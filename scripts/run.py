#!/usr/bin/env python3
"""Run the Tamarin lemmas listed in analysis/runs.json and compare to the baseline.

Usage:
  scripts/run.py --tier fast                 # every fast-tier run
  scripts/run.py --tier slow --jobs 2        # the long privacy proofs
  scripts/run.py --only 'shortcut\\.'         # regex on run ids
  scripts/run.py --tier fast --update-baseline   # write today's verdicts as the new baseline

Writes <out>/results.json, <out>/report.md and <out>/logs/<id>.log.
Exit code: 0 all runs match the baseline, 1 some verdict changed,
2 a sanity lemma found no trace or a run errored (results not trustworthy).

A run that hits its timeout or runs out of memory is "not_finished". It never
counts as verified.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNS = ROOT / "analysis" / "runs.json"

VERDICT_RE = re.compile(
    r"^\s*(?:DiffLemma:\s*)?(?P<lemma>[A-Za-z0-9_]+)\s*(?:\([a-z-]+\))?\s*:\s*"
    r"(?P<verdict>verified|falsified - found trace|falsified - no trace found|analysis incomplete)"
    r"(?:\s*\((?P<steps>\d+) steps\))?"
)


def tamarin_cmd(run, tamarin):
    cmd = [tamarin]
    if run.get("diff"):
        cmd.append("--diff")
    cmd.append(f"--prove={run['lemma']}")
    cmd += [f"-D{f}" for f in run.get("flags", [])]
    cmd.append(str(ROOT / run["theory"]))
    rts = os.environ.get("TAMARIN_RTS", "+RTS -N1 -RTS").split()
    return cmd + rts


# Message derivation warnings are expected: proof checks are modeled as pattern
# matches on the only terms that pass them. Any other wellformedness category
# (unbound variables, fact arity, Fr misuse...) usually means a broken edit.
EXPECTED_WF = {"Message Derivation Checks"}


def wellformedness_categories(out):
    if "wellformedness check" not in out.lower():
        return []
    text = out.split("wellformedness checks failed!", 1)[-1]
    cats = set()
    lines = text.splitlines()
    for i in range(len(lines) - 1):
        if re.fullmatch(r"=+", lines[i + 1].strip() or "x") and lines[i].strip():
            cats.add(lines[i].strip())
    return sorted(cats - EXPECTED_WF)


def run_one(run, tamarin, logdir, timeout_scale):
    timeout = int(run.get("timeout", 300) * timeout_scale)
    cmd = ["timeout", "-k", "15", str(timeout)] + tamarin_cmd(run, tamarin)
    env = dict(os.environ, LANG="C.UTF-8", LC_ALL="C.UTF-8")
    t0 = time.time()
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=env, cwd=ROOT)
    secs = round(time.time() - t0)
    out = proc.stdout.decode("utf-8", "replace")
    (logdir / f"{run['id']}.log").write_text(" ".join(cmd) + "\n\n" + out)

    res = {"id": run["id"], "seconds": secs, "exit": proc.returncode,
           "wellformedness_warnings": wellformedness_categories(out)}
    if proc.returncode in (124, 137) or "heap overflow" in out or "out of memory" in out.lower():
        res["verdict"] = "not_finished"
        return res
    verdict = None
    for line in out.splitlines()[::-1]:
        m = VERDICT_RE.match(line)
        if m and m.group("lemma") in (run["lemma"], "Observational_equivalence"):
            v = m.group("verdict")
            verdict = {"verified": "verified",
                       "falsified - found trace": "falsified",
                       "falsified - no trace found": "falsified",
                       "analysis incomplete": "not_finished"}[v]
            res["steps"] = int(m.group("steps")) if m.group("steps") else None
            break
    if verdict is None:
        res["verdict"] = "error"
        res["error"] = "no verdict for the lemma in Tamarin's output (see log)"
    else:
        res["verdict"] = verdict
    return res


def classify(run, res):
    exp, got, kind = run["expect"], res["verdict"], run["kind"]
    if got == "error":
        return "ERROR"
    if kind == "sanity" and got != "verified":
        return "SANITY FAILED"
    if got == exp:
        return "same"
    if got == "not_finished":
        return "did not finish"
    if exp == "not_finished":
        return f"now finishes: {got}"
    if kind in ("proof", "open"):
        return "NEW ATTACK" if got == "falsified" else "changed"
    if kind == "attack":
        return "known attack no longer found"
    if kind == "fixed":
        return "fix no longer holds"
    return "changed"


def report(runs_by_id, results, out, header):
    lines = [header, "",
             "| Run | Flags | Lemma | Kind | Baseline | Now | Time | Status |",
             "|---|---|---|---|---|---|---|---|"]
    for r in results:
        run = runs_by_id[r["id"]]
        flags = " ".join(run.get("flags", [])) or "-"
        wf = (" (wellformedness: " + ", ".join(r["wellformedness_warnings"]) + ")"
              if r.get("wellformedness_warnings") else "")
        lines.append(f"| `{r['id']}` | {flags} | {run['lemma']} | {run['kind']} | "
                     f"{run['expect']} | {r['verdict']} | {r['seconds']}s | {r['status']}{wf} |")
    changed = [r for r in results if r["status"] != "same"]
    lines += ["", f"{len(results)} runs, {len(changed)} differ from the baseline."]
    lines += ["", "Kinds: proof should hold; attack is a known attack (falsified = still there); "
              "fixed is a known attack under the FIXES flags (should stay gone); sanity must "
              "find a trace; open never finished before. not_finished means timeout or out "
              "of memory, never a pass."]
    (out / "report.md").write_text("\n".join(lines) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tier", choices=["fast", "slow", "all"], default="fast")
    ap.add_argument("--only", help="regex on run ids")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2)))
    ap.add_argument("--out", default=str(ROOT / "out"))
    ap.add_argument("--tamarin", default=os.environ.get("TAMARIN", "tamarin-prover"))
    ap.add_argument("--timeout-scale", type=float, default=1.0)
    ap.add_argument("--update-baseline", action="store_true",
                    help="write today's verdicts into analysis/runs.json (except sanity failures and errors)")
    ap.add_argument("--header", default="## Tamarin results")
    a = ap.parse_args()

    if not shutil.which(a.tamarin):
        sys.exit(f"tamarin-prover not found ({a.tamarin}); run scripts/setup-tamarin.sh")

    cfg = json.loads(RUNS.read_text())
    runs = [r for r in cfg["runs"]
            if (a.tier == "all" or r["tier"] == a.tier)
            and (not a.only or re.search(a.only, r["id"]))]
    if not runs:
        sys.exit("no runs selected")
    out = Path(a.out)
    (out / "logs").mkdir(parents=True, exist_ok=True)

    # progress.txt grows one line per finished run, for anyone following along.
    progress = out / "progress.txt"
    with progress.open("a") as fh:
        fh.write(f"started {len(runs)} runs ({a.tier} tier{', only ' + a.only if a.only else ''})\n")

    results = []
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(run_one, r, a.tamarin, out / "logs", a.timeout_scale): r for r in runs}
        for f in cf.as_completed(futs):
            run = futs[f]
            res = f.result()
            res["status"] = classify(run, res)
            results.append(res)
            line = f"{res['status']:>28}  {run['id']}: {res['verdict']} ({res['seconds']}s)"
            print(line, flush=True)
            with progress.open("a") as fh:
                fh.write(line.strip() + "\n")

    order = {r["id"]: i for i, r in enumerate(runs)}
    results.sort(key=lambda r: order[r["id"]])
    by_id = {r["id"]: r for r in runs}
    (out / "results.json").write_text(json.dumps(
        {"tier": a.tier, "results": results}, indent=2) + "\n")
    report(by_id, results, out, a.header)

    if a.update_baseline:
        for r in results:
            if r["status"] not in ("same", "ERROR", "SANITY FAILED"):
                by_id[r["id"]]["expect"] = r["verdict"]
        RUNS.write_text(json.dumps(cfg, indent=2) + "\n")

    if any(r["status"] in ("ERROR", "SANITY FAILED") for r in results):
        return 2
    if any(r["status"] != "same" for r in results):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
