#!/usr/bin/env python3
"""Build the Lean proofs and check what every main theorem rests on.

  scripts/check.py [--out DIR] [--header TEXT] [--timeout MIN]

Runs `lake build` in lean/, then `lake env lean scripts/CheckAxioms.lean`,
which prints the axioms behind each main theorem. A theorem counts as proved
only if it builds and uses nothing beyond Lean's standard axioms (propext,
Classical.choice, Quot.sound). One that uses `sorry` is NOT PROVED, never a
pass. The list of main theorems is the `#print axioms` lines in
lean/scripts/CheckAxioms.lean.

Writes DIR/report.md (a table), DIR/results.json, DIR/build.log and
DIR/progress.txt (one line per stage, read by the @analyzer status comment).

Exit 0: every main theorem proved. 1: the build worked but some theorem is
not proved, missing or uses an extra axiom. 2: the build failed or timed out.
"""
import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
AXIOMS_FILE = LEAN / "scripts" / "CheckAxioms.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "out" / "check"))
    ap.add_argument("--header", default="## Lean proof check")
    ap.add_argument("--timeout", type=float, default=90, help="minutes for lake build")
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    progress = open(out / "progress.txt", "a", buffering=1)

    def note(line):
        progress.write(line + "\n")
        print(line, flush=True)

    names = re.findall(r"^#print axioms\s+(\S+)", AXIOMS_FILE.read_text(), re.M)
    note(f"started: lake build, then the axiom check of {len(names)} main theorems")

    # Build, streaming the log so progress shows while it runs.
    t0 = time.time()
    errors = []
    with open(out / "build.log", "w") as log:
        p = subprocess.Popen(["lake", "build"], cwd=LEAN, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        try:
            for line in p.stdout:
                log.write(line)
                s = line.strip()
                m = re.search(r"Built (MoleGames\S*)", s)
                if m:
                    note(f"built {m.group(1)}")
                if s.startswith("error") or ": error" in s:
                    errors.append(s)
                    if len(errors) <= 20:
                        note(s[:300])
                if time.time() - t0 > a.timeout * 60:
                    p.kill()
                    errors.append(f"lake build passed the {a.timeout:g}-minute limit")
                    break
            rc = p.wait()
        except Exception as e:  # noqa: BLE001
            p.kill()
            errors.append(str(e))
            rc = 1
    build_secs = round(time.time() - t0)
    build_ok = rc == 0
    note(f"lake build {'finished' if build_ok else 'FAILED'} in {build_secs}s")

    results = []
    if build_ok:
        r = subprocess.run(["lake", "env", "lean", str(AXIOMS_FILE.relative_to(LEAN))],
                           cwd=LEAN, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (out / "axioms.txt").write_text(r.stdout)
        found = {}
        for line in r.stdout.splitlines():
            m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
            if m:
                found[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
                continue
            m = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
            if m:
                found[m.group(1)] = []
        for n in names:
            key = next((k for k in found if k == n or k.endswith("." + n)), None)
            if key is None:
                status, detail = "MISSING", "not found (renamed, removed or failed to build)"
            else:
                ax = found[key]
                extra = [x for x in ax if x not in STANDARD]
                if "sorryAx" in ax:
                    status, detail = "NOT PROVED", "uses sorry"
                elif extra:
                    status, detail = "EXTRA AXIOM", ", ".join(extra)
                else:
                    status, detail = "proved", ""
            results.append({"theorem": n, "status": status, "detail": detail})
            note(f"{n}: {status}{' (' + detail + ')' if detail else ''}")

    ok = build_ok and all(x["status"] == "proved" for x in results)
    code = 0 if ok else (2 if not build_ok else 1)
    lines = [a.header, ""]
    if not build_ok:
        lines += [f"**The Lean build failed** after {build_secs}s, so no theorem is checked.", ""]
        if errors:
            lines += ["First errors:", "", "```"] + [e[:300] for e in errors[:20]] + ["```", ""]
    else:
        n_ok = sum(x["status"] == "proved" for x in results)
        lines += [f"Build finished in {build_secs}s. **{n_ok} of {len(results)} main theorems proved** "
                  "with only Lean's standard axioms." if ok else
                  f"Build finished in {build_secs}s. **{n_ok} of {len(results)} main theorems proved**; "
                  "the rest are listed below and are not results.", "",
                  "| Theorem | Status | Detail |", "|---|---|---|"]
        lines += [f"| `{x['theorem']}` | {x['status']} | {x['detail']} |" for x in results]
        lines.append("")
    (out / "report.md").write_text("\n".join(lines) + "\n")
    (out / "results.json").write_text(json.dumps(
        {"build_ok": build_ok, "build_seconds": build_secs, "errors": errors[:50],
         "theorems": results}, indent=2) + "\n")
    note(f"done: {'all main theorems proved' if ok else 'not all proved'}")
    return code


if __name__ == "__main__":
    sys.exit(main())
