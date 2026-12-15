#!/usr/bin/env python3
"""Compare the MOLE drafts against the commit the model is pinned to.

  scripts/watch.py                      # clone upstream main into out/drafts
  scripts/watch.py --drafts-dir PATH    # use an existing checkout (e.g. a fork or PR head)
  scripts/watch.py --ref <sha|branch>   # compare a specific upstream ref

Writes out/watch.json and out/drafts.diff (watched files only). In GitHub
Actions also sets outputs: changed (true if a watched draft changed), head,
head_short. Exit 0 either way; it only reports.
"""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def git(*args, cwd):
    return subprocess.run(["git", *args], cwd=cwd, check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--drafts-dir")
    ap.add_argument("--ref")
    ap.add_argument("--out", default=str(ROOT / "out"))
    a = ap.parse_args()

    pin = json.loads((ROOT / "analysis" / "pin.json").read_text())
    watched = json.loads((ROOT / "analysis" / "watched.json").read_text())
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)

    if a.drafts_dir:
        d = Path(a.drafts_dir).resolve()
        # Make sure the pinned commit is present (a fork may not have it yet).
        try:
            git("cat-file", "-e", pin["commit"] + "^{commit}", cwd=d)
        except subprocess.CalledProcessError:
            git("fetch", "--quiet", pin["repo"], pin["branch"], cwd=d)
        head = git("rev-parse", a.ref or "HEAD", cwd=d)
    else:
        d = out / "drafts"
        if not (d / ".git").exists():
            subprocess.run(["git", "clone", "--quiet", "--filter=blob:none",
                            pin["repo"], str(d)], check=True)
        else:
            git("fetch", "--quiet", "origin", cwd=d)
        if a.ref:
            git("fetch", "--quiet", "origin", a.ref, cwd=d)
            head = git("rev-parse", "FETCH_HEAD", cwd=d)
        else:
            head = git("rev-parse", f"origin/{pin['branch']}", cwd=d)
        git("checkout", "--quiet", "--detach", head, cwd=d)

    files = [f for f in git("diff", "--name-only", pin["commit"], head, cwd=d).splitlines() if f]
    modeled = [f for f in files if f in watched["modeled"]]
    adjacent = [f for f in files if f in watched["adjacent"]]
    diff = ""
    if modeled or adjacent:
        diff = git("diff", pin["commit"], head, "--", *(modeled + adjacent), cwd=d)
    (out / "drafts.diff").write_text(diff + ("\n" if diff else ""))
    commits = git("log", "--oneline", f"{pin['commit']}..{head}", cwd=d) if head != pin["commit"] else ""
    info = {
        "pin": pin["commit"], "head": head, "drafts_dir": str(d),
        "commits": commits.splitlines(),
        "changed_files": files, "modeled_changed": modeled, "adjacent_changed": adjacent,
        "changed": bool(modeled or adjacent),
    }
    (out / "watch.json").write_text(json.dumps(info, indent=2) + "\n")
    print(json.dumps(info, indent=2))

    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a") as f:
            f.write(f"changed={'true' if info['changed'] else 'false'}\n")
            f.write(f"head={head}\nhead_short={head[:7]}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
