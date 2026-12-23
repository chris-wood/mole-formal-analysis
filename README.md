# mole-formal-analysis

Formal analysis of the MOLE drafts
([Moderation-of-unLinkable-Endorsements/internet-drafts](https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts)),
pinned to a drafts commit (`analysis/pin.json`) and kept in step with the
drafts by a daily check, plus an `@analyzer` tag for on-demand analysis of a
spec change.

## What MOLE should guarantee

MOLE has three parties beyond the Client: an Anchor that vouches for a Client
(an Endorsement), a Moderator that turns Endorsements into Credentials and
accepts Credentials when a Client spends them, and a Relying Party (RP), a
website that asks for a spend and trusts the Moderator's receipt. The goals
below are the ones the Lean model proves. `lean/README.md` maps each goal to
its theorem.

### Security goals

Endorsements (Anchor to Client to Moderator):

- **H1, endorsement key secrecy:** an honest Client's Endorsement key never
  becomes known to anyone else, Anchors and Moderators included.
- **S1, redemptions trace to grants:** every redemption a Moderator accepts
  comes from an Endorsement that an Anchor in that Moderator's configured set
  actually granted.
- **S2, bounded reuse:** one Endorsement is redeemed at most
  `presentation_limit` times at each Moderator.
- **S3a, bound to the issuance request:** a redemption carries the Client's own
  Credential request, so nobody can swap in another request.
- **S3b, bound to the Moderator:** a redemption made for one Moderator can't be
  replayed at another.

Credentials (Moderator and Client):

- **H2, stored Credentials are real:** a Credential a Client keeps was actually
  issued by the Moderator.
- **S4, presentations trace to issuance:** every presentation the Moderator
  accepts uses a Credential it issued, never more presentations than
  Credentials.
- **S5, one use per Credential:** a Moderator accepts each Credential at most
  once.
- **S6, revocation sticks:** when the Moderator answers a Client's replacement
  request with the blocked state, that Credential is never accepted, unless an
  `ok` Credential was issued for the same request.

Moderation with an RP (the HTTP moderation draft):

- **S7, receipts are real:** an RP accepts a receipt only if the Moderator
  accepted a presentation for that spend.
- **S8, one receipt, one session:** a receipt opens at most one RP session.
- **S9, receipts stay with their RP:** a receipt issued for one RP isn't
  accepted by another.
- **S10, the RP's revoke wins:** if the RP decides to revoke, the Moderator
  never issues an `ok` update for that receipt.
- **S10b, refunds can't be inflated:** an update issued from a refund context
  carries exactly the state the RP decided.

When an RP's key or the Moderator leaks, S7 to S10b are allowed to fail for
the parties that key covers; the model states that escape explicitly.

### Privacy goals

- **P_GRANT, grants don't link to redemptions:** a Moderator, even working
  with the Anchors, can't tell which grant, or which Anchor, a redemption came
  from.
- **P_CROSS, Moderators can't link a Client:** redemptions of the same
  Endorsement at two different Moderators can't be linked.
- **P_MULTI, reuse doesn't link:** two redemptions of one Endorsement at the
  same Moderator, within `presentation_limit`, can't be linked.
- **P_CRED, the update chain doesn't link:** the Moderator can't link a
  presentation to the issuance, or to the earlier presentation, that produced
  the Credential being spent. This includes the Moderator answering the
  replacement requests of the Clients it is trying to tell apart; there the
  goal needs a rule against selective failure (see `docs/findings.md`,
  finding 5).

`docs/findings.md` lists which goals hold on the drafts as written, the
attacks found, and the proposed fixes.

## Approach: game-based proofs in Lean

The drafts are modeled in Lean 4 with VCV-io (`lean/`), as a computational,
game-based model. HMAC, VOLE-IHAT and VOLE-ACT are abstract schemes, and each
theorem bounds the attacker's success probability by a named assumption about
one of them, so every result says what it relies on. Privacy goals are
indistinguishability games. The known attacks are explicit attackers that win
with probability 1. Every proof is machine-checked, and CI fails if a main
theorem uses `sorry` or an axiom beyond Lean's standard three. The model covers
only the VOLE schemes; EC-IHAT and EC-ACT are out of scope.

This repo used to keep a symbolic Tamarin model alongside. It was retired on
2026-12-23; `docs/findings.md` keeps its results as history, and the git
history before that date has the model.

## Layout

| Path | What |
|---|---|
| `lean/` | The model and the game-based proofs; see `lean/README.md` for every theorem, bound and assumption. |
| `lean/scripts/CheckAxioms.lean` | The list of main theorems; prints the axioms each one uses. |
| `analysis/pin.json` | Drafts commit the model matches (starts at `7440ecb`, 2026-12-14), and `adopted_fixes`: the fixes the drafts at that commit already require. |
| `analysis/watched.json` | Draft files whose changes trigger analysis. |
| `docs/spec-map.md` | Draft section to Lean definition to theorem. |
| `docs/findings.md` | Known attacks, the proposed fixes, and the history of results. |
| `scripts/setup-lean.sh` | Installs elan and fetches the Mathlib build cache. |
| `scripts/check.py` | Builds the proofs and checks what every main theorem rests on; writes a report. |
| `scripts/watch.py` | Diffs the drafts against the pin. |
| `scripts/mole` | One command for both (`mole check`, `mole build`, `mole lean FILE`, `mole watch`), the one Claude is allowed to run in workflows. |
| `.claude/skills/mole-analysis/` | The one analysis procedure used by the daily job and by `@analyzer`. |
| `fork-setup/` | The `@analyzer` workflow for a fork of the drafts repo: on an issue it proposes the spec and model change and checks soundness; on a PR it analyzes the change. |

## Fixes as flags

`Moderation.Fixes` (`lean/MoleGames/Moderation/Defs.lean`) holds the proposed
fixes `FIX_SPEND_NONCE`, `FIX_ORIGIN`, `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`;
a shared platform key is a non-injective `keyOf`. The theorems are stated for
the configurations they need. The drafts as written are the configuration with
exactly `adopted_fixes` set.

## What a check reports

`scripts/check.py` builds `lean/` and runs `CheckAxioms.lean`. Each main theorem
is **proved** (only Lean's standard axioms), **NOT PROVED** (uses `sorry`),
**EXTRA AXIOM** or **MISSING**; a failed build checks nothing. Only "proved" is
a result.

## Workflows

- `lean.yml`: builds the proofs on every change under `lean/` and fails if any
  main theorem uses `sorry` or an extra axiom.
- `daily.yml`: compares the drafts' main to the pin. If a watched draft changed,
  Claude updates the Lean model from the diff, the workflow re-checks the
  proofs and opens a PR here (branch `drafts-lean/<commit>`) with the pin bump,
  edits, proof results and draft issue text. Nothing is posted to the drafts repo.
- `analyzer.yml`: `@analyzer` on an issue or PR here. Link a drafts PR or commit
  in the comment to analyze it.

## Running locally

```
scripts/setup-lean.sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/mole check          # build and check every main theorem; report in out/check
scripts/mole watch          # diff the drafts against the pin
```

VCV-io has no prebuilt cache, so the first build compiles it (several minutes).
