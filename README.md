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
below are the ones both models check. Names match the Tamarin lemmas and the
Lean theorems.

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
the parties that key covers; both models state that escape explicitly.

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

### Binding a payment to who sends the request

Sometimes a request carries two proofs: a MOLE spend, and a separate proof of
who sends it, such as a platform's Web Bot Auth signature. When the RP treats
them as coming from one party, it has to tie the payment to that sender. It
either keeps the sender it challenged next to the nonce, or puts a salted
commitment to the sender in the spend context, which the receipt covers. When a
MOLE proof itself covers the request and there is no other proof, there is
nothing to bind.

The Lean proofs (`lean/MoleGames/Requester/`, see `lean/README.md`) hold for any
way of recognizing the sender: message signatures, DPoP, client certificates,
TLS exporter values, cookies, bearer tokens. They check:

- **A receipt stays with its sender:** a payment is redeemed only for the sender
  its challenge was issued to, so an attacker can't strip the operator's
  signature and re-sign with its own key, or send the receipt with no signature.
  This assumes nothing about how senders are recognized.
- **The sender vouches for the receipt:** a receipt POST accepted for a sender
  carries a body that sender authenticated. This needs evidence that is hard to
  forge and that covers the body: a message signature over the body digest, or
  an authenticated connection. It fails with certainty for a signature that
  leaves the body out, for DPoP, and for cookies and bearer tokens.
- **Hiding:** the commitment tells the Moderator nothing about the sender, and
  two spends don't link through it, with fresh salts or salts from a PRF over
  distinct nonces.
- **Requests without authentication:** they need a commitment too. If an RP
  leaves it out, the Moderator sees which requests were authenticated, and can
  strip the commitment from a spend context, so that anybody can redeem the
  receipt. If every spend context has one, the receipt stays with its sender
  even if the Moderator doesn't follow the protocol. An RP that keeps the sender
  next to the nonce has neither problem.
- **Bytes:** the encodings are unambiguous if the nonce, the salt and the
  commitment have fixed lengths, and collide if they may vary.

Not covered: that the payer is one of the operator's own users. An operator
can have any credential holder pay its challenges, so this binds operator
accountability, not user membership. With a bearer credential, "the sender" is
anyone who has learned it. A key per user would let the RP track users by the
signature, whatever the Moderator learns.

`docs/findings.md` lists which goals hold on the drafts as written, the
attacks found, and the proposed fixes.

## Approach: two models, side by side

The drafts are modeled twice, and the two models are developed together.

- **Tamarin** (`model/`) is a symbolic model: cryptography is perfect and the
  network attacker manipulates terms. It searches automatically, so it is good
  at finding attacks and gives a concrete trace when a goal fails. Security
  goals are trace lemmas (`model/mole_security.spthy`) and privacy goals are
  observational-equivalence lemmas (`model/mole_privacy.spthy`).
- **Lean** (`lean/`) is a computational, game-based model in Lean 4 with
  VCV-io. HMAC, VOLE-IHAT and VOLE-ACT are abstract schemes, and each theorem
  bounds the attacker's success probability by a named assumption about one of
  them, so every result says what it relies on. Privacy goals are
  indistinguishability games. Every proof is machine-checked, with no `sorry`.

They share the goal names, the `FIX_*` flags and the pinned drafts commit,
and `lean/README.md` maps each Lean theorem to its Tamarin lemma. A result in
one model is a lead for the other: Tamarin's attacks appear in Lean as
explicit attackers that win with probability 1, and goals Tamarin can't finish
in time (full S6, S10 with the fixes, P_CROSS, P_MULTI, P_CRED) are proved in
Lean under its assumptions. Where the two differ in scope, `lean/README.md`
says how. The Lean model covers only the VOLE schemes (EC-IHAT and EC-ACT were
dropped); the EC-IHAT linkage stays a Tamarin-only run.

Both run for now:

- Tamarin: `check.yml` (fast tier on every change to the model), `daily.yml`
  (drafts sync), `slow.yml` (weekly slow tier).
- Lean: `lean.yml` builds the proofs on every change under `lean/` and fails if
  any theorem uses `sorry` or an extra axiom.

The daily drafts check updates the Tamarin model only. Lean changes are made
by hand alongside, for now.

## Layout

| Path | What |
|---|---|
| `model/mole_security.spthy` | Trace properties: endorsement (H1, S1-S3b), credentials (H2, S4-S6), moderation with a Relying Party (S7-S10b). |
| `model/mole_privacy.spthy` | Diff-equivalence: P_GRANT, P_CROSS, P_MULTI, P_CRED (+ ECIHAT, NO_KEY_CHECK). |
| `analysis/pin.json` | Drafts commit the model matches (starts at `7440ecb`, 2026-12-14). |
| `analysis/runs.json` | Every run (theory, flags, lemma, tier, timeout) and its baseline verdict. |
| `analysis/watched.json` | Draft files whose changes trigger analysis. |
| `docs/spec-map.md` | Draft section to model rule to lemma. |
| `docs/findings.md` | Known attacks and the proposed fixes. |
| `lean/` | Game-based (computational) proofs of the security and privacy goals in Lean 4 with VCV-io; see `lean/README.md`. |
| `scripts/setup-tamarin.sh` | Installs pinned Tamarin 1.10.0 and Maude 3.5.1 (checksums pinned). |
| `scripts/watch.py` | Diffs the drafts against the pin. |
| `scripts/run.py` | Runs lemmas, compares to the baseline, writes a report. |
| `.claude/skills/mole-analysis/` | The one analysis procedure used by the daily job and by `@analyzer`. |
| `fork-setup/` | The `@analyzer` workflow for a fork of the drafts repo: on an issue it proposes the spec and model change and checks soundness; on a PR it analyzes the change. |

## Flags

Security model: `SHARED_RP_KEY` (one MAC key per platform), `SHORTCUT`
(attack-finding aid; attacks found with it are real), and the proposed fixes
`FIX_SPEND_NONCE`, `FIX_ORIGIN`, `FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`, or
`FIXES` for all four. With no fix flag the moderation rules are exactly the
drafts as written.

## Tiers and baseline

- **Fast** (every PR, daily, `@analyzer`): the security lemmas that prove in
  seconds, the known attacks under `SHORTCUT`, the same lemmas under `FIXES`,
  and P_GRANT.
- **Slow** (weekly, on demand, or the `slow-tier` label on a PR): full-model
  S6/S8/S10, P_CROSS, P_MULTI, P_CRED, and the EC-IHAT linkage.

Each run has a `kind`: `proof` (should hold), `attack` (known attack, expected
to be found), `fixed` (known attack under the fix flags, expected to be gone),
`sanity` (an exists-trace lemma that must find a trace, so a model edit that
breaks the protocol run can't pass silently), `open` (never finished).
A timeout is `not_finished` and never a pass.

## Workflows

- `check.yml`: fast tier on PRs and pushes that touch the model, scripts or baseline.
- `daily.yml`: compares the drafts' main to the pin. If a watched draft changed,
  Claude updates the model, the workflow re-runs the fast tier and opens a PR
  here with the pin bump, edits, results and draft issue text. Nothing is posted
  to the drafts repo.
- `slow.yml`: slow tier, weekly / manual / `slow-tier` label.
- `lean.yml`: builds the Lean proofs and checks that no theorem uses `sorry` or an extra axiom.
- `analyzer.yml`: `@analyzer` on an issue or PR here. Link a drafts PR or commit
  in the comment to analyze it.

## Running locally

```
scripts/setup-tamarin.sh
export PATH="$HOME/.local/mole-tools/bin:$PATH" MAUDE_LIB="$HOME/.local/mole-tools/maude"
python3 scripts/run.py --tier fast
python3 scripts/watch.py
cd lean && lake exe cache get && lake build   # Lean proofs
```
