import MoleGames.Moderation.Defs

/-!
# The moderation invariant

`Inv fx keyOf mk s q` relates the honest parties' state `s` to the MAC game state `q`. It has three
parts:

* `Base`: facts that hold in every run;
* `NoColl`: facts that hold unless two tag queries collided;
* `Good`: facts that hold unless a verification accepted a message that was never tagged.

`inv_step` shows that every oracle query preserves it, so it holds at the end of every run
(`inv_reachable`). The security theorems read the properties off it.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

variable {M R N T I : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]

/-- MAC game state of the moderation game. -/
abbrev MState (I R N T : Type) := AuthState I (Msg R N T) T

variable (fx : Fixes) (keyOf : R → I) (mk : I → M)

/-- Facts that hold in every run. -/
structure Base (s : ModState R N T) (q : MState I R N T) : Prop where
  fresh : ∀ sid, s.next ≤ sid → s.sessions sid = none
  sess : ∀ sid ss, s.sessions sid = some ss →
    ss.n = nonceOf fx sid ∧ ss.o = originOf fx ss.rp ∧
      (keyOf ss.rp, Msg.spend ss.n ss.o, ss.sc) ∈ q.tagged
  acc : ∀ r sid sc nf, Event.rpAccept r sid sc nf ∈ s.log →
    ∃ ss, s.sessions sid = some ss ∧ ss.rp = r ∧ ss.sc = sc ∧ ss.phase ≠ .challenged
  nodup : ((presNfs s.log).map fun p => (mk (keyOf p.1), p.2)).Nodup
  used : ∀ p ∈ presNfs s.log, p ∈ s.usedNf
  zero : fx.zeroDefault = true → ∀ r rc,
    Event.updateIssued r rc .ok ∈ s.log → Event.updateFromRP r rc .ok ∈ s.log
  one : fx.oneUpdate = true → ∀ r1 r2 rc st1 st2,
    Event.rpDecides r1 rc st1 ∈ s.log → Event.rpDecides r2 rc st2 ∈ s.log → st1 = st2
  dec : ∀ r rc st, Event.rpDecides r rc st ∈ s.log → rc ∈ s.decided
  dsess : ∀ r rc st, Event.rpDecides r rc st ∈ s.log →
    ∃ sid ss, s.sessions sid = some ss ∧ ss.phase = .decided rc st

/-- Facts that hold unless two tag queries collided. -/
structure NoColl (s : ModState R N T) (q : MState I R N T) : Prop where
  inj : ∀ e1 ∈ q.tagged, ∀ e2 ∈ q.tagged, e1.2.2 = e2.2.2 → e1.1 = e2.1 ∧ e1.2.1 = e2.2.1
  s8 : fx.spendNonce = true → (rpAccKeys s.log).Nodup

/-- What an RP acceptance is justified by, when no MAC was forged. -/
def AccOK (e : Event R N T) (earlier : List (Event R N T)) : Prop :=
  match e with
  | .rpAccept r _ sc nf => (∃ r2, keyOf r2 = keyOf r ∧ originOf fx r2 = originOf fx r ∧
      Event.presAccept r2 nf sc ∈ earlier) ∨ KeyLeaked keyOf earlier (keyOf r)
  | _ => True

/-- Facts that hold unless a verification accepted a message that was never tagged. -/
structure Good (s : ModState R N T) (q : MState I R N T) : Prop where
  rcpt : ∀ i sc nf o t, (i, Msg.receipt sc nf o, t) ∈ q.tagged →
    (∃ r2, keyOf r2 = i ∧ originOf fx r2 = o ∧ Event.presAccept r2 nf sc ∈ s.log) ∨
      KeyLeaked keyOf s.log i
  refund : ∀ i st rc t, (i, Msg.refund st rc, t) ∈ q.tagged →
    (∃ r, Event.rpDecides r rc st ∈ s.log) ∨ KeyLeaked keyOf s.log i
  acc : AllPrec (AccOK fx keyOf) s.log
  upd : S10b keyOf mk s.log
  ver : ∀ sid ss rc, s.sessions sid = some ss →
    (ss.phase = .established rc ∨ ∃ st, ss.phase = .decided rc st) →
      (keyOf ss.rp, Msg.receipt ss.sc rc.nf ss.o, rc.tag) ∈ q.tagged

theorem KeyLeaked.mono {l l' : List (Event R N T)} {i : I} (h : ∀ e ∈ l, e ∈ l')
    (hl : KeyLeaked keyOf l i) : KeyLeaked keyOf l' i := by
  obtain ⟨r, hr, hk⟩ := hl
  exact ⟨r, h _ hr, hk⟩

theorem KeyLeaked.mod {l : List (Event R N T)} {i : I} (hl : KeyLeaked keyOf l i) :
    ModLeaked keyOf mk l (mk i) := by
  obtain ⟨r, hr, hk⟩ := hl
  exact ⟨r, hr, by rw [hk]⟩

theorem ModLeaked.mono {l l' : List (Event R N T)} {m : M} (h : ∀ e ∈ l, e ∈ l')
    (hl : ModLeaked keyOf mk l m) : ModLeaked keyOf mk l' m := by
  obtain ⟨r, hr, hk⟩ := hl
  exact ⟨r, h _ hr, hk⟩

theorem leakedB_iff (l : List (Event R N T)) (i : I) :
    leakedB keyOf l i = true ↔ KeyLeaked keyOf l i := by
  unfold leakedB KeyLeaked
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    cases e <;> simp at h
    exact ⟨_, he, h⟩
  · rintro ⟨r, hr, hk⟩
    exact ⟨_, hr, by simp [hk]⟩

/-- The moderation invariant. -/
def Inv (s : ModState R N T) (q : MState I R N T) : Prop :=
  Base fx keyOf mk s q ∧ (q.collided = true ∨ NoColl fx s q) ∧
    (q.forged = true ∨ Good fx keyOf mk s q)

end MoleGames.Moderation
