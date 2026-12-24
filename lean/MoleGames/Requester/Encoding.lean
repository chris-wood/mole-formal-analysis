import MoleGames.Deploy.Encoding

/-!
# The bytes of the sender commitment

The game (`Defs.lean`) takes the commitment as a function `H r k` and the spend context as a
message over `(n, c)`. This file covers the step from there to bytes, for the example in the
drafts' section on binding a spend to the sender of a request:

```
sender_id     = method || 0x00 || value
commitment    = SHA-256("MOLE-Sender-Commitment-v1" || 0x00 || salt ||
                        I2OSP(len(sender_id), 2) || sender_id)
spend_context = nonce || commitment || HMAC(k, input || commitment)
```

`input` is the spend context input of `Deploy/Encoding.lean`, which ends with the nonce.

* **Commitment input.** With salts of one length, the bytes determine the salt and the identifier
  (`commitInput_inj`). The length in front of the identifier is not enough: if the length of the
  salt may vary, two well-formed identifiers share an input (`commitInput_collision`).
* **MAC input.** With a 32-octet nonce, the bytes determine the parameters, the nonce and the
  commitment (`boundInput_inj`), and they are never the input of a spend context without a
  commitment, of a receipt or of a refund context (`boundInput_ne_taggedEnc`). If the length of
  the nonce may vary, octets move between the nonce and the commitment (`boundInput_collision`).
* **Spend context.** With a nonce and a commitment of fixed length, the bytes determine the three
  parts (`boundContext_inj`).
* **Identifier.** The zero octet keeps the method apart from the value (`senderId_inj`), so
  identifiers of two methods never coincide, and none is the identifier of a request without
  authentication (`senderId_ne_noSender`). Without it they can coincide
  (`unseparated_collision`).
-/

namespace MoleGames.Requester.Encoding

open MoleGames.Deploy

/-! ## Identifiers -/

/-- `method || 0x00 || value`. -/
def senderId (method value : Bytes) : Bytes := method ++ 0 :: value

/-- The identifier of every request without authentication: method `none`, empty value. -/
def noSender : Bytes := senderId (ascii "none") []

/-- An identifier determines its method and its value, if methods contain no zero octet. -/
theorem senderId_inj {m m' v v' : Bytes} (hm : (0 : UInt8) ∉ m) (hm' : (0 : UInt8) ∉ m')
    (h : senderId m v = senderId m' v') : m = m' ∧ v = v' := by
  induction m generalizing m' with
  | nil =>
    cases m' with
    | nil => simpa [senderId] using h
    | cons b l =>
      simp only [senderId, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hm'
  | cons a l ih =>
    cases m' with
    | nil =>
      simp only [senderId, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hm
    | cons b l' =>
      simp only [senderId, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun hx => hm (List.mem_cons_of_mem _ hx))
        (fun hx => hm' (List.mem_cons_of_mem _ hx)) h
      exact ⟨rfl, rfl⟩

/-- No other method yields the identifier of a request without authentication. -/
theorem senderId_ne_noSender {m v : Bytes} (hm : (0 : UInt8) ∉ m) (hne : m ≠ ascii "none") :
    senderId m v ≠ noSender := fun h =>
  hne (senderId_inj hm (by decide) h).1

/-- Without the zero octet, identifiers of two methods can coincide. -/
theorem unseparated_collision :
    ascii "a" ≠ ascii "ab" ∧ ascii "a" ++ ascii "bc" = ascii "ab" ++ ascii "c" := by decide

/-! ## The commitment input -/

/-- `"MOLE-Sender-Commitment-v1" || 0x00 || salt || I2OSP(len(sender_id), 2) || sender_id`. -/
def commitInput (salt sid : Bytes) : Bytes :=
  ascii "MOLE-Sender-Commitment-v1" ++ 0 :: (salt ++ lp sid)

/-- With salts of the same length, the commitment input determines the salt and the
identifier. -/
theorem commitInput_inj {salt salt' sid sid' : Bytes} (hs : salt.length = salt'.length)
    (hi : sid.length < 2 ^ 16) (hi' : sid'.length < 2 ^ 16)
    (h : commitInput salt sid = commitInput salt' sid') : salt = salt' ∧ sid = sid' := by
  simp only [commitInput, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hs
  exact ⟨h1, lp_inj hi hi' h2⟩

/-- If the length of the salt may vary, two different identifiers, both well-formed and of
different methods, have the same commitment input. -/
theorem commitInput_collision :
    let sid := senderId (ascii "a") (lp (senderId (ascii "b") []))
    let sid' := senderId (ascii "b") []
    sid ≠ sid' ∧ commitInput [] sid = commitInput (u16 sid.length ++ ascii "a" ++ [0]) sid' := by
  decide

/-! ## The MAC input and the spend context -/

/-- The MAC input of a spend context with a commitment: `input || commitment`. -/
def boundInput (w : Wire) (c : Bytes) : Bytes := taggedEnc w ++ c

/-- With 32-octet nonces (part of `Wire.WF`), the MAC input determines the spend parameters, the
nonce and the commitment. -/
theorem boundInput_inj {w w' : Wire} {c c' : Bytes} (hw : w.WF) (hw' : w'.WF)
    (hr : w.role = .spend) (hr' : w'.role = .spend) (h : boundInput w c = boundInput w' c') :
    w = w' ∧ c = c' := by
  cases w <;> simp only [Wire.role, reduceCtorEq] at hr
  cases w' <;> simp only [Wire.role, reduceCtorEq] at hr'
  obtain ⟨hs, hmt, hu, ho, hn⟩ := hw
  obtain ⟨hs', hmt', hu', ho', hn'⟩ := hw'
  simp only [boundInput, taggedEnc, Wire.role, fields, List.append_assoc, List.cons_append,
    List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨rfl, h1⟩ := u32_append_inj hs hs' h
  obtain ⟨rfl, h2⟩ := u32_append_inj hmt hmt' h1
  obtain ⟨rfl, h3⟩ := lp_append_inj hu hu' h2
  obtain ⟨rfl, h4⟩ := lp_append_inj ho ho' h3
  obtain ⟨rfl, rfl⟩ := List.append_inj h4 (hn.trans hn'.symm)
  exact ⟨rfl, rfl⟩

/-- The MAC input of a spend context with a commitment is not the MAC input of a spend context
without one, of a receipt or of a refund context. -/
theorem boundInput_ne_taggedEnc {w w' : Wire} {c : Bytes} (hw : w.WF) (hw' : w'.WF)
    (hr : w.role = .spend) (hc : c ≠ []) : boundInput w c ≠ taggedEnc w' := by
  intro h
  have hr' : w'.role = .spend := by
    rw [← hr]
    symm
    apply label_take8_inj
    have := congrArg (List.take 8) h
    simpa [boundInput, taggedEnc, List.append_assoc,
      List.take_append_of_le_length (label_length_ge _)] using this
  exact hc (boundInput_inj (c' := []) hw hw' hr hr' (by simpa [boundInput] using h)).2

/-- If the length of the nonce may vary, the same MAC input stands for two nonces with two
commitments. -/
theorem boundInput_collision (s mt : ℕ) (url origin nonce x c : Bytes) :
    boundInput (.spend s mt url origin nonce) (x ++ c) =
      boundInput (.spend s mt url origin (nonce ++ x)) c := by
  simp [boundInput, taggedEnc, fields, Wire.role]

/-- `nonce || commitment || tag`. -/
def boundContext (nonce c tag : Bytes) : Bytes := nonce ++ c ++ tag

/-- With a nonce and a commitment of fixed length, the spend context determines its parts. -/
theorem boundContext_inj {n n' c c' t t' : Bytes} (hn : n.length = n'.length)
    (hc : c.length = c'.length) (h : boundContext n c t = boundContext n' c' t') :
    n = n' ∧ c = c' ∧ t = t' := by
  simp only [boundContext, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hn
  obtain ⟨h3, h4⟩ := List.append_inj h2 hc
  exact ⟨h1, h3, h4⟩

end MoleGames.Requester.Encoding
