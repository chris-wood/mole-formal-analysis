import MoleGames.Basic

/-!
# Byte encodings of the three values

The draft's example MAC inputs, at commit `006b9ee` of the drafts repository:

```
spend:   I2OSP(spend, 4) || I2OSP(max_top_up, 4) ||
         len(moderator_url) || moderator_url || len(origin) || origin || nonce
receipt: len(spend_context) || spend_context || len(nullifier) || nullifier
refund:  I2OSP(refund_amount, 4) || len(receipt) || receipt
```

The width of `len` is not stated; we take 2 octets, as the redemption context does. The
proposed fix starts each input with a label and a zero octet and fixes the lengths at 2 octets:

```
spend:   "MOLE-Spend-Context-v1" || 0x00 || (the spend fields above, 2-octet lengths)
receipt: "MOLE-Receipt-v1" || 0x00 || (the receipt fields above, 2-octet lengths)
refund:  "MOLE-Refund-Context-v1" || 0x00 || (the refund fields above, 2-octet lengths)
```

Results:

* `taggedEnc_injective`: the tagged encoding is injective on well-formed messages (integers
  below `2^32`, length-prefixed fields below `2^16` octets, a 32-octet nonce), across roles and
  within each role.
* `draftEnc_injective_of_role_eq`: the draft's untagged encoding is injective within each role,
  so per-role keys are enough to separate it.
* `draftEnc_collision`: it is not injective across roles. A well-formed spend context input
  and a well-formed refund context input have the same bytes.
-/

namespace MoleGames.Deploy

/-- Byte strings. -/
abbrev Bytes := List UInt8

/-- `I2OSP(n, 2)`. -/
def u16 (n : ℕ) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- `I2OSP(n, 4)`. -/
def u32 (n : ℕ) : Bytes :=
  [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- `I2OSP(len(x), 2) || x`. -/
def lp (x : Bytes) : Bytes := u16 x.length ++ x

/-- ASCII bytes of a label. -/
def ascii (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

/-- The three roles. -/
inductive Role
  | spend
  | receipt
  | refund
deriving DecidableEq, Repr

/-- The values the draft's MAC inputs cover, as bytes and integers. -/
inductive Wire
  /-- Spend context input: spend, max_top_up, moderator_url, origin, nonce. -/
  | spend (s mt : ℕ) (url origin nonce : Bytes)
  /-- Receipt input: spend context and nullifier. -/
  | receipt (sc nf : Bytes)
  /-- Refund context input: refund amount and receipt. -/
  | refund (a : ℕ) (rc : Bytes)
deriving DecidableEq

/-- The role of a message. -/
def Wire.role : Wire → Role
  | .spend .. => .spend
  | .receipt .. => .receipt
  | .refund .. => .refund

/-- Well-formed: every field fits its encoding. -/
def Wire.WF : Wire → Prop
  | .spend s mt url origin nonce => s < 2 ^ 32 ∧ mt < 2 ^ 32 ∧ url.length < 2 ^ 16 ∧
      origin.length < 2 ^ 16 ∧ nonce.length = 32
  | .receipt sc nf => sc.length < 2 ^ 16 ∧ nf.length < 2 ^ 16
  | .refund a rc => a < 2 ^ 32 ∧ rc.length < 2 ^ 16

instance : DecidablePred Wire.WF := fun w => by
  cases w <;> unfold Wire.WF <;> infer_instance

/-- The fields of a message, encoded as in the draft (2-octet lengths), without a label. -/
def fields : Wire → Bytes
  | .spend s mt url origin nonce => u32 s ++ u32 mt ++ lp url ++ lp origin ++ nonce
  | .receipt sc nf => lp sc ++ lp nf
  | .refund a rc => u32 a ++ lp rc

/-- The draft's example MAC inputs. -/
def draftEnc (w : Wire) : Bytes := fields w

/-- The label of each role. -/
def label : Role → Bytes
  | .spend => ascii "MOLE-Spend-Context-v1"
  | .receipt => ascii "MOLE-Receipt-v1"
  | .refund => ascii "MOLE-Refund-Context-v1"

/-- The proposed MAC inputs: label, zero octet, fields. -/
def taggedEnc (w : Wire) : Bytes := label w.role ++ 0 :: fields w

/-! ## Cancellation lemmas -/

theorem toNat_ofNat_div {n k : ℕ} (h : n / k < 256) : (UInt8.ofNat (n / k)).toNat = n / k := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u16_inj {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : u16 a = u16 b) : a = b := by
  simp only [u16, List.cons.injEq, and_true] at h
  have h1 := congrArg UInt8.toNat h.1
  have h2 := congrArg UInt8.toNat h.2
  simp only [UInt8.toNat_ofNat'] at h1 h2
  omega

theorem u32_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : u32 a = u32 b) : a = b := by
  simp only [u32, List.cons.injEq, and_true] at h
  have h1 := congrArg UInt8.toNat h.1
  have h2 := congrArg UInt8.toNat h.2.1
  have h3 := congrArg UInt8.toNat h.2.2.1
  have h4 := congrArg UInt8.toNat h.2.2.2
  simp only [UInt8.toNat_ofNat'] at h1 h2 h3 h4
  omega

@[simp] theorem u16_length (n : ℕ) : (u16 n).length = 2 := rfl
@[simp] theorem u32_length (n : ℕ) : (u32 n).length = 4 := rfl

theorem u32_append_inj {a b : ℕ} {x y : Bytes} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : u32 a ++ x = u32 b ++ y) : a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨u32_inj ha hb h1, h2⟩

theorem lp_append_inj {a b x y : Bytes} (ha : a.length < 2 ^ 16) (hb : b.length < 2 ^ 16)
    (h : lp a ++ x = lp b ++ y) : a = b ∧ x = y := by
  simp only [lp, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have hl : a.length = b.length := u16_inj ha hb h1
  exact List.append_inj h2 hl

theorem lp_inj {a b : Bytes} (ha : a.length < 2 ^ 16) (hb : b.length < 2 ^ 16)
    (h : lp a = lp b) : a = b :=
  (lp_append_inj (x := []) (y := []) ha hb (by simpa using h)).1

/-! ## Within one role -/

theorem fields_inj {w w' : Wire} (hw : w.WF) (hw' : w'.WF) (hr : w.role = w'.role)
    (h : fields w = fields w') : w = w' := by
  cases w <;> cases w' <;> simp only [Wire.role, reduceCtorEq] at hr
  · case spend.spend s mt url origin nonce s' mt' url' origin' nonce' =>
    obtain ⟨hs, hmt, hu, ho, -⟩ := hw
    obtain ⟨hs', hmt', hu', ho', -⟩ := hw'
    simp only [fields, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := u32_append_inj hs hs' h
    obtain ⟨rfl, h2⟩ := u32_append_inj hmt hmt' h1
    obtain ⟨rfl, h3⟩ := lp_append_inj hu hu' h2
    obtain ⟨rfl, rfl⟩ := lp_append_inj ho ho' h3
    rfl
  · case receipt.receipt sc nf sc' nf' =>
    simp only [fields] at h
    obtain ⟨rfl, h1⟩ := lp_append_inj hw.1 hw'.1 h
    obtain rfl := lp_inj hw.2 hw'.2 h1
    rfl
  · case refund.refund a rc a' rc' =>
    simp only [fields] at h
    obtain ⟨rfl, h1⟩ := u32_append_inj hw.1 hw'.1 h
    obtain rfl := lp_inj hw.2 hw'.2 h1
    rfl

/-- The draft's encoding is injective within each role. -/
theorem draftEnc_injective_of_role_eq {w w' : Wire} (hw : w.WF) (hw' : w'.WF)
    (hr : w.role = w'.role) (h : draftEnc w = draftEnc w') : w = w' :=
  fields_inj hw hw' hr h

/-! ## Across roles -/

/-- The first eight octets of each label already differ. -/
theorem label_take8_inj {r r' : Role} (h : (label r).take 8 = (label r').take 8) : r = r' := by
  cases r <;> cases r' <;> first | rfl | (exfalso; revert h; decide)

theorem label_length_ge (r : Role) : 8 ≤ (label r).length := by
  cases r <;> decide

/-- The tagged encoding is injective on well-formed messages. -/
theorem taggedEnc_injective {w w' : Wire} (hw : w.WF) (hw' : w'.WF)
    (h : taggedEnc w = taggedEnc w') : w = w' := by
  have hr : w.role = w'.role := by
    apply label_take8_inj
    have := congrArg (List.take 8) h
    simpa [taggedEnc, List.take_append_of_le_length (label_length_ge _)] using this
  refine fields_inj hw hw' hr ?_
  simp only [taggedEnc, hr] at h
  simpa using h

/-! ## The draft's encoding confuses roles -/

/-- A spend context input. -/
def spendW : Wire :=
  .spend 1 (77 * 2 ^ 16) (ascii "https://mod.example/c") (ascii "https://rp.example")
    (List.replicate 32 0)

/-- A refund context input. -/
def refundW : Wire :=
  .refund 1 ([0, 0] ++ lp (ascii "https://mod.example/c") ++ lp (ascii "https://rp.example") ++
    List.replicate 32 0)

theorem spendW_wf : spendW.WF := by decide
theorem refundW_wf : refundW.WF := by decide

/-- Under the draft's untagged encoding a spend context input and a refund context input have
the same bytes, so a MAC on one verifies as a MAC on the other under a shared key. With 2-octet
lengths, the refund input's receipt length occupies the high octets of `max_top_up`, and the
refund input's receipt is the rest of the spend input. The spend input is an ordinary one: real
Moderator URL and origin, a 32-octet nonce. -/
theorem draftEnc_collision :
    spendW.role ≠ refundW.role ∧ draftEnc spendW = draftEnc refundW := by
  refine ⟨by decide, ?_⟩
  decide

end MoleGames.Deploy
