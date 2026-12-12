import Mathlib

set_option autoImplicit false

namespace Audit.A2504s13

abbrev Vec115 : Type := (Fin 1 → ZMod 4) × (Fin 15 → ZMod 4)
abbrev Gray115 : Type := (Fin 1 → ZMod 2 × ZMod 2) × (Fin 15 → ZMod 2 × ZMod 2)
def fC (j : Fin 15) : ZMod 4 :=
  match j.val with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 5 => 3
  | 6 => 3
  | 8 => 3
  | 9 => 1
  | 10 => 1
  | _ => 0
def leeW (a : ZMod 4) : ℕ :=
  match a.val with
  | 0 => 0
  | 2 => 2
  | _ => 1
def bitW (a : ZMod 2) : ℕ := a.val
def vecLee (v : Vec115) : ℕ :=
  (∑ i : Fin 1, leeW (v.1 i)) + ∑ j : Fin 15, leeW (v.2 j)
def grayBit (a : ZMod 4) : ZMod 2 × ZMod 2 :=
  match a.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | _ => (1, 0)
def grayVec (v : Vec115) : Gray115 :=
  (fun i => grayBit (v.1 i), fun j => grayBit (v.2 j))
def hamW (w : Gray115) : ℕ :=
  (∑ i : Fin 1, (bitW (w.1 i).1 + bitW (w.1 i).2)) +
    ∑ j : Fin 15, (bitW (w.2 j).1 + bitW (w.2 j).2)
noncomputable def polyF : Polynomial (ZMod 4) :=
  1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 8 +
    Polynomial.X ^ 9 + Polynomial.X ^ 10
def shift15 (k : ℕ) (v : Fin 15 → ZMod 4) : Fin 15 → ZMod 4 :=
  fun j => v ⟨(j.val + 15 - k % 15) % 15, Nat.mod_lt _ (by norm_num)⟩
def shiftVec (k : ℕ) (v : Vec115) : Vec115 :=
  (fun _ => v.1 0, shift15 k v.2)
def baseS : Vec115 := (fun _ => 1, fC)
def baseC : Vec115 := (fun _ => 1, fun j => fC j + 2 * fC j)
def codeGenSet : Set Vec115 := {y | ∃ k : ℕ, y = shiftVec k baseC}
noncomputable def codeSub : Submodule (ZMod 4) Vec115 :=
  Submodule.span (ZMod 4) codeGenSet
def s3Set : Set Vec115 := {y | ∃ i : ℕ, i ≤ 4 ∧ y = shiftVec i baseS}
def grayCodeSet : Set Gray115 := {w | ∃ v ∈ codeSub, grayVec v = w}
noncomputable def claim_1 : Prop :=
  polyF ∣ polyF ∧
  polyF ∣ Polynomial.X ^ 15 - 1 ∧
  (∃ h k : Polynomial (ZMod 4), polyF * h = Polynomial.X ^ 15 - 1 ∧
    h * 1 = (Polynomial.X ^ 1 - 1) * k) ∧
  polyF.natDegree = 10 ∧
  (∀ v ∈ codeSub, shiftVec 1 v ∈ codeSub) ∧
  Submodule.span (ZMod 4) s3Set = codeSub ∧
  (codeSub : Set Vec115).ncard = 4 ^ 5 ∧
  (∀ v ∈ codeSub, v ≠ 0 → 12 ≤ vecLee v) ∧
  (∃ v ∈ codeSub, v ≠ 0 ∧ vecLee v = 12) ∧
  grayCodeSet.ncard = 2 ^ 10 ∧
  (∀ w ∈ grayCodeSet, w ≠ 0 → 12 ≤ hamW w) ∧
  (∃ w ∈ grayCodeSet, w ≠ 0 ∧ hamW w = 12) ∧
  (¬ ∃ L : Submodule (ZMod 2) Gray115,
    ∀ w : Gray115, w ∈ L ↔ w ∈ grayCodeSet) ∧
  {v | v ∈ codeSub ∧ vecLee v = 0}.ncard = 1 ∧
  {v | v ∈ codeSub ∧ vecLee v = 12}.ncard = 240 ∧
  {v | v ∈ codeSub ∧ vecLee v = 16}.ncard = 542 ∧
  {v | v ∈ codeSub ∧ vecLee v = 20}.ncard = 240 ∧
  {v | v ∈ codeSub ∧ vecLee v = 32}.ncard = 1 ∧
  (∀ v ∈ codeSub,
    vecLee v = 0 ∨ vecLee v = 12 ∨ vecLee v = 16 ∨ vecLee v = 20 ∨
      vecLee v = 32)

end Audit.A2504s13
