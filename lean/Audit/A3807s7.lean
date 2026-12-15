import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s7

noncomputable def gf4 : Type := ZMod 2 × ZMod 2

instance gf4Zero : Zero gf4 := ⟨(0, 0)⟩

instance gf4Add : Add gf4 := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩

instance gf4Mul : Mul gf4 :=
  ⟨fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)⟩

instance gf4DecidableEq : DecidableEq gf4 :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

instance gf4Fintype : Fintype gf4 :=
  inferInstanceAs (Fintype (ZMod 2 × ZMod 2))

noncomputable def gf4conj (x : gf4) : gf4 := (x.1 + x.2, x.2)

noncomputable def gf4trace (x : gf4) : ZMod 2 := x.2

noncomputable def traceInner {n : ℕ} (u v : Fin n → gf4) : ZMod 2 :=
  ∑ j : Fin n, gf4trace (u j * gf4conj (v j))

noncomputable def hammingWeight {n : ℕ} {α : Type} [Zero α] [DecidableEq α]
    (u : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun j => u j ≠ 0)).card

noncomputable def traceDual {n : ℕ} (C : Set (Fin n → gf4)) : Set (Fin n → gf4) :=
  {u : Fin n → gf4 | ∀ v ∈ C, traceInner u v = 0}

noncomputable def isAdditiveGF4 {n : ℕ} (C : Set (Fin n → gf4)) : Prop :=
  (0 : Fin n → gf4) ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C

noncomputable def isLinearGF4 {n : ℕ} (C : Set (Fin n → gf4)) : Prop :=
  isAdditiveGF4 C ∧ ∀ (c : gf4) (u : Fin n → gf4), u ∈ C →
    (fun j => c * u j) ∈ C

noncomputable def existsLinearQuantumCode (n k d : ℕ) : Prop :=
  ∃ C : Set (Fin n → gf4),
    isLinearGF4 C ∧
    Nat.card C = 2 ^ (n - k) ∧
    C ⊆ traceDual C ∧
    (∀ u ∈ traceDual C, u ∉ C → d - 1 < hammingWeight u)

noncomputable def supportBinary {n : ℕ} (u : Fin n → gf4) : Fin n → ZMod 2 :=
  fun j => if u j = 0 then 0 else 1

noncomputable def supportBinaryCode {n : ℕ} (C : Set (Fin n → gf4)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (supportBinary '' C)

noncomputable def binaryDual {n : ℕ} (D : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (Fin n → ZMod 2) :=
  {w : Fin n → ZMod 2 | ∀ v ∈ D, ∑ j : Fin n, w j * v j = 0}

noncomputable def claim_1 : Prop :=
  ∀ (n k d : ℕ) (C : Set (Fin n → gf4)),
    isLinearGF4 C →
    Nat.card C = 2 ^ (n - k) →
    C ⊆ traceDual C →
    (∀ u ∈ traceDual C, u ∉ C → d - 1 < hammingWeight u) →
    ∀ m : ℕ,
      (∃ w ∈ binaryDual (supportBinaryCode C), hammingWeight w = m) →
      ∃ k' d' : ℕ, k - m ≤ k' ∧ d ≤ d' ∧ existsLinearQuantumCode (n - m) k' d'

end Audit.A3807s7
