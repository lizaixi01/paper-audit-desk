import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s10

open Finset

noncomputable def trF (p m : ℕ) [Fact (Nat.Prime p)] [NeZero m] (x : GaloisField p m) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p m) x

def wtV {n : ℕ} {K : Type*} [Field K] [DecidableEq K] (v : Fin n → K) : ℕ :=
  (univ.filter (fun i => v i ≠ 0)).card

noncomputable def isBentF (p m : ℕ) [Fact (Nat.Prime p)] [NeZero m]
    (Q : GaloisField p m → ZMod p) : Prop :=
  letI : Fintype (GaloisField p m) := Fintype.ofFinite _
  ∀ b : GaloisField p m,
    ‖∑ x : GaloisField p m,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((Q x - trF p m (b * x)).val : ℂ) / (p : ℂ)))‖
      = (p : ℝ) ^ ((m : ℝ) / 2)

noncomputable def DQset (p m : ℕ) [Fact (Nat.Prime p)] [NeZero m]
    (Q : GaloisField p m → ZMod p) : Finset (GaloisField p m) :=
  letI : Fintype (GaloisField p m) := Fintype.ofFinite _
  haveI : DecidablePred (fun x : GaloisField p m => x ≠ 0 ∧ Q x = 0) :=
    Classical.decPred _
  univ.filter (fun x => x ≠ 0 ∧ Q x = 0)

noncomputable def codeOfF (p m n : ℕ) [Fact (Nat.Prime p)] [NeZero m]
    (d : Fin n → GaloisField p m) : Set (Fin n → ZMod p) :=
  Set.range (fun b : GaloisField p m => fun i => trF p m (b * d i))

noncomputable def isLinearCodeF (p n : ℕ) [Fact (Nat.Prime p)] (C : Set (Fin n → ZMod p))
    (k : ℕ) : Prop :=
  ∃ S : Submodule (ZMod p) (Fin n → ZMod p),
    (S : Set (Fin n → ZMod p)) = C ∧ Module.finrank (ZMod p) S = k

noncomputable def numWeightsF (p n : ℕ) [Fact (Nat.Prime p)] (C : Set (Fin n → ZMod p)) : ℕ :=
  Nat.card {w : ℕ // w ≠ 0 ∧ ∃ v ∈ C, wtV v = w}

noncomputable def weightCountF (p n : ℕ) [Fact (Nat.Prime p)] (C : Set (Fin n → ZMod p)) (w : ℕ) : ℕ :=
  Nat.card {v : Fin n → ZMod p // v ∈ C ∧ wtV v = w}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact (Nat.Prime p)], Odd p → ∀ [NeZero m],
  ∀ (α : GaloisField p m), IsPrimitiveRoot α (p ^ m - 1) →
  ∀ (t : ℕ), t ≤ p ^ m - 2 →
  ∀ (j : ℕ), 1 ≤ j → j ≤ m →
  ¬ (((p : ℤ) ^ Nat.gcd (2 * j) m - 1) ∣
      (((p : ℤ) ^ m - 1) / 2 - (t : ℤ) * ((p : ℤ) ^ j - 1))) →
  let c : GaloisField p m := α ^ t
  let Q : GaloisField p m → ZMod p := fun x => trF p m (c * x ^ (p ^ j + 1))
  ∀ (n : ℕ) (d : Fin n → GaloisField p m),
    Function.Injective d → Set.range d = (DQset p m Q : Set (GaloisField p m)) →
    let C := codeOfF p m n d
    (Odd m →
      isLinearCodeF p n C m ∧
      numWeightsF p n C = 3 ∧
      n = p ^ (m - 1) - 1 ∧
      weightCountF p n C 0 = 1 ∧
      weightCountF p n C ((p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)))
        = (p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
      weightCountF p n C ((p - 1) * p ^ (m - 2)) = p ^ (m - 1) - 1 ∧
      weightCountF p n C ((p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2)))
        = (p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2))) ∧
    (Even m →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        isLinearCodeF p n C m ∧
        numWeightsF p n C = 2 ∧
        (n : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
        weightCountF p n C 0 = 1 ∧
        weightCountF p n C ((p - 1) * p ^ (m - 2)) =
          (((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat) ∧
        weightCountF p n C
            (((p - 1) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2))).toNat) =
          (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))).toNat)

end Audit.A3140s10
