import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s39

def suppFinset {k : Nat} {K : Type} [DecidableEq K] [Zero K] (v : Fin k → K) : Finset (Fin k) :=
  Finset.univ.filter (fun a => v a ≠ 0)

def HasRep {n k : Nat} {K : Type} [Field K] [DecidableEq K]
    (Cpts : Fin n → Fin k → K) (t : Fin n) (l : Nat) : Prop :=
  ∃ L : Finset (Fin n), L.card = l ∧ t ∉ L ∧
    ∃ coeff : Fin n → K, (∀ i ∈ L, coeff i ≠ 0) ∧
      ∑ i ∈ L, coeff i • Cpts i = Cpts t

def IsLoc {n k : Nat} {K : Type} [Field K] [DecidableEq K]
    (Cpts : Fin n → Fin k → K) (t : Fin n) (l : Nat) : Prop :=
  HasRep Cpts t l ∧ ∀ m : Nat, m < l → ¬ HasRep Cpts t m

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Nontrivial K]
    (n k d r : Nat)
    (Cpts : Fin n → Fin k → K)
    (IIdx : Fin k → Fin n)
    (CpIdx : Fin (k / r) → Fin n)
    (CppIdx : Fin (d - 2) → Fin n)
    (R : Fin (k / r) → Finset (Fin n)),
    0 < r → 0 < k → r < k → r ∣ k → d < r + 3 →
    n = k + k / r + d - 2 →
    (∀ S : Finset (Fin n),
      Module.finrank K (Submodule.span K (Cpts '' (S : Set (Fin n)))) ≤ k - 1 →
      S.card ≤ n - d) →
    Module.finrank K (Submodule.span K (Cpts '' Set.univ)) = k →
    (∃ J : Finset (Fin n),
      Module.finrank K (Submodule.span K (Cpts '' (J : Set (Fin n)))) = k ∧
      ∀ i ∈ J, ∃ m : Nat, m ≤ r ∧ HasRep Cpts i m) →
    Function.Injective IIdx →
    Function.Injective CpIdx →
    Function.Injective CppIdx →
    (∀ a : Fin k, ∀ j : Fin (k / r), IIdx a ≠ CpIdx j) →
    (∀ a : Fin k, ∀ t : Fin (d - 2), IIdx a ≠ CppIdx t) →
    (∀ j : Fin (k / r), ∀ t : Fin (d - 2), CpIdx j ≠ CppIdx t) →
    (∀ i : Fin n, (∃ a : Fin k, IIdx a = i) ∨ (∃ j : Fin (k / r), CpIdx j = i) ∨
      (∃ t : Fin (d - 2), CppIdx t = i)) →
    (∀ a : Fin k, Cpts (IIdx a) = fun b => if b = a then 1 else 0) →
    (∀ j : Fin (k / r), (suppFinset (Cpts (CpIdx j))).card = r) →
    (∀ j₁ j₂ : Fin (k / r), j₁ ≠ j₂ →
      Disjoint (suppFinset (Cpts (CpIdx j₁))) (suppFinset (Cpts (CpIdx j₂)))) →
    (∀ a : Fin k, ∃! j : Fin (k / r), Cpts (CpIdx j) a ≠ 0) →
    (∀ t : Fin (d - 2), (suppFinset (Cpts (CppIdx t))).card = k) →
    (∀ j : Fin (k / r), (R j).card = r + 1) →
    (∀ j₁ j₂ : Fin (k / r), j₁ ≠ j₂ → Disjoint (R j₁) (R j₂)) →
    (∀ j : Fin (k / r), CpIdx j ∈ R j ∧
      ∀ i ∈ R j, i = CpIdx j ∨ ∃ a : Fin k, IIdx a = i) →
    (∀ j : Fin (k / r), ∃ coeff : Fin n → K,
      (∀ i ∈ R j, coeff i ≠ 0) ∧ ∑ i ∈ R j, coeff i • Cpts i = 0) →
    (∀ i : Fin n, (∃ j : Fin (k / r), i ∈ R j) ↔
      (∃ a : Fin k, IIdx a = i) ∨ (∃ j : Fin (k / r), CpIdx j = i)) →
    ∀ (t : Fin (d - 2)) (l : Nat), IsLoc Cpts (CppIdx t) l →
      ∃ L : Finset (Fin n), L.card = l ∧ CppIdx t ∉ L ∧
        ∃ coeff : Fin n → K, (∀ i ∈ L, coeff i ≠ 0) ∧
          ∑ i ∈ L, coeff i • Cpts i = Cpts (CppIdx t)

end Audit.A3759s39
