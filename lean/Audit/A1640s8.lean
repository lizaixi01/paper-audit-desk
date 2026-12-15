import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s8

def paperZ {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (Multiset.count i lam.parts) * (Multiset.count i lam.parts).factorial

noncomputable def paperIndicator {X : Type} (S : Set X) : X → ℚ :=
  Set.indicator S (fun _ => 1)

def claim_1 : Prop :=
  ∀ (r n : ℕ)
    (E : Type) [TopologicalSpace E]
    (F : Type) [TopologicalSpace F]
    (catalanPoint : F)
    (allMatroidsPolytope : Set F)
    (catalanPolytope : Set E)
    (uniformPolytope : Nat.Partition n → Set E),
    catalanPoint ∈ interior allMatroidsPolytope ∧
      ∀ x : E, paperIndicator catalanPolytope x =
        ∑ lam : Nat.Partition n, (1 : ℚ) / (paperZ lam : ℚ) * paperIndicator (uniformPolytope lam) x

end Audit.A1640s8
