import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10306s1

noncomputable def triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.filter
    (fun A : Finset (Fin n) =>
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (Finset.powersetCard 3 (Finset.univ : Finset (Fin n)))).card

def ContainsBook {n : ℕ} (s : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧
    ∃ w : Fin s → Fin n,
      Function.Injective w ∧
      (∀ i : Fin s, w i ≠ u ∧ w i ≠ v) ∧
      (∀ i : Fin s, G.Adj (w i) u ∧ G.Adj (w i) v)

noncomputable def exTriangleBook (n s : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k : ℕ =>
      ∃ G : SimpleGraph (Fin n),
        ¬ ContainsBook s G ∧ triangleCount G = k)
    (Nat.choose n 3)

def claim_1 : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    ((∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) ^ (2 - ε) ≤ (exTriangleBook n s : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => (exTriangleBook n s : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop
        (nhds 0))

end Audit.A10306s1
