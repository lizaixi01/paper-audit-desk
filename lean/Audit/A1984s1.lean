import Mathlib

set_option autoImplicit false

namespace Audit.A1984s1

open scoped Classical
noncomputable def degCount {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun v => G.degree v = i).card
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ((G.degree p.1 = i ∧ G.degree p.2 = j) ∨ (G.degree p.1 = j ∧ G.degree p.2 = i))).card
noncomputable def sOred {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2), Real.sqrt (((G.degree p.1 : ℝ) - 1) ^ 2 + ((G.degree p.2 : ℝ) - 1) ^ 2)
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 9 ≤ n → G.Connected → (∀ v, G.degree v ≤ 4) → G.edgeFinset.card = n + 2 →
    degCount G 1 = 1 → degCount G 2 = n - 4 → degCount G 3 = 1 → degCount G 4 = 2 →
    edgeCount G 1 2 = 0 → edgeCount G 1 3 = 0 → edgeCount G 1 4 = 1 → edgeCount G 2 3 = 3 → edgeCount G 2 4 = 7 →
    edgeCount G 3 3 = 0 → edgeCount G 3 4 = 0 → edgeCount G 4 4 = 0 → edgeCount G 2 2 = n - 9 →
    sOred G = Real.sqrt 2 * (n : ℝ) + 16.116

end Audit.A1984s1
