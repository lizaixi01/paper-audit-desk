import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10306

open SimpleGraph Filter

-- Unlabelled subgraphs, not necessarily induced.  Fin n just names the vertices.
noncomputable def cliqueCopies {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : ℝ :=
  (G.copyCount (completeGraph (Fin m)) : ℝ)

-- The two Bool vertices span the shared edge. Each of the s other vertices
-- meets both endpoints and no other page. fromRel symmetrizes and removes loops.
def bookGraph (s : ℕ) : SimpleGraph (Bool ⊕ Fin s) :=
  fromRel fun x _ => x.isLeft = true

-- Proposition 3.3, Books, p. 9, L625–658. The two triangles in the
-- introduction (L248–250) are the s = 2 case of the printed proposition.
-- An attainable lower bound and a bound for every graph bound the maximum.
def claim_1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∃ G : SimpleGraph (Fin n), (bookGraph s).Free G ∧
      (n : ℝ) ^ (2 - ε) ≤ cliqueCopies G 3) ∧
    (∀ G : SimpleGraph (Fin n), (bookGraph s).Free G →
      cliqueCopies G 3 ≤ ε * (n : ℝ) ^ 2)

-- [REPAIR] SAFE_GENERALIZATION: Lemma 4.4. Cancel (m-s)! against the
-- binomial denominator before evaluating. The quotient agrees with the printed
-- product when s ≤ m and stays positive for s > m, as t+s > m and t ≥ 1.
noncomputable def bipartiteFactor (m s t : ℕ) : ℝ :=
  ((t - 1).factorial : ℝ) / ((t + s - (m + 1)).factorial : ℝ)

theorem bipartiteFactor_eq_product {m s t : ℕ} (ht : m < t + s) (hs : s ≤ m) :
    bipartiteFactor m s t = ((m - s).factorial : ℝ) * ((t - 1).choose (m - s) : ℝ) := by
  have hk : m - s ≤ t - 1 := by omega
  have he : t + s - (m + 1) = t - 1 - (m - s) := by omega
  unfold bipartiteFactor
  rw [he, div_eq_iff (by positivity), mul_comm ((m - s).factorial : ℝ)]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm

-- Lemma 4.4, p. 13, L877–880. The maximum is bounded iff every eligible G is.
-- [REPAIR] IMPLICIT_GUARD: The introduction (L85–87) excludes isolated vertices,
-- so the nonempty complete target K_m has m ≥ 2, as in Lemma 4.1 (L712).
-- [REPAIR] SAFE_GENERALIZATION: L936–942 explicitly include s > m. Use the cancelled
-- quotient above on that range too, without truncating a negative m-s to zero.
def claim_2 : Prop :=
  ∀ m s t : ℕ, 2 ≤ m → 1 ≤ s → s ≤ t → m < t + s →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin s) (Fin t)).Free G →
      cliqueCopies G m ≤ (1 + ε) *
        (bipartiteFactor m s t * ((t : ℝ) - 1) ^ (((s : ℝ) - 1) / 2) / m.factorial) *
        (n : ℝ) ^ (((s : ℝ) + 1) / 2)

end Audit.A10306
