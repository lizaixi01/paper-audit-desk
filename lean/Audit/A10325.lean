import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10325

open Finset Filter
open scoped Classical Topology symmDiff
variable {n r m : ℕ}
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

-- L97: largest real eigenvalue of the symmetric adjacency matrix.
-- Only positive orders occur beyond the chosen threshold.
noncomputable def rad (G : Graph n) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧
    ∀ i, (∑ j, if G.Adj i j then x j else 0) = t * x i}

open SimpleGraph
variable {h : ℕ}
def turan (r : ℕ) (G : Graph n) := Nonempty (G ≃g turanGraph n r)
def closeTo (G : Graph n) (r : ℕ) (eps : ℝ) :=
  ∃ T : Graph n, turan r T ∧ ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) ≤ eps*n^2
def chrom (F : Graph h) (r : ℕ) := F.Colorable (r+1) ∧ ¬F.Colorable r

def stabilityFor (r : ℕ) : Prop := ∀ h (F : Graph h), chrom F r →
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ n, n₀ ≤ n → ∀ G : Graph n, F.Free G →
      (1-1/(r:ℝ)-d)*n ≤ rad G → closeTo G r eps

-- [REPAIR] IMPLICIT_GUARD: r is positive so 1/r in L139 is defined.
-- [REPAIR] SAFE_GENERALIZATION: L130 assumes r ≥ 2 but L139 does not
-- repeat this. Include r = 1 and prove that case separately below.
def claim_1 : Prop := ∀ r : ℕ, 1 ≤ r → stabilityFor r

-- [REPAIR] SAFE_GENERALIZATION: Corollary 2.6 does not repeat r ≥ 2 from the
-- preceding lemma. For r = 1 the edit bound holds even without the spectral
-- assumption, so any δ > 0 works in this case.
theorem bipartiteEdit : ∀ h (F : Graph h), chrom F 1 →
    ∀ eps : ℝ, 0 < eps → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ n, n₀ ≤ n → ∀ G : Graph n, F.Free G → closeTo G 1 eps := by
  rintro h F ⟨⟨C⟩, _⟩ eps he
  have hK := isContained_completeEquipartiteGraph_of_colorable C h fun c ↦
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree (half_pos he) 1 h)
  have bound (n : ℕ) (hn : N ≤ n) :
      (extremalNumber n F : ℝ) ≤ extremalNumber N F + eps / 2 * n^2 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      rw [← Fintype.card_fin (n+1), extremalNumber_le_iff_of_nonneg _ (by positivity)]
      intro G _ hfree
      have hd : (G.minDegree : ℝ) < eps / 2 * (n+1) := by
        by_contra! hdeg
        exact hfree (hK.trans (hN (n+1) (by omega) (G := G) (by simpa using hdeg)))
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel,
        ← hv, Nat.sub_le_iff_le_add] at hdel
      refine (Nat.cast_le.mpr hdel).trans ?_
      rw [Fintype.card_fin]
      push_cast
      linarith [mul_nonneg he.le n.cast_nonneg]
  obtain ⟨M, hM⟩ := exists_nat_gt ((extremalNumber N F : ℝ) / (eps / 2))
  refine ⟨max N M + 1, by omega, ?_⟩
  intro n hn G hfree
  have hsmall : (extremalNumber N F : ℝ) ≤ eps / 2 * n^2 := by
    rw [← div_le_iff₀' (half_pos he)]
    exact hM.le.trans (by exact_mod_cast (show M ≤ n^2 by nlinarith [show M < n by omega]))
  refine ⟨⊥, by rw [turan, turanGraph_one]; exact ⟨Iso.refl⟩, ?_⟩
  have hle := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hle
  have hex : (extremalNumber n F : ℝ) ≤ eps * n^2 := by linarith [bound n (by omega)]
  simpa [edgeFinset, symmDiff] using (Nat.cast_le.mpr hle).trans hex

theorem bipartiteStability : stabilityFor 1 := by
  intro h F col eps pos
  obtain ⟨n₀, hn, u⟩ := bipartiteEdit h F col eps pos
  exact ⟨1, by norm_num, n₀, hn, fun n e G f _ => u n e G f⟩

end Audit.A10325
