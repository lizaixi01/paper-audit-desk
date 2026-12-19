import Mathlib
import Audit.A7068

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7973

open Audit.A7068

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {X : EgGraph V} {k : ℕ}

omit [DecidableEq V] in
private lemma cross_sym (X : EgGraph V) (S T : Finset V) :
    egEdgeBetween X S T = egEdgeBetween X T S := by
  unfold egEdgeBetween
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => X.symm i j

private lemma cross_bounds (h : egRegular X k) (S T : Finset V)
    (hd : Disjoint S T) (hu : S ∪ T = univ) :
    (egBoundary X S).card ≤ egEdgeBetween X S T ∧
      egEdgeBetween X S T ≤ k * (egBoundary X S).card := by
  have heq : (∑ j ∈ egBoundary X S, ∑ i ∈ S, X.adj j i) = egEdgeBetween X S T := by
    rw [cross_sym X S T]
    apply sum_subset
    · intro j hj
      exact (mem_union.mp (show j ∈ S ∪ T by rw [hu]; exact mem_univ j)).resolve_left
        (mem_filter.mp hj).2.1
    · intro j hj hj'
      refine sum_eq_zero fun i hi => ?_
      exact of_not_not (fun hn => hj' (mem_filter.mpr
        ⟨mem_univ j, fun hS => disjoint_left.mp hd hS hj, i, hi, hn⟩))
  rw [← heq]
  constructor
  · calc
      _ = ∑ _j ∈ egBoundary X S, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨i, hi, hn⟩ := (mem_filter.mp hj).2.2
        exact (Nat.one_le_iff_ne_zero.mpr hn).trans (single_le_sum (f := X.adj j)
          (fun _ _ => Nat.zero_le _) hi)
  · calc
      _ ≤ ∑ _j ∈ egBoundary X S, k := by
        refine sum_le_sum fun j _ => ?_
        rw [← h j]
        exact sum_le_sum_of_subset (subset_univ S)
      _ = _ := by simp [mul_comm]

private lemma expansion_to_cross (h : egRegular X k) (eps : ℝ) (he : egExpander X eps)
    (S T : Finset V) (hd : Disjoint S T) (hu : S ∪ T = univ) (hc : S.card ≤ T.card) :
    eps * S.card ≤ (egEdgeBetween X S T : ℝ) := by
  have hsize := card_union_of_disjoint hd
  rw [hu, card_univ] at hsize
  exact (he S (by omega)).trans (by exact_mod_cast (cross_bounds h S T hd hu).1)

private def crossRatios (X : EgGraph V) : Set ℝ :=
  { r : ℝ | ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = univ ∧
    r = (egEdgeBetween X S T : ℝ) / (min S.card T.card : ℝ) }

private lemma cross_nonneg (X : EgGraph V) (q : ℝ) (hq : q ∈ crossRatios X) : 0 ≤ q := by
  rcases hq with ⟨S, T, _, _, _, _, rfl⟩
  positivity

private lemma expansion_ub (h : egRegular X k) (eps : ℝ) (he : egExpander X eps)
    (q : ℝ) (hq : q ∈ crossRatios X) : eps ≤ q := by
  rcases hq with ⟨S, T, hS, hT, hd, hu, rfl⟩
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  rcases le_total S.card T.card with hc|hc
  · simpa [min_eq_left (show (S.card : ℝ) ≤ T.card by exact_mod_cast hc),
      min_eq_left hc] using (le_div_iff₀ hs).mpr (expansion_to_cross h eps he S T hd hu hc)
  · rw [cross_sym]
    simpa [min_eq_right (show (T.card : ℝ) ≤ S.card by exact_mod_cast hc),
      min_eq_right hc] using (le_div_iff₀ ht).mpr
        (expansion_to_cross h eps he T S hd.symm (by rw [union_comm, hu]) hc)

private lemma small_cut (S : Finset V)
    (hs : S.Nonempty) (hc : 2 * S.card ≤ Fintype.card V) :
    Sᶜ.Nonempty ∧ S.card ≤ Sᶜ.card := by
  rw [← card_pos, card_compl]
  have := hs.card_pos
  omega

theorem prove_claim_1 : Audit.A7068.claim_1 := by
  intro W fw dw G d h hk
  change sInf (crossRatios G) / d ≤ egExpansion G ∧ egExpansion G ≤ sInf (crossRatios G)
  have hd : (0 : ℝ) < d := by exact_mod_cast hk
  rcases (crossRatios G).eq_empty_or_nonempty with hnone | hsome
  · have hall : ∀ e : ℝ, egExpander G e := by
      intro e S hc
      rcases S.eq_empty_or_nonempty with rfl | hs
      · simp
      · have hx : (crossRatios G).Nonempty :=
          ⟨_, S, Sᶜ, hs, (small_cut S hs hc).1, disjoint_compl_right, union_compl S, rfl⟩
        exact (hx.ne_empty hnone).elim
    have hu : ¬ BddAbove {e : ℝ | 0 < e ∧ egExpander G e} := by
      rintro ⟨b, hb⟩
      have := hb (show |b| + 1 ∈ {e : ℝ | 0 < e ∧ egExpander G e} from
        ⟨by positivity, hall _⟩)
      linarith [le_abs_self b]
    simp [hnone, egExpansion, Real.sSup_of_not_bddAbove hu]
  have hu : ∀ e : ℝ, egExpander G e → e ≤ sInf (crossRatios G) := by
    exact fun e he => le_csInf hsome (expansion_ub h e he)
  have hl : 0 ≤ sInf (crossRatios G) := Real.sInf_nonneg (cross_nonneg G)
  refine ⟨?_, Real.sSup_le (fun e he => hu e he.2) hl⟩
  rcases hl.eq_or_lt with hz | hp
  · rw [← hz, zero_div]
    exact Real.sSup_nonneg (fun _ he => he.1.le)
  refine le_csSup ⟨_, fun e he => hu e he.2⟩ ⟨div_pos hp hd, ?_⟩
  intro S hc
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨ht, hst⟩ := small_cut S hs hc
  have hq : sInf (crossRatios G) ≤
      (egEdgeBetween G S Sᶜ : ℝ) / (min S.card Sᶜ.card : ℝ) := by
    exact csInf_le ⟨0, cross_nonneg G⟩
      ⟨S, Sᶜ, hs, ht, disjoint_compl_right, union_compl S, rfl⟩
  have hst' : (S.card : ℝ) ≤ Sᶜ.card := by exact_mod_cast hst
  rw [min_eq_left hst'] at hq
  have hE : (egEdgeBetween G S Sᶜ : ℝ) ≤ d * ((egBoundary G S).card : ℝ) := by
    exact_mod_cast (cross_bounds h S Sᶜ disjoint_compl_right (union_compl S)).2
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm _ (d : ℝ)]
  exact ((le_div_iff₀ (by exact_mod_cast hs.card_pos : (0 : ℝ) < S.card)).mp hq).trans hE

private lemma eg_root (G : EgGraph V) (r : ℝ) :
    (∃ i, egEig G i = r) ↔ (Matrix.scalar V r - egAdjR G).det = 0 := by
  rw [← Matrix.eval_charpoly, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    (egAdjR_herm G).roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
  simp [egEig]

private lemma eg_bottom (G : EgGraph V) (hn : 0 < Fintype.card V)
    (h : ∀ r : ℝ, (Matrix.scalar V r - egAdjR G).det = 0 ↔ r = -1 ∨ r = 1) :
    egEig G ⟨Fintype.card V - 1, by omega⟩ = -1 := by
  let j : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨i, hi⟩ := (eg_root G (-1)).mpr ((h _).mpr (Or.inl rfl))
  have he : egEig G j ≤ -1 := calc
    _ ≤ egEig G i := (egAdjR_herm G).eigenvalues₀_antitone (by
      apply Fin.le_def.mpr
      dsimp [j]
      omega)
    _ = _ := hi
  rcases (h (egEig G j)).mp ((eg_root G _).mp ⟨j, rfl⟩) with h'|h'
  · exact h'
  · linarith

private def loopEdge : EgGraph (Fin 3) where
  adj := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  symm := by intro i j; fin_cases i <;> fin_cases j <;> rfl

private def oneEdge : EgGraph (Fin 2) where
  adj := !![0, 1; 1, 0]
  symm := by intro i j; fin_cases i <;> fin_cases j <;> rfl

-- arXiv:1105.2389v1, pp. 5-6. The matrix row sum counts a loop
-- once in this convention. In the disconnected 1-regular graph made of
-- one loop and a separate K2, the K2 component contributes -1, while
-- the loop prevents bipartiteness. This tests the unrestricted 1.4(b).
theorem refute_claim_2 : ¬ Audit.A7068.claim_2 := by
  intro hc
  have hd : egRegular loopEdge 1 := by
    intro i
    fin_cases i <;> norm_num [loopEdge, Fin.sum_univ_succ]
  have hdet (r : ℝ) : (Matrix.scalar (Fin 3) r - egAdjR loopEdge).det =
      (r + 1) * (r - 1) ^ 2 := by
    norm_num [Matrix.det_fin_three, Matrix.scalar_apply, Matrix.diagonal_apply,
      egAdjR, loopEdge]
    ring
  have hmin := eg_bottom loopEdge (by simp) fun r => by
    rw [hdet]
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, add_eq_zero_iff_eq_neg]
  obtain ⟨c, he⟩ := (hc (Fin 3) loopEdge 1 (by simp) hd).2.mpr (by simpa using hmin)
  exact he 0 0 (by decide) rfl

-- In Proposition 1.5 as printed, K2 gives k=1 and lambda_1=-1.
-- The displayed lower and upper bounds then require 1 <= h <= 0.
theorem refute_claim_3 : ¬ Audit.A7068.claim_3 := by
  intro hc
  have hd : egRegular oneEdge 1 := by
    intro i
    fin_cases i <;> norm_num [oneEdge, Fin.sum_univ_succ]
  have hdet (r : ℝ) : (Matrix.scalar (Fin 2) r - egAdjR oneEdge).det =
      (r + 1) * (r - 1) := by
    norm_num [Matrix.det_fin_two, Matrix.scalar_apply, Matrix.diagonal_apply,
      egAdjR, oneEdge]
    ring
  have hmin := eg_bottom oneEdge (by simp) fun r => by
    rw [hdet]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have he : egEig oneEdge ⟨1, by simp⟩ = -1 := hmin
  obtain ⟨hl, hu⟩ := hc (Fin 2) oneEdge 1 (by simp) hd (by decide)
  norm_num [he] at hl hu
  linarith

end Sub.S7973
