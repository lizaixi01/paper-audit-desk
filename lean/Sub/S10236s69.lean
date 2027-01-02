import Mathlib
import Audit.A10236
import Audit.A10236s69

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s69

open scoped BigOperators Matrix

private lemma rowGramQuadratic_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) :
    Audit.A10236s69.rowGramQuadratic A x = ∑ j : κ, (x ᵥ* A) j ^ 2 := by
  simp only [Audit.A10236s69.rowGramQuadratic, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma sphere_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    {x : ι → ℝ | ∑ i : ι, x i ^ 2 = 1}.Nonempty := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
  simp

private lemma gram_set_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℝ) :
    {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧
      r = Audit.A10236s69.rowGramQuadratic A x}.Nonempty := by
  obtain ⟨x, hx⟩ := sphere_nonempty (ι := ι)
  exact ⟨Audit.A10236s69.rowGramQuadratic A x, x, hx, rfl⟩

private lemma gram_set_bddBelow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    BddBelow {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧
      r = Audit.A10236s69.rowGramQuadratic A x} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma gram_set_bddAbove {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    BddAbove {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧
      r = Audit.A10236s69.rowGramQuadratic A x} := by
  refine ⟨∑ j : κ, ∑ i : ι, A i j ^ 2, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun j _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => A i j) x
  rw [hx, mul_one] at hcs
  exact hcs

private lemma minGram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℝ) : 0 ≤ Audit.A10236s69.minGramQuadratic A := by
  refine le_csInf (gram_set_nonempty A) ?_
  rintro r ⟨x, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma maxGram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℝ) : 0 ≤ Audit.A10236s69.maxGramQuadratic A := by
  obtain ⟨r, hr⟩ := gram_set_nonempty A
  calc
    (0 : ℝ) ≤ r := by
      rcases hr with ⟨x, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    _ ≤ Audit.A10236s69.maxGramQuadratic A := le_csSup (gram_set_bddAbove A) hr

private lemma rowGram_scale {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (v : ι → ℝ) :
    Audit.A10236s69.rowGramQuadratic A (fun i => c * v i) =
      c ^ 2 * Audit.A10236s69.rowGramQuadratic A v := by
  simp only [Audit.A10236s69.rowGramQuadratic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (∑ i : ι, A i j * (c * v i)) = c * ∑ i : ι, A i j * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

private lemma boundsRows_of_min_max {ι : Type} [Fintype ι] [Nonempty ι] {p : ℕ}
    (A : Matrix ι (Fin p) ℝ) :
    Audit.A10236.boundsRows A (Audit.A10236s69.minGramQuadratic A)
      (Audit.A10236s69.maxGramQuadratic A) := by
  intro v
  rw [← rowGramQuadratic_eq]
  set s : ℝ := ∑ i : ι, v i ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hs : s = 0
  · have hv0 : ∀ i : ι, v i = 0 := by
      intro i
      have hi : v i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hs i (Finset.mem_univ i)
      exact eq_zero_of_pow_eq_zero hi
    simp [Audit.A10236s69.rowGramQuadratic, hv0, hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
    let c : ℝ := (Real.sqrt s)⁻¹
    let u : ι → ℝ := fun i => c * v i
    have hc_sq : c ^ 2 = s⁻¹ := by
      simp [c, inv_pow, Real.sq_sqrt hs_nonneg]
    have hu_norm : ∑ i : ι, u i ^ 2 = 1 := by
      calc
        ∑ i : ι, (c * v i) ^ 2 = c ^ 2 * s := by
          simp only [s, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        _ = s⁻¹ * s := by rw [hc_sq]
        _ = 1 := inv_mul_cancel₀ hs
    have hmem : Audit.A10236s69.rowGramQuadratic A u ∈
        {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧
          r = Audit.A10236s69.rowGramQuadratic A x} :=
      ⟨u, hu_norm, rfl⟩
    have hlo : Audit.A10236s69.minGramQuadratic A ≤ Audit.A10236s69.rowGramQuadratic A u :=
      csInf_le (gram_set_bddBelow A) hmem
    have hhi : Audit.A10236s69.rowGramQuadratic A u ≤ Audit.A10236s69.maxGramQuadratic A :=
      le_csSup (gram_set_bddAbove A) hmem
    have hscale : Audit.A10236s69.rowGramQuadratic A u =
        s⁻¹ * Audit.A10236s69.rowGramQuadratic A v := by
      rw [rowGram_scale, hc_sq]
    rw [hscale] at hlo hhi
    constructor
    · have := mul_le_mul_of_nonneg_left hlo hs_nonneg
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, mul_comm] at this
      exact this
    · have := mul_le_mul_of_nonneg_left hhi hs_nonneg
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, mul_comm] at this
      exact this

theorem solution : Audit.A10236.claim_69 ↔ Audit.A10236s69.claim_1 := by
  constructor
  · intro h n m p hn hnp Z W
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
    have haug_bounds := boundsRows_of_min_max (Audit.A10236s69.augmentedMatrix Z W)
    have hZ_bounds : Audit.A10236.boundsRows Z
        (Audit.A10236s69.minGramQuadratic (Audit.A10236s69.augmentedMatrix Z W))
        (Audit.A10236s69.maxGramQuadratic (Audit.A10236s69.augmentedMatrix Z W)) :=
      h n m p hnp Z W _ _ haug_bounds
    constructor
    · apply Real.sqrt_le_sqrt
      refine le_csInf (gram_set_nonempty Z) ?_
      rintro r ⟨x, hx, rfl⟩
      have := (hZ_bounds x).1
      rw [hx, mul_one, ← rowGramQuadratic_eq] at this
      exact this
    · apply Real.sqrt_le_sqrt
      refine csSup_le (gram_set_nonempty Z) ?_
      rintro r ⟨x, hx, rfl⟩
      have := (hZ_bounds x).2
      rw [hx, mul_one, ← rowGramQuadratic_eq] at this
      exact this
  · intro h n m p hnp Z W a b haug
    cases n with
    | zero =>
      intro v
      simp
    | succ n' =>
      have hn : 0 < n' + 1 := Nat.succ_pos n'
      letI : Nonempty (Fin (n' + 1)) := ⟨⟨0, hn⟩⟩
      letI : Nonempty (Fin (n' + 1) ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
      obtain ⟨hmin, hmax⟩ := h (n' + 1) m p hn hnp Z W
      have hmin_sq : Audit.A10236s69.minGramQuadratic (Audit.A10236s69.augmentedMatrix Z W) ≤
          Audit.A10236s69.minGramQuadratic Z := by
        exact (Real.sqrt_le_sqrt_iff (minGram_nonneg Z)).mp hmin
      have hmax_sq : Audit.A10236s69.maxGramQuadratic Z ≤
          Audit.A10236s69.maxGramQuadratic (Audit.A10236s69.augmentedMatrix Z W) := by
        exact (Real.sqrt_le_sqrt_iff (maxGram_nonneg _)).mp hmax
      have ha_le : a ≤ Audit.A10236s69.minGramQuadratic (Audit.A10236s69.augmentedMatrix Z W) := by
        refine le_csInf (gram_set_nonempty _) ?_
        rintro r ⟨x, hx, rfl⟩
        have := (haug x).1
        rw [hx, mul_one] at this
        rw [rowGramQuadratic_eq]
        exact this
      have hb_ge : Audit.A10236s69.maxGramQuadratic (Audit.A10236s69.augmentedMatrix Z W) ≤ b := by
        refine csSup_le (gram_set_nonempty _) ?_
        rintro r ⟨x, hx, rfl⟩
        have := (haug x).2
        rw [hx, mul_one] at this
        rw [rowGramQuadratic_eq]
        exact this
      have hZ := boundsRows_of_min_max Z
      intro v
      have hs : 0 ≤ ∑ i : Fin (n' + 1), v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_trans ha_le hmin_sq) hs) (hZ v).1,
        le_trans (hZ v).2 (mul_le_mul_of_nonneg_right (le_trans hmax_sq hb_ge) hs)⟩

end Sub.S10236s69
