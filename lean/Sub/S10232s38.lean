import Mathlib
import Audit.A10232
import Audit.A10232s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s38

open Finset Matrix

private lemma soft_eq_softThreshold (l x : ℝ) :
    Audit.A10232.soft x l = Audit.A10232s38.softThreshold l x := by
  unfold Audit.A10232.soft Audit.A10232s38.softThreshold Audit.A10232s38.sgnReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos hx, abs_of_neg hx]; field_simp [hx.ne]
  · simp
  · rw [if_neg (not_lt.2 hx.le), if_neg hx.ne', abs_of_pos hx]; field_simp [hx.ne']

private lemma soft_mul_pos {c l x : ℝ} (hc : 0 < c) :
    Audit.A10232.soft (c * x) (c * l) = c * Audit.A10232.soft x l := by
  unfold Audit.A10232.soft
  have habs : |c * x| = c * |x| := by rw [abs_mul, abs_of_pos hc]
  have hmax : max (c * |x| - c * l) 0 = c * max (|x| - l) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_sub, mul_zero]
  rw [habs, hmax]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos (mul_neg_of_pos_of_neg hc hx), if_pos hx]; ring
  · simp
  · rw [if_neg (not_lt.2 (mul_pos hc hx).le), if_neg (mul_pos hc hx).ne',
      if_neg (not_lt.2 hx.le), if_neg hx.ne']; ring

private lemma design_zero_orth {n p S : ℕ} (X : Audit.A10232.Mat n p)
    (h : Audit.A10232.design X S 0 0) :
    Audit.A10232.orthogonal X ∧ Xᵀ * X = 1 := by
  obtain ⟨_, hS, h3S, hunit, _, hθ⟩ := h
  have hro : Audit.A10232.ro X S (2 * S) 0 := hθ.1
  have hgram : Xᵀ * X = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simpa [Audit.A10232.e2, dotProduct, sq] using hunit i
    · rw [if_neg hij]
      let ei : Audit.A10232.V p := fun k => if k = i then 1 else 0
      let ej : Audit.A10232.V p := fun k => if k = j then 1 else 0
      have hdisj : ∀ k, ¬ (ei k ≠ 0 ∧ ej k ≠ 0) := fun k ⟨h1, h2⟩ => by
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact hij (hki.symm.trans hkj)
        · simp [ej, hkj] at h2
        · simp [ei, hki] at h1
        · simp [ei, hki] at h1
      have hsi : Audit.A10232.onSet ei {i} := fun k hk => by simp [ei, show k ≠ i from by simpa using hk]
      have hsj : Audit.A10232.onSet ej {j} := fun k hk => by simp [ej, show k ≠ j from by simpa using hk]
      have h0 := hro.2 {i} {j} (by simp; omega) (by simp; omega) (disjoint_singleton.2 hij) ei ej hsi hsj
      simp only [zero_mul, abs_nonpos_iff] at h0
      have hdot : (X *ᵥ ei) ⬝ᵥ (X *ᵥ ej) = ∑ k : Fin n, Xᵀ i k * X k j := by
        simp [dotProduct, Matrix.mulVec, ei, ej]
      rwa [hdot] at h0
  refine ⟨fun v => ?_, hgram⟩
  rw [Matrix.mulVec_mulVec, hgram, Matrix.one_mulVec]

private lemma id_ric_zero {p k : ℕ} :
    Audit.A10232s38.restrictedIsometryConstant (1 : Matrix (Fin p) (Fin p) ℝ) k = 0 := by
  have hmem : (0 : ℝ) ∈ Audit.A10232s38.restrictedIsometrySet (1 : Matrix (Fin p) (Fin p) ℝ) k :=
    ⟨le_rfl, fun _ _ c _ => by simp⟩
  have hlb : ∀ d ∈ Audit.A10232s38.restrictedIsometrySet (1 : Matrix (Fin p) (Fin p) ℝ) k, 0 ≤ d :=
    fun _ hd => hd.1
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)

private lemma id_roc_zero {p k l : ℕ} :
    Audit.A10232s38.restrictedOrthogonalityConstant (1 : Matrix (Fin p) (Fin p) ℝ) k l = 0 := by
  have hmem : (0 : ℝ) ∈ Audit.A10232s38.restrictedOrthogonalitySet (1 : Matrix (Fin p) (Fin p) ℝ) k l :=
    ⟨le_rfl, fun T T' _ _ hdisj c c' hc hc' => by
      simp only [Matrix.one_mulVec, zero_mul, abs_nonpos_iff, Audit.A10232s38.vecInner]
      refine sum_eq_zero fun i _ => ?_
      by_cases h1 : c i = 0
      · simp [h1]
      · by_cases h2 : c' i = 0
        · simp [h2]
        · exfalso
          have : i ∈ T ∩ T' := mem_inter.2 ⟨hc i h1, hc' i h2⟩
          rw [hdisj] at this; exact notMem_empty i this⟩
  have hlb : ∀ t ∈ Audit.A10232s38.restrictedOrthogonalitySet (1 : Matrix (Fin p) (Fin p) ℝ) k l, 0 ≤ t :=
    fun _ ht => ht.1
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)

private lemma min_coord_eq {p : ℕ} {u w : Fin p → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hf : ∀ i, |u i - w i| ≤ l)
    (hm : ∀ v : Fin p → ℝ, (∀ i, |u i - v i| ≤ l) → ∑ i, |w i| ≤ ∑ i, |v i|)
    (j : Fin p) :
    ∀ t : ℝ, |u j - t| ≤ l → |w j| ≤ |t| := by
  intro t ht
  let v : Fin p → ℝ := Function.update w j t
  have hfv : ∀ i, |u i - v i| ≤ l := fun i => by
    by_cases h : i = j
    · subst h; simpa [v] using ht
    · simpa [v, Function.update_of_ne h] using hf i
  have hle := hm v hfv
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)] at hle
  have hrest : ∑ i ∈ univ.erase j, |v i| = ∑ i ∈ univ.erase j, |w i| :=
    sum_congr rfl fun i hi => by simp [v, Function.update_of_ne (ne_of_mem_erase hi)]
  have hvj : v j = t := by simp [v]
  rw [hrest, hvj] at hle; linarith

private lemma ds_id_iff {p : ℕ} {u w : Fin p → ℝ} {l : ℝ} (hl : 0 ≤ l) :
    Audit.A10232s38.IsDantzigSelector (1 : Matrix (Fin p) (Fin p) ℝ) u l w ↔
      (∀ i, |u i - w i| ≤ l) ∧ ∀ v : Fin p → ℝ, (∀ i, |u i - v i| ≤ l) → ∑ i, |w i| ≤ ∑ i, |v i| := by
  simp [Audit.A10232s38.IsDantzigSelector, Audit.A10232s38.adjointMulVec, Audit.A10232s38.l1Norm]

theorem solution : Audit.A10232.claim_38 ↔ Audit.A10232s38.claim_1 := by
  constructor
  · intro h p S hpos hS X β hsp ⟨hXtX, _⟩ _ _ z y hy hz βhat hds
    let u := Audit.A10232s38.adjointMulVec X y
    have hXty : Xᵀ *ᵥ (X *ᵥ β + z) = β + Xᵀ *ᵥ z := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hXtX, Matrix.one_mulVec]
    have hres_eq : ∀ v : Fin p → ℝ,
        Audit.A10232s38.adjointMulVec X (y - X *ᵥ v) = u - v := fun v => by
      simp [Audit.A10232s38.adjointMulVec, u, hy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hXtX]
    by_cases hp1 : p = 1
    · subst hp1
      have hlam0 : Audit.A10232s38.lambdaP 1 = 0 := by simp [Audit.A10232s38.lambdaP]
      have hz0 : ∀ i : Fin 1, (Xᵀ *ᵥ z) i = 0 := fun i => by
        have := hz i; simp [Audit.A10232s38.adjointMulVec, hlam0] at this; exact this
      have hβh : ∀ i : Fin 1, βhat i = u i := fun i => by
        have := hds.1 i; rw [hres_eq, hlam0] at this; simp at this; linarith
      have hu : ∀ i : Fin 1, u i = β i := fun i => by
        dsimp only [u, Audit.A10232s38.adjointMulVec]; rw [hy, hXty]; simp [hz0 i]
      refine ⟨fun j => ?_, ?_⟩
      · rw [hβh j, hlam0, ← soft_eq_softThreshold]
        unfold Audit.A10232.soft
        rcases lt_trichotomy (u j) 0 with hj | hj | hj
        · rw [abs_of_neg hj, if_pos hj, sub_zero, max_eq_left (by linarith : 0 ≤ -u j)]; ring
        · change u j = max (|u j| - 0) 0 * (if u j < 0 then -1 else if u j = 0 then 0 else 1)
          rw [hj]; simp
        · rw [abs_of_pos hj, if_neg hj.not_gt, if_neg hj.ne', sub_zero, max_eq_left hj.le]; ring
      · simp only [hlam0, Audit.A10232s38.vecSqNorm, hβh, hu, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sum_const_zero, mul_zero]
        exact sum_nonneg fun i _ => le_min (sq_nonneg _) le_rfl
    · have hp2 : 2 ≤ p := by omega
      have hlam_pos : 0 < Audit.A10232s38.lambdaP p := by
        unfold Audit.A10232s38.lambdaP
        exact Real.sqrt_pos.2 (mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))))
      by_cases hS0 : S = 0
      · subst hS0
        have hβ0 : β = 0 := by
          ext i; by_contra hi
          have hcard : (univ.filter fun j : Fin p => β j ≠ 0).card ≤ 0 := hsp
          have : 1 ≤ (univ.filter fun j : Fin p => β j ≠ 0).card :=
            card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
          omega
        have h0f : ∀ j : Fin p, |Audit.A10232s38.adjointMulVec X (y - X *ᵥ 0) j| ≤ Audit.A10232s38.lambdaP p := by
          intro j; rw [hres_eq, sub_zero]; simpa [u, Audit.A10232s38.adjointMulVec, hy, hβ0] using hz j
        have hbh0 : βhat = 0 := by
          have hle := hds.2 0 h0f
          simp only [Audit.A10232s38.l1Norm, Pi.zero_apply, abs_zero, sum_const_zero] at hle
          ext j
          have hge : 0 ≤ |βhat j| := abs_nonneg _
          have hle_j : |βhat j| ≤ ∑ i, |βhat i| :=
            single_le_sum (f := fun i => |βhat i|) (fun i _ => abs_nonneg _) (mem_univ j)
          exact abs_eq_zero.1 (le_antisymm (hle_j.trans hle) hge)
        refine ⟨fun j => ?_, ?_⟩
        · simp only [hbh0, Pi.zero_apply, ← soft_eq_softThreshold]
          have huj : |u j| ≤ Audit.A10232s38.lambdaP p := by
            simpa [u, Audit.A10232s38.adjointMulVec, hy, hβ0] using hz j
          change 0 = Audit.A10232.soft (u j) (Audit.A10232s38.lambdaP p)
          unfold Audit.A10232.soft
          rw [max_eq_right (sub_nonpos.2 huj), zero_mul]
        · simp only [hβ0, hbh0, Audit.A10232s38.vecSqNorm, Pi.zero_apply, sub_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
          exact sum_nonneg fun i _ => le_min le_rfl (by positivity)
      · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
        have hdes : Audit.A10232.design X S 0 0 := by
          refine ⟨hpos, hSpos, hS, fun i => ?_, ?_, ?_⟩
          · have := congrFun (congrFun hXtX i) i
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
            simpa [Audit.A10232.e2, dotProduct, sq] using this
          · refine ⟨⟨le_rfl, fun v _ => ?_⟩, fun _ hd => hd.1⟩
            have heq : Audit.A10232.e2 (X *ᵥ v) = Audit.A10232.e2 v := by
              unfold Audit.A10232.e2
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hXtX, Matrix.one_mulVec]
            simp [heq]
          · refine ⟨⟨le_rfl, fun T U _ _ hd v w hv hw => ?_⟩, fun _ hq => hq.1⟩
            have heq : (X *ᵥ v) ⬝ᵥ (X *ᵥ w) = v ⬝ᵥ w := by
              calc (X *ᵥ v) ⬝ᵥ (X *ᵥ w) = ((X *ᵥ v) ᵥ* X) ⬝ᵥ w := dotProduct_mulVec _ _ _
                _ = (Xᵀ *ᵥ (X *ᵥ v)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
                _ = ((Xᵀ * X) *ᵥ v) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
                _ = v ⬝ᵥ w := by rw [hXtX, Matrix.one_mulVec]
            have h0 : v ⬝ᵥ w = 0 := sum_eq_zero fun i _ => by
              by_cases h1 : i ∈ T
              · simp [hw i (Finset.disjoint_left.1 hd h1)]
              · simp [hv i h1]
            simp [heq, h0]
        have hres := h X S β βhat z (Audit.A10232s38.lambdaP p) hdes hlam_pos hz (hy ▸ hds)
        refine ⟨fun j => by
          rw [hres.2.1 j, soft_eq_softThreshold, ← hy]; rfl, ?_⟩
        simpa [Audit.A10232.e2, Audit.A10232s38.vecSqNorm, dotProduct, sq] using hres.2.2
  · intro hs38 n p X S b w z l hdes hl hz hds
    have ⟨horth, hXtX⟩ := design_zero_orth X hdes
    obtain ⟨_, hS, h3S, _, _, _⟩ := hdes
    have hp3 : 3 ≤ p := by omega
    have hlam_pos : 0 < Audit.A10232s38.lambdaP p := by
      unfold Audit.A10232s38.lambdaP
      exact Real.sqrt_pos.2 (mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))))
    let u : Fin p → ℝ := Xᵀ *ᵥ (X *ᵥ b + z)
    have hres_eq : ∀ v : Fin p → ℝ, Xᵀ *ᵥ (X *ᵥ b + z - X *ᵥ v) = u - v := fun v => by
      simp [u, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hXtX]
    have hwf : ∀ i, |u i - w i| ≤ l := fun i => by
      have := hds.1 i; rwa [hres_eq] at this
    have hwm : ∀ v : Fin p → ℝ, (∀ i, |u i - v i| ≤ l) → ∑ i, |w i| ≤ ∑ i, |v i| := fun v hv =>
      hds.2 v fun i => by rw [hres_eq]; exact hv i
    have hcoord : ∀ j : Fin p,
        w j = Audit.A10232.soft (u j) l ∧ (b j - w j) ^ 2 ≤ min (b j ^ 2) (4 * l ^ 2) := fun j => by
      let c : ℝ := Audit.A10232s38.lambdaP p / l
      have hc : 0 < c := div_pos hlam_pos hl
      let b' : Fin p → ℝ := fun i => if i = j then c * b j else 0
      let z' : Fin p → ℝ := fun i => if i = j then c * (Xᵀ *ᵥ z) j else 0
      let w' : Fin p → ℝ := fun i => if i = j then c * w j else 0
      let y' : Fin p → ℝ := (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ b' + z'
      have hsp' : Audit.A10232s38.SparseVector p S b' := by
        unfold Audit.A10232s38.SparseVector
        calc (univ.filter fun i : Fin p => b' i ≠ 0).card ≤ ({j} : Finset (Fin p)).card :=
              card_le_card fun i hi => by
                have := (mem_filter.1 hi).2
                rw [mem_singleton]
                by_contra hne; simp [b', hne] at this
          _ = 1 := card_singleton j
          _ ≤ S := hS
      have hz' : ∀ i : Fin p, |Audit.A10232s38.adjointMulVec (1 : Matrix (Fin p) (Fin p) ℝ) z' i| ≤ Audit.A10232s38.lambdaP p := by
        intro i; simp only [Audit.A10232s38.adjointMulVec, Matrix.transpose_one, Matrix.one_mulVec, z']
        split_ifs with h
        · rw [abs_mul, abs_of_pos hc]
          have := mul_le_mul_of_nonneg_left (hz j) hc.le
          rwa [show c * l = Audit.A10232s38.lambdaP p by dsimp [c]; field_simp [hl.ne']] at this
        · simp [hlam_pos.le]
      have hds' : Audit.A10232s38.IsDantzigSelector (1 : Matrix (Fin p) (Fin p) ℝ) y' (Audit.A10232s38.lambdaP p) w' := by
        rw [ds_id_iff hlam_pos.le]
        have hy_eq : ∀ i, y' i = if i = j then c * u j else 0 := fun i => by
          dsimp only [y', b', z', u]
          rw [Matrix.one_mulVec]
          split_ifs with h
          · subst h
            simp only [Pi.add_apply, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_mulVec, hXtX, Matrix.one_mulVec]
            ring
          · simp [h]
        refine ⟨fun i => ?_, fun v hv => ?_⟩
        · rw [hy_eq]; dsimp only [w']; split_ifs with h
          · rw [← mul_sub, abs_mul, abs_of_pos hc]
            have := mul_le_mul_of_nonneg_left (hwf j) hc.le
            rwa [show c * l = Audit.A10232s38.lambdaP p by dsimp [c]; field_simp [hl.ne']] at this
          · simp [hlam_pos.le]
        · have hvj : |u j - v j / c| ≤ l := by
            have := hv j; rw [hy_eq, if_pos rfl] at this
            rw [show c * u j - v j = c * (u j - v j / c) by field_simp [hc.ne'], abs_mul, abs_of_pos hc] at this
            exact (le_div_iff₀' hc).2 (by simpa [c, div_mul_cancel₀ _ hl.ne'] using this) |> fun h' => by
              have hcl : Audit.A10232s38.lambdaP p / c = l := by dsimp [c]; field_simp [hlam_pos.ne', hl.ne']
              rwa [hcl] at h'
          have hmin := min_coord_eq hl.le hwf hwm j (v j / c) hvj
          have hmw : |w' j| ≤ |v j| := by
            dsimp only [w']; rw [if_pos rfl, abs_mul, abs_of_pos hc]
            have := mul_le_mul_of_nonneg_left hmin hc.le
            rwa [abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne'] at this
          calc ∑ i, |w' i| = |w' j| := by
                rw [sum_eq_single j]
                · intro i _ hi; simp [w', hi]
                · intro hm; exact absurd (mem_univ j) hm
            _ ≤ |v j| := hmw
            _ ≤ ∑ i, |v i| := single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (mem_univ j)
      have hres := hs38 p S (by omega) h3S 1 b' hsp' ⟨by simp, by simp⟩ id_ric_zero id_roc_zero z' y' rfl hz' w' hds'
      have h1 : w j = Audit.A10232.soft (u j) l := by
        have hsoft := hres.1 j
        simp only [w', ↓reduceIte, Audit.A10232s38.adjointMulVec, Matrix.transpose_one,
          Matrix.one_mulVec, ← soft_eq_softThreshold] at hsoft
        have hyj : y' j = c * u j := by
          dsimp only [y', b', z', u]
          rw [Matrix.one_mulVec]
          simp only [Pi.add_apply, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_mulVec, hXtX, Matrix.one_mulVec]
          ring
        rw [hyj, show Audit.A10232s38.lambdaP p = c * l by dsimp [c]; field_simp [hl.ne'], soft_mul_pos hc] at hsoft
        exact mul_left_cancel₀ hc.ne' hsoft
      have h2 : (b j - w j) ^ 2 ≤ min (b j ^ 2) (4 * l ^ 2) := by
        have hsq := hres.2
        have hlhs : Audit.A10232s38.vecSqNorm (fun i => b' i - w' i) = c ^ 2 * (b j - w j) ^ 2 := by
          unfold Audit.A10232s38.vecSqNorm; rw [sum_eq_single j]
          · simp [b', w']; ring
          · intro i _ hi; simp [b', w', hi]
          · intro hm; exact absurd (mem_univ j) hm
        have hrhs : ∑ i, min (b' i ^ 2) (4 * Audit.A10232s38.lambdaP p ^ 2) = c ^ 2 * min (b j ^ 2) (4 * l ^ 2) := by
          rw [sum_eq_single j]
          · simp only [b', ↓reduceIte, show Audit.A10232s38.lambdaP p = c * l by dsimp [c]; field_simp [hl.ne']]
            rw [show (c * b j) ^ 2 = c ^ 2 * b j ^ 2 by ring,
              show 4 * (c * l) ^ 2 = c ^ 2 * (4 * l ^ 2) by ring,
              ← mul_min_of_nonneg _ _ (sq_nonneg c)]
          · intro i _ hi; simp [b', hi]; positivity
          · intro hm; exact absurd (mem_univ j) hm
        rw [hlhs, hrhs] at hsq
        exact le_of_mul_le_mul_left hsq (sq_pos_of_pos hc)
      exact ⟨h1, h2⟩
    refine ⟨horth, fun j => (hcoord j).1, ?_⟩
    simpa [Audit.A10232.e2, dotProduct, sq] using sum_le_sum fun j _ => (hcoord j).2

end Sub.S10232s38
