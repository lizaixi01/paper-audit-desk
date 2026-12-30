import Audit.A10803
import Audit.A10803s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11165

open Matrix Finset Audit.A10803
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private theorem colOrth {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin p) ι ℝ) :
    Xᵀ * X = 1 ↔ Orthonormal ℝ (fun i => (WithLp.toLp 2 (fun k => X k i) : DVec p)) := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h i j
    have e := congrFun (congrFun h j) i
    simpa [Matrix.mul_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, eq_comm] using e
  · intro h
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, eq_comm] using h j i

private theorem colEig {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a : ℝ)
    (x : Fin p → ℝ) :
    M *ᵥ x = a • x ↔ dkLin M (WithLp.toLp 2 x) = a • (WithLp.toLp 2 x : DVec p) := by
  change _ ↔ WithLp.toLp 2 (M *ᵥ x) = WithLp.toLp 2 (a • x)
  exact (WithLp.toLp_injective 2).eq_iff.symm

private theorem matFrob {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) :
    dkFrob (dkLin N - dkLin M) = Real.sqrt (∑ i, ∑ j, ((M - N) i j) ^ 2) := by
  unfold dkFrob
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  simp [dkLin, EuclideanSpace.basisFun_apply,
    Real.norm_eq_abs, sq_abs, sub_sq_comm]

private theorem matOp {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) :
    ‖dkLin N - dkLin M‖ = ‖M - N‖ := by
  rw [norm_sub_rev]
  have he : dkLin M - dkLin N = dkLin (M - N) := by
    ext x i
    simp [dkLin]
  rw [he]
  rfl

private theorem spectrumLe {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (hM : M.IsSymm) (a b : Fin p → ℝ) (ha : Antitone a) (hb : Antitone b)
    (U V : Matrix (Fin p) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hu : ∀ i, M *ᵥ (fun k => U k i) = a i • (fun k => U k i))
    (hv : ∀ i, M *ᵥ (fun k => V k i) = b i • (fun k => V k i))
    (k : Fin p) : a k ≤ b k := by
  by_contra! h
  let W := Uᵀ * V
  have hW : Wᵀ * W = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Vᵀ U, mul_eq_one_comm.mp hU, Matrix.mul_one, hV]
  have hw : W * Wᵀ = 1 := mul_eq_one_comm.mp hW
  have hzero (i : Fin p) (hi : i ∈ Iic k) (j : Fin p) (hj : j ∉ Iio k) : W i j ^ 2 = 0 := by
    let u := (WithLp.toLp 2 (fun l => U l i) : DVec p)
    let v := (WithLp.toLp 2 (fun l => V l j) : DVec p)
    have hs : inner ℝ (dkLin M u) v = inner ℝ u (dkLin M v) := dkSymm hM u v
    have hgt : b j < a i :=
      lt_of_le_of_lt (hb (le_of_not_gt (fun hj' => hj (mem_Iio.mpr hj'))))
        (lt_of_lt_of_le h (ha (mem_Iic.mp hi)))
    have hui : dkLin M u = a i • u := (colEig _ _ _).mp (hu i)
    have hvj : dkLin M v = b j • v := (colEig _ _ _).mp (hv j)
    rw [hui, hvj, real_inner_smul_left, real_inner_smul_right] at hs
    have hz : (a i - b j) * inner ℝ u v = 0 := by rw [sub_mul, hs, sub_self]
    have he : inner ℝ u v = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hgt.ne')
    rw [real_inner_comm] at he
    have he' : W i j = 0 := by
      simpa [W, Matrix.mul_apply, u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using he
    rw [he', sq, mul_zero]
  have hsum : ∑ i ∈ Iic k, (1 : ℝ) ≤ ∑ j ∈ Iio k, (1 : ℝ) := by
    calc
      _ = ∑ i ∈ Iic k, ∑ j ∈ Iio k, W i j ^ 2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_subset (subset_univ _) (fun j _ hj => hzero i hi j hj)]
        simpa [sq, Matrix.mul_apply] using (congrFun (congrFun hw i) i).symm
      _ = ∑ j ∈ Iio k, ∑ i ∈ Iic k, W i j ^ 2 := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        calc
          _ ≤ ∑ i, W i j ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
          _ = 1 := by simpa [sq, Matrix.mul_apply] using congrFun (congrFun hW j) j
  simp [Fin.card_Iic, Fin.card_Iio] at hsum
  exact (not_le_of_gt zero_lt_one) hsum

private theorem spectralBridge {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (hM : M.IsSymm) (a : ℕ → ℝ) :
    ((∀ i j : Fin p, i.val ≤ j.val → a j.val ≤ a i.val) ∧
     (∃ U : Matrix (Fin p) (Fin p) ℝ, Uᵀ * U = 1 ∧
       ∀ i : Fin p, M *ᵥ (fun k => U k i) = a i.val • (fun k => U k i))) ↔
    (∀ i : Fin p, a i.val = (dkSymm hM).eigenvalues (dkDim p) i) := by
  let b := (dkSymm hM).eigenvalues (dkDim p)
  let V := (dkSymm hM).eigenvectorBasis (dkDim p)
  have hb : Antitone b := (dkSymm hM).eigenvalues_antitone (dkDim p)
  let Y : Matrix (Fin p) (Fin p) ℝ := Matrix.of (fun k i => V i k)
  have hY : Yᵀ * Y = 1 := (colOrth Y).mpr V.orthonormal
  have hy : ∀ i, M *ᵥ (fun k => Y k i) = b i • (fun k => Y k i) := by
    intro i
    exact (colEig M _ _).mpr ((dkSymm hM).apply_eigenvectorBasis (dkDim p) i)
  constructor
  · rintro ⟨ha, U, hU, hu⟩ i
    have ha' : Antitone (fun j : Fin p => a j.val) := fun j k hjk => ha j k hjk
    exact le_antisymm (spectrumLe M hM _ b ha' hb U Y hU hY hu hy i)
      (spectrumLe M hM b _ hb ha' Y U hY hU hy hu i)
  · intro heq
    refine ⟨fun i j hij => ?_, Y, hY, ?_⟩
    · rw [heq, heq]
      exact hb hij
    · intro i
      rw [heq]
      exact hy i

private theorem gapBridge {p : ℕ} (r s : Fin p) (hrs : r ≤ s)
    (a : ℕ → ℝ) (b : Fin p → ℝ) (ha : ∀ i : Fin p, a i.val = b i)
    (δ : ℝ) :
    let extLam : ℕ → EReal := fun i =>
      if i = 0 then ⊤ else if i = p + 1 then ⊥ else (a (i - 1) : EReal)
    let gap : EReal :=
      min (extLam (r.val + 1 - 1) - extLam (r.val + 1))
        (extLam (s.val + 1) - extLam (s.val + 1 + 1))
    let I := Icc r s
    let R := if Iᶜ.Nonempty then 2 * δ / dkGap b r s else 0
    (gap > 0 ↔ (Iᶜ.Nonempty → 0 < dkGap b r s)) ∧
    (gap > 0 → ((2 : EReal) * (δ : EReal) / gap = (R : EReal) ∧
      ((2 * Real.sqrt 2 : ℝ) : EReal) * (δ : EReal) / gap =
      ((Real.sqrt 2 * R : ℝ) : EReal))) := by
  intro extLam gap I R
  have inside (i : Fin p) : extLam (i.val + 1) = (b i : EReal) := by
    dsimp only [extLam]
    rw [ite_eq_right (show i.val + 1 ≠ 0 by omega), ite_eq_right (show i.val + 1 ≠ p + 1 by omega),
        Nat.add_sub_cancel, ha i]
  have outside : Iᶜ.Nonempty ↔ 0 < r.val ∨ s.val + 1 < p := by
    constructor
    · rintro ⟨i, hi⟩
      simp only [I, mem_compl, mem_Icc] at hi
      omega
    · rintro (hl | hr)
      · refine ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt (show r.val ≤ s.val from hrs) s.isLt)⟩, mem_compl.mpr fun h => ?_⟩
        exact Nat.not_le_of_lt hl (mem_Icc.mp h).1
      · refine ⟨⟨s.val + 1, hr⟩, mem_compl.mpr fun h => ?_⟩
        exact Nat.not_le_of_lt (Nat.lt_succ_self s.val) (mem_Icc.mp h).2
  have gap_eq : gap = if Iᶜ.Nonempty then (dkGap b r s : EReal) else ⊤ := by
    dsimp only [gap]
    rw [Nat.add_sub_cancel, inside r, inside s]
    have rightMissing (hr : ¬s.val + 1 < p) : extLam (s.val + 1 + 1) = ⊥ := by
      dsimp only [extLam]
      rw [ite_eq_right (show s.val + 1 + 1 ≠ 0 by omega), ite_eq_left (show s.val + 1 + 1 = p + 1 by omega)]
    by_cases hl : 0 < r.val
    · have prev : extLam r.val = (b ⟨r.val - 1, by omega⟩ : EReal) := by
        simpa only [Nat.sub_add_cancel hl] using inside ⟨r.val - 1, by omega⟩
      rw [prev, ite_eq_left (outside.mpr (Or.inl hl)), dkGap, ite_eq_left hl]
      by_cases hr : s.val + 1 < p
      · rw [inside ⟨s.val + 1, hr⟩, dite_eq_left hr, ← EReal.coe_sub, ← EReal.coe_sub]
        exact EReal.coe_strictMono.monotone.map_min.symm
      · rw [rightMissing hr, EReal.coe_sub_bot, min_eq_left le_top, dite_eq_right hr, EReal.coe_sub]
    · have start : extLam r.val = ⊤ := by
        dsimp only [extLam]
        rw [ite_eq_left (show r.val = 0 by omega)]
      rw [start, EReal.top_sub_coe, min_eq_right le_top]
      by_cases hr : s.val + 1 < p
      · rw [inside ⟨s.val + 1, hr⟩, ite_eq_left (outside.mpr (Or.inr hr)),
            dkGap, ite_eq_right hl, dite_eq_left hr, EReal.coe_sub]
      · rw [rightMissing hr, EReal.coe_sub_bot, ite_eq_right (mt outside.mp (not_or.mpr ⟨hl, hr⟩))]
  dsimp only [R]
  rw [gap_eq]
  by_cases h : Iᶜ.Nonempty
  · rw [ite_eq_left h, ite_eq_left h]
    refine ⟨by simpa only [h, true_implies] using (EReal.coe_pos (x := dkGap b r s)), fun _ => ⟨rfl, ?_⟩⟩
    rw [← mul_div_assoc, ← mul_assoc (Real.sqrt 2), mul_comm (Real.sqrt 2) 2, EReal.coe_div, EReal.coe_mul _ δ]
  · simp [h, EReal.zero_lt_top, EReal.div_top]

private theorem sumFrob {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ∑ i, ∑ j, (X i j)^2 = Matrix.trace (Xᵀ * X) := by
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private theorem projFormula {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X Y : Matrix m n ℝ) (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) :
    ∑ i, ∑ j, ((((1 : Matrix m m ℝ) - X * Xᵀ) * Y) i j)^2 =
      (Fintype.card n : ℝ) - ∑ j, ∑ i, ((Xᵀ * Y) i j)^2 := by
  have idem : ((1 : Matrix m m ℝ) - X * Xᵀ)ᵀ * ((1 : Matrix m m ℝ) - X * Xᵀ) = (1 : Matrix m m ℝ) - X * Xᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc X Xᵀ, ← Matrix.mul_assoc Xᵀ X, hX, Matrix.one_mul, sub_self, sub_zero]
  rw [sumFrob, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, idem,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hY, Matrix.trace_sub,
    Matrix.trace_one, Matrix.mul_assoc X Xᵀ, ← Matrix.mul_assoc Yᵀ X]
  congr 1
  rw [Finset.sum_comm, sumFrob, transpose_mul, transpose_transpose]

private theorem rotatedFormula {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] (X Y : Matrix m n ℝ) (O : Matrix n n ℝ) (hO : Oᵀ * O = 1) :
    ∑ i, ∑ j, ((X * Oᵀ - Y) i j)^2 = ∑ i, ∑ j, ((Y * O - X) i j)^2 := by
  have hP := mul_eq_one_comm.mp hO
  have he : X * Oᵀ - Y = -(Y * O - X) * Oᵀ := by
    rw [neg_sub, Matrix.sub_mul, Matrix.mul_assoc Y O, hP, Matrix.mul_one]
  rw [he, sumFrob, sumFrob, transpose_mul, transpose_transpose, transpose_neg,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hO, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem indexedOrth {p : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ κ) (X : Matrix (Fin p) ι ℝ) (U : κ → DVec p)
    (hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i)) :
    Xᵀ * X = 1 ↔ Orthonormal ℝ U := by
  rw [colOrth, show (fun i => WithLp.toLp 2 (fun k => X k i) : ι → DVec p) =
      U ∘ e from funext hu]
  constructor
  · intro h
    simpa [Function.comp_def] using h.comp e.symm e.symm.injective
  · intro h
    exact h.comp e e.injective

private theorem indexedProj {p : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : ι ≃ κ) (X Y : Matrix (Fin p) ι ℝ) (U V : κ → DVec p)
    (hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i))
    (hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i))
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) :
    ∑ i, ∑ j, ((((1 : Matrix (Fin p) (Fin p) ℝ) - X * Xᵀ) * Y) i j)^2 =
      (Fintype.card ι : ℝ) - ∑ j, ∑ i, ⟪U i, V j⟫^2 := by
  rw [projFormula X Y hX hY]
  congr 1
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [← e.sum_comp (fun i => ⟪U i, V (e j)⟫^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hu, ← hv]
  simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem indexedRot {p : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (X Y : Matrix (Fin p) ι ℝ) (U V : κ → DVec p)
    (hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i))
    (hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i))
    (O : Matrix κ κ ℝ) :
    ∑ i, ∑ j, ((Y * O.submatrix e e - X) i j)^2 =
      ∑ j, ‖(∑ i, O i j • V i) - U j‖^2 := by
  rw [Finset.sum_comm, ← e.sum_comp (fun j => ‖(∑ i, O i j • V i) - U j‖^2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp (fun i => O i (e j) • V i), ← hu]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_apply, ← hv, Real.norm_eq_abs, sq_abs, mul_comm]

private theorem reindexOrth {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (O : Matrix κ κ ℝ) (h : Oᵀ * O = 1) :
    (O.submatrix e e)ᵀ * O.submatrix e e = 1 := by
  ext i j
  have hij := congrFun (congrFun h (e i)) (e j)
  rw [Matrix.mul_apply, ← e.sum_comp (fun k => Oᵀ (e i) k * O k (e j))] at hij
  simpa [Matrix.mul_apply, Matrix.one_apply] using hij

private theorem indexedWitness {p : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (X Y : Matrix (Fin p) ι ℝ) (U V : κ → DVec p)
    (hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i))
    (hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i))
    (R : ℝ) :
    (∃ O : Matrix κ κ ℝ, Oᵀ * O = 1 ∧
      Real.sqrt (∑ j, ‖(∑ i, O i j • V i) - U j‖^2) ≤ R) ↔
    (∃ P : Matrix ι ι ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      (Real.sqrt (∑ i, ∑ j, ((X * P - Y) i j)^2) : EReal) ≤ (R : EReal)) := by
  constructor
  · rintro ⟨O,hO,hr⟩
    have hQ := reindexOrth e O hO
    refine ⟨(O.submatrix e e)ᵀ, ?_, ?_, ?_⟩
    · rw [transpose_transpose]
      exact mul_eq_one_comm.mp hQ
    · rw [transpose_transpose]
      exact hQ
    · rw [EReal.coe_le_coe_iff, rotatedFormula X Y _ hQ, indexedRot e X Y U V hu hv O]
      exact hr
  · rintro ⟨P,_,hP,hr⟩
    have ht : Pᵀᵀ * Pᵀ = 1 := by rw [transpose_transpose, hP]
    refine ⟨Pᵀ.submatrix e.symm e.symm, reindexOrth e.symm Pᵀ ht, ?_⟩
    rw [← indexedRot e X Y U V hu hv, ← rotatedFormula X Y _ (reindexOrth e _ (reindexOrth e.symm Pᵀ ht))]
    have ee : (Pᵀ.submatrix e.symm e.symm).submatrix e e = Pᵀ := by
      ext i j
      simp
    rw [ee, transpose_transpose]
    exact EReal.coe_le_coe_iff.mp hr

private theorem windowEquiv {p : ℕ} (r s : Fin p) (hrs : r ≤ s) :
    ∃ e : Fin (s.val + 1 - (r.val + 1) + 1) ≃ ↥(Icc r s),
      ∀ i, (e i).val.val = r.val + 1 + i.val - 1 := by
  let f : Fin (s.val + 1 - (r.val + 1) + 1) → ↥(Icc r s) := fun i =>
    ⟨⟨r.val + i.val, by omega⟩, mem_Icc.mpr
      ⟨by change r.val ≤ r.val + i.val; omega, by change r.val + i.val ≤ s.val; omega⟩⟩
  let g : ↥(Icc r s) → Fin (s.val + 1 - (r.val + 1) + 1) := fun j =>
    ⟨j.val.val - r.val, by have hj := mem_Icc.mp j.property; omega⟩
  have left : Function.LeftInverse g f := by
    intro i
    apply Fin.ext
    simp [g, f]
  have right : Function.RightInverse g f := by
    intro j
    apply Subtype.ext
    apply Fin.ext
    have hj := mem_Icc.mp j.property
    simp [g, f]
    omega
  refine ⟨⟨f,g,left,right⟩, ?_⟩
  intro i
  change r.val + i.val = _
  omega

private theorem boundBridge {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ)
    (r s : Fin p) (hrs : r ≤ s) (a : ℕ → ℝ) (b : Fin p → ℝ)
    (ha : ∀ i : Fin p, a i.val = b i)
    (e : Fin (s.val + 1 - (r.val + 1) + 1) ≃ ↥(Icc r s))
    (X Y : Matrix (Fin p) (Fin (s.val + 1 - (r.val + 1) + 1)) ℝ)
    (U V : ↥(Icc r s) → DVec p)
    (hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i))
    (hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i))
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) :
    let I := Icc r s
    let m := min (Real.sqrt I.card * ‖dkLin N - dkLin M‖) (dkFrob (dkLin N - dkLin M))
    let R := if Iᶜ.Nonempty then 2 * m / dkGap b r s else 0
    let extLam : ℕ → EReal := fun i =>
      if i = 0 then ⊤ else if i = p + 1 then ⊥ else (a (i - 1) : EReal)
    let gap : EReal :=
      min (extLam (r.val + 1 - 1) - extLam (r.val + 1))
        (extLam (s.val + 1) - extLam (s.val + 1 + 1))
    let d := s.val + 1 - (r.val + 1) + 1
    let δ := min (Real.sqrt (d : ℝ) * ‖M - N‖)
      (Real.sqrt (∑ i, ∑ j, ((M - N) i j)^2))
    ((Iᶜ.Nonempty → 0 < dkGap b r s) →
      Real.sqrt ((I.card : ℝ) - ∑ j, ∑ i, ⟪U i, V j⟫^2) ≤ R ∧
      ∃ O : Matrix I I ℝ, Oᵀ * O = 1 ∧
        Real.sqrt (∑ j, ‖(∑ i, O i j • V i) - U j‖^2) ≤ Real.sqrt 2 * R) ↔
    (gap > 0 →
      (Real.sqrt (∑ i, ∑ j, ((((1 : Matrix (Fin p) (Fin p) ℝ) - X * Xᵀ) * Y) i j)^2) : EReal) ≤
        (2 : EReal) * (δ : EReal) / gap ∧
      ∃ P : Matrix (Fin d) (Fin d) ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
        (Real.sqrt (∑ i, ∑ j, ((X * P - Y) i j)^2) : EReal) ≤
          ((2 * Real.sqrt 2 : ℝ) : EReal) * (δ : EReal) / gap) := by
  intro I m R extLam gap d δ
  have hc : I.card = d := by
    calc
      I.card = Fintype.card ↥I := (Fintype.card_coe I).symm
      _ = Fintype.card (Fin d) := (Fintype.card_congr e).symm
      _ = d := Fintype.card_fin d
  have hm : m = δ := by
    unfold m δ
    rw [hc, matOp, matFrob]
  have hg := gapBridge r s hrs a b ha δ
  have hiff : gap > 0 ↔ (Iᶜ.Nonempty → 0 < dkGap b r s) := hg.1
  rw [← hiff]
  apply forall_congr'
  intro hgap
  have hr : (2 : EReal) * (δ : EReal) / gap = (R : EReal) ∧
      ((2 * Real.sqrt 2 : ℝ) : EReal) * (δ : EReal) / gap =
        ((Real.sqrt 2 * R : ℝ) : EReal) := by
    unfold R
    rw [hm]
    exact hg.2 hgap
  rw [hr.1, hr.2, indexedProj e X Y U V hu hv hX hY, EReal.coe_le_coe_iff,
    Fintype.card_fin, hc, ← indexedWitness e X Y U V hu hv (Real.sqrt 2 * R)]

theorem solution : Audit.A10803.claim_1 ↔ Audit.A10803s1.claim_1 := by
  constructor
  · intro h p M N a b r s hrs
    obtain _ | r := r
    · omega
    obtain _ | s := s
    · omega
    rintro ⟨hM,hN⟩ ha hb hA hB X Y hX hY heX heY
    have hMa := (spectralBridge M hM a).mp ⟨ha,hA⟩
    have hNb := (spectralBridge N hN b).mp ⟨hb,hB⟩
    let r' : Fin p := ⟨r, by omega⟩
    let s' : Fin p := ⟨s, by omega⟩
    have hrs' : r' ≤ s' := by change r ≤ s; omega
    obtain ⟨e, he⟩ := windowEquiv r' s' hrs'
    let U : ↥(Icc r' s') → DVec p := fun i => WithLp.toLp 2 (fun k => X k (e.symm i))
    let V : ↥(Icc r' s') → DVec p := fun i => WithLp.toLp 2 (fun k => Y k (e.symm i))
    have hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i) := by simp [U]
    have hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i) := by simp [V]
    apply (boundBridge M N r' s' hrs' a _ hMa e X Y U V hu hv hX hY).mp
    intro hg
    apply h p M N hM hN r' s' hrs' hg U V
      ((indexedOrth e X U hu).mp hX) ((indexedOrth e Y V hv).mp hY)
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [← hu, ← hMa, he]
      exact (colEig _ _ _).mp (heX j)
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [← hv, ← hNb, he]
      exact (colEig _ _ _).mp (heY j)
  · intro h p M N hM hN r s hrs A B a b I hg U V hU hV heU heV
    let a' : ℕ → ℝ := fun i => if hi : i < p then a ⟨i,hi⟩ else 0
    let b' : ℕ → ℝ := fun i => if hi : i < p then b ⟨i,hi⟩ else 0
    have ha : ∀ i : Fin p, a' i.val = a i := by intro i; simp [a']
    have hb : ∀ i : Fin p, b' i.val = b i := by intro i; simp [b']
    obtain ⟨ha',hM'⟩ := (spectralBridge M hM a').mpr ha
    obtain ⟨hb',hN'⟩ := (spectralBridge N hN b').mpr hb
    obtain ⟨e, he⟩ := windowEquiv r s hrs
    let X : Matrix (Fin p) (Fin (s.val + 1 - (r.val + 1) + 1)) ℝ :=
      Matrix.of fun k j => U (e j) k
    let Y : Matrix (Fin p) (Fin (s.val + 1 - (r.val + 1) + 1)) ℝ :=
      Matrix.of fun k j => V (e j) k
    have hu : ∀ i, WithLp.toLp 2 (fun k => X k i) = U (e i) := fun _ => rfl
    have hv : ∀ i, WithLp.toLp 2 (fun k => Y k i) = V (e i) := fun _ => rfl
    have hX := (indexedOrth e X U hu).mpr hU
    have hY := (indexedOrth e Y V hv).mpr hV
    refine (boundBridge M N r s hrs a' a ha e X Y U V hu hv hX hY).mpr ?_ hg
    apply h p M N a' b' (r.val + 1) (s.val + 1) (by omega) ⟨hM,hN⟩
      ha' hb' hM' hN' X Y hX hY
    · intro i
      rw [← he, ha, colEig, hu]
      exact heU (e i)
    · intro i
      rw [← he, hb, colEig, hv]
      exact heV (e i)

end Sub.S11165
