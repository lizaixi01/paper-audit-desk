import Mathlib
import Audit.A5851

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7856

open Audit.A5851 Matrix Module Finset
open scoped Classical Matrix

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {m n r : ℕ} {X Y Z : Mat m n} {u : Fin r → Vec m} {v : Fin r → Vec n}

-- Work with the right singular basis furnished by the spectral theorem
-- for X*X. This includes null directions and rectangular matrices.
theorem dimE (n : ℕ) : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

noncomputable def frame (X : Mat m n) :=
  (mcLin X).isSymmetric_adjoint_comp_self.eigenvectorBasis (dimE n)
noncomputable def evec (X : Mat m n) (i : Fin n) : Vec n := (frame X i).ofLp
noncomputable def valS (X : Mat m n) (i : Fin n) := (mcLin X).singularValues i.val

theorem vals (X : Mat m n) : mcNuclear X = ∑ i : Fin n, valS X i := by
  have sub : (mcLin X).singularValues.support ⊆ range n := by
    intro i hi
    rw [mem_range]
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi)
      ((mcLin X).singularValues_of_finrank_le ((dimE n).trans_le hn))
  unfold mcNuclear
  rw [Finsupp.sum_of_support_subset _ sub (fun _ z => z) (fun _ _ => rfl)]
  exact (Fin.sum_univ_eq_sum_range (mcLin X).singularValues n).symm

theorem values_nn (X : Mat m n) (i : Fin n) : 0 ≤ valS X i :=
  (mcLin X).singularValues_nonneg _

theorem singularEq (X : Mat m n) (i : Fin n) :
    (Xᵀ*X) *ᵥ evec X i = (valS X i)^2 • evec X i := by
  have h := (mcLin X).isSymmetric_adjoint_comp_self.apply_eigenvectorBasis (dimE n) i
  rw [←(mcLin X).sq_singularValues_fin (dimE n) i] at h
  have adj : LinearMap.adjoint (mcLin X) = mcLin Xᵀ := by
    change X.toEuclideanLin.adjoint = Xᵀ.toEuclideanLin
    rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp
  rw [LinearMap.comp_apply] at h
  rw (occs := .pos [1]) [adj] at h
  rw [← Matrix.mulVec_mulVec]
  have eq := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp) h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at eq
  exact eq

theorem unitE (X : Mat m n) (i : Fin n) : evec X i ⬝ᵥ evec X i = 1 := by
  have e := EuclideanSpace.inner_eq_star_dotProduct (frame X i) (frame X i)
  simpa only [evec,star_trivial,real_inner_self_eq_norm_sq,(frame X).orthonormal.1,one_pow]
    using e.symm

theorem resolve (X : Mat m n) (x y : Vec n) :
    x ⬝ᵥ y = ∑ i, (x ⬝ᵥ evec X i) * (y ⬝ᵥ evec X i) := by
  have h := (frame X).sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  refine h.symm.trans (sum_congr rfl (fun i _ => ?_))
  rw [dotProduct_comm (frame X i).ofLp y,mul_comm]
  rfl

theorem frobInBasis (X Y Z : Mat m n) :
    mcFrobInner X Y = ∑ i, (X *ᵥ evec Z i) ⬝ᵥ (Y *ᵥ evec Z i) := by
  calc
    _ = ∑ j, ∑ i, (X j ⬝ᵥ evec Z i) * (Y j ⬝ᵥ evec Z i) :=
      sum_congr rfl (fun j _ => resolve Z _ _)
    _ = _ := by rw [sum_comm];rfl

theorem qnn (x : Vec n) : 0 ≤ x ⬝ᵥ x := sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem qcs (x y : Vec n) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ x y

theorem transfer (X : Mat m n) (x : Vec n) (y : Vec m) :
    (X *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Xᵀ *ᵥ y) := by
  rw [dotProduct_transpose_mulVec,dotProduct_comm]

theorem singularNorm (X : Mat m n) (i : Fin n) :
    (X *ᵥ evec X i) ⬝ᵥ (X *ᵥ evec X i) = valS X i ^ 2 := by
  rw [transfer,mulVec_mulVec,singularEq,dotProduct_smul,unitE,smul_eq_mul,mul_one]

def opAtMost (X : Mat m n) (a : ℝ) :=
  ∀ x : Vec n, (X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ a^2 * (x ⬝ᵥ x)

theorem spectralBound (X : Mat m n) : opAtMost X (mcSpectral X) := by
  intro x
  rw [transfer,mulVec_mulVec,resolve X x,resolve X x x,mul_sum]
  apply sum_le_sum
  intro i _
  have e : ((Xᵀ*X) *ᵥ x) ⬝ᵥ evec X i = valS X i ^ 2 * (x ⬝ᵥ evec X i) := by
    rw [transfer,transpose_mul,transpose_transpose,singularEq,dotProduct_smul,smul_eq_mul]
  rw [e,mul_left_comm]
  have le : valS X i ≤ mcSpectral X := (mcLin X).singularValues_antitone (Nat.zero_le _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (values_nn X _) le 2) (mul_self_nonneg _)

theorem opAdd {a b : ℝ} (hx : opAtMost X a) (hy : opAtMost Y b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : opAtMost (X+Y) (a+b) := by
  intro x
  have cross : (X *ᵥ x) ⬝ᵥ (Y *ᵥ x) ≤ a*b*(x ⬝ᵥ x) := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg ha hb) (qnn _))
    refine (qcs _ _).trans ?_
    exact (mul_le_mul (hx x) (hy x) (qnn _) (mul_nonneg (sq_nonneg _) (qnn _))).trans_eq (by ring)
  rw [add_mulVec,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (Y *ᵥ x) (X *ᵥ x)]
  linarith [hx x,hy x]

theorem opTranspose (h : opAtMost X 1) : opAtMost Xᵀ 1 := by
  intro y
  let z := Xᵀ *ᵥ y
  have e : y ⬝ᵥ (X *ᵥ z) = z ⬝ᵥ z := by rw [dotProduct_mulVec,←mulVec_transpose]
  have t := qcs y (X *ᵥ z)
  rw [e] at t
  have b := h z
  rw [one_pow,one_mul] at b
  have le := mul_le_mul_of_nonneg_left b (qnn y)
  rw [one_pow,one_mul]
  change z ⬝ᵥ z ≤ _
  nlinarith [qnn z,qnn y]

theorem nuclearBound (h : opAtMost Y 1) (X : Mat m n) :
    mcFrobInner Y X ≤ mcNuclear X := by
  rw [vals,frobInBasis Y X X]
  apply sum_le_sum
  intro i _
  have le := h (evec X i)
  rw [unitE,one_pow,one_mul] at le
  have sq := qcs (Y *ᵥ evec X i) (X *ᵥ evec X i)
  rw [singularNorm] at sq
  exact le_of_sq_le_sq (sq.trans (mul_le_of_le_one_left (sq_nonneg _) le)) (values_nn X i)

theorem rootAction {R : Mat n n} (pos : R.PosSemidef) (eq : R * R = Xᵀ*X) (i : Fin n) :
    R *ᵥ evec X i = valS X i • evec X i := by
  let x := evec X i
  let s := valS X i
  let z := R *ᵥ x - s • x
  have sqr : R *ᵥ (R *ᵥ x) = s^2 • x := by rw [mulVec_mulVec,eq];exact singularEq X i
  have sym : Rᵀ = R := by simpa using pos.isHermitian.eq
  have zzero {v : Vec n} (h : v ⬝ᵥ v = 0) : v = 0 := by
    by_contra ne
    have h' := (PosDef.one : (1 : Mat n n).PosDef).dotProduct_mulVec_pos ne
    simpa [h] using h'
  rcases (show 0 ≤ s from values_nn X i).eq_or_lt with zero|gt
  · change R *ᵥ x = s • x
    rw [←zero,zero_smul]
    apply zzero
    rw [transfer,sym,sqr,←zero]
    simp
  · have ev : R *ᵥ z = (-s) • z := by
      unfold z
      rw [mulVec_sub,mulVec_smul,sqr,sq,←smul_smul]
      module
    have h := pos.dotProduct_mulVec_nonneg z
    rw [star_trivial,ev,dotProduct_smul,smul_eq_mul,neg_mul,neg_nonneg] at h
    exact sub_eq_zero.mp (zzero (v:=z)
      (le_antisymm (nonpos_of_mul_nonpos_right h gt) (qnn _)))

theorem nuclearEq {R : Mat n n} (pos : R.PosSemidef) (sq : R * R = Xᵀ*X)
    (dual : Yᵀ * X = R) : mcFrobInner Y X = mcNuclear X := by
  rw [vals,frobInBasis Y X X]
  apply sum_congr rfl
  intro i _
  rw [transfer,mulVec_mulVec,dual,rootAction pos sq,dotProduct_smul,smul_eq_mul,unitE,mul_one]

theorem ipSym (X Y : Mat m n) : mcFrobInner X Y = mcFrobInner Y X := by
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => mul_comm _ _))

theorem ipTr (X Y : Mat m n) : mcFrobInner X Y = trace (Xᵀ * Y) := by
  rw [mcFrobInner,sum_comm]
  rfl

theorem ipAdd (X Y Z : Mat m n) :
    mcFrobInner X (Y+Z) = mcFrobInner X Y + mcFrobInner X Z := by
  rw [ipTr,ipTr,ipTr,Matrix.mul_add,trace_add]
theorem ipSub (X Y Z : Mat m n) :
    mcFrobInner X (Y-Z) = mcFrobInner X Y - mcFrobInner X Z := by
  rw [ipTr,ipTr,ipTr,Matrix.mul_sub,trace_sub]
theorem ipAddL (X Y Z : Mat m n) :
    mcFrobInner (X+Y) Z = mcFrobInner X Z + mcFrobInner Y Z := by
  rw [ipSym,ipAdd,ipSym Z X,ipSym Z Y]
theorem ipSubL (X Y Z : Mat m n) :
    mcFrobInner (X-Y) Z = mcFrobInner X Z - mcFrobInner Y Z := by
  rw [ipSym,ipSub,ipSym Z X,ipSym Z Y]
theorem ipSmul (a : ℝ) (X Y : Mat m n) :
    mcFrobInner (a • X) Y = a * mcFrobInner X Y := by
  rw [ipTr,ipTr,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
theorem fnn (X : Mat m n) : 0 ≤ mcFrobSq X :=
  sum_nonneg (s := univ) (fun i _ => qnn (X i))

theorem fzero {X : Mat m n} (h : mcFrobSq X = 0) : X = 0 := by
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun k _ => qnn (X k))).mp h i (mem_univ _)
  exact mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (s:=univ) (fun k _ => mul_self_nonneg (X i k))).mp hi j (mem_univ _))

theorem fcs (X Y : Mat m n) : mcFrobInner X Y ^ 2 ≤ mcFrobSq X * mcFrobSq Y := by
  simpa only [Fintype.sum_prod_type,sq,mcFrobSq,mcFrobInner] using
    sum_mul_sq_le_sq_mul_sq univ (fun p : Fin m × Fin n => X p.1 p.2)
      (fun p : Fin m × Fin n => Y p.1 p.2)

theorem contractedSq (h : opAtMost X 1) : mcFrobSq X ≤ (min m n : ℕ) := by
  have small {a b} (Z : Mat a b) (hz : opAtMost Z 1) : mcFrobSq Z ≤ b := by
    rw [mcFrobSq,frobInBasis Z Z Z]
    calc
      _ ≤ ∑ _i : Fin b, (1:ℝ) := sum_le_sum (fun i _ => by simpa [unitE] using hz (evec Z i))
      _ = _ := by simp
  have le := small Xᵀ (opTranspose h)
  have eq : mcFrobSq Xᵀ = mcFrobSq X := by
    rw [mcFrobSq,mcFrobSq,ipTr,ipTr,transpose_transpose,trace_mul_comm]
  rw [eq] at le
  rw [Nat.cast_min]
  exact le_min le (small _ h)

theorem normalizedBound (a : ℝ) (X : Mat m n) :
    opAtMost ((a / Real.sqrt (mcFrobSq X)) • X) a := by
  intro x
  have le : (X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ mcFrobSq X * (x ⬝ᵥ x) := by
    rw [mcFrobSq,mcFrobInner,sum_mul]
    apply sum_le_sum
    intro i _
    rw [←sq]
    exact qcs (X i) x
  rw [smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  rcases (fnn X).eq_or_lt with eq|gt
  · rw [←eq,Real.sqrt_zero,div_zero,zero_pow (by decide),zero_mul]
    exact mul_nonneg (sq_nonneg _) (qnn x)
  · apply le_trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))
    rw [div_pow,Real.sq_sqrt gt.le,←mul_assoc,div_mul_cancel₀ _ gt.ne']

theorem normalizedGain (a : ℝ) (X : Mat m n) :
    (a / Real.sqrt (mcFrobSq X)) * mcFrobSq X = a * Real.sqrt (mcFrobSq X) := by
  rcases (fnn X).eq_or_lt with eq|gt
  · simp [←eq]
  · have p := Real.sqrt_pos.mpr gt
    rw [div_mul_eq_mul_div,div_eq_iff p.ne',mul_assoc,←sq,Real.sq_sqrt gt.le]

noncomputable def cols (u : Fin r → Vec m) : Mat m r := Matrix.of (fun i k => u k i)
noncomputable def perp (u : Fin r → Vec m) : Mat m m := 1 - cols u * (cols u)ᵀ
def orth (u : Fin r → Vec m) := (cols u)ᵀ * cols u = 1

theorem orthCols (h : ∀ k l, (∑ i, u k i * u l i) = if k=l then 1 else 0) : orth u := by
  ext i j
  rw [Matrix.one_apply]
  exact h i j

theorem signMatrix (u : Fin r → Vec m) (v : Fin r → Vec n) :
    mcSignMatrix u v = cols u * (cols v)ᵀ := rfl

theorem perpFormula (u : Fin r → Vec m) (v : Fin r → Vec n) (X : Mat m n) :
    mcProjTperp u v X = perp u * X * perp v := by
  have e : mcProjT u v X = cols u * ((cols u)ᵀ*X) + (X*cols v)*(cols v)ᵀ -
      cols u * (((cols u)ᵀ*(X*cols v)) * (cols v)ᵀ) := by
    ext i j
    simp only [mcProjT,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,transpose_apply,
      cols,Matrix.of_apply]
    congr 2
    · apply sum_congr rfl
      intro k _
      exact mul_comm _ _
    · funext k
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      simp_rw [mul_sum,mul_assoc]
      ring
  change X - mcProjT u v X = _
  rw [e]
  simp only [perp,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  abel

theorem perpT (u : Fin r → Vec m) : (perp u)ᵀ = perp u := by
  simp [perp,transpose_mul]

theorem perpKill (h : orth u) : perp u * cols u = 0 := by
  rw [perp,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]

theorem perpKillT (h : orth u) : (cols u)ᵀ * perp u = 0 := by
  simpa [transpose_mul,perpT] using congrArg Matrix.transpose (perpKill h)

theorem perpSq (h : orth u) : perp u * perp u = perp u := by
  conv_lhs => arg 2;rw [perp]
  rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,perpKill h,Matrix.zero_mul,sub_zero]

def off (u : Fin r → Vec m) (v : Fin r → Vec n) (X : Mat m n) :=
  (cols u)ᵀ * X = 0 ∧ X * cols v = 0

theorem offPart (hu : orth u) (hv : orth v) (X : Mat m n) : off u v (mcProjTperp u v X) := by
  rw [perpFormula]
  constructor
  · rw [←Matrix.mul_assoc,←Matrix.mul_assoc,perpKillT hu,Matrix.zero_mul,Matrix.zero_mul]
  · rw [Matrix.mul_assoc,perpKill hv,Matrix.mul_zero]

theorem offFixed (h : off u v X) : mcProjTperp u v X = X := by
  have left : perp u * X = X := by
    rw [perp,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.1,Matrix.mul_zero,sub_zero]
  rw [perpFormula,left,perp,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,h.2,
    Matrix.zero_mul,sub_zero]

theorem perpAdj (u : Fin r → Vec m) (v : Fin r → Vec n) (X Y : Mat m n) :
    mcFrobInner (mcProjTperp u v X) Y = mcFrobInner X (mcProjTperp u v Y) := by
  rw [ipTr,ipTr,perpFormula,perpFormula,transpose_mul,transpose_mul,perpT,perpT,
    Matrix.mul_assoc,trace_mul_comm (perp v)]
  simp only [Matrix.mul_assoc]

theorem tangentFixed (hu : orth u) (hv : orth v) (X : Mat m n) :
    mcInT u v (mcProjT u v X) := by
  have h := offFixed (offPart hu hv X)
  have e : mcProjT u v X = X - mcProjTperp u v X := by
    change _ = X - (X - mcProjT u v X)
    rw [sub_sub_cancel]
  have z : mcProjTperp u v (mcProjT u v X) = 0 := by
    rw [e,perpFormula,Matrix.mul_sub,Matrix.sub_mul,←perpFormula,←perpFormula,h,sub_self]
  exact (sub_eq_zero.mp z).symm

theorem svdMat {σ : Fin r → ℝ}
    (h : ∀ i j, X i j = ∑ k, σ k * u k i * v k j) :
    X = cols u * diagonal σ * (cols v)ᵀ := by
  ext i j
  rw [h,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  simp [Matrix.mul_diagonal,cols,mul_comm]

theorem signGram (hu : orth u) (v : Fin r → Vec n) :
    (mcSignMatrix u v)ᵀ * mcSignMatrix u v = cols v * (cols v)ᵀ := by
  rw [signMatrix,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc (cols u)ᵀ,hu,Matrix.one_mul]

theorem satIdentity (svd : mcSVDof X u v) (ha : off u v Y) :
    mcFrobInner (mcSignMatrix u v + Y) X = mcNuclear X := by
  obtain ⟨σ,hσ,hx,hu,hv⟩ := svd
  have uo := orthCols hu
  have vo := orthCols hv
  let D := diagonal σ
  let R := cols v * D * (cols v)ᵀ
  have eq : X = cols u * D * (cols v)ᵀ := svdMat hx
  have psd : R.PosSemidef := by
    have pos : D.PosSemidef := PosSemidef.diagonal hσ
    simpa [R] using pos.mul_mul_conjTranspose_same (cols v)
  apply nuclearEq psd
  · have e : Dᵀ = D := by unfold D; simp
    rw [eq,transpose_mul,transpose_transpose,transpose_mul,e]
    unfold R
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (cols u)ᵀ (cols u),←Matrix.mul_assoc (cols v)ᵀ (cols v),uo,vo]
  · have e : Yᵀ * cols u = 0 := by
      simpa [transpose_mul] using congrArg Matrix.transpose ha.1
    rw [signMatrix,transpose_add,transpose_mul,transpose_transpose,eq]
    simp only [Matrix.add_mul,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (cols u)ᵀ (cols u),←Matrix.mul_assoc Yᵀ (cols u),uo,e,
      Matrix.one_mul,Matrix.zero_mul,add_zero]
    exact (Matrix.mul_assoc _ _ _).symm

theorem satContract (hu : orth u) (hv : orth v) (ha : off u v Y) (hy : opAtMost Y 1) :
    opAtMost (mcSignMatrix u v+Y) 1 := by
  let E := mcSignMatrix u v
  let Q := perp v
  have cross : Eᵀ * Y = 0 := by
    unfold E
    rw [signMatrix,transpose_mul,transpose_transpose,Matrix.mul_assoc,ha.1,Matrix.mul_zero]
  have gram : (E+Y)ᵀ*(E+Y) = cols v * (cols v)ᵀ + Yᵀ*Y := by
    have et : Yᵀ * E = 0 := by
      simpa [transpose_mul] using congrArg Matrix.transpose cross
    rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,cross,et,add_zero,zero_add,
      signGram hu]
  have fixed : Y*Q = Y := by
    unfold Q
    rw [perp,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,ha.2,Matrix.zero_mul,sub_zero]
  intro x
  have q : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x - x ⬝ᵥ ((cols v*(cols v)ᵀ) *ᵥ x) := by
    unfold Q
    rw [transfer,mulVec_mulVec,perpT,perpSq hv,perp,sub_mulVec,one_mulVec,dotProduct_sub]
  have le := hy (Q *ᵥ x)
  rw [mulVec_mulVec,fixed,q,one_pow,one_mul] at le
  change ((E+Y) *ᵥ x) ⬝ᵥ ((E+Y) *ᵥ x) ≤ _
  rw [transfer,mulVec_mulVec,gram,add_mulVec,dotProduct_add,←mulVec_mulVec x Yᵀ Y,←transfer,one_pow,one_mul]
  linarith

variable {Ω : Finset (Fin m × Fin n)} {M H Λ : Mat m n}

theorem sampleAdj (Ω : Finset (Fin m × Fin n)) (X Y : Mat m n) :
    mcFrobInner (mcSample Ω X) Y = mcFrobInner X (mcSample Ω Y) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [mcSample,ite_mul,mul_ite]

theorem sampleSub (Ω : Finset (Fin m × Fin n)) (X Y : Mat m n) :
    mcSample Ω (X-Y) = mcSample Ω X - mcSample Ω Y := by
  ext i j
  by_cases h : (i,j) ∈ Ω <;> simp [mcSample,h]
theorem sampleTwice (Ω : Finset (Fin m × Fin n)) (X : Mat m n) :
    mcSample Ω (mcSample Ω X) = mcSample Ω X := by
  ext i j
  by_cases h : (i,j) ∈ Ω <;> simp [mcSample,h]

theorem perpSelf (hu : orth u) (hv : orth v) (H : Mat m n) :
    mcFrobInner (mcProjTperp u v H) H = mcFrobSq (mcProjTperp u v H) := by
  have e := perpAdj u v (mcProjTperp u v H) H
  rwa [offFixed (offPart hu hv _)] at e

-- Use the Frobenius-normalized normal perturbation as a dual test matrix.
-- Its correlation gain suffices even for the noisy estimate.
theorem certificate (svd : mcSVDof M u v) (cert : mcDualCert Ω u v Λ)
    (zero : mcSample Ω H = 0) :
    ∃ W : Mat m n, opAtMost W 1 ∧ mcFrobInner W M = mcNuclear M ∧
      mcFrobInner W H =
        (1 - mcSpectral (mcProjTperp u v Λ)) * Real.sqrt (mcFrobSq (mcProjTperp u v H)) := by
  obtain ⟨σ,ps,repr,hu,hv⟩ := svd
  have a := orthCols hu
  have b := orthCols hv
  let N := mcProjTperp u v H
  let L := mcProjTperp u v Λ
  let ρ := mcSpectral L
  let t := (1-ρ) / Real.sqrt (mcFrobSq N)
  let Z := L + t • N
  have offL : off u v L := offPart a b _
  have offN : off u v N := offPart a b _
  have offZ : off u v Z := by
    unfold Z
    constructor
    · rw [Matrix.mul_add,Matrix.mul_smul,offL.1,offN.1,smul_zero,add_zero]
    · rw [Matrix.add_mul,Matrix.smul_mul,offL.2,offN.2,smul_zero,add_zero]
  have contract : opAtMost Z 1 := by
    have le : ρ ≤ 1 := cert.2.2
    have nn : 0 ≤ ρ := (mcLin L).singularValues_nonneg _
    have h := opAdd (spectralBound L) (normalizedBound (1-ρ) N) nn (sub_nonneg.mpr le)
    rwa [show mcSpectral L + (1-ρ) = 1 by change ρ+(1-ρ)=1;ring] at h
  refine ⟨_,satContract a b offZ contract,satIdentity ⟨σ,ps,repr,hu,hv⟩ offZ,?_⟩
  have eq : mcSignMatrix u v + L = Λ := by
    change _ + (Λ - mcProjT u v Λ) = _
    rw [cert.2.1,add_sub_cancel]
  have ann : mcFrobInner Λ H = 0 := by
    rw [←cert.1,sampleAdj,zero]
    simp [mcFrobInner]
  unfold Z
  rw [←add_assoc,eq,ipAddL,ann,zero_add,ipSmul,perpSelf a b]
  exact normalizedGain _ _

theorem grow (svd : mcSVDof M u v) (cert : mcDualCert Ω u v Λ)
    (zero : mcSample Ω H = 0) :
    mcNuclear M + (1 - mcSpectral (mcProjTperp u v Λ)) *
      Real.sqrt (mcFrobSq (mcProjTperp u v H)) ≤ mcNuclear (M+H) := by
  obtain ⟨W,op,eq,gain⟩ := certificate svd cert zero
  have h := nuclearBound op (M+H)
  rwa [ipAdd,eq,gain] at h

theorem prove_claim_3 : Audit.A5851.claim_3 := by
  intro m n r Ω M H Λ u v svd cert zero
  have nn : 0 ≤ mcNuclear (mcProjTperp u v H) := by
    rw [vals]
    exact sum_nonneg (fun i _ => values_nn _ _)
  have le := sub_nonneg.mpr cert.2.2
  exact le_trans (sub_le_self _ (mul_nonneg le nn))
    (le_trans (le_add_of_nonneg_right (mul_nonneg le (Real.sqrt_nonneg _))) (grow svd cert zero))

theorem prove_claim_4 : Audit.A5851.claim_4 := by
  intro m n r Ω M u v Λ svd cert strict inject
  have comp (X : Mat m n) (eq : mcSample Ω X = mcSample Ω M) :
      mcNuclear M + (1-mcSpectral (mcProjTperp u v Λ)) *
        Real.sqrt (mcFrobSq (mcProjTperp u v (X-M))) ≤ mcNuclear X := by
    have h := grow svd cert (H := X-M) (by rw [sampleSub,eq,sub_self])
    rwa [add_sub_cancel] at h
  constructor
  · exact fun X eq => (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr strict.le) (Real.sqrt_nonneg _))).trans (comp X eq)
  · intro X eq cost
    have h := comp X eq
    rw [cost] at h
    have z : mcProjTperp u v (X-M) = 0 := by
      apply fzero
      by_contra ne
      have pos := mul_pos (sub_pos.mpr strict)
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (fnn _) (Ne.symm ne)))
      exact (lt_add_of_pos_right _ pos).not_ge h
    apply sub_eq_zero.mp
    exact inject _ (sub_eq_zero.mp z).symm (by rw [sampleSub,eq,sub_self])

theorem pythag (h : mcFrobInner X Y = mcFrobSq X) :
    mcFrobSq Y = mcFrobSq X + mcFrobSq (Y-X) := by
  unfold mcFrobSq at *
  rw [ipSub,ipSubL,ipSubL,ipSym Y X,h]
  ring

theorem sampledPythag (Ω : Finset (Fin m × Fin n)) (X : Mat m n) :
    mcFrobSq X = mcFrobSq (mcSample Ω X) + mcFrobSq (X-mcSample Ω X) := by
  apply pythag
  rw [sampleAdj,mcFrobSq,sampleAdj Ω X (mcSample Ω X),sampleTwice]

theorem fsub (X Y : Mat m n) :
    mcFrobSq (X-Y) ≤ 2 * (mcFrobSq X + mcFrobSq Y) := by
  have pos := fnn (X+Y)
  unfold mcFrobSq at *
  rw [ipAdd,ipAddL,ipAddL] at pos
  rw [ipSub,ipSubL,ipSubL]
  linarith

theorem normalBudget (svd : mcSVDof M u v) (cert : mcDualCert Ω u v Λ)
    (small : mcSpectral (mcProjTperp u v Λ) ≤ 1/2) (O N : Mat m n)
    (zero : mcSample Ω N = 0) (cone : mcNuclear (M+N+O) ≤ mcNuclear M) :
    mcFrobSq (mcProjTperp u v N) ≤ 4 * (min m n : ℕ) * mcFrobSq O := by
  obtain ⟨W,op,eq,gain⟩ := certificate svd cert zero
  have le := (nuclearBound op (M+N+O)).trans cone
  rw [ipAdd,ipAdd,eq,gain] at le
  let q := mcFrobSq (mcProjTperp u v N)
  have hh := Real.sqrt_nonneg q
  have h : Real.sqrt q ≤ 2 * (-mcFrobInner W O) := by
    linarith [mul_le_mul_of_nonneg_right small hh]
  have sqr := pow_le_pow_left₀ hh h 2
  rw [Real.sq_sqrt (fnn _)] at sqr
  have cs := (fcs W O).trans (mul_le_mul_of_nonneg_right (contractedSq op) (fnn O))
  linarith

theorem tangentialBudget (hu : orth u) (hv : orth v) {p : ℝ}
    (iso : ∀ X : Mat m n, mcInT u v X → (p / 2) * mcFrobSq X ≤ mcFrobSq (mcSample Ω X))
    (zero : mcSample Ω H = 0) :
    p * mcFrobSq H ≤ (2+p) * mcFrobSq (mcProjTperp u v H) := by
  let T := mcProjT u v H
  let N := mcProjTperp u v H
  have py : mcFrobSq H = mcFrobSq N + mcFrobSq T := by
    have eq := pythag (perpSelf hu hv H)
    change _ = mcFrobSq N + mcFrobSq (H-(H-T)) at eq
    rwa [sub_sub_cancel] at eq
  have neg : mcSample Ω N = -mcSample Ω T := by
    change mcSample Ω (H-T) = _
    rw [sampleSub,zero,zero_sub]
  have same : mcFrobSq (mcSample Ω N) = mcFrobSq (mcSample Ω T) := by
    rw [neg]
    simp [mcFrobSq,mcFrobInner]
  have le : mcFrobSq (mcSample Ω T) ≤ mcFrobSq N := by
    rw [←same]
    exact (le_add_of_nonneg_right (fnn _)).trans_eq (sampledPythag Ω N).symm
  have small := (iso T (tangentFixed hu hv H)).trans le
  change p * mcFrobSq H ≤ (2+p) * mcFrobSq N
  rw [py]
  linarith

theorem prove_claim_6 : Audit.A5851.claim_6 := by
  intro m n r count Ω M W Y Λ u v δ p size pos _ svd cert small iso trueFit obsFit optimal
  let O := mcSample Ω (W-M)
  let N := W-M-O
  have tube : mcFrobSq O ≤ 4*δ^2 := by
    have eq : O = mcSample Ω (W-Y) - mcSample Ω (M-Y) := by
      rw [←sampleSub,sub_sub_sub_cancel_right]
    rw [eq]
    exact (fsub _ _).trans (by linarith)
  have zero : mcSample Ω N = 0 := by
    unfold N O
    rw [sampleSub,sampleTwice,sub_self]
  have cone : mcNuclear (M+N+O) ≤ mcNuclear M := by
    rw [show M+N+O=W by unfold N; abel]
    exact optimal _ trueFit
  have nz := normalBudget svd cert small O N zero cone
  obtain ⟨_,_,_,hu,hv⟩ := svd
  have tz := tangentialBudget (orthCols hu) (orthCols hv) iso.1 zero
  let d : ℝ := (min m n : ℕ)
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have le : mcFrobSq (mcProjTperp u v N) ≤ 16*d*δ^2 := by
    change _ ≤ 4*d*mcFrobSq O at nz
    exact nz.trans ((mul_le_mul_of_nonneg_left tube (by positivity : 0 ≤ 4*d)).trans_eq (by ring))
  let a := (2+p)*d/p
  have nn : 0 ≤ a := by unfold a; positivity
  have nb : mcFrobSq N ≤ 16*a*δ^2 := by
    have e : 16*a*δ^2 = (2+p)*(16*d*δ^2)/p := by unfold a;ring
    rw [e,le_div_iff₀ pos,mul_comm]
    exact tz.trans (mul_le_mul_of_nonneg_left le (by positivity))
  have hpy : mcFrobSq (M-W) = mcFrobSq O + mcFrobSq N := by
    rw [←neg_sub W M]
    simpa only [mcFrobSq,mcFrobInner,Matrix.neg_apply,neg_mul_neg] using sampledPythag Ω (W-M)
  rw [hpy]
  change _ ≤ (4*Real.sqrt a*δ + 2*δ)^2
  have cross : 0 ≤ (4*Real.sqrt a*δ)*(2*δ) := by positivity
  rw [add_sq,mul_pow,mul_pow (4:ℝ),Real.sq_sqrt nn]
  linarith

end Sub.S7856
