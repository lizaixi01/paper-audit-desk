import Mathlib
import Audit.A1682

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7830

open Audit.A1682

open Matrix Polynomial SimpleGraph
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℝ} {x y z w : I → ℝ}

noncomputable def revMat (A : Matrix I I ℝ) : Matrix I I (Polynomial ℝ) :=
  1 - (X : Polynomial ℝ) • A.map C

noncomputable def momentsNum (A : Matrix I I ℝ) (x y : I → ℝ) : Polynomial ℝ :=
  (C ∘ x) ⬝ᵥ (revMat A).adjugate *ᵥ (C ∘ y)

theorem numer_step (A : Matrix I I ℝ) (x y : I → ℝ) :
    momentsNum A x y = A.charpolyRev * C (x ⬝ᵥ y) + X * momentsNum A x (A *ᵥ y) := by
  have v : C ∘ (A *ᵥ y) = A.map C *ᵥ (C ∘ y) := funext (fun i => C.map_mulVec A y i)
  have shift : (revMat A).adjugate =
      A.charpolyRev • 1 + (X : Polynomial ℝ) • ((revMat A).adjugate * A.map C) := by
    have e := Matrix.adjugate_mul (revMat A)
    change _ * (1 - (X : Polynomial ℝ) • A.map C) = A.charpolyRev • 1 at e
    rw [mul_sub,Matrix.mul_one,Matrix.mul_smul] at e
    exact sub_eq_iff_eq_add.mp e
  unfold momentsNum
  conv_lhs => rw [shift,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    ← mulVec_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]
  rw [v,C.map_dotProduct]
  rfl

theorem numer_eval (A : Matrix I I ℝ) (x y : I → ℝ) :
    Polynomial.eval 0 (momentsNum A x y) = x ⬝ᵥ y := by
  rw [numer_step]
  simp

def EqualSeries (A : Matrix I I ℝ) (x y : I → ℝ) (B : Matrix I I ℝ) (z w : I → ℝ) :
    Prop := momentsNum A x y * B.charpolyRev = momentsNum B z w * A.charpolyRev

theorem equal_dot (h : EqualSeries A x y B z w) : x ⬝ᵥ y = z ⬝ᵥ w := by
  have e := congrArg (Polynomial.eval 0) h
  simpa [numer_eval] using e

theorem shifted_series (h : EqualSeries A x y B z w) :
    EqualSeries A x (A *ᵥ y) B z (B *ᵥ w) := by
  have t := equal_dot h
  unfold EqualSeries at *
  rw [numer_step A,numer_step B,t] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  linear_combination h

theorem equal_powers (h : EqualSeries A x x B z z) (r : ℕ) :
    x ⬝ᵥ A^r *ᵥ x = z ⬝ᵥ B^r *ᵥ z := by
  apply equal_dot
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact shifted_series ih

theorem delta_num (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    momentsNum A (unitVec u) (unitVec u) = (revMat A).adjugate u u := by
  have e : C ∘ unitVec u = Pi.single u (1 : Polynomial ℝ) := by
    ext i
    by_cases h : i = u <;> simp [unitVec,h]
  rw [momentsNum,e,Matrix.mulVec_single_one,single_dotProduct]
  simp

theorem delete_minor {J : Type} [Fintype J] [DecidableEq J]
    (u : Fin (n+1)) (e : Fin n ≃ J)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (B : Matrix J J ℝ)
    (entries : A.submatrix u.succAbove u.succAbove = B.submatrix e e) :
    momentsNum A (unitVec u) (unitVec u) = B.charpolyRev := by
  rw [delta_num,Matrix.adjugate_fin_succ_eq_det_submatrix,← two_mul,
    pow_mul,neg_sq,one_pow,one_pow,one_mul]
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self e (revMat B))
  congr 1
  ext i j
  have a : A (u.succAbove i) (u.succAbove j) = B (e i) (e j) :=
    congrArg (fun M => M i j) entries
  simp [revMat,Matrix.one_apply,a,Fin.succAbove_right_injective.eq_iff]

theorem deleted_reverse (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    [DecidableRel (G.induce {w | w ≠ u}).Adj] :
    momentsNum (G.adjMatrix ℝ) (unitVec u) (unitVec u) =
      ((G.induce {w | w ≠ u}).adjMatrix ℝ).charpolyRev := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
    let e : Fin n ≃ ↥({w : Fin (n+1) | w ≠ u} : Set (Fin (n+1))) := finSuccAboveEquiv u
    apply delete_minor u e
    ext i j
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,adjMatrix_apply,adjMatrix_apply]
    by_cases a : G.Adj (u.succAbove i) (u.succAbove j) <;>
      simp [a] <;> exact a

theorem cross_vanish (ha : A.IsSymm) (e : EqualSeries A x x A y y) (i j : ℕ) :
    (A^i *ᵥ (x+y)) ⬝ᵥ (A^j *ᵥ (x-y)) = 0 := by
  have swap : y ⬝ᵥ (A^(i+j) *ᵥ x) = x ⬝ᵥ (A^(i+j) *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_pow,ha.eq,
      dotProduct_comm]
  calc
    _ = (x+y) ⬝ᵥ (A^(i+j) *ᵥ (x-y)) := by
      rw [pow_add,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec (x+y),
        ← Matrix.mulVec_transpose,Matrix.transpose_pow,ha.eq]
    _ = 0 := by
      rw [mulVec_sub,add_dotProduct,dotProduct_sub,dotProduct_sub,swap,equal_powers e]
      ring

theorem sum_decompose (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    aCyclicMod A x ⊔ aCyclicMod A y ≤ aCyclicMod A (x+y) ⊔ aCyclicMod A (x-y) := by
  let U := aCyclicMod A (x+y) ⊔ aCyclicMod A (x-y)
  have plus (k : ℕ) : A^k *ᵥ (x+y) ∈ U :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨k,rfl⟩)
  have minus (k : ℕ) : A^k *ᵥ (x-y) ∈ U :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨k,rfl⟩)
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have eq : A^k *ᵥ x = (1/2 : ℝ) • ((A^k *ᵥ (x+y)) + (A^k *ᵥ (x-y))) := by
      rw [mulVec_add,mulVec_sub]; module
    change A^k *ᵥ x ∈ U
    rw [eq]
    exact U.smul_mem _ (U.add_mem (plus k) (minus k))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  have eq : A^k *ᵥ y = (1/2 : ℝ) • ((A^k *ᵥ (x+y)) - (A^k *ᵥ (x-y))) := by
    rw [mulVec_add,mulVec_sub]; module
  change A^k *ᵥ y ∈ U
  rw [eq]
  exact U.smul_mem _ (U.sub_mem (plus k) (minus k))

-- Theorem 5.1. The two diagonal cofactors recover the same closed-walk
-- moments. Symmetry makes the mixed terms cancel.
theorem prove_claim_13 : Audit.A1682.claim_13 := by
  intro n _ G adj u v
  let : DecidableRel (G.induce {w | w ≠ u}).Adj := Classical.decRel _
  let : DecidableRel (G.induce {w | w ≠ v}).Adj := Classical.decRel _
  intro cospec
  let M := G.adjMatrix ℝ
  let a := unitVec u
  let b := unitVec v
  have e : EqualSeries M a a M b b := by
    unfold EqualSeries M a b
    rw [deleted_reverse,deleted_reverse,← Matrix.reverse_charpoly,cospec,Matrix.reverse_charpoly]
  have orth (x) (hx : x ∈ aCyclicMod M (a+b)) (y) (hy : y ∈ aCyclicMod M (a-b)) :
      x ⬝ᵥ y = 0 := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => x ⬝ᵥ y = 0)
      ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact cross_vanish G.isSymm_adjMatrix e i j
    · intro x y z _ _ _ s t; rw [add_dotProduct,s,t,zero_add]
    · intro x y z _ _ _ s t; rw [dotProduct_add,s,t,zero_add]
    · intro r x y _ _ t; rw [smul_dotProduct,t,smul_zero]
    intro r x y _ _ t; rw [dotProduct_smul,t,smul_zero]
  refine ⟨orth,fun full => isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr ?_,
    codisjoint_iff_le_sup.mpr ?_⟩⟩
  · exact fun x hx hy => dotProduct_self_eq_zero.mp (orth x hx x hy)
  exact full.ge.trans (sum_decompose M a b)

noncomputable def liftRat := algebraMap (Polynomial ℝ) (RatFunc ℝ)

omit [Fintype I] [DecidableEq I] in
theorem lift_constants (x : I → ℝ) :
    liftRat ∘ (C ∘ x) = algebraMap ℝ (RatFunc ℝ) ∘ x := by
  funext i
  simp [liftRat,RatFunc.algebraMap_eq_C]

theorem adj_fraction (D : Matrix I I (Polynomial ℝ)) (nz : D.det ≠ 0) (x : I → ℝ) :
    liftRat ((C ∘ x) ⬝ᵥ D.adjugate *ᵥ (C ∘ x)) =
      liftRat D.det * ((algebraMap ℝ (RatFunc ℝ) ∘ x) ⬝ᵥ
        (liftRat.mapMatrix D)⁻¹ *ᵥ (algebraMap ℝ (RatFunc ℝ) ∘ x)) := by
  let T := liftRat.mapMatrix D
  have p : IsUnit T.det := by
    unfold T
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero nz)
  have m : T.adjugate = T.det • T⁻¹ := by
    calc
      _ = T.adjugate * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T p,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have v : liftRat ∘ (D.adjugate *ᵥ (C ∘ x)) =
      (liftRat.mapMatrix D).adjugate *ᵥ (algebraMap ℝ (RatFunc ℝ) ∘ x) := by
    rw [← RingHom.map_adjugate,← lift_constants]
    exact funext (fun i => liftRat.map_mulVec _ _ i)
  rw [RingHom.map_dotProduct,v,lift_constants,RingHom.map_det]
  change _ ⬝ᵥ T.adjugate *ᵥ _ = _
  rw [m,Matrix.smul_mulVec,dotProduct_smul]
  rfl

theorem rev_lift (A : Matrix I I ℝ) : liftRat.mapMatrix (revMat A) =
    1 - (RatFunc.X : RatFunc ℝ) • A.map (algebraMap ℝ (RatFunc ℝ)) := by
  ext i j
  simp [liftRat,revMat,Matrix.one_apply,RatFunc.algebraMap_eq_C,apply_ite]
  exact mul_comm _ _

theorem rev_ne_zero (A : Matrix I I ℝ) : A.charpolyRev ≠ 0 := by
  intro e
  have t := congrArg (Polynomial.eval 0) e
  simp at t

theorem lift_numerator (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    liftRat (momentsNum A x x) = liftRat A.charpolyRev * transFunMul A x := by
  have e := adj_fraction (revMat A) (rev_ne_zero A) x
  rw [rev_lift] at e
  exact e

theorem equal_rational {A B : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ} :
    transFunMul A x = transFunMul B y ↔ EqualSeries A x x B y y := by
  constructor
  · intro t
    apply RatFunc.algebraMap_injective
    change liftRat (_ * _) = liftRat (_ * _)
    rw [map_mul,map_mul,lift_numerator,lift_numerator,t]
    ring
  intro h
  have e := congrArg liftRat h
  rw [map_mul,map_mul,lift_numerator,lift_numerator] at e
  apply mul_left_cancel₀ (show liftRat A.charpolyRev * liftRat B.charpolyRev ≠ 0 from
    mul_ne_zero (RatFunc.algebraMap_ne_zero (rev_ne_zero A))
      (RatFunc.algebraMap_ne_zero (rev_ne_zero B)))
  linear_combination e

theorem moment_entry (A : Matrix I I ℝ) (ha : A.IsSymm) (x : I → ℝ) (k : ℕ) (i j : I) :
    ((walkMat A x)ᵀ * A^k * walkMat A x) i j =
      x ⬝ᵥ A^((Fintype.equivFin I i).val+k+(Fintype.equivFin I j).val) *ᵥ x := by
  let f := fun j => (Fintype.equivFin I j).val
  rw [Matrix.mul_assoc]
  change (A^f i *ᵥ x) ⬝ᵥ (A^k *ᵥ A^f j *ᵥ x) = x ⬝ᵥ A^(f i+k+f j) *ᵥ x
  rw [pow_add,pow_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x (A^f i),← Matrix.mulVec_transpose,Matrix.transpose_pow,ha.eq]

theorem series_controls {A B : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (hn : 1 ≤ n) (ha : A.IsSymm) (hb : B.IsSymm)
    (gen : isControllableMat A x) (h : EqualSeries A x x B y y) : isPairIsom A x B y := by
  let W := walkMat A x
  let V := walkMat B y
  let L := V * W⁻¹
  have u : IsUnit W.det := isUnit_iff_ne_zero.mpr gen
  have unit := (Matrix.isUnit_iff_isUnit_det W).mpr u
  have tr : IsUnit Wᵀ := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]; exact u
  have send : L * W = V := by
    rw [show L = V * W⁻¹ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,Matrix.mul_one]
  have bridge (k : ℕ) : A^k = Lᵀ * B^k * L := by
    apply tr.mul_left_cancel
    apply unit.mul_right_cancel
    have e : Wᵀ * A^k * W = Vᵀ * B^k * V := by
      ext i j
      rw [moment_entry A ha,moment_entry B hb,equal_powers h]
    rw [e,← send,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have e₀ : Lᵀ * L = 1 := by simpa using (bridge 0).symm
  have e₁ : L * Lᵀ = 1 := mul_eq_one_comm.mp e₀
  refine ⟨L,e₁,?_,?_⟩
  · have f : A = Lᵀ * B * L := by simpa using bridge 1
    rw [f,← Matrix.mul_assoc L (Lᵀ * B) L,← Matrix.mul_assoc L Lᵀ B,e₁,Matrix.one_mul,
      Matrix.mul_assoc B L Lᵀ,e₁,Matrix.mul_one]
  let j := (Fintype.equivFin (Fin n)).symm ⟨0,by rw [Fintype.card_fin]; exact hn⟩
  funext i
  have v := congrArg (fun M => M i j) send
  change (L *ᵥ A^(Fintype.equivFin (Fin n) j).val *ᵥ x) i =
    (B^(Fintype.equivFin (Fin n) j).val *ᵥ y) i at v
  simpa [j] using v

-- Corollary 3.2. Equality of all moments recovers the Gram matrices
-- with and without the adjacency operator between the two walk matrices.
theorem prove_claim_5 : Audit.A1682.claim_5 := by
  intro n hn G H ga ha x y
  dsimp only
  intro ctrl _ t
  exact series_controls hn G.isSymm_adjMatrix H.isSymm_adjMatrix ctrl
    (equal_rational.mp t)

theorem reflected_isometry (R : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (iso : ∀ a b, R a ⬝ᵥ R b = a ⬝ᵥ b) :
    (LinearMap.toMatrix' R)ᵀ * LinearMap.toMatrix' R = 1 := by
  ext i j
  have t := iso (Pi.single j 1) (Pi.single i 1)
  rw [← LinearMap.toMatrix'_mulVec,← LinearMap.toMatrix'_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec] at t
  simpa [Matrix.mulVec_single_one,Matrix.col_apply,Pi.single_apply,Matrix.one_apply] using t

theorem reflect_series {A : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (sym : A.IsSymm) (eq : EqualSeries A x x A y y) : isPairIsom A x A y := by
  let U := aCyclicMod A (x+y)
  let D : LinearMap.BilinForm ℝ (Fin n → ℝ) := dotProductBilin ℝ ℝ
  let W := D.orthogonal U
  have dis : IsCompl U W := by
    have refl : D.IsRefl := by
      intro a b t
      exact (dotProduct_comm b a).trans t
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr
    exact Submodule.disjoint_def.mpr fun u h k =>
      dotProduct_self_eq_zero.mp ((LinearMap.BilinForm.mem_orthogonal_iff.mp k) u h)
  have split (a : Fin n → ℝ) : ∃ u ∈ U, ∃ w ∈ W, u+w = a :=
    Submodule.mem_sup.mp (by rw [dis.sup_eq_top]; trivial)
  have stable : ∀ u ∈ U, A *ᵥ u ∈ U := by
    change U ≤ U.comap A.mulVecLin
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change A *ᵥ A^k *ᵥ (x+y) ∈ U
    rw [mulVec_mulVec,← pow_succ']
    exact Submodule.subset_span ⟨_,rfl⟩
  have other (w) (hw : w ∈ W) : A *ᵥ w ∈ W := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    change u ⬝ᵥ (A *ᵥ w) = 0
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,sym.eq]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hw) _ (stable u hu)
  let R := (2 : ℝ) • U.projection W dis - LinearMap.id
  have act (u w) (hu : u ∈ U) (hw : w ∈ W) : R (u+w) = u-w := by
    have pu : U.projection W dis u = u := Submodule.projection_apply_left dis ⟨u,hu⟩
    have pw : U.projection W dis w = 0 := Submodule.projection_apply_right dis ⟨w,hw⟩
    simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,pu,pw]
    module
  have iso (a b) : R a ⬝ᵥ R b = a ⬝ᵥ b := by
    obtain ⟨u,hu,w,hw,rfl⟩ := split a
    obtain ⟨v,hv,t,ht,rfl⟩ := split b
    have c : u ⬝ᵥ t = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp ht) _ hu
    have d : w ⬝ᵥ v = 0 := (dotProduct_comm w v).trans
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp hw) _ hv)
    rw [act _ _ hu hw,act _ _ hv ht]
    simp [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,c,d]
  let P := LinearMap.toMatrix' R
  have orth : P * Pᵀ = 1 := mul_eq_one_comm.mp (reflected_isometry R iso)
  have commute : P * A = A * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨u,hu,w,hw,e⟩ := split (Pi.single i 1)
    rw [← e,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    unfold P
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,act _ _ hu hw,
      Matrix.mulVec_add,Matrix.mulVec_sub,act _ _ (stable _ hu) (other _ hw)]
  refine ⟨P,orth,by rw [commute,Matrix.mul_assoc,orth,Matrix.mul_one],?_⟩
  have add : x+y ∈ U := by
    exact Submodule.subset_span ⟨0,by simp⟩
  have sub : x-y ∈ W := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    change u ⬝ᵥ (x-y) = 0
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k,rfl⟩ := hu
      simpa using cross_vanish sym eq k 0
    | zero => simp
    | add _ _ _ _ p q => rw [add_dotProduct,p,q,zero_add]
    | smul r _ _ p => rw [smul_dotProduct,p,smul_zero]
  have t := act _ _ add sub
  rw [map_add,map_add,map_sub] at t
  unfold P
  rw [LinearMap.toMatrix'_mulVec]
  linear_combination (norm := module) (1/2:ℝ) • t

theorem transport_rational (A P : Matrix (Fin n) (Fin n) ℝ) (u : P * Pᵀ = 1)
    (x : Fin n → ℝ) : transFunMul (P*A*Pᵀ) (P *ᵥ x) = transFunMul A x := by
  let f := algebraMap ℝ (RatFunc ℝ)
  let L := f.mapMatrix P
  have tr : f.mapMatrix Pᵀ = Lᵀ := rfl
  have ll : L * Lᵀ = 1 := by
    rw [← tr]; unfold L
    rw [← map_mul,u,map_one]
  have rr := mul_eq_one_comm.mp ll
  let t := RatFunc.X (K := ℝ)
  have rev : 1 - t • f.mapMatrix (P*A*Pᵀ) = L * (1 - t • f.mapMatrix A) * Lᵀ := by
    rw [map_mul,map_mul,tr,mul_sub,Matrix.mul_one,Matrix.mul_smul,
      sub_mul,ll,Matrix.smul_mul]
  have v : f ∘ (P *ᵥ x) = L *ᵥ (f ∘ x) := funext fun i => f.map_mulVec P x i
  change (f ∘ (P *ᵥ x)) ⬝ᵥ (1 - t • f.mapMatrix (P*A*Pᵀ))⁻¹ *ᵥ (f ∘ (P *ᵥ x)) =
    (f ∘ x) ⬝ᵥ (1 - t • f.mapMatrix A)⁻¹ *ᵥ (f ∘ x)
  rw [v,rev,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv ll,
    Matrix.inv_eq_right_inv rr]
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec (f ∘ x) Lᵀ,rr,one_mulVec]
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,rr,one_mulVec]

theorem spectral_align (ha : A.IsHermitian) (hb : B.IsHermitian)
    (cp : A.charpoly = B.charpoly) : ∃ P : Matrix I I ℝ, P * Pᵀ = 1 ∧ P*A*Pᵀ = B := by
  let U := ha.eigenvectorUnitary.val
  let V := hb.eigenvectorUnitary.val
  have u : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using ha.eigenvectorUnitary.property.1
  have v : V * Vᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using hb.eigenvectorUnitary.property.2
  have specA : A = U * diagonal ha.eigenvalues * Uᵀ := ha.spectral_theorem
  have specB : B = V * diagonal hb.eigenvalues * Vᵀ := hb.spectral_theorem
  have e := (ha.eigenvalues_eq_eigenvalues_iff hb).mpr cp
  refine ⟨V * Uᵀ,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc V Uᵀ U,u,
      Matrix.mul_one,v]
  rw [specA,specB,transpose_mul,transpose_transpose,e]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U,u,Matrix.one_mul]

theorem similar_char {A B : Matrix (Fin n) (Fin n) ℝ} (sim : isSimilarMat A B) :
    A.charpoly = B.charpoly := by
  obtain ⟨P,u,rfl⟩ := sim
  simpa only [u.unit_spec] using (Matrix.charpoly_units_conj u.unit A).symm

theorem pair_series {A B : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    isPairIsom A x B y ↔ A.charpoly = B.charpoly ∧ transFunMul A x = transFunMul B y := by
  constructor
  · rintro ⟨P,u,rfl,rfl⟩
    refine ⟨similar_char ⟨P,?_,by rw [Matrix.inv_eq_right_inv u]⟩,(transport_rational A P u x).symm⟩
    exact ⟨⟨P,Pᵀ,u,mul_eq_one_comm.mp u⟩,rfl⟩
  rintro ⟨cp,t⟩
  obtain ⟨P,u,b⟩ := spectral_align ha hb cp
  have same : transFunMul B (P *ᵥ x) = transFunMul B y := by
    rw [← b,transport_rational A P u,t,b]
  obtain ⟨Q,q,s,v⟩ := reflect_series hb.isSymm (equal_rational.mp same)
  refine ⟨Q*P,?_,?_,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Q P Pᵀ,u,Matrix.mul_one,q]
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Q P A,Matrix.mul_assoc Q (P*A) Pᵀ,b,s]
  rw [← mulVec_mulVec,v]

-- Theorem 3.1. After matching the eigenspaces, reflection in the module
-- generated by the sum sends one vector to the other.
theorem prove_claim_4 : Audit.A1682.claim_4 := by
  intro n _ G H dg dh x y
  dsimp only
  constructor
  · rintro ⟨P,u,m,v⟩
    refine ⟨⟨P,⟨⟨P,Pᵀ,u,mul_eq_one_comm.mp u⟩,rfl⟩,by rw [Matrix.inv_eq_right_inv u,m]⟩,?_⟩
    rw [← m,← v,transport_rational _ P u]
  rintro ⟨s,t⟩
  exact (pair_series (G.isHermitian_adjMatrix ℝ) (H.isHermitian_adjMatrix ℝ)).mpr
    ⟨similar_char s,t⟩

theorem same_char_rev (A B : Matrix I I ℝ) :
    A.charpoly = B.charpoly ↔ liftRat A.charpolyRev = liftRat B.charpolyRev := by
  rw [← Matrix.reverse_charpoly,← Matrix.reverse_charpoly]
  constructor
  · intro e; rw [e]
  intro e
  have t := RatFunc.algebraMap_injective ℝ e
  unfold Polynomial.reverse at t
  rw [Matrix.charpoly_natDegree_eq_dim,Matrix.charpoly_natDegree_eq_dim] at t
  simpa using congrArg (Polynomial.reflect (Fintype.card I)) t

noncomputable def ratRev (A : Matrix I I ℝ) :=
  1 - (RatFunc.X : RatFunc ℝ) • A.map (algebraMap ℝ (RatFunc ℝ))

theorem rat_det (A : Matrix I I ℝ) : (ratRev A).det = liftRat A.charpolyRev := by
  rw [ratRev,← rev_lift,← RingHom.map_det]
  rfl

theorem cone_block (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    [DecidableRel (coneGraph G S).Adj] :
    let e : Fin n ⊕ Unit ≃ Option (Fin n) := (Equiv.optionEquivSumPUnit _).symm
    let w := algebraMap ℝ (RatFunc ℝ) ∘ charVec S
    let t := RatFunc.X (K := ℝ)
    (ratRev ((coneGraph G S).adjMatrix ℝ)).submatrix e e =
      Matrix.fromBlocks (ratRev (G.adjMatrix ℝ))
        ((-t) • replicateCol Unit w) ((-t) • replicateRow Unit w) 1 := by
  dsimp only
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change ratRev _ (some i) (some j) = ratRev _ i j
    simp only [ratRev,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.map_apply,
      adjMatrix_apply,Option.some.injEq]
    by_cases a : G.Adj i j
    · simp [coneGraph,fromRel_adj,a,a.ne]
    simp [coneGraph,fromRel_adj,a,mt SimpleGraph.Adj.symm a]
  · change ratRev _ (some i) none = _
    rw [fromBlocks_apply₁₂]
    simp only [ratRev,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.map_apply,
      adjMatrix_apply]
    by_cases h : i ∈ S <;> simp [coneGraph,fromRel_adj,h,charVec]
  · change ratRev _ none (some j) = _
    rw [fromBlocks_apply₂₁]
    simp only [ratRev,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.map_apply,
      adjMatrix_apply]
    by_cases h : j ∈ S <;> simp [coneGraph,fromRel_adj,h,charVec]
  change ratRev _ none none = _
  simp [ratRev,Subsingleton.elim i j]

theorem cone_det (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    [DecidableRel (coneGraph G S).Adj] :
    liftRat ((coneGraph G S).adjMatrix ℝ).charpolyRev =
      liftRat (G.adjMatrix ℝ).charpolyRev * (1 - (RatFunc.X : RatFunc ℝ)^2 *
        transFunMul (G.adjMatrix ℝ) (charVec S)) := by
  let e : Fin n ⊕ Unit ≃ Option (Fin n) := (Equiv.optionEquivSumPUnit _).symm
  let D := ratRev (G.adjMatrix ℝ)
  let w := algebraMap ℝ (RatFunc ℝ) ∘ charVec S
  let t := RatFunc.X (K := ℝ)
  have ne : IsUnit D.det := by
    rw [show D = _ from rfl,rat_det]
    exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero (rev_ne_zero _))
  let : Invertible D := Matrix.invertibleOfIsUnitDet D ne
  rw [← rat_det,← Matrix.det_submatrix_equiv_self e]
  have eq := cone_block G S
  dsimp only at eq
  rw [eq,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,rat_det,Matrix.det_unique,
    Matrix.sub_apply,Matrix.one_apply_eq]
  congr 2
  change ((-t) • replicateRow Unit w * D⁻¹ * ((-t) • replicateCol Unit w)) default default =
    t^2 * (w ⬝ᵥ D⁻¹ *ᵥ w)
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,← pow_two,
    Matrix.smul_apply,Matrix.mul_assoc]
  rfl

-- Theorem 4.3. The Schur complement of the original graph block in the
-- cone determines the transfer function.
theorem prove_claim_8 : Audit.A1682.claim_8 := by
  intro n _ G H dg dh S T
  let : DecidableRel (coneGraph G S).Adj := Classical.decRel _
  let : DecidableRel (coneGraph H T).Adj := Classical.decRel _
  rw [pair_series (G.isHermitian_adjMatrix ℝ) (H.isHermitian_adjMatrix ℝ)]
  apply and_congr_right
  intro same
  rw [same_char_rev] at same
  rw [same_char_rev,cone_det,cone_det,same]
  have ne : liftRat (H.adjMatrix ℝ).charpolyRev ≠ 0 :=
    RatFunc.algebraMap_ne_zero (rev_ne_zero _)
  rw [mul_right_inj' ne,sub_right_inj,mul_right_inj' (pow_ne_zero 2 RatFunc.X_ne_zero)]

-- With respect to an orthonormal eigenbasis the walk matrix is a diagonal
-- scaling of a Vandermonde matrix, up to the enumeration of its columns.
theorem eig_walk {A U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (x : Fin n → ℝ)
    (orth : Uᵀ * U = 1) (spec : A = U * diagonal d * Uᵀ) :
    isControllableMat A x ↔ (∀ i, (Uᵀ *ᵥ x) i ≠ 0) ∧ Function.Injective d := by
  let e : Equiv.Perm (Fin n) := (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))
  have comm : SemiconjBy Uᵀ A (diagonal d) := by
    rw [SemiconjBy,spec,← Matrix.mul_assoc,← Matrix.mul_assoc,orth,Matrix.one_mul]
  have prod : Uᵀ * walkMat A x =
      diagonal (Uᵀ *ᵥ x) * ((vandermonde d).submatrix id e) := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.submatrix_apply,Matrix.vandermonde_apply]
    let k := (Fintype.equivFin (Fin n) j).val
    change (Uᵀ *ᵥ A^k *ᵥ x) i = (Uᵀ *ᵥ x) i * d i ^ k
    rw [Matrix.mulVec_mulVec,(comm.pow_right k).eq,← Matrix.mulVec_mulVec,Matrix.diagonal_pow,
      Matrix.mulVec_diagonal,Pi.pow_apply,mul_comm]
  have unit : Uᵀ.det ≠ 0 := by
    have s := congrArg Matrix.det orth
    rw [Matrix.det_mul,Matrix.det_one] at s
    exact left_ne_zero_of_mul_eq_one s
  have sign : ((e.sign : ℤ) : ℝ) ≠ 0 := by exact_mod_cast e.sign.ne_zero
  have q := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_permute'] at q
  rw [isControllableMat,← mul_ne_zero_iff_left unit,q,mul_ne_zero_iff,
    Finset.prod_ne_zero_iff,mul_ne_zero_iff,det_vandermonde_ne_zero_iff]
  simp [sign]

theorem diagonal_adj {R : Type} [CommRing R] {U : Matrix I I R} (d : I → R)
    (orth : Uᵀ * U = 1) :
    (U * diagonal d * Uᵀ).adjugate =
      U * diagonal (fun i => ∏ j ∈ Finset.univ.erase i, d j) * Uᵀ := by
  have ident {P Q : Matrix I I R} (h : P * Q = 1) : P.adjugate = P.det • Q := by
    calc
      _ = P.adjugate * (P*Q) := by rw [h,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,Matrix.adjugate_diagonal,
    ident orth,ident (mul_eq_one_comm.mp orth),Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Matrix.det_mul,orth,Matrix.det_one,one_smul,Matrix.mul_assoc]

noncomputable def subNum (A : Matrix I I ℝ) (x : I → ℝ) : Polynomial ℝ :=
  (C ∘ x) ⬝ᵥ A.charmatrix.adjugate *ᵥ (C ∘ x)

theorem sub_formula {U : Matrix I I ℝ} {d : I → ℝ} (x : I → ℝ)
    (orth : Uᵀ * U = 1) (spec : A = U * diagonal d * Uᵀ) :
    subNum A x = ∑ i, C (((Uᵀ *ᵥ x) i)^2) * ∏ j ∈ Finset.univ.erase i, (X - C (d j)) := by
  let W := (C : ℝ →+* Polynomial ℝ).mapMatrix U
  have p : Wᵀ * W = 1 := by
    change C.mapMatrix Uᵀ * C.mapMatrix U = _
    rw [← map_mul,orth,map_one]
  have shape : A.charmatrix = W * diagonal (fun i => X - C (d i)) * Wᵀ := by
    have c : A.charmatrix = (X : Polynomial ℝ) • 1 - C.mapMatrix A := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have z : diagonal (fun i => X - C (d i)) =
        (X : Polynomial ℝ) • 1 - C.mapMatrix (diagonal d) := by
      rw [← Matrix.charmatrix_diagonal]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [c,z,mul_sub,sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      mul_eq_one_comm.mp p,spec,map_mul,map_mul]
    rfl
  have vec : Wᵀ *ᵥ (C ∘ x) = C ∘ (Uᵀ *ᵥ x) := by
    exact funext (fun i => (C.map_mulVec Uᵀ x i).symm)
  rw [subNum,shape,diagonal_adj _ p,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,vec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal,Function.comp_apply,map_pow]
  ring

theorem sub_residue {U : Matrix I I ℝ} {d : I → ℝ} (x : I → ℝ)
    (orth : Uᵀ * U = 1) (spec : A = U * diagonal d * Uᵀ) (i : I) :
    Polynomial.eval (d i) (subNum A x) =
      ((Uᵀ *ᵥ x) i)^2 * ∏ j ∈ Finset.univ.erase i, (d i - d j) := by
  rw [sub_formula x orth spec,Polynomial.eval_finsetSum,Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro j _ ne
    rw [Polynomial.eval_mul,Polynomial.eval_prod]
    have e : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero e (by simp),mul_zero]
  simp

omit [DecidableEq I] in
theorem coprime_product (p : Polynomial ℝ) (d : I → ℝ) :
    IsCoprime p (∏ i, (X - C (d i))) ↔ ∀ i, Polynomial.eval (d i) p ≠ 0 := by
  rw [IsCoprime.prod_right_iff]
  constructor
  · intro h i z
    exact (irreducible_X_sub_C _).coprime_iff_not_dvd.mp (h i (Finset.mem_univ _)).symm
      (Polynomial.dvd_iff_isRoot.mpr z)
  intro h i _
  apply IsCoprime.symm
  exact (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun dvd =>
    h i (Polynomial.dvd_iff_isRoot.mp dvd)

theorem ctrl_coprime {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (x : Fin n → ℝ) :
    isControllableMat A x ↔ IsCoprime (subNum A x) A.charpoly := by
  let U := h.eigenvectorUnitary.val
  have ort : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.1
  have spec : A = U * diagonal h.eigenvalues * Uᵀ := h.spectral_theorem
  have cp : A.charpoly = ∏ i, (X - C (h.eigenvalues i)) := h.charpoly_eq
  rw [eig_walk x ort spec,cp,coprime_product]
  simp_rw [sub_residue x ort spec,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨nz,inj⟩ i
    exact ⟨pow_ne_zero _ (nz i),fun j hj =>
      sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (inj e).symm)⟩
  intro t
  constructor
  · exact fun i => fun e => (t i).1 (by rw [e]; norm_num)
  intro i j e
  by_contra ne
  exact (t i).2 j (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩) (sub_eq_zero.mpr e)

theorem vertex_minor {J : Type} [Fintype J] [DecidableEq J]
    (u : Fin (n+1)) (e : Fin n ≃ J)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (B : Matrix J J ℝ)
    (entries : A.submatrix u.succAbove u.succAbove = B.submatrix e e) :
    subNum A (unitVec u) = B.charpoly := by
  have delta : C ∘ unitVec u = Pi.single u (1 : Polynomial ℝ) := by
    ext i
    by_cases h : i = u <;> simp [unitVec,h]
  rw [subNum,delta,Matrix.mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,← two_mul,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self e B.charmatrix)
  congr 1
  ext i j
  have t : A (u.succAbove i) (u.succAbove j) = B (e i) (e j) :=
    congrArg (fun M => M i j) entries
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,t,Fin.succAbove_right_injective.eq_iff]

-- Lemma 5.2. The numerator at a unit vector is its deleted principal minor.
theorem prove_claim_14 : Audit.A1682.claim_14 := by
  intro n hn G dx u
  cases n with
  | zero => omega
  | succ n =>
    let : DecidableRel (G.induce {w | w ≠ u}).Adj := Classical.decRel _
    have vec : charVec ({u} : Finset _) = unitVec u := by funext i; simp [charVec,unitVec]
    let e : Fin n ≃ ↥({w : Fin (n+1) | w ≠ u} : Set (Fin (n+1))) := finSuccAboveEquiv u
    have cp : subNum (G.adjMatrix ℝ) (unitVec u) =
        ((G.induce {w | w ≠ u}).adjMatrix ℝ).charpoly := by
      apply vertex_minor u e
      ext i j
      rw [Matrix.submatrix_apply,Matrix.submatrix_apply,adjMatrix_apply,adjMatrix_apply]
      by_cases a : G.Adj (u.succAbove i) (u.succAbove j) <;> simp [a] <;> exact a
    rw [isControllablePair,vec,ctrl_coprime (G.isHermitian_adjMatrix ℝ),cp]

theorem lift_sub {A : Matrix (Fin n) (Fin n) ℝ} (x : Fin n → ℝ) :
    liftRat (subNum A x) = liftRat A.charpoly * transFunSub A x := by
  have m : liftRat.mapMatrix A.charmatrix =
      diagonal (fun _ => (RatFunc.X : RatFunc ℝ)) - A.map (algebraMap ℝ (RatFunc ℝ)) := by
    ext i j
    by_cases eq : i = j <;> simp [liftRat,eq,RatFunc.algebraMap_eq_C]
  have e := adj_fraction A.charmatrix A.charpoly_monic.ne_zero x
  rw [m] at e
  exact e

theorem denominator_test (q : RatFunc ℝ) (N D : Polynomial ℝ)
    (h : liftRat N = liftRat D * q) (mon : D.Monic) :
    q.denom ∣ D ∧ (D = q.denom ↔ IsCoprime N D) := by
  have den : liftRat q.denom ≠ 0 := RatFunc.algebraMap_ne_zero q.denom_ne_zero
  have e : q.num * D = N * q.denom := by
    apply RatFunc.algebraMap_injective
    change liftRat (_ * _) = liftRat (_ * _)
    have p : liftRat q.num / liftRat q.denom = q := q.num_div_denom
    rw [map_mul,map_mul,h,(div_eq_iff den).mp p]
    ring
  have div : q.denom ∣ D := by
    apply q.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_left _ _
  refine ⟨div,?_⟩
  constructor
  · intro same
    rw [same] at e
    have num := mul_right_cancel₀ q.denom_ne_zero e
    rw [← num,same]
    exact q.isCoprime_num_denom
  intro cop
  have dvd : D ∣ q.denom := by
    apply cop.symm.dvd_of_dvd_mul_left
    rw [← e]
    exact dvd_mul_left _ _
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le q.monic_denom mon div
    (Polynomial.natDegree_le_of_dvd dvd q.denom_ne_zero)

-- Lemma 2.1. The numerator and characteristic polynomial have no common
-- root precisely when the walk matrix is nonsingular.
theorem prove_claim_2 : Audit.A1682.claim_2 := by
  intro n _ G adj S
  let A := G.adjMatrix ℝ
  let x := charVec S
  let h : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let q := transFunSub A x
  obtain ⟨div,test⟩ := denominator_test q (subNum A x) A.charpoly (lift_sub x) A.charpoly_monic
  change isControllableMat A x ↔ q.denom.roots.toFinset.card = n
  constructor
  · intro ctrl
    have e := test.mpr ((ctrl_coprime h x).mp ctrl)
    let U := h.eigenvectorUnitary.val
    have ort : Uᵀ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
        using h.eigenvectorUnitary.property.1
    have spec : A = U * diagonal h.eigenvalues * Uᵀ := h.spectral_theorem
    have inj := ((eig_walk x ort spec).mp ctrl).2
    have roots : A.charpoly.roots = Finset.univ.val.map h.eigenvalues :=
      h.roots_charpoly_eq_eigenvalues
    rw [← e,roots,Multiset.toFinset_card_of_nodup
      (Multiset.Nodup.map inj Finset.univ.nodup)]
    simp
  intro poles
  have deg : A.charpoly.natDegree ≤ q.denom.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    exact poles.ge.trans (q.denom.roots.toFinset_card_le.trans q.denom.card_roots')
  exact (ctrl_coprime h x).mpr (test.mp
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le q.monic_denom A.charpoly_monic div deg))

end Sub.S7830
