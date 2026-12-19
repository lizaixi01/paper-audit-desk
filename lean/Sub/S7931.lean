import Mathlib
import Audit.A1681

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7931

open Audit.A1681

open Matrix
open scoped Classical
variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {l : ℕ}
abbrev IntMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def ratMat (M : IntMat n) := (Int.castRingHom ℚ).mapMatrix M

theorem ratMat_inj : Function.Injective (ratMat (n := n)) := by
  intro A B eq
  ext i j
  have e := congrArg (fun M => M i j) eq
  change (A i j : ℚ) = B i j at e
  exact_mod_cast e

theorem rat_product (A B : IntMat n) : ratMat (A * B) = ratMat A * ratMat B :=
  map_mul _ _ _

theorem rat_power (A : IntMat n) (k : ℕ) : ratMat (A ^ k) = ratMat A ^ k :=
  map_pow _ _ _

theorem rat_transpose (A : IntMat n) : ratMat Aᵀ = (ratMat A)ᵀ := rfl

theorem rat_scale (a : ℤ) (A : IntMat n) : ratMat (a • A) = (a:ℚ) • ratMat A := by
  ext i j
  change ((a • A) i j : ℚ) = (a:ℚ) * (A i j : ℚ)
  rw [Matrix.smul_apply,zsmul_eq_mul,Int.cast_mul]
  simp

theorem rat_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ratMat (G.adjMatrix ℤ) = G.adjMatrix ℚ := by
  ext i j
  by_cases e : G.Adj i j <;> simp [ratMat,SimpleGraph.adjMatrix_apply,e]

theorem rat_walk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    ratMat (walkMatrix G) i j = (G.adjMatrix ℚ ^ j.val *ᵥ (fun _ => 1)) i := by
  let f := Int.castRingHom ℚ
  change f ((G.adjMatrix ℤ ^ j.val *ᵥ (fun _ => 1)) i) = _
  rw [RingHom.map_mulVec,Matrix.map_pow]
  change (ratMat (G.adjMatrix ℤ) ^ j.val *ᵥ (fun _ => f 1)) i = _
  rw [rat_adj,map_one]

theorem walk_transfer {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (unit : Q*Qᵀ = 1) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1))
    (conj : Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ) :
    Q * ratMat (walkMatrix H) = ratMat (walkMatrix G) ∧
    (ratMat (walkMatrix G))ᵀ * Q = (ratMat (walkMatrix H))ᵀ ∧
    SemiconjBy Q (H.adjMatrix ℚ) (G.adjMatrix ℚ) := by
  have c : SemiconjBy Q (H.adjMatrix ℚ) (G.adjMatrix ℚ) := by
    rw [SemiconjBy,← conj,← Matrix.mul_assoc,← Matrix.mul_assoc,unit,Matrix.one_mul]
  have e : Q * ratMat (walkMatrix H) = ratMat (walkMatrix G) := by
    ext i j
    rw [Matrix.mul_apply,rat_walk]
    simp_rw [rat_walk H]
    change (Q *ᵥ H.adjMatrix ℚ ^ j.val *ᵥ (fun _ => 1)) i = _
    rw [mulVec_mulVec,(c.pow_right _).eq,← mulVec_mulVec,fix]
  refine ⟨e,?_,c⟩
  rw [← e,transpose_mul,Matrix.mul_assoc,mul_eq_one_comm.mp unit,Matrix.mul_one]

theorem level_matrix (h : hasLevel Q l) : ∃ Z : IntMat n, ratMat Z = (l:ℚ) • Q := by
  choose f hf using h.1.2
  refine ⟨Matrix.of f,?_⟩
  ext i j
  exact (hf i j).symm

-- The least positive common denominator divides every integer clearing Q.
theorem level_divides (h : hasLevel Q l) {t : ℤ} {B : IntMat n}
    (clears : ratMat B = (t:ℚ) • Q) : (l:ℤ) ∣ t := by
  obtain ⟨Z,z⟩ := level_matrix h
  have p : 0 < (l:ℤ) := by exact_mod_cast h.1.1
  have nn := Int.emod_nonneg t p.ne'
  have lt := Int.emod_lt_of_pos t p
  apply Int.dvd_iff_emod_eq_zero.mpr
  by_contra ne
  have le : l ≤ (t % l).toNat := h.2 (by
    refine ⟨by omega,?_⟩
    intro i j
    refine ⟨B i j - (t/l) * Z i j,?_⟩
    have b : (B i j : ℚ) = (t:ℚ) * Q i j := congrArg (fun A => A i j) clears
    have a : (Z i j : ℚ) = (l:ℚ) * Q i j := congrArg (fun A => A i j) z
    rw [← Int.cast_natCast (R := ℚ),Int.toNat_of_nonneg nn,Int.emod_def]
    push_cast
    rw [b,a]
    ring)
  omega

open Matrix Polynomial SimpleGraph
variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℚ} {x y z w : I → ℚ}

noncomputable def revMat (A : Matrix I I ℚ) : Matrix I I (Polynomial ℚ) :=
  1 - (X : Polynomial ℚ) • A.map C

noncomputable def momentsNum (A : Matrix I I ℚ) (x y : I → ℚ) : Polynomial ℚ :=
  (C ∘ x) ⬝ᵥ (revMat A).adjugate *ᵥ (C ∘ y)

theorem numer_step (A : Matrix I I ℚ) (x y : I → ℚ) :
    momentsNum A x y = A.charpolyRev * C (x ⬝ᵥ y) + X * momentsNum A x (A *ᵥ y) := by
  have v : C ∘ (A *ᵥ y) = A.map C *ᵥ (C ∘ y) := funext (fun i => C.map_mulVec A y i)
  have shift : (revMat A).adjugate =
      A.charpolyRev • 1 + (X : Polynomial ℚ) • ((revMat A).adjugate * A.map C) := by
    have e := Matrix.adjugate_mul (revMat A)
    change _ * (1 - (X : Polynomial ℚ) • A.map C) = A.charpolyRev • 1 at e
    rw [mul_sub,Matrix.mul_one,Matrix.mul_smul] at e
    exact sub_eq_iff_eq_add.mp e
  unfold momentsNum
  conv_lhs => rw [shift,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    ← mulVec_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]
  rw [v,C.map_dotProduct]
  rfl

theorem numer_eval (A : Matrix I I ℚ) (x y : I → ℚ) :
    Polynomial.eval 0 (momentsNum A x y) = x ⬝ᵥ y := by
  rw [numer_step]
  simp

def EqualSeries (A : Matrix I I ℚ) (x y : I → ℚ) (B : Matrix I I ℚ) (z w : I → ℚ) :
    Prop := momentsNum A x y * B.charpolyRev = momentsNum B z w * A.charpolyRev

theorem equal_dot (h : EqualSeries A x y B z w) : x ⬝ᵥ y = z ⬝ᵥ w := by
  have e := congrArg (Polynomial.eval 0) h
  simpa [numer_eval] using e

theorem shifted_series (h : EqualSeries A x y B z w) :
    EqualSeries A x (A *ᵥ y) B z (B *ᵥ w) := by
  have t := equal_dot h
  unfold EqualSeries at *
  rw [numer_step A,numer_step B,t] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination h

theorem equal_powers (h : EqualSeries A x x B z z) (r : ℕ) :
    x ⬝ᵥ A^r *ᵥ x = z ⬝ᵥ B^r *ᵥ z := by
  apply equal_dot
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact shifted_series ih


noncomputable def liftRat := algebraMap (Polynomial ℚ) (RatFunc ℚ)

omit [Fintype I] [DecidableEq I] in
theorem lift_constants (x : I → ℚ) :
    liftRat ∘ (C ∘ x) = algebraMap ℚ (RatFunc ℚ) ∘ x := by
  funext i
  simp [liftRat]

theorem adj_fraction (D : Matrix I I (Polynomial ℚ)) (nz : D.det ≠ 0) (x : I → ℚ) :
    liftRat ((C ∘ x) ⬝ᵥ D.adjugate *ᵥ (C ∘ x)) =
      liftRat D.det * ((algebraMap ℚ (RatFunc ℚ) ∘ x) ⬝ᵥ
        (liftRat.mapMatrix D)⁻¹ *ᵥ (algebraMap ℚ (RatFunc ℚ) ∘ x)) := by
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
      (liftRat.mapMatrix D).adjugate *ᵥ (algebraMap ℚ (RatFunc ℚ) ∘ x) := by
    rw [← RingHom.map_adjugate,← lift_constants]
    exact funext (fun i => liftRat.map_mulVec _ _ i)
  rw [RingHom.map_dotProduct,v,lift_constants,RingHom.map_det]
  change _ ⬝ᵥ T.adjugate *ᵥ _ = _
  rw [m,Matrix.smul_mulVec,dotProduct_smul]
  rfl

theorem rev_lift (A : Matrix I I ℚ) : liftRat.mapMatrix (revMat A) =
    1 - (RatFunc.X : RatFunc ℚ) • A.map (algebraMap ℚ (RatFunc ℚ)) := by
  ext i j
  simp [liftRat,revMat,Matrix.one_apply,apply_ite]
  exact mul_comm _ _

theorem rev_ne_zero (A : Matrix I I ℚ) : A.charpolyRev ≠ 0 := by
  intro e
  have t := congrArg (Polynomial.eval 0) e
  simp at t

abbrev RatField := RatFunc ℚ
noncomputable def incQ := algebraMap ℚ RatField
noncomputable def tX := RatFunc.X (K := ℚ)

theorem rdet_rank_one (A : Matrix I I RatField) (h : IsUnit A.det) :
    (A + tX • (vecMulVec (fun _ => 1) (fun _ => 1) : Matrix I I RatField)).det =
      A.det * (1 + tX * ((fun _ => 1) ⬝ᵥ A⁻¹ *ᵥ (fun _ => 1))) := by
  let e := fun _ : I => (1 : RatField)
  let L := tX • Matrix.replicateCol Unit e
  let R := Matrix.replicateRow Unit e
  have eq : tX • vecMulVec e e = L * R := by
    ext i j
    simp [L,R,Matrix.mul_apply,Matrix.vecMulVec_apply,mul_assoc]
  change (A + tX • vecMulVec e e).det = A.det * (1 + tX * (e ⬝ᵥ A⁻¹ *ᵥ e))
  rw [eq,Matrix.det_add_mul _ _ h,Matrix.det_unique (n := Unit),Matrix.add_apply,Matrix.one_apply_eq]
  unfold L
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  rfl

theorem lift_sum (A : Matrix I I ℚ) :
    liftRat (A.charpolyRev + X * momentsNum A 1 1) =
      (1 - tX • incQ.mapMatrix A +
        tX • (vecMulVec (fun _ => 1) (fun _ => 1) : Matrix I I RatField)).det := by
  let T := liftRat.mapMatrix (revMat A)
  have inv : IsUnit T.det := by
    unfold T
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero (rev_ne_zero A))
  have a : T = 1 - tX • incQ.mapMatrix A := rev_lift A
  have e : liftRat (momentsNum A 1 1) = liftRat A.charpolyRev *
      ((fun _ => 1) ⬝ᵥ T⁻¹ *ᵥ (fun _ => 1)) := by
    have t : algebraMap ℚ RatField ∘ (1 : I → ℚ) = (fun _ => 1) := by ext; simp
    rw [momentsNum,adj_fraction (revMat A) (rev_ne_zero A) 1,t]; rfl
  rw [← a,rdet_rank_one T inv,map_add,map_mul,e]
  have d : T.det = liftRat A.charpolyRev := (RingHom.map_det liftRat (revMat A)).symm
  rw [d,show liftRat X = tX from RatFunc.algebraMap_X]
  ring

theorem complement_identity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    Gᶜ.adjMatrix ℚ = vecMulVec (fun _ => 1) (fun _ => 1) - 1 - G.adjMatrix ℚ := by
  ext i j
  by_cases e : i = j
  · subst j; simp [Matrix.vecMulVec_apply]
  by_cases h : G.Adj i j <;>
    simp [e,h,Matrix.vecMulVec_apply,SimpleGraph.adjMatrix_apply]

theorem rev_complement (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    liftRat ((G.adjMatrix ℚ).charpolyRev + X * momentsNum (G.adjMatrix ℚ) 1 1) =
      (-tX)^n * Polynomial.eval (-(1+tX)/tX)
        ((Gᶜ.adjMatrix ℚ).charpoly.map incQ) := by
  rw [lift_sum,← Matrix.charpoly_map,Matrix.eval_charpoly]
  let s := -(1+tX)/tX
  have scalar_eq : -tX • Matrix.scalar (Fin n) s = (1+tX) • (1 : Matrix (Fin n) (Fin n) RatField) := by
    have m : Matrix.scalar (Fin n) s = s • (1 : Matrix (Fin n) (Fin n) RatField) := by
      ext i j; simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply]
    rw [m,smul_smul,show -tX*s = 1+tX by
      have nx : tX ≠ 0 := RatFunc.X_ne_zero
      unfold s; field_simp]
  conv_rhs => lhs; rw [← Fintype.card_fin n]
  rw [← Matrix.det_smul]
  congr 1
  change _ = -tX • (Matrix.scalar (Fin n) s - incQ.mapMatrix (Gᶜ.adjMatrix ℚ))
  have eq : incQ.mapMatrix (vecMulVec (fun _ => 1) (fun _ => 1) : Matrix (Fin n) (Fin n) ℚ) =
      vecMulVec (fun _ => 1) (fun _ => 1) := by ext; simp [Matrix.vecMulVec_apply]
  rw [smul_sub,scalar_eq,complement_identity,map_sub,map_sub,map_one,eq,neg_smul,sub_neg_eq_add,
    add_smul,one_smul,smul_sub,smul_sub]
  abel

variable {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem adj_polynomials :
    (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly ↔
      (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly := by
  let f := Int.castRingHom ℚ
  have map (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
      (J.adjMatrix ℤ).charpoly.map f = (J.adjMatrix ℚ).charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (rat_adj J)
  rw [← map G,← map H]
  exact (Polynomial.map_injective f (by intro a b h; simpa [f] using h)).eq_iff.symm

theorem cospec_series [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj] (h : isGenCospectral G H) :
    EqualSeries (G.adjMatrix ℚ) 1 1 (H.adjMatrix ℚ) 1 1 := by
  have a := adj_polynomials.mp h.1
  have b := adj_polynomials.mp h.2
  have rev := congrArg Polynomial.reverse a
  rw [Matrix.reverse_charpoly,Matrix.reverse_charpoly] at rev
  have eq := rev_complement G
  rw [b,← rev_complement H] at eq
  have e := RatFunc.algebraMap_injective ℚ eq
  rw [rev] at e
  have c := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ)) (add_left_cancel e)
  rw [EqualSeries,c,rev]

theorem walk_entry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (i j : Fin n) :
    ((ratMat (walkMatrix G))ᵀ * G.adjMatrix ℚ ^ k * ratMat (walkMatrix G)) i j =
      (1 : Fin n → ℚ) ⬝ᵥ (G.adjMatrix ℚ ^ (i.val+k+j.val) *ᵥ 1) := by
  let A := G.adjMatrix ℚ
  have eq : ratMat (walkMatrix G) =
      Matrix.of (fun i j : Fin n => (A^j.val *ᵥ 1) i) := Matrix.ext (rat_walk G)
  rw [eq,Matrix.mul_assoc]
  change (A^i.val *ᵥ 1) ⬝ᵥ (A^k *ᵥ A^j.val *ᵥ 1) = (1 : Fin n → ℚ) ⬝ᵥ A^(i.val+k+j.val) *ᵥ 1
  rw [pow_add,pow_add,← mulVec_mulVec,← mulVec_mulVec,
    Matrix.dotProduct_mulVec (1 : Fin n → ℚ) (A^i.val),← Matrix.mulVec_transpose,
    Matrix.transpose_pow,show Aᵀ = A from G.isSymm_adjMatrix]

theorem rational_walk_unit (ctrl : isControllableGraph G) : IsUnit (ratMat (walkMatrix G)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,ratMat,← RingHom.map_det]
  change ((walkMatrix G).det : ℚ) ≠ 0
  exact_mod_cast (show (walkMatrix G).det ≠ 0 from ctrl)

theorem graph_transport (hn : 1 ≤ n) (ctrl : isControllableGraph G)
    (s : EqualSeries (G.adjMatrix ℚ) 1 1 (H.adjMatrix ℚ) 1 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℚ, Q * Qᵀ = 1 ∧ Q *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ := by
  let W := ratMat (walkMatrix G)
  let V := ratMat (walkMatrix H)
  let L := V * W⁻¹
  have u : IsUnit W := rational_walk_unit ctrl
  have d := (Matrix.isUnit_iff_isUnit_det _).mp u
  have t : IsUnit Wᵀ := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]; exact d
  have tr : L * W = V := by
    unfold L
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ d,Matrix.mul_one]
  have gram (k : ℕ) : G.adjMatrix ℚ ^ k = Lᵀ * H.adjMatrix ℚ ^ k * L := by
    apply t.mul_left_cancel
    apply u.mul_right_cancel
    have e : Wᵀ * G.adjMatrix ℚ ^ k * W = Vᵀ * H.adjMatrix ℚ ^ k * V := by
      ext i j
      rw [walk_entry G,walk_entry H,equal_powers s]
    rw [e,← tr,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have ort : Lᵀ * L = 1 := by simpa using (gram 0).symm
  have rev := mul_eq_one_comm.mp ort
  have send : L *ᵥ (fun _ => 1) = (fun _ => 1) := by
    let j : Fin n := ⟨0,hn⟩
    have ones (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
        ratMat (walkMatrix J) *ᵥ Pi.single j 1 = (fun _ => 1) := by
      rw [Matrix.mulVec_single_one]
      funext i
      rw [Matrix.col_apply,rat_walk]
      simp [j]
    rw [← ones G,mulVec_mulVec,tr,ones H,ones G]
  refine ⟨Lᵀ,by rw [transpose_transpose,ort],?_,?_⟩
  · conv_lhs => rhs; rw [← send]
    rw [mulVec_mulVec,ort,one_mulVec]
  have e : G.adjMatrix ℚ = Lᵀ * H.adjMatrix ℚ * L := by simpa using gram 1
  rw [transpose_transpose,e,← Matrix.mul_assoc L (Lᵀ * _) L,
    ← Matrix.mul_assoc L Lᵀ,rev,Matrix.one_mul,Matrix.mul_assoc,rev,Matrix.mul_one]

theorem orth_char {A B : Matrix (Fin n) (Fin n) ℚ} (unit : Q * Qᵀ = 1)
    (c : Qᵀ * A * Q = B) : A.charpoly = B.charpoly := by
  rw [← c,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul]

theorem matrix_spectra [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj]
    (unit : Q * Qᵀ = 1) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1))
    (c : Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ) : isGenCospectral G H := by
  have u := mul_eq_one_comm.mp unit
  have t : Qᵀ *ᵥ (fun _ => 1) = (fun _ => 1) := by
    conv_lhs => rhs; rw [← fix]
    rw [mulVec_mulVec,u,one_mulVec]
  refine ⟨adj_polynomials.mpr (orth_char unit c),adj_polynomials.mpr (orth_char unit ?_)⟩
  rw [complement_identity,complement_identity,mul_sub,mul_sub,sub_mul,sub_mul,
    Matrix.mul_one,u,c,Matrix.mul_vecMulVec,t,Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,t]

-- Theorem 2.1, proved for each fixed target graph H.
theorem fixed_graph (hn : 1 ≤ n) (ctrl : isControllableGraph G)
    [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj] :
    isGenCospectral G H ↔ ∃ Q : Matrix (Fin n) (Fin n) ℚ, Q * Qᵀ = 1 ∧
      Q *ᵥ (fun _ => 1) = (fun _ => 1) ∧ Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ := by
  constructor
  · exact fun h => graph_transport hn ctrl (cospec_series h)
  rintro ⟨Q,u,v,c⟩
  exact matrix_spectra u v c

theorem prove_claim_2 : Audit.A1681.claim_2 := by
  intro n hn G dg ctrl
  let : DecidableRel Gᶜ.Adj := Classical.decRel _
  constructor
  · rintro ⟨H,h⟩
    let : DecidableRel H.Adj := Classical.decRel _
    let : DecidableRel Hᶜ.Adj := Classical.decRel _
    obtain ⟨P,u,v,c⟩ := (fixed_graph hn ctrl).mp h
    exact ⟨P,H,Classical.decRel _,u,v,c⟩
  rintro ⟨P,H,dh,u,v,c⟩
  have t : dh = Classical.decRel H.Adj := Subsingleton.elim _ _
  subst dh
  let : DecidableRel Hᶜ.Adj := Classical.decRel _
  exact ⟨H,matrix_spectra u v c⟩

def permutationArray (e : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if e i = j then 1 else 0

theorem perm_unit (e : Equiv.Perm (Fin n)) :
    permutationArray e * (permutationArray e)ᵀ = 1 ∧
    permutationArray e *ᵥ (fun _ => 1) = (fun _ => 1) := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    simp [permutationArray,Matrix.one_apply]
  funext i
  simp [mulVec,dotProduct,permutationArray]

theorem conjugates_iff (e : Equiv.Perm (Fin n)) :
    (permutationArray e)ᵀ * G.adjMatrix ℚ * permutationArray e = H.adjMatrix ℚ ↔
      ∀ i j, H.Adj (e i) (e j) ↔ G.Adj i j := by
  let P := permutationArray e
  have unit : P * Pᵀ = 1 := (perm_unit e).1
  have rel (i j) : (P * H.adjMatrix ℚ * Pᵀ) i j = H.adjMatrix ℚ (e i) (e j) := by
    simp [Matrix.mul_apply,P,permutationArray,Function.swap,-SimpleGraph.adjMatrix_apply]
  constructor
  · intro c i j
    have a : P * H.adjMatrix ℚ * Pᵀ = G.adjMatrix ℚ := by
      change Pᵀ * _ * P = _ at c
      rw [← c,← Matrix.mul_assoc P (Pᵀ * _) P,← Matrix.mul_assoc P Pᵀ,unit,
        Matrix.one_mul,Matrix.mul_assoc,unit,Matrix.mul_one]
    have q := rel i j
    rw [a] at q
    by_cases b : G.Adj i j <;> by_cases g : H.Adj (e i) (e j) <;>
      simp [SimpleGraph.adjMatrix_apply,b,g] at q ⊢
  intro h
  have a : P * H.adjMatrix ℚ * Pᵀ = G.adjMatrix ℚ := by
    ext i j; rw [rel]; simp [SimpleGraph.adjMatrix_apply,h]
  have r := mul_eq_one_comm.mp unit
  change Pᵀ * _ * P = _
  rw [← a,← Matrix.mul_assoc Pᵀ (P * _) Pᵀ,← Matrix.mul_assoc Pᵀ P,r,
    Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]

-- Theorem 2.2. Controllability makes the orthogonal intertwiner unique.
theorem prove_claim_3 : Audit.A1681.claim_3 := by
  intro n hn G dg ctrl
  have t : dg = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dg
  let : DecidableRel Gᶜ.Adj := Classical.decRel _
  constructor
  · intro dgs P mem
    obtain ⟨u,v,H,dh,c⟩ := mem
    have r : dh = Classical.decRel H.Adj := Subsingleton.elim _ _
    subst dh
    let : DecidableRel Hᶜ.Adj := Classical.decRel _
    obtain ⟨σ⟩ := dgs H (matrix_spectra u v c)
    let e := σ.toEquiv
    have perm := (conjugates_iff (G := G) (H := H) e).mpr (fun _ _ => σ.map_adj_iff)
    have p := (perm_unit e)
    have first := (walk_transfer p.1 p.2 perm).2.1
    have second := (walk_transfer u v c).2.1
    have unit : IsUnit (ratMat (walkMatrix G))ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
      exact rational_walk_unit ctrl
    have eP : P = permutationArray e := unit.mul_left_cancel (second.trans first.symm)
    exact ⟨e,fun i j => congrArg (fun M => M i j) eP⟩
  intro all H h
  let : DecidableRel H.Adj := Classical.decRel _
  let : DecidableRel Hᶜ.Adj := Classical.decRel _
  obtain ⟨P,u,v,c⟩ := (fixed_graph hn ctrl).mp h
  obtain ⟨e,m⟩ := all P ⟨u,v,H,Classical.decRel _,c⟩
  have eq : P = permutationArray e := Matrix.ext m
  rw [eq] at c
  exact ⟨⟨e,fun {i j} => (conjugates_iff e).mp c i j⟩⟩

-- Eight-vertex matrices in the order 0,…,7. The first two are adjacency matrices.
def exA : IntMat 8 :=
  !![0,1,0,0,1,0,1,1;
     1,0,0,0,1,1,0,1;
     0,0,0,1,0,1,1,0;
     0,0,1,0,0,0,0,0;
     1,1,0,0,0,1,1,0;
     0,1,1,0,1,0,0,1;
     1,0,1,0,1,0,0,0;
     1,1,0,0,0,1,0,0]

def exB : IntMat 8 :=
  !![0,1,0,0,0,1,0,0;
     1,0,0,0,0,0,1,0;
     0,0,0,1,1,0,0,1;
     0,0,1,0,1,1,1,1;
     0,0,1,1,0,1,1,0;
     1,0,0,1,1,0,0,1;
     0,1,0,1,1,0,0,0;
     0,0,1,1,0,1,0,0]

def extwiceQ : IntMat 8 :=
  !![-1,1,1,1,0,0,0,0;
     1,-1,1,1,0,0,0,0;
     1,1,-1,1,0,0,0,0;
     1,1,1,-1,0,0,0,0;
     0,0,0,0,2,0,0,0;
     0,0,0,0,0,2,0,0;
     0,0,0,0,0,0,2,0;
     0,0,0,0,0,0,0,2]

def exW : IntMat 8 :=
  !![1,4,14,53,189,688,2474,8939;
     1,4,15,55,200,722,2609,9407;
     1,3,8,28,95,343,1222,4416;
     1,1,3,8,28,95,343,1222;
     1,4,15,54,195,704,2537,9156;
     1,4,14,50,180,648,2338,8426;
     1,3,11,37,135,479,1735,6233;
     1,3,12,43,158,569,2058,7421]

def exU : IntMat 8 :=
  !![1,0,0,0,0,0,0,0;
     1,0,-1,0,0,0,0,0;
     -1,1,0,0,0,0,0,0;
     0,1,0,0,-1,0,0,0;
     -2,3,1,0,0,-1,-1,0;
     -5,6,3,0,3,-4,-3,0;
     3,-5,-2,0,-2,4,1,1;
     -3,5,1,1,2,-2,-2,-2]

def exV : IntMat 8 :=
  !![1,-4,10,27,-58,40,12,8;
     0,1,-6,-13,37,-18,-6,-38;
     0,0,1,-2,-1,5,18,27;
     0,0,0,1,-5,-3,1,45;
     0,0,0,0,1,-3,-11,-16;
     0,0,0,0,0,1,-1,-16;
     0,0,0,0,0,0,1,1;
     0,0,0,0,0,0,0,1]

def exUinv : IntMat 8 :=
  !![1,0,0,0,0,0,0,0;
     1,0,1,0,0,0,0,0;
     1,-1,0,0,0,0,0,0;
     1,-3,7,16,-18,6,2,1;
     1,0,1,-1,0,0,0,0;
     1,0,0,-3,3,-1,0,0;
     1,-1,3,3,-4,1,0,0;
     1,-1,4,7,-8,3,1,0]

def exVinv : IntMat 8 :=
  !![1,4,14,53,189,688,2474,8939;
     0,1,6,25,94,345,1252,4523;
     0,0,1,2,11,34,135,468;
     0,0,0,1,5,18,72,251;
     0,0,0,0,1,3,14,50;
     0,0,0,0,0,1,1,15;
     0,0,0,0,0,0,1,-1;
     0,0,0,0,0,0,0,1]

def exWV : IntMat 8 :=
  !![1,0,0,0,0,0,0,0;
     1,0,1,0,0,0,0,0;
     1,-1,0,0,0,0,0,0;
     1,-3,7,16,-36,24,8,8;
     1,0,1,-1,0,0,0,0;
     1,0,0,-3,6,-4,0,0;
     1,-1,3,3,-8,4,0,0;
     1,-1,4,7,-16,12,4,0]

def exFactors : Fin 8 → ℤ := ![1,1,1,1,2,4,4,8]

def entry8 (M : IntMat 8) (i j : Fin 8) : ℤ := M i j

theorem int_ext8 {M N : IntMat 8} (e : ∀ i j : Fin 8, entry8 M i j = entry8 N i j) :
    M = N := Matrix.ext e

-- These integer products and the walk recurrence are checked by reduction.
theorem inv_left8 : exU * exUinv = 1 := by apply int_ext8; decide
theorem inv_right8 : exV * exVinv = 1 := by apply int_ext8; decide
theorem scaled_orth8 : extwiceQ * extwiceQᵀ = (4:ℤ) • (1 : IntMat 8) := by apply int_ext8; decide
theorem scaled_conj8 : exA * extwiceQ = extwiceQ * exB := by apply int_ext8; decide
theorem factor_right8 : exW * exV = exWV := by apply int_ext8; decide
theorem factor_left8 : exU * exWV = diagonal exFactors := by apply int_ext8; decide

theorem rows8 : extwiceQ *ᵥ (fun _ => 1) = (fun _ => 2) := by
  let f (i : Fin 8) : ℤ := (extwiceQ *ᵥ (fun _ => 1)) i
  exact funext (show ∀ i, f i = 2 by decide)

def graph8 (M : IntMat 8) : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j => entry8 M i j = 1

theorem graph8_spec (M : IntMat 8) [DecidableRel (graph8 M).Adj]
    (test : ∀ i j, entry8 M i j =
      if i ≠ j ∧ (entry8 M i j = 1 ∨ entry8 M j i = 1) then 1 else 0) :
    (graph8 M).adjMatrix ℤ = M := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  have t := test i j
  change _ = entry8 M i j
  split_ifs at t ⊢ <;> first | exact t.symm | contradiction

theorem exA_graph [DecidableRel (graph8 exA).Adj] : (graph8 exA).adjMatrix ℤ = exA :=
  graph8_spec exA (by decide)

theorem exB_graph [DecidableRel (graph8 exB).Adj] : (graph8 exB).adjMatrix ℤ = exB :=
  graph8_spec exB (by decide)

theorem ex_walk [DecidableRel (graph8 exA).Adj] : walkMatrix (graph8 exA) = exW := by
  have start : ∀ i : Fin 8, entry8 exW i 0 = 1 := by decide
  have step : ∀ (i : Fin 8) (k : Fin 7),
      entry8 (exA*exW) i k.castSucc = entry8 exW i k.succ := by decide
  have col (j : Fin 8) : exA^j.val *ᵥ (fun _ => 1) = exW.col j := by
    induction j using Fin.induction with
    | zero =>
      rw [Fin.val_zero,pow_zero,one_mulVec]
      exact funext fun i => (start i).symm
    | succ j ih =>
      rw [Fin.val_succ,pow_succ',← Matrix.mulVec_mulVec]
      change exA *ᵥ exA^j.castSucc.val *ᵥ (fun _ => 1) = _
      rw [ih]
      exact funext fun i => step i j
  ext i j
  unfold walkMatrix
  rw [exA_graph,col]
  rfl

noncomputable def witnessQ : Matrix (Fin 8) (Fin 8) ℚ := (1/2:ℚ) • ratMat extwiceQ

theorem witness_orth : witnessQ * witnessQᵀ = 1 := by
  unfold witnessQ
  rw [Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,← rat_transpose,← rat_product,
    scaled_orth8,rat_scale,show ratMat (1 : IntMat 8) = 1 from map_one _,smul_smul,smul_smul]
  norm_num

theorem witness_fix : witnessQ *ᵥ (fun _ => 1) = (fun _ => 1) := by
  let f := Int.castRingHom ℚ
  have eq : ratMat extwiceQ *ᵥ (fun _ => 1) = (fun _ => 2) := by
    funext i
    have a : (fun _ : Fin 8 => (1:ℚ)) = f ∘ (fun _ => 1) := by ext; simp
    rw [a]
    change (extwiceQ.map f *ᵥ (f ∘ (fun _ => 1))) i = _
    rw [← RingHom.map_mulVec,rows8]
    norm_num
  rw [witnessQ,smul_mulVec,eq]
  ext i
  norm_num

theorem witness_not_permutation : ¬ isPermMatrix witnessQ := by
  rintro ⟨e,h⟩
  have a : witnessQ 0 0 = -1/2 := by
    rw [witnessQ,Matrix.smul_apply,smul_eq_mul]
    have t : entry8 extwiceQ 0 0 = -1 := by decide
    change (1/2:ℚ) * (entry8 extwiceQ 0 0 : ℚ) = _
    rw [t]
    norm_num
  rw [h] at a
  split at a <;> norm_num at a

theorem witness_member [DecidableRel (graph8 exA).Adj] : inQGraph (graph8 exA) witnessQ := by
  let : DecidableRel (graph8 exB).Adj := Classical.decRel _
  have h : (graph8 exA).adjMatrix ℚ * witnessQ = witnessQ * (graph8 exB).adjMatrix ℚ := by
    rw [← rat_adj,← rat_adj (graph8 exB),exA_graph,exB_graph,witnessQ,
      Matrix.mul_smul,Matrix.smul_mul,← rat_product,← rat_product,scaled_conj8]
  refine ⟨witness_orth,witness_fix,graph8 exB,Classical.decRel _,?_⟩
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,mul_eq_one_comm.mp witness_orth,Matrix.one_mul]

theorem left_unit8 : IsUnit exU := ⟨⟨exU,exUinv,inv_left8,mul_eq_one_comm.mp inv_left8⟩,rfl⟩

theorem right_unit8 : IsUnit exV := ⟨⟨exV,exVinv,inv_right8,mul_eq_one_comm.mp inv_right8⟩,rfl⟩

theorem cert_eight : exU * exW * exV = diagonal exFactors := by
  rw [Matrix.mul_assoc,factor_right8,factor_left8]

theorem snf_eight : isSNF exW exFactors := by
  have inv {X Y : IntMat 8} (e : X * Y = 1) : |Y.det| = 1 :=
    Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det Y).mp
      ⟨⟨Y,X,mul_eq_one_comm.mp e,e⟩,rfl⟩)
  refine ⟨exUinv,exVinv,inv inv_left8,inv inv_right8,by decide,?_,?_⟩
  · intro i hi
    have d : ∀ j : Fin 7, exFactors j.castSucc ∣ exFactors j.succ := by decide
    exact d ⟨i.val,by omega⟩
  rw [← cert_eight,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mul_eq_one_comm.mp inv_left8,Matrix.one_mul,Matrix.mul_assoc,inv_right8,Matrix.mul_one]

theorem det_eight_nonzero : exW.det ≠ 0 := by
  have p : (diagonal exFactors).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => (show ∀ i, 0 < exFactors i by decide) i |>.ne'
  rw [← cert_eight,Matrix.det_mul,Matrix.det_mul] at p
  intro z; simp [z] at p

theorem rank_eight : rank2 exW = 4 := by
  let f := Int.castRingHom (ZMod 2)
  have unit {B : IntMat 8} (h : IsUnit B) : IsUnit (f.mapMatrix B).det := by
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).map f
  have a : f.mapMatrix (diagonal exFactors) = diagonal (fun i => (exFactors i : ZMod 2)) :=
    Matrix.diagonal_map (f := f) (map_zero _)
  have t := congrArg (fun B => (f.mapMatrix B).rank) cert_eight
  simp only [a,map_mul,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit right_unit8),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (unit left_unit8),Matrix.rank_diagonal] at t
  change (f.mapMatrix exW).rank = 4
  rw [t,Fintype.card_subtype]
  decide

theorem type3_eight : isSNFType3 exFactors 1 := by
  intro i
  have mid (i : Fin 8) (hl : 4 ≤ i.val) :
      ∃ r : ℕ, 1 ≤ r ∧ exFactors i = (2:ℤ)^r := by
    let p : Fin 8 → ℕ := ![1,1,1,1,1,2,2,3]
    refine ⟨p i, (show ∀ j, 1 ≤ p j by decide) i,?_⟩
    exact (show ∀ j : Fin 8, 4 ≤ j.val → exFactors j = (2:ℤ)^(p j) by decide) i hl
  refine ⟨(show ∀ j : Fin 8, j.val < (8+1)/2 → exFactors j = 1 by decide) i,
    fun h _ => mid _ h,?_⟩
  intro _ h
  simpa using mid i (by omega)

-- Equation (4) of Lemma 4.1 is not among the stated assumptions of Theorem 4.2.
-- In fact its inclusion fails on the second standard basis vector for this graph.
theorem fails_inclusion [DecidableRel (graph8 exA).Adj] :
    ∃ x : Fin 8 → ZMod 2,
      matHalfMod2 ((walkMatrix (graph8 exA))ᵀ * w1 (graph8 exA)) *ᵥ x = 0 ∧
      (walkMatrix (graph8 exA)).map (Int.castRingHom (ZMod 2)) *ᵥ x ≠ 0 := by
  let G := graph8 exA
  have col : (w1 G).col 1 = exW.col 2 := by
    rw [← ex_walk]
    rfl
  have val (i : Fin 8) : (exWᵀ * w1 G) i 1 = (exWᵀ * exW) i 2 :=
    congrArg (fun v => (exWᵀ *ᵥ v) i) col
  have even : ∀ i, entry8 (exWᵀ * exW) i 2 / 2 % 2 = 0 := by decide
  refine ⟨Pi.single 1 1,?_,?_⟩
  · rw [ex_walk,Matrix.mulVec_single_one]
    funext i
    change ((((exWᵀ * w1 G) i 1 / 2 : ℤ) : ZMod 2)) = 0
    rw [val,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [entry8] using Int.dvd_iff_emod_eq_zero.mpr (even i)
  rw [ex_walk,Matrix.mulVec_single_one]
  intro z
  have m : (entry8 exW 3 1 : ZMod 2) = 0 := congrFun z 3
  rw [show entry8 exW 3 1 = 1 by decide,Int.cast_one] at m
  exact one_ne_zero m

-- Theorem 4.2 as printed, with b = 1 and exponents 1, 2, 2, 3.
-- A nonpermutation orthogonal matrix fixes the all-ones vector and
-- intertwines the two adjacency matrices. Apply the proved Theorem 2.2.
theorem refute_claim_19 : ¬ Audit.A1681.claim_19 := by
  intro h
  let : DecidableRel (graph8 exA).Adj := Classical.decRel _
  have ctrl : isControllableGraph (graph8 exA) := by
    rw [isControllableGraph,ex_walk]; exact det_eight_nonzero
  have rk : rank2 (walkMatrix (graph8 exA)) = (8+1)/2 := by rw [ex_walk]; exact rank_eight
  have snf : isSNF (walkMatrix (graph8 exA)) exFactors := by rw [ex_walk]; exact snf_eight
  have dgs := h 8 (by decide) (graph8 exA) ctrl rk exFactors 1 snf squarefree_one type3_eight
  exact witness_not_permutation ((prove_claim_3 8 (by decide) (graph8 exA) ctrl).mp
    dgs witnessQ witness_member)

end Sub.S7931
