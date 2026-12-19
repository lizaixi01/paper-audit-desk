import Mathlib
import Audit.A1681

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7919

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

theorem snf_dvd {M : IntMat n} {d : Fin n → ℤ} (snf : isSNF M d)
    (i j : Fin n) (h : i ≤ j) : d i ∣ d j := by
  have chain := snf.choose_spec.choose_spec.2.2.2.1
  obtain ⟨j,hj⟩ := j
  change i.val ≤ j at h
  induction j with
  | zero =>
    have t : i = ⟨0,hj⟩ := Fin.ext (by change i.val = 0; omega)
    rw [t]
  | succ j ih =>
    rcases h.eq_or_lt with e|e
    · have t : i = ⟨j+1,hj⟩ := Fin.ext e
      rw [t]
    exact dvd_trans (ih (by omega) (by omega)) (chain ⟨j,by omega⟩ hj)

theorem level_clear_left {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (mem : inQGraph G Q) (lev : hasLevel Q l) (B : IntMat n) (z : ℤ)
    (h : B * (walkMatrix G)ᵀ = z • (1 : IntMat n)) : (l:ℤ) ∣ z := by
  obtain ⟨unit,fix,H,dh,conj⟩ := mem
  have t := (walk_transfer unit fix conj).2.1
  apply level_divides lev (B := B * (walkMatrix H)ᵀ)
  rw [rat_product,rat_transpose,← t,← Matrix.mul_assoc,← rat_transpose,← rat_product,h,rat_scale,
    show ratMat (1 : IntMat n) = 1 from map_one _,Matrix.smul_mul,Matrix.one_mul]

theorem divides_det {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (mem : inQGraph G Q) (lev : hasLevel Q l) : (l:ℤ) ∣ (walkMatrix G).det := by
  apply level_clear_left mem lev (walkMatrix G)ᵀ.adjugate
  rw [Matrix.adjugate_mul,Matrix.det_transpose]

-- Theorem 2.4. The last Smith factor clears the inverse of the walk matrix.
theorem prove_claim_5 : Audit.A1681.claim_5 := by
  intro n hn G dg _ Q l mem lev d snf
  let j : Fin n := ⟨n-1,by omega⟩
  have div (i) := snf_dvd snf i j (by simp [j,Fin.le_iff_val_le_val]; omega)
  choose t ht using div
  have scale : diagonal t * diagonal d = d j • (1 : IntMat n) := by
    rw [diagonal_mul_diagonal]
    ext r s
    by_cases e : r = s
    · subst s
      rw [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,zsmul_eq_mul,mul_one,
        Int.cast_id,mul_comm]
      exact (ht r).symm
    simp only [diagonal_apply_ne _ e,Matrix.smul_apply,Matrix.one_apply_ne e,smul_zero]
  obtain ⟨U,V,du,dv,_,_,eq⟩ := snf
  have iu : IsUnit Uᵀ.det := by rw [Matrix.det_transpose]; exact Int.isUnit_iff_abs_eq.mpr du
  have iv : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact Int.isUnit_iff_abs_eq.mpr dv
  apply level_clear_left mem lev (Uᵀ⁻¹ * diagonal t * Vᵀ⁻¹)
  rw [eq,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,
    Matrix.mul_assoc _ Vᵀ⁻¹,← Matrix.mul_assoc Vᵀ⁻¹ Vᵀ,Matrix.nonsing_inv_mul _ iv,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ⁻¹ (diagonal t),scale,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.nonsing_inv_mul _ iu]

theorem primitive_column {Z : IntMat n} (lev : hasLevel Q l)
    (scale : ratMat Z = (l:ℚ) • Q) {p : ℕ} (hp : 1 < p) (div : p ∣ l) :
    ∃ j i, ¬ (p:ℤ) ∣ Z i j := by
  by_contra! bad
  choose B b using bad
  obtain ⟨s,e⟩ := div
  let Y : IntMat n := Matrix.of fun i j => B j i
  have u : ratMat Y = ((s:ℤ) : ℚ) • Q := by
    ext i j
    have t : (Z i j : ℚ) = (l:ℚ)*Q i j := congrArg (fun A => A i j) scale
    rw [b j i,e] at t
    push_cast at t
    change (B j i : ℚ) = ((s:ℤ) : ℚ) * Q i j
    push_cast
    rw [mul_assoc] at t
    exact mul_left_cancel₀ (by exact_mod_cast (show p ≠ 0 by omega)) t
  have divides := Int.natCast_dvd_natCast.mp (level_divides lev u)
  have pos : 0 < l := lev.1.1
  have ps : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at e; omega
  have bigger : s < l := by rw [e]; exact lt_mul_of_one_lt_left ps hp
  exact bigger.not_ge (Nat.le_of_dvd ps divides)

theorem scaled_walk {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (unit : Q*Qᵀ = 1) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1))
    (conj : Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ)
    {Z : IntMat n} (scale : ratMat Z = (l:ℚ) • Q) :
    (walkMatrix G)ᵀ * Z = (l:ℤ) • (walkMatrix H)ᵀ ∧
    ∀ k : ℕ, Zᵀ * (G.adjMatrix ℤ)^k * Z = ((l:ℤ)^2) • (H.adjMatrix ℤ)^k := by
  obtain ⟨_,e,s⟩ := walk_transfer unit fix conj
  constructor
  · apply ratMat_inj
    rw [rat_product,rat_transpose,scale,Matrix.mul_smul,e,rat_scale,rat_transpose]
    simp
  intro k
  apply ratMat_inj
  rw [rat_product,rat_product,rat_transpose,rat_power,rat_adj,scale,transpose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc Qᵀ,
    ← (s.pow_right k).eq,← Matrix.mul_assoc Qᵀ Q,mul_eq_one_comm.mp unit,
    Matrix.one_mul,rat_scale,rat_power,rat_adj]
  simp [pow_two]

theorem form_mod_four (M : IntMat n) (h : M.IsSymm) (x y : Fin n → ℤ) :
    (x + (2:ℤ) • y) ⬝ᵥ M *ᵥ (x + (2:ℤ) • y) =
      x ⬝ᵥ M *ᵥ x + 4 * (x ⬝ᵥ M *ᵥ y + y ⬝ᵥ M *ᵥ y) := by
  have e : y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h.eq,dotProduct_comm]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,e]
  ring

-- Lemma 3.1. Reduce a primitive integral column modulo 2. Symmetry
-- ensures that changing the lift preserves the quadratic form modulo 4.
theorem prove_claim_8 : Audit.A1681.claim_8 := by
  intro n _ G dg _
  rintro ⟨Q,l,mem,lev,even⟩
  obtain ⟨Z,scale⟩ := level_matrix lev
  obtain ⟨j,i,odd⟩ := primitive_column lev scale (by decide : 1 < 2) even
  obtain ⟨unit,fix,H,dh,conj⟩ := mem
  obtain ⟨walk,form⟩ := scaled_walk unit fix conj scale
  let u := fun i => Z i j % 2
  let y := fun i => Z i j / 2
  have lift : (fun i => Z i j) = u + (2:ℤ) • y := by
    funext i; exact (Int.emod_add_mul_ediv _ _).symm
  have l2 : (l:ℤ) % 2 = 0 := by omega
  refine ⟨u,fun r => by unfold u; omega,⟨i,?_⟩,?_,?_⟩
  · rw [Int.dvd_iff_emod_eq_zero] at odd
    norm_num at odd
    unfold u; omega
  · intro k _
    have t := congrArg (fun B => B j j) (form k)
    rw [Matrix.mul_assoc] at t
    change (fun i => Z i j) ⬝ᵥ ((G.adjMatrix ℤ)^k *ᵥ (fun i => Z i j)) =
      (l:ℤ)^2 * ((H.adjMatrix ℤ)^k) j j at t
    rw [lift,form_mod_four _ (G.isSymm_adjMatrix.pow k)] at t
    obtain ⟨s,ls⟩ := Int.dvd_iff_emod_eq_zero.mpr l2
    rw [ls,show (2*s)^2 = 4*(s^2) by ring,mul_assoc] at t
    omega
  intro r
  have t : ((walkMatrix G)ᵀ *ᵥ (fun i => Z i j)) r = (l:ℤ) * (walkMatrix H) j r :=
    congrArg (fun B => B r j) walk
  rw [lift,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at t
  obtain ⟨s,ls⟩ := Int.dvd_iff_emod_eq_zero.mpr l2
  rw [ls,mul_assoc] at t
  omega

variable {K : Type} [Field K]
abbrev SqMat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

-- A nonzero cofactor makes the nullspace at most one-dimensional.
theorem thin_kernel {M : SqMat K n} (nz : M.adjugate ≠ 0)
    {x : Fin n → K} (ne : x ≠ 0) (mx : M *ᵥ x = 0)
    {y : Fin n → K} (my : M *ᵥ y = 0) : ∃ c : K, y = c • x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let L := M.updateCol i (Pi.single j 1)
  have unit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    unfold L
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single_one]
    exact hj
  have unique (z : Fin n → K) (h : M *ᵥ z = 0) (p : z i = 0) : z = 0 := by
    have e : L *ᵥ z = M *ᵥ z := by
      funext u
      rw [mulVec,mulVec,dotProduct,dotProduct]
      apply Finset.sum_congr rfl
      intro v _
      by_cases d : v = i
      · simp [d,p]
      simp [L,Matrix.updateCol_ne d]
    exact Matrix.mulVec_injective_iff_isUnit.mpr unit (e.trans (h.trans (mulVec_zero L).symm))
  have xi : x i ≠ 0 := fun t => ne (unique x mx t)
  refine ⟨y i / x i,sub_eq_zero.mp (unique _ ?_ ?_)⟩
  · rw [mulVec_sub,mulVec_smul,mx,my,smul_zero,sub_zero]
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ xi,sub_self]

theorem eigen_collapse {A B W T : SqMat K n} (sing : T.det = 0)
    (nz : W * T.adjugate ≠ 0)
    (c : A * (W*T.adjugate) = (W*T.adjugate) * B) :
    ∃ r : K, A * (W*T.adjugate) = r • (W*T.adjugate) := by
  let L := W * T.adjugate
  have nonzero : T.adjugate ≠ 0 := by intro e; simp [e] at nz
  obtain ⟨j,hj⟩ : ∃ j, L *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra! no
    apply nz
    apply Matrix.ext_of_mulVec_single
    intro i; rw [zero_mulVec]; exact no i
  let v := T.adjugate *ᵥ Pi.single j 1
  have ne : v ≠ 0 := by
    intro e
    apply hj
    unfold L
    unfold v at e
    rw [← Matrix.mulVec_mulVec,e,Matrix.mulVec_zero]
  have zero (u : Fin n → K) : T *ᵥ T.adjugate *ᵥ u = 0 := by
    rw [mulVec_mulVec,Matrix.mul_adjugate,sing,zero_smul,zero_mulVec]
  have prop (u : Fin n → K) : ∃ a : K, L *ᵥ u = a • (L *ᵥ Pi.single j 1) := by
    obtain ⟨a,e⟩ := thin_kernel nonzero ne (zero _) (zero u)
    unfold L
    exact ⟨a,by rw [← mulVec_mulVec,← mulVec_mulVec,e,mulVec_smul]⟩
  obtain ⟨a,e⟩ := prop (B *ᵥ Pi.single j 1)
  rw [mulVec_mulVec,show L * B = A * L from c.symm,← mulVec_mulVec] at e
  refine ⟨a,?_⟩
  change A * L = a • L
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨b,t⟩ := prop (Pi.single i 1)
  rw [← mulVec_mulVec,smul_mulVec,t,mulVec_smul,e,smul_comm]

def Shifted (A W : SqMat K (n+1)) : Prop :=
  ∀ z : Fin (n+1) → K, z (Fin.last n) = 0 →
    A *ᵥ (W *ᵥ z) = W *ᵥ (fun i => z (i-1))

theorem shift_columns {A W : SqMat K (n+1)}
    (cols : ∀ i j, j.val+1 < n+1 → (A*W) i j = W i (j+1)) : Shifted A W := by
  intro z hz
  rw [Matrix.mulVec_mulVec]
  funext i
  simp only [mulVec,dotProduct]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight 1)]
  apply Finset.sum_congr rfl
  intro j _
  change (A*W) i j * z j = W i (j+1) * z (j+1-1)
  rw [add_sub_cancel_right]
  by_cases bound : j.val+1 < n+1
  · rw [cols _ _ bound]
  have e : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e,hz,mul_zero,mul_zero]

theorem walk_shift (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (f : ℤ →+* K) :
    Shifted (f.mapMatrix (G.adjMatrix ℤ)) (f.mapMatrix (walkMatrix G)) := by
  apply shift_columns
  intro i j h
  rw [← map_mul]
  apply congrArg f
  change (G.adjMatrix ℤ *ᵥ (G.adjMatrix ℤ)^j.val *ᵥ (fun _ => 1)) i =
      ((G.adjMatrix ℤ)^(j+1).val *ᵥ (fun _ => 1)) i
  rw [Matrix.mulVec_mulVec,← pow_succ',Fin.val_add_one_of_lt' h]

theorem no_last {A B W T : SqMat K (n+1)} (a : Shifted A W) (b : Shifted B T)
    (both : ∀ z, W *ᵥ z = 0 → T *ᵥ z = 0 → z = 0)
    {r : K} {z : Fin (n+1) → K} (last : z (Fin.last n) = 0)
    (e : A *ᵥ W *ᵥ z = r • (W *ᵥ z)) (f : B *ᵥ T *ᵥ z = r • (T *ᵥ z)) : z = 0 := by
  have q : (fun i => z (i-1)) = r • z := by
    apply sub_eq_zero.mp
    apply both
    · rw [mulVec_sub,mulVec_smul,← a z last,e,sub_self]
    rw [mulVec_sub,mulVec_smul,← b z last,f,sub_self]
  funext i
  induction i using Fin.reverseInduction with
  | last => exact last
  | cast i ih =>
    have s : i.succ - 1 = i.castSucc := by
      rw [sub_eq_iff_eq_add]
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by simp)]
      rfl
    have t : z (i.succ - 1) = r * z i.succ := congrFun q i.succ
    change z i.succ = 0 at ih
    rw [s,ih,mul_zero] at t
    exact t

theorem cannot_share {A B W T : SqMat K (n+1)} (a : Shifted A W) (b : Shifted B T)
    {x y : Fin (n+1) → K} {r : K} (adj : W.adjugate ≠ 0)
    (wx : W *ᵥ x ≠ 0) (tx : T *ᵥ x = 0) (wy : W *ᵥ y = 0) (ty : T *ᵥ y ≠ 0)
    (e : A *ᵥ W *ᵥ x = r • (W *ᵥ x)) (f : B *ᵥ T *ᵥ y = r • (T *ᵥ y)) : False := by
  have yn : y ≠ 0 := by intro z; simp [z] at ty
  have both (z) (h : W *ᵥ z = 0) (l : T *ᵥ z = 0) : z = 0 := by
    obtain ⟨c,rfl⟩ := thin_kernel adj yn wy h
    rw [mulVec_smul] at l
    rw [(smul_eq_zero.mp l).resolve_right ty,zero_smul]
  let j := Fin.last n
  let z := y j • x - x j • y
  have last : z j = 0 := by simp [z,mul_comm]
  have zero : z = 0 := by
    apply no_last a b both (r := r) last
    · simp only [z,mulVec_sub,mulVec_smul,wy,smul_zero,sub_zero,e]
      rw [smul_comm]
    simp only [z,mulVec_sub,mulVec_smul,tx,smul_zero,zero_sub,mulVec_neg,f,smul_neg]
    rw [smul_comm]
  have kill : W *ᵥ z = 0 := by rw [zero,Matrix.mulVec_zero]
  unfold z at kill
  rw [mulVec_sub,mulVec_smul,mulVec_smul,wy,smul_zero,sub_zero] at kill
  have ylast := (smul_eq_zero.mp kill).resolve_right wx
  exact yn (no_last a b both ylast (r := r) (by rw [wy,mulVec_zero,smul_zero]) f)

-- The two walk matrices cannot have different one-dimensional kernels
-- carrying the same eigenvalue. Their shared shift would then have an
-- eigenvector with vanishing final coordinate.
theorem cross_zero {A B W T : SqMat K (n+1)}
    (a : Shifted A W) (b : Shifted B T) (sym : Bᵀ = B)
    (dw : W.det = 0) (dt : T.det = 0)
    (c : A * (W*T.adjugate) = (W*T.adjugate) * B)
    {t : K} (ne : t ≠ 0) (eq : T*W.adjugate = t • (W*T.adjugate)ᵀ) :
    W*T.adjugate = 0 := by
  by_contra nz
  obtain ⟨r,re⟩ := eigen_collapse dt nz c
  have te : B * (T*W.adjugate) = r • (T*W.adjugate) := by
    have e := congrArg Matrix.transpose (c.symm.trans re)
    rw [Matrix.transpose_mul,sym,Matrix.transpose_smul] at e
    rw [eq,Matrix.mul_smul,e,smul_comm]
  obtain ⟨i,h⟩ := Function.ne_iff.mp nz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have entry : (T*W.adjugate) j i ≠ 0 := by
    rw [eq,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
    exact mul_ne_zero ne hj
  have nzW : W.adjugate ≠ 0 := by intro e; simp [e] at entry
  let u : Fin (n+1) → K := Pi.single i (1 : K)
  let v : Fin (n+1) → K := Pi.single j (1 : K)
  apply cannot_share a b (x := T.adjugate *ᵥ v) (y := W.adjugate *ᵥ u) (r := r) nzW
  · rw [Matrix.mulVec_mulVec,show v = Pi.single j (1:K) from rfl,mulVec_single_one]
    intro e; exact hj (congrFun e i)
  · rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,dt,zero_smul,zero_mulVec]
  · rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,dw,zero_smul,zero_mulVec]
  · rw [Matrix.mulVec_mulVec,show u = Pi.single i (1:K) from rfl,mulVec_single_one]
    intro e; exact entry (congrFun e j)
  · rw [mulVec_mulVec v W,mulVec_mulVec,re,smul_mulVec]
  rw [mulVec_mulVec u T,mulVec_mulVec,te,smul_mulVec]

theorem integral_cross {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (unit : Q*Qᵀ = 1) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1))
    (conj : Qᵀ * G.adjMatrix ℚ * Q = H.adjMatrix ℚ) :
    let W := walkMatrix G
    let T := walkMatrix H
    (T.det = W.det ∨ T.det = -W.det) ∧
    ratMat (W*T.adjugate) = (T.det : ℚ) • Q ∧
    ratMat (T*W.adjugate) = (W.det : ℚ) • Qᵀ ∧
    G.adjMatrix ℤ * (W*T.adjugate) = (W*T.adjugate) * H.adjMatrix ℤ := by
  obtain ⟨u,v,h⟩ := walk_transfer unit fix conj
  let W := walkMatrix G
  let T := walkMatrix H
  have v' : Qᵀ * ratMat W = ratMat T := by
    rw [show W = walkMatrix G from rfl,← u,← Matrix.mul_assoc,mul_eq_one_comm.mp unit,
      Matrix.one_mul]
  have cross {P : Matrix (Fin n) (Fin n) ℚ} {M N : IntMat n}
      (p : P * ratMat M = ratMat N) :
      ratMat (N*M.adjugate) = (M.det : ℚ) • P := by
    rw [rat_product,← p,Matrix.mul_assoc,← rat_product,Matrix.mul_adjugate,rat_scale,
      show ratMat (1 : IntMat n) = 1 from map_one _,Matrix.mul_smul,Matrix.mul_one]
  have t : ratMat (W*T.adjugate) = (T.det : ℚ) • Q := cross u
  refine ⟨?_,t,cross v',?_⟩
  · have gram : ratMat (Wᵀ * W) = ratMat (Tᵀ * T) := by
      rw [rat_product,rat_product,rat_transpose,rat_transpose]
      unfold W T
      conv_lhs => rhs; rw [← u]
      rw [← Matrix.mul_assoc,v]
    have e := congrArg Matrix.det (ratMat_inj gram)
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_transpose,← pow_two,
      ← pow_two] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e.symm
  apply ratMat_inj
  unfold W T at t
  rw [rat_product,rat_product _ (H.adjMatrix ℤ),rat_adj,rat_adj,t,Matrix.mul_smul,Matrix.smul_mul,h.eq]

theorem cross_reduction {G H : SimpleGraph (Fin (n+1))}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : ℤ →+* K)
    (zero : f (walkMatrix G).det = 0)
    (P : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (orth : P*Pᵀ = 1)
    (fix : P *ᵥ (fun _ => 1) = (fun _ => 1))
    (conj : Pᵀ * G.adjMatrix ℚ * P = H.adjMatrix ℚ) :
    f.mapMatrix (walkMatrix G * (walkMatrix H).adjugate) = 0 := by
  let W := walkMatrix G
  let T := walkMatrix H
  obtain ⟨sign,x,y,c⟩ := integral_cross orth fix conj
  have rel : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ T*W.adjugate = t • (W*T.adjugate)ᵀ := by
    rcases sign with e|e
    · refine ⟨1,Or.inl rfl,ratMat_inj ?_⟩
      unfold W T
      rw [one_smul,y,rat_transpose,x,e,Matrix.transpose_smul]
    refine ⟨-1,Or.inr rfl,ratMat_inj ?_⟩
    unfold W T
    rw [rat_scale,y,rat_transpose,x,e,Matrix.transpose_smul]
    simp
  obtain ⟨t,pm,e⟩ := rel
  have nz : f t ≠ 0 := by rcases pm with rfl|rfl <;> simp
  have zt : f (walkMatrix H).det = 0 := by
    rcases sign with a|a
    · rw [a,zero]
    rw [a,map_neg,zero,neg_zero]
  rw [map_mul,RingHom.map_adjugate]
  refine cross_zero (walk_shift G f) (walk_shift H f) ?_
    (by rwa [← RingHom.map_det]) (by rwa [← RingHom.map_det]) ?_ nz ?_
  · change f.mapMatrix (H.adjMatrix ℤ)ᵀ = _
    rw [H.isSymm_adjMatrix.eq]
  · simpa only [map_mul,RingHom.map_adjugate] using congrArg f.mapMatrix c
  rw [← RingHom.map_adjugate,← RingHom.map_adjugate,← map_mul,← map_mul]
  unfold W T at e
  rw [e]
  rcases pm with rfl|rfl
  · rw [one_smul,map_one,one_smul]; rfl
  rw [neg_one_smul,map_neg,map_neg,map_one,neg_one_smul]
  rfl

-- The cleared matrix cannot vanish modulo a prime divisor of the level
-- unless the clearing integer is divisible by its square.
theorem twice_divides {p : ℕ} (hp : Nat.Prime p) (lev : hasLevel Q l) (pl : p ∣ l)
    {M : IntMat n} {t : ℤ} (s : ratMat M = (t:ℚ) • Q)
    (z : (Int.castRingHom (ZMod p)).mapMatrix M = 0) : (p:ℤ)^2 ∣ t := by
  have h := dvd_trans (Int.natCast_dvd_natCast.mpr pl) (level_divides lev s)
  obtain ⟨d,hd⟩ := h
  have div (i j) : (p:ℤ) ∣ M i j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun B => B i j) z)
  choose b hb using div
  let B : IntMat n := Matrix.of b
  have mat : ratMat B = (d:ℚ) • Q := by
    ext i j
    have a : (M i j : ℚ) = (t:ℚ)*Q i j := congrArg (fun A => A i j) s
    rw [hb,hd] at a
    push_cast at a
    rw [mul_assoc] at a
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0) a
  rw [hd,pow_two]
  exact mul_dvd_mul_left _ (dvd_trans (Int.natCast_dvd_natCast.mpr pl) (level_divides lev mat))

-- Theorem 2.5. A simple prime divisor of det W cannot occur in the level.
theorem prove_claim_6 : Audit.A1681.claim_6 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    intro G dg _ Q l p mem lev hp _ div no pl
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨orth,fix,H,dh,conj⟩ := mem
    let f := Int.castRingHom (ZMod p)
    have z : f (walkMatrix G).det = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
    have mat := cross_reduction f z Q orth fix conj
    obtain ⟨e,t,_⟩ := integral_cross orth fix conj
    have bad := twice_divides hp lev pl t mat
    rcases e with e|e <;> rw [e] at bad
    · exact no bad
    exact no (dvd_neg.mp bad)

-- Theorem 2.6. Away from 2 all prime divisors are simple.
theorem prove_claim_7 : Audit.A1681.claim_7 := by
  intro n hn G dg family Q l mem lev
  obtain ⟨ctrl,b,_,sq,det⟩ := family
  refine ⟨l.primeFactorsList.length,Nat.eq_prime_pow_of_unique_prime_dvd
    (Nat.ne_of_gt lev.1.1) ?_⟩
  intro p hp pl
  by_contra ne
  have big : 2 < p := by have := hp.two_le; omega
  have div := dvd_trans (Int.natCast_dvd_natCast.mpr pl) (divides_det mem lev)
  apply prove_claim_6 n hn G ctrl Q l p mem lev hp big div _ pl
  intro p2
  rw [det] at p2
  have ip : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have cop : IsCoprime (p:ℤ) 2 := ip.irreducible.coprime_iff_not_dvd.mpr (by
    intro d
    have t : p ∣ 2 := Int.natCast_dvd_natCast.mp d
    exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp t))
  have d : (p:ℤ)^2 ∣ b := cop.pow.dvd_of_dvd_mul_left p2
  rw [pow_two] at d
  exact ip.not_isUnit (sq _ d)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem symmetric_even (f : Fin n → Fin n → ℤ)
    (sym : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0) :
    Even (∑ i, ∑ j, f i j) := by
  let g := fun i j => if i < j then f i j else 0
  have split (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with a|a|a
    · simp [g,a,a.not_gt]
    · subst j; simp [g,diag]
    simp [g,a,a.not_gt,sym i j]
  refine ⟨∑ i, ∑ j, g i j,?_⟩
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => split i j

theorem parity_trace (k : ℕ) : Even (G.adjMatrix ℤ ^ (k+1)).trace := by
  rw [pow_succ',Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply symmetric_even
  · intro i j
    rw [(G.isSymm_adjMatrix (α := ℤ)).apply i j,
      ((G.isSymm_adjMatrix (α := ℤ)).pow k).apply i j]
  intro i
  simp

-- Lemma 3.2. The total number of walks of positive length is even.
theorem even_walks : ∀ (n : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∀ l : ℕ, 1 ≤ l → Even ((fun _ => (1:ℤ)) ⬝ᵥ
      (G.adjMatrix ℤ ^ l *ᵥ (fun _ => (1:ℤ)))) := by
  intro n _ G dg l hl
  cases l with
  | zero => omega
  | succ k =>
    let M := G.adjMatrix ℤ ^ (k+1)
    have h : M.IsSymm := G.isSymm_adjMatrix.pow _
    have off : Even (∑ i, ∑ j, (M i j - if j=i then M i i else 0)) := by
      apply symmetric_even
      · intro i j
        by_cases e : i = j
        · subst j; rfl
        simp [e,Ne.symm e,h.apply i j]
      intro i; simp
    have diag : Even M.trace := parity_trace G k
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at off
    have t := off.add diag
    change Even ((∑ i, ∑ j, M i j) - (∑ i, M i i) + (∑ i, M i i)) at t
    rw [sub_add_cancel] at t
    simpa [dotProduct,Matrix.mulVec,M] using t

theorem gram_moment (i j : Fin n) :
    ((walkMatrix G)ᵀ * walkMatrix G) i j =
      (fun _ => (1:ℤ)) ⬝ᵥ G.adjMatrix ℤ ^ (i.val+j.val) *ᵥ (fun _ => 1) := by
  let u := fun _ : Fin n => (1:ℤ)
  let A := G.adjMatrix ℤ
  change (A^i.val *ᵥ u) ⬝ᵥ (A^j.val *ᵥ u) = u ⬝ᵥ (A^(i.val+j.val) *ᵥ u)
  rw [pow_add,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec u (A^i.val),← Matrix.mulVec_transpose,
    Matrix.transpose_pow,show Aᵀ = A from G.isSymm_adjMatrix]

theorem gram_even (hn : 1 ≤ n) (i j : Fin n) (h : Even n ∨ i.val+j.val ≠ 0) :
    Even (((walkMatrix G)ᵀ * walkMatrix G) i j) := by
  rw [gram_moment]
  by_cases zero : i.val+j.val = 0
  · have even := h.resolve_right (not_not.mpr zero)
    rw [zero,pow_zero,one_mulVec]
    simpa [dotProduct] using even
  exact even_walks n hn G _ (by omega)

abbrev modTwo := Int.castRingHom (ZMod 2)
abbrev reduceMat (M : IntMat n) := modTwo.mapMatrix M
abbrev reduceVec (v : Fin n → ℤ) := modTwo ∘ v
def liftVec (v : Fin n → ZMod 2) : Fin n → ℤ := fun i => (v i).val

theorem lift_inverse (v : Fin n → ZMod 2) : reduceVec (liftVec v) = v := by
  funext i
  change ((↑(v i).val : ℤ) : ZMod 2) = _
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem reduce_apply (M : IntMat n) (u : Fin n → ℤ) :
    reduceVec (M *ᵥ u) = reduceMat M *ᵥ reduceVec u :=
  funext fun i => modTwo.map_mulVec M u i

theorem reduce_zero (u : Fin n → ℤ) :
    reduceVec u = 0 ↔ ∀ i, (2:ℤ) ∣ u i := by
  constructor
  · intro e i
    have h : (u i : ZMod 2) = 0 := congrFun e i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  intro e
  funext i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u i) 2).mpr (by simpa using e i)

def keep (j : Fin n) := Even n ∨ j.val ≠ 0

noncomputable def scaleD (n : ℕ) : IntMat n :=
  diagonal fun j => if keep j then 1 else 2

noncomputable def halfGram : IntMat n :=
  let W := walkMatrix G
  Matrix.of fun i j => if keep j then (Wᵀ*W) i j / 2 else (Wᵀ*W) i j

theorem scale_entry (M : IntMat n) (i j) :
    (M * scaleD n) i j = M i j * (if keep j then 1 else 2) := Matrix.mul_diagonal _ _ _ _

theorem scaled_halves (hn : 1 ≤ n) :
    (walkMatrix G)ᵀ * (walkMatrix G * scaleD n) = (2:ℤ) • halfGram G := by
  ext i j
  rw [← Matrix.mul_assoc,scale_entry,Matrix.smul_apply,zsmul_eq_mul,Int.cast_id]
  by_cases a : keep j
  · have h := gram_even G hn i j (a.imp_right (by omega))
    rw [ite_eq_left a,mul_one]
    simp only [halfGram,Matrix.of_apply,a,ite_true]
    exact (Int.mul_ediv_cancel' (even_iff_two_dvd.mp h)).symm
  simp [halfGram,a,mul_comm]

theorem scale_det (hn : 1 ≤ n) : (scaleD n).det = (2:ℤ)^(n%2) := by
  rw [scaleD,Matrix.det_diagonal]
  rcases Nat.even_or_odd n with h|h
  · simp [keep,h,Nat.even_iff.mp h]
  let z : Fin n := ⟨0,hn⟩
  rw [Finset.prod_eq_single z]
  · simp [keep,z,Nat.odd_iff.mp h,Nat.not_even_iff_odd.mpr h]
  · intro j _ ne
    have nz : j.val ≠ 0 := fun p => ne (Fin.ext p)
    simp [keep,nz]
  simp

theorem half_injective (hn : 1 ≤ n) (fam : inFamilyF G) :
    Function.Injective (reduceMat (halfGram G)).mulVec := by
  obtain ⟨_,b,odd,_,e⟩ := fam
  have t := congrArg Matrix.det (scaled_halves G hn)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,scale_det hn,e,
    ← Int.cast_smul_eq_zsmul ℤ,Int.cast_id,Matrix.det_smul,Fintype.card_fin] at t
  have m : (halfGram G).det = b^2 := by
    apply mul_left_cancel₀ (show (2:ℤ)^n ≠ 0 by positivity)
    rw [← t]
    calc
      _ = ((2:ℤ)^(n/2) * (2:ℤ)^(n/2) * 2^(n%2)) * b^2 := by ring
      _ = _ := by rw [← pow_add,← pow_add,show n/2+n/2+n%2 = n by omega]
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,← RingHom.map_det,m,map_pow]
  apply pow_ne_zero
  change (b : ZMod 2) ≠ 0
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using odd

theorem normalized_range (hn : 1 ≤ n) (fam : inFamilyF G)
    (u : Fin n → ZMod 2) (hu : (reduceMat (walkMatrix G))ᵀ *ᵥ u = 0) :
    ∃ z, reduceMat (walkMatrix G) *ᵥ z = u := by
  let W := walkMatrix G
  let D := W * scaleD n
  let L := (reduceMat D).mulVecLin
  let B := (reduceMat (halfGram G)).mulVecLin
  let M := (reduceMat W)ᵀ.mulVecLin
  have rel : Wᵀ * D = (2:ℤ) • halfGram G := scaled_halves G hn
  have lift (x : Fin n → ZMod 2) (hx : L x = 0) :
      B x ∈ LinearMap.range M := by
    let y := liftVec x
    have e : reduceVec (D *ᵥ y) = 0 := by
      rw [reduce_apply,lift_inverse]; exact hx
    choose t ht using (reduce_zero _).mp e
    have s : D *ᵥ y = (2:ℤ) • t := funext ht
    have h : Wᵀ *ᵥ t = halfGram G *ᵥ y := by
      apply smul_right_injective _ (by norm_num : (2:ℤ) ≠ 0)
      change (2:ℤ) • (Wᵀ *ᵥ t) = _
      rw [← Matrix.mulVec_smul,← s,Matrix.mulVec_mulVec,rel,Matrix.smul_mulVec]
    refine ⟨reduceVec t,?_⟩
    change reduceMat Wᵀ *ᵥ reduceVec t = _
    rw [← reduce_apply,h,reduce_apply,lift_inverse]
    rfl
  let K := LinearMap.ker L
  let F := B.comp K.subtype
  have small : LinearMap.range F ≤ LinearMap.range M := by
    rintro _ ⟨x,rfl⟩
    exact lift x.val x.property
  have inject : Function.Injective F := fun _ _ e => Subtype.ext (half_injective G hn fam e)
  have a := Submodule.finrank_mono small
  rw [LinearMap.finrank_range_of_inj inject] at a
  have p := LinearMap.finrank_range_add_finrank_ker L
  have q := LinearMap.finrank_range_add_finrank_ker M
  have inclusion : LinearMap.range L ≤ LinearMap.ker M := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change reduceMat Wᵀ *ᵥ reduceMat D *ᵥ x = 0
    rw [Matrix.mulVec_mulVec,show reduceMat Wᵀ * reduceMat D = reduceMat (Wᵀ*D) from
      (map_mul _ _ _).symm,rel]
    have z : reduceMat ((2:ℤ) • halfGram G) = 0 := by
      ext i j
      change (((2:ℤ) • halfGram G) i j : ZMod 2) = 0
      rw [Matrix.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_mul]
      rw [show ((2:ℤ) : ZMod 2) = 0 by decide,zero_mul]
    rw [z,Matrix.zero_mulVec]
  have equality : LinearMap.range L = LinearMap.ker M := by
    apply Submodule.eq_of_le_of_finrank_le inclusion
    change Module.finrank (ZMod 2) (LinearMap.ker L) ≤ _ at a
    omega
  have mem : u ∈ LinearMap.range L := by rw [equality]; exact hu
  obtain ⟨x,hx⟩ := mem
  refine ⟨reduceMat (scaleD n) *ᵥ x,?_⟩
  rw [Matrix.mulVec_mulVec,show reduceMat (walkMatrix G) * reduceMat (scaleD n) =
    reduceMat D from (map_mul _ _ _).symm]
  exact hx

noncomputable def binaryW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (walkMatrix G).map (Int.castRingHom (ZMod 2))

theorem gram_zero (hn : 1 ≤ n) (i j : Fin n) (h : Even n ∨ i.val+j.val ≠ 0) :
    ((binaryW G)ᵀ * binaryW G) i j = 0 := by
  let f := Int.castRingHom (ZMod 2)
  have e : (binaryW G)ᵀ * binaryW G = f.mapMatrix ((walkMatrix G)ᵀ * walkMatrix G) := by
    rw [map_mul]; rfl
  rw [e]
  change (((walkMatrix G)ᵀ * walkMatrix G) i j : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using even_iff_two_dvd.mp (gram_even G hn i j h)

-- Lemma 3.3. The binary Gram matrix has at most one nonzero entry.
theorem walk_rank : ∀ (n : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], rank2 (walkMatrix G) ≤ (n + 1) / 2 := by
  intro n hn G dg
  let W := binaryW G
  let z : Fin n := ⟨0,hn⟩
  let P := Wᵀ * W
  have e : P = vecMulVec (fun i => P i z) (fun j => if j=z then 1 else 0) := by
    ext i j
    rw [vecMulVec_apply]
    by_cases t : j = z
    · simp [t]
    have h : j.val ≠ 0 := fun e => t (Fin.ext e)
    simp [t,P,W,gram_zero G hn i j (Or.inr (by omega))]
  have b : P.rank ≤ 1 := e ▸ rank_vecMulVec_le _ _
  have r := rank_mul_ge Wᵀ W
  rw [rank_transpose,Fintype.card_fin] at r
  change W.rank + W.rank ≤ P.rank + n at r
  change W.rank ≤ (n+1)/2
  omega


open Matrix

variable {J₀ K₀ : Type} [Fintype J₀] [DecidableEq J₀] [Field K₀]

noncomputable def orbitSpan (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) (m : ℕ) :
    Submodule K₀ (J₀ → K₀) :=
  Submodule.span K₀ {u | ∃ r : ℕ, r < m ∧ A^r *ᵥ x = u}

theorem orbit_mem (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) {m r : ℕ} (h : r < m) :
    A^r *ᵥ x ∈ orbitSpan A x m := Submodule.subset_span ⟨r,h,rfl⟩

theorem orbit_jump (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) (m : ℕ) :
    orbitSpan A x m ≤ orbitSpan A x (m+1) ∧
    ∀ u ∈ orbitSpan A x m, A *ᵥ u ∈ orbitSpan A x (m+1) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    exact orbit_mem A x (by omega)
  change orbitSpan A x m ≤ (orbitSpan A x (m+1)).comap A.mulVecLin
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,rfl⟩
  change A *ᵥ A^r *ᵥ x ∈ orbitSpan A x (m+1)
  rw [Matrix.mulVec_mulVec,← pow_succ']
  exact orbit_mem A x (by omega)

theorem orbit_saturates (A : Matrix J₀ J₀ K₀) (x : J₀ → K₀) (m : ℕ)
    (le : m ≤ n) (bound : Module.finrank K₀ (orbitSpan A x n) ≤ m) :
    orbitSpan A x n ≤ orbitSpan A x m := by
  have mono : Monotone (orbitSpan A x) := monotone_nat_of_le_succ fun j => (orbit_jump A x j).1
  have growth (j : ℕ) : orbitSpan A x n ≤ orbitSpan A x j ∨
      j ≤ Module.finrank K₀ (orbitSpan A x j) := by
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      obtain ⟨inc,step⟩ := orbit_jump A x j
      rcases inc.eq_or_lt with e|lt
      · left
        apply Submodule.span_le.mpr
        rintro _ ⟨r,t,rfl⟩
        clear t
        induction r with
        | zero => exact orbit_mem _ _ (by omega)
        | succ r ind =>
          rw [pow_succ',← Matrix.mulVec_mulVec]
          exact step _ (e.symm ▸ ind)
      rcases ih with s|dim
      · exact Or.inl (s.trans inc)
      exact Or.inr (dim.trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  rcases growth m with h|dim
  · exact h
  exact (Submodule.eq_of_le_of_finrank_le (mono le) (bound.trans dim)).ge

theorem binary_col (i : Fin n) :
    (binaryW G).col i = reduceMat (G.adjMatrix ℤ)^i.val *ᵥ (fun _ => 1) := by
  funext j
  change modTwo (((G.adjMatrix ℤ)^i.val *ᵥ (fun _ => 1)) j) = _
  rw [RingHom.map_mulVec,Matrix.map_pow]
  rfl

theorem short_columns (hn : 1 ≤ n) (u : Fin n → ZMod 2)
    (mem : ∃ z, binaryW G *ᵥ z = u) :
    ∃ v : Fin n → ZMod 2, binaryW G *ᵥ v = u ∧ ∀ i, (n+1)/2 ≤ i.val → v i = 0 := by
  let A := reduceMat (G.adjMatrix ℤ)
  let e := fun _ : Fin n => (1 : ZMod 2)
  let W := binaryW G
  have range : LinearMap.range W.mulVecLin = orbitSpan A e n := by
    rw [Matrix.range_mulVecLin,orbitSpan]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,i.isLt,(binary_col G i).symm⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,binary_col G _⟩
  have bound : Module.finrank (ZMod 2) (orbitSpan A e n) ≤ (n+1)/2 := by
    rw [← range]
    exact walk_rank n hn G
  have s : u ∈ orbitSpan A e ((n+1)/2) := by
    apply orbit_saturates A e _ (by omega) bound
    rw [← range]
    exact mem
  clear mem
  induction s using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    let l : Fin n := ⟨j,by omega⟩
    refine ⟨Pi.single l 1,by rw [Matrix.mulVec_single_one,binary_col],?_⟩
    intro i hi
    exact Pi.single_eq_of_ne (show i ≠ l by intro h; subst i; change (n+1)/2 ≤ j at hi; omega) _
  | zero => exact ⟨0,Matrix.mulVec_zero _,fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨v,a,b⟩ := hx
    obtain ⟨w,c,d⟩ := hy
    exact ⟨v+w,by rw [mulVec_add,a,c],fun i h => by rw [Pi.add_apply,b i h,d i h,add_zero]⟩
  | smul r x _ h =>
    obtain ⟨v,a,b⟩ := h
    exact ⟨r • v,by rw [mulVec_smul,a],fun i h => by rw [Pi.smul_apply,b i h,smul_zero]⟩

theorem keep_forced (hn : 1 ≤ n) {v : Fin n → ZMod 2}
    (orth : (binaryW G)ᵀ *ᵥ binaryW G *ᵥ v = 0) (i : Fin n) (h : ¬keep i) : v i = 0 := by
  have e := congrFun orth i
  rw [mulVec_mulVec,mulVec,dotProduct,Finset.sum_eq_single i] at e
  · have nz : (((binaryW G)ᵀ * binaryW G) i i) ≠ 0 := by
      have z : i.val = 0 := by by_contra ne; exact h (Or.inr ne)
      have t : ((binaryW G)ᵀ * binaryW G) i i =
          ((((walkMatrix G)ᵀ * walkMatrix G) i i : ℤ) : ZMod 2) := by
        exact congrArg (fun M => M i i)
          (map_mul modTwo.mapMatrix (walkMatrix G)ᵀ (walkMatrix G)).symm
      rw [t,gram_moment,z,zero_add,pow_zero,one_mulVec,Ne,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro dv
      apply h
      left
      rw [even_iff_two_dvd]
      apply Int.natCast_dvd_natCast.mp
      simpa [dotProduct] using dv
    exact (mul_eq_zero.mp e).resolve_left nz
  · intro j _ ne
    have t : i.val+j.val ≠ 0 := by omega
    rw [gram_zero G hn _ _ (Or.inr t),zero_mul]
  simp

theorem fourth_diagonal (M : IntMat n) (sym : M.IsSymm)
    (off : ∀ i j, i ≠ j → Even (M i j)) (x : Fin n → ℤ) (bits : ∀ i, x i = 0 ∨ x i = 1) :
    4 ∣ (x ⬝ᵥ M *ᵥ x) - ∑ i, M i i * x i := by
  let f := fun i j => if i = j then (0:ℤ) else x i * M i j * x j / 2
  have t : Even (∑ i, ∑ j, f i j) := by
    apply symmetric_even
    · intro i j
      by_cases e : i = j
      · subst j; rfl
      simp only [f,ite_eq_right e,ite_eq_right (Ne.symm e),sym.apply i j]
      congr 1
      ring
    intro i; simp [f]
  have split (i j) : x i * (M i j * x j) =
      2 * f i j + if j=i then M i i * x i else 0 := by
    by_cases e : i = j
    · subst j
      rcases bits i with h|h <;> simp [f,h]
    have p : 2 ∣ x i * M i j * x j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (off i j e)) _) _
    rw [ite_eq_right (Ne.symm e),add_zero,show f i j = _ from ite_eq_right e,
      Int.mul_ediv_cancel' p,mul_assoc]
  have a : x ⬝ᵥ M *ᵥ x = 2 * (∑ i, ∑ j, f i j) + ∑ i, M i i * x i := by
    simp only [dotProduct,mulVec,Finset.mul_sum,split,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [a,add_sub_cancel_right]
  obtain ⟨b,hb⟩ := even_iff_two_dvd.mp t
  exact ⟨b,by rw [hb]; ring⟩

theorem moment_positive_length (hn : 1 ≤ n) (m : ℕ) (p : m ≠ 0) :
    Even ((fun _ => (1:ℤ)) ⬝ᵥ G.adjMatrix ℤ ^ m *ᵥ (fun _ => 1)) :=
  even_walks n hn G m (by omega)

theorem mixed_entry (k : ℕ) (i j : Fin n) :
    ((walkMatrix G)ᵀ * G.adjMatrix ℤ ^ k * walkMatrix G) i j =
      (fun _ => (1:ℤ)) ⬝ᵥ G.adjMatrix ℤ ^ (i.val+k+j.val) *ᵥ (fun _ => 1) := by
  let u := fun _ : Fin n => (1:ℤ)
  let A := G.adjMatrix ℤ
  rw [Matrix.mul_assoc]
  change (A^i.val *ᵥ u) ⬝ᵥ (A^k *ᵥ A^j.val *ᵥ u) = u ⬝ᵥ A^(i.val+k+j.val) *ᵥ u
  rw [pow_add,pow_add,← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec u (A^i.val),
    ← Matrix.mulVec_transpose,Matrix.transpose_pow,show Aᵀ = A from G.isSymm_adjMatrix]

theorem second_entry (i j : Fin n) :
    ((walkMatrix G)ᵀ * w1 G) i j =
      (fun _ => (1:ℤ)) ⬝ᵥ G.adjMatrix ℤ ^ (i.val+2*j.val) *ᵥ (fun _ => 1) := by
  let u := fun _ : Fin n => (1:ℤ)
  let A := G.adjMatrix ℤ
  change (A^i.val *ᵥ u) ⬝ᵥ (A^(2*j.val) *ᵥ u) = u ⬝ᵥ A^(i.val+2*j.val) *ᵥ u
  rw [pow_add,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec u (A^i.val),
    ← Matrix.mulVec_transpose,Matrix.transpose_pow,show Aᵀ = A from G.isSymm_adjMatrix]

theorem fourth_projection (hn : 1 ≤ n) (u : Fin n → ℤ)
    (zero : ∀ k : ℕ, k < n → (u ⬝ᵥ G.adjMatrix ℤ ^ k *ᵥ u) % 4 = 0)
    (z : Fin n → ZMod 2) (rep : binaryW G *ᵥ z = reduceVec u) (i : Fin n) :
    4 ∣ (((walkMatrix G)ᵀ * w1 G) *ᵥ liftVec z) i := by
  let W := walkMatrix G
  let x := liftVec z
  let A := G.adjMatrix ℤ ^ i.val
  have sym : A.IsSymm := G.isSymm_adjMatrix.pow _
  have h : reduceVec (u - W *ᵥ x) = 0 := by
    have d : reduceVec (u - W *ᵥ x) = reduceVec u - reduceVec (W *ᵥ x) := by
      funext r; exact map_sub modTwo _ _
    rw [d,reduce_apply,lift_inverse,← rep]
    exact sub_self _
  choose y hy using (reduce_zero _).mp h
  have e : u = W *ᵥ x + (2:ℤ) • y := by
    rw [add_comm,← sub_eq_iff_eq_add]
    exact funext hy
  have t := zero _ i.isLt
  change (u ⬝ᵥ A *ᵥ u) % 4 = 0 at t
  rw [e,form_mod_four A sym] at t
  have form : (4:ℤ) ∣ x ⬝ᵥ (Wᵀ * A * W) *ᵥ x := by
    rw [Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec x Wᵀ,
      ← Matrix.mulVec_transpose,Matrix.transpose_transpose]
    omega
  have mir : (Wᵀ * A * W).IsSymm := by
    rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      sym.eq,Matrix.mul_assoc]
  have off (a b) (ne : a ≠ b) : Even ((Wᵀ * A * W) a b) := by
    unfold W A
    rw [mixed_entry]
    exact moment_positive_length G hn _ (by omega)
  have bits (a) : x a = 0 ∨ x a = 1 := by
    have p := (z a).val_lt
    change ((z a).val : ℤ) = 0 ∨ ((z a).val : ℤ) = 1
    omega
  have v := fourth_diagonal _ mir off x bits
  have target : ((Wᵀ*w1 G) *ᵥ x) i = ∑ j, (Wᵀ*A*W) j j * x j := by
    rw [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    unfold W A
    rw [second_entry,mixed_entry,show i.val+2*j.val = j.val+i.val+j.val by omega]
  change 4 ∣ ((Wᵀ*w1 G) *ᵥ x) i
  rw [target]
  exact (dvd_sub_right form).mp v

def doubleAt (x : Fin n → ℤ) (j : Fin n) : Fin n → ℤ :=
  if h : 2*j.val < n then Pi.single ⟨2*j.val,h⟩ (x j) else 0

def stretch (x : Fin n → ℤ) := ∑ j, doubleAt x j

theorem stretch_at (x : Fin n → ℤ) (j : Fin n) (hj : 2*j.val < n) :
    stretch x ⟨2*j.val,hj⟩ = x j := by
  rw [stretch,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [doubleAt,hj]
  · intro k _ ne
    rw [doubleAt]
    split
    · next hk =>
      exact Pi.single_eq_of_ne (show (⟨2*j.val,hj⟩ : Fin n) ≠ ⟨2*k.val,hk⟩ by
        rw [Ne,Fin.ext_iff]; simp only; omega) _
    rfl
  simp

theorem stretch_gram (hn : 1 ≤ n) (x : Fin n → ℤ)
    (short : ∀ j, (n+1)/2 ≤ j.val → x j = 0) (avoid : ∀ j, ¬keep j → x j = 0)
    (i : Fin n) : (((walkMatrix G)ᵀ * w1 G) *ᵥ x) i = 2 * (halfGram G *ᵥ stretch x) i := by
  rw [stretch,Matrix.mulVec_sum,Finset.sum_apply,Finset.mul_sum]
  change (∑ j, ((walkMatrix G)ᵀ * w1 G) i j * x j) = _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 2*j.val < n
  · let l : Fin n := ⟨2*j.val,h⟩
    rw [doubleAt,dite_eq_left h,Matrix.mulVec_single,Pi.smul_apply,Matrix.col_apply]
    change _ = 2 * (halfGram G i l * x j)
    by_cases keepj : keep j
    · have kl : keep l := keepj.imp_right (by dsimp [l]; omega)
      have half : 2 * halfGram G i l = ((walkMatrix G)ᵀ * walkMatrix G) i l := by
        have ev := gram_even G hn i l (kl.imp_right (by omega))
        simp only [halfGram,Matrix.of_apply,kl,ite_true]
        exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp ev)
      rw [← mul_assoc,half,gram_moment,second_entry]
    rw [avoid _ keepj,mul_zero,mul_zero,mul_zero]
  rw [doubleAt,dite_eq_right h,mulVec_zero,Pi.zero_apply,mul_zero,short j (by omega),mul_zero]

-- Lemma 3.11. Use just those powers with 2j < n. After doubling their
-- indices the coefficient vector belongs to the kernel of the normalized Gram matrix.
theorem prove_claim_17 : Audit.A1681.claim_17 := by
  intro n hn G dg fam Q l mem lev even
  obtain ⟨u,_,⟨i,hi⟩,form,orth⟩ := prove_claim_8 n hn G fam.1 ⟨Q,l,mem,lev,even⟩
  have nonzero : reduceVec u ≠ 0 := by
    intro e
    exact hi (Int.dvd_iff_emod_eq_zero.mp ((reduce_zero _).mp e i))
  have ker : (binaryW G)ᵀ *ᵥ reduceVec u = 0 := by
    change reduceMat (walkMatrix G)ᵀ *ᵥ reduceVec u = 0
    rw [← reduce_apply,reduce_zero]
    exact fun j => Int.dvd_iff_emod_eq_zero.mpr (orth j)
  obtain ⟨z,rep,short⟩ := short_columns G hn _ (normalized_range G hn fam _ ker)
  have avoid := keep_forced G hn (v := z) (by rw [rep,ker])
  have e : reduceVec (halfGram G *ᵥ stretch (liftVec z)) = 0 := by
    rw [reduce_zero]
    intro j
    have p := fourth_projection G hn u form z rep j
    rw [stretch_gram G hn _ (by intro t h; simp [liftVec,short t h])
      (by intro t h; simp [liftVec,avoid t h])] at p
    omega
  rw [reduce_apply] at e
  have s : reduceVec (stretch (liftVec z)) = 0 :=
    half_injective G hn fam (e.trans (Matrix.mulVec_zero _).symm)
  have zz : z = 0 := by
    funext j
    by_cases h : 2*j.val < n
    · have a := congrFun s ⟨2*j.val,h⟩
      change modTwo (stretch (liftVec z) ⟨2*j.val,h⟩) = 0 at a
      rw [stretch_at] at a
      exact (congrFun (lift_inverse z) j).symm.trans a
    exact short j (by omega)
  exact nonzero (rep.symm.trans (by rw [zz,Matrix.mulVec_zero]))

end Sub.S7919
