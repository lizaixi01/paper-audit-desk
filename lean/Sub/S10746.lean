import Audit.A10219
import Audit.A10219s75
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10746

open Audit.A10219 Audit.A10219s75 Matrix Module
variable {n r : ℕ}

private def gramDiff75 (A : RMat n r) : RMat n r →ₗ[ℝ] RMat n n where
  toFun H := A * Hᵀ + H * Aᵀ
  map_add' H L := by simp only [transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c H := by
    simp [transpose_smul, Matrix.mul_smul, Matrix.smul_mul,smul_add]

private theorem measureG (A : RMat n r) :
    gramTangentDim n r A = Module.finrank ℝ (LinearMap.range (gramDiff75 A)) := by
  have hs : {X : RMat n n | ∃ H : RMat n r, X = A * Hᵀ + H * Aᵀ} =
      (LinearMap.range (gramDiff75 A) : Set (RMat n n)) := by
    ext X
    exact ⟨fun ⟨H,h⟩ => ⟨H,h.symm⟩,fun ⟨H,h⟩ => ⟨H,h.symm⟩⟩
  unfold gramTangentDim
  rw [hs,Submodule.span_eq]

private theorem in_cols {A : RMat n r} {B : RMat r n} (h : B * A = 1)
    {H : RMat n r} (hz : gramDiff75 A H = 0) : A * (B * H) = H := by
  change A * Hᵀ + H * Aᵀ = 0 at hz
  have e := congrArg (fun X : RMat n n => X * Bᵀ) hz
  have et : Aᵀ * Bᵀ = 1 := by rw [← transpose_mul,h,transpose_one]
  change (A * Hᵀ + H * Aᵀ) * Bᵀ = 0 * Bᵀ at e
  rw [Matrix.add_mul,Matrix.mul_assoc H, et, Matrix.mul_one,Matrix.zero_mul] at e
  have aux := (eq_neg_of_add_eq_zero_left e)
  calc
    _ = (A * B) * H := (Matrix.mul_assoc _ _ _).symm
    _ = (A * B) * -(A * Hᵀ * Bᵀ) := by rw [aux, neg_neg]
    _ = -(A * Hᵀ * Bᵀ) := by
      rw [Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc A B A,h,Matrix.mul_one]
    _ = H := by rw [aux, neg_neg]

private theorem transfer_ker {A : RMat n r} (F : RMat n r) {B : RMat r n}
    (h : B * A = 1) {H : RMat n r} (hz : gramDiff75 A H = 0) :
    gramDiff75 F (F * (B * H)) = 0 := by
  let L := F * B
  have hL : L * A = F := by simp [L,Matrix.mul_assoc,h]
  have hz' : L * (A * Hᵀ + H * Aᵀ) * Lᵀ = 0 := by
    change A * Hᵀ + H * Aᵀ = 0 at hz
    rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  rw [← Matrix.mul_assoc]
  change F * (L * H)ᵀ + L * H * Fᵀ = 0
  rw [← hL,transpose_mul L H,transpose_mul L A]
  simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] using hz'


private def kerLift {A F : RMat n r} {B C : RMat r n}
    (h : B * A = 1) (k : C * F = 1) :
    LinearMap.ker (gramDiff75 A) ≃ₗ[ℝ] LinearMap.ker (gramDiff75 F) where
  toFun H := ⟨F * (B * H.val), transfer_ker F h (LinearMap.mem_ker.mp H.property)⟩
  invFun L := ⟨A * (C * L.val), transfer_ker A k (LinearMap.mem_ker.mp L.property)⟩
  left_inv H := by
    apply Subtype.ext
    change A * (C * (F * (B * H.val))) = H.val
    rw [← Matrix.mul_assoc C F, k, Matrix.one_mul]
    exact in_cols h (LinearMap.mem_ker.mp H.property)
  right_inv L := by
    apply Subtype.ext
    change F * (B * (A * (C * L.val))) = L.val
    rw [← Matrix.mul_assoc B A, h, Matrix.one_mul]
    exact in_cols k (LinearMap.mem_ker.mp L.property)
  map_add' H L := by
    apply Subtype.ext
    change F * (B * (H.val + L.val)) = F * (B * H.val) + F * (B * L.val)
    simp only [Matrix.mul_add]
  map_smul' c H := by
    apply Subtype.ext
    change F * (B * (c • H.val)) = c • (F * (B * H.val))
    simp only [Matrix.mul_smul]

private theorem eqDim {A F : RMat n r} {B C : RMat r n}
    (h : B * A = 1) (k : C * F = 1) :
    gramTangentDim n r A = gramTangentDim n r F := by
  have same := (kerLift h k).finrank_eq
  have a := LinearMap.finrank_range_add_finrank_ker (gramDiff75 A)
  have b := LinearMap.finrank_range_add_finrank_ker (gramDiff75 F)
  rw [measureG, measureG]
  omega

private theorem isoFrame (h : r ≤ n) : ∃ U : RMat n r, frame U := by
  let e := Fin.castLE h
  let U : RMat n r := Matrix.of fun i j => if i = e j then 1 else 0
  refine ⟨U,?_⟩
  have he : Function.Injective e := fun a b z => Fin.ext (congrArg (fun j : Fin n => j.val) z)
  unfold frame
  ext i j
  simp [U,Matrix.mul_apply, Matrix.one_apply,he.eq_iff,Function.swap,eq_comm]

private theorem frame_le {U : RMat n r} (hu : frame U) : r ≤ n := by
  have hh := (Matrix.rank_mul_le_right Uᵀ U).trans (Matrix.rank_le_card_height U)
  rw [show Uᵀ * U = 1 from hu,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh


private theorem upper_card_mul (n : ℕ) : D_n n * 2 = n * (n+1) := by
  let e : {p : Fin n × Fin n // p.1 ≤ p.2} ≃ (Σ j : Fin n, Fin (j.val+1)) :=
    { toFun := fun p => ⟨p.val.2,⟨p.val.1.val,Nat.lt_succ_of_le p.property⟩⟩
      invFun := fun q => ⟨(⟨q.2.val,lt_of_le_of_lt (Nat.le_of_lt_succ q.2.isLt) q.1.isLt⟩,q.1),
        Nat.le_of_lt_succ q.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold D_n
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1) n,Finset.sum_add_distrib,Nat.add_mul,
    Finset.sum_range_id_mul_two]
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  cases n <;> simp
  ring

private theorem drop_cast (r : ℕ) :
    ((r * (r - 1) / 2 : ℕ) : ℝ) = (r : ℝ) * (r - 1) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  have he : r * (r - 1) / 2 * 2 = r * (r - 1) := by
    rw [← Finset.sum_range_id,Finset.sum_range_id_mul_two]
  have p := congrArg (Nat.cast : ℕ → ℝ) he
  cases r with
  | zero => norm_num
  | succ r =>
    push_cast [Nat.cast_sub (Nat.succ_pos _)] at p
    push_cast [Nat.cast_sub (Nat.succ_pos _)]
    simpa using p

private theorem rhs_cast (h : r ≤ n) :
    ((n*r-r*(r-1)/2:ℕ) : ℝ) = (n:ℝ)*r - (r:ℝ)*(r-1)/2 := by
  have hh : r*(r-1)/2 ≤ n*r := by
    apply (Nat.div_le_self _ _).trans
    rw [mul_comm r]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans h)
  rw [Nat.cast_sub hh, Nat.cast_mul, drop_cast]


private theorem project_fixed {U : RMat n r} (hu : frame U)
    {X : RMat n n} (hx : tangent U U X) : tangentLin U U X = X := by
  obtain ⟨B,A,rfl⟩ := hx
  have pu : proj U * U = U := by
    rw [proj,Matrix.mul_assoc,show Uᵀ * U = 1 from hu,Matrix.mul_one]
  have up : Uᵀ * proj U = Uᵀ := by
    rw [proj,← Matrix.mul_assoc,show Uᵀ * U = 1 from hu, Matrix.one_mul]
  have left : proj U * (U * B) = U * B := by rw [← Matrix.mul_assoc,pu]
  have right : A * Uᵀ * proj U = A * Uᵀ := by rw [Matrix.mul_assoc,up]
  change tangentProj U U (U * B + A * Uᵀ) = _
  unfold tangentProj
  rw [Matrix.mul_add, left, Matrix.add_mul, right, Matrix.add_mul,
     Matrix.mul_assoc (proj U) (A * Uᵀ), right]
  abel

private theorem project_mem (U : RMat n r) (X : RMat n n) :
    tangent U U (tangentLin U U X) := by
  refine ⟨Uᵀ * X, X * U - (proj U * X) * U, ?_⟩
  change tangentProj U U X = _
  rw [Matrix.sub_mul,Matrix.mul_assoc X,Matrix.mul_assoc (proj U * X),← Matrix.mul_assoc U]
  unfold tangentProj proj
  abel

private theorem makeGram (U : RMat n r) {X : RMat n n} (hx : tangent U U X) :
    (1/2:ℝ) • (X + Xᵀ) ∈ LinearMap.range (gramDiff75 U) := by
  obtain ⟨B,A,rfl⟩ := hx
  refine ⟨(1/2:ℝ) • (Bᵀ + A),?_⟩
  change U * ((1/2:ℝ) • (Bᵀ + A))ᵀ + ((1/2:ℝ) • (Bᵀ + A)) * Uᵀ = _
  simp only [transpose_smul,transpose_add,transpose_transpose,transpose_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,smul_add]
  abel

private theorem gramCriteria (U : RMat n r) (X : RMat n n) :
    X ∈ LinearMap.range (gramDiff75 U) ↔ Xᵀ = X ∧ tangent U U X := by
  constructor
  · rintro ⟨A,rfl⟩
    refine ⟨?_,⟨Aᵀ,A,rfl⟩⟩
    change (U * Aᵀ + A * Uᵀ)ᵀ = U * Aᵀ + A * Uᵀ
    rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,add_comm]
  · rintro ⟨hs,hT⟩
    have h := makeGram U hT
    rw [hs, ← two_smul ℝ X,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] at h
    exact h

private theorem gram_eq {U : RMat n r} (hu : frame U) :
    LinearMap.range (symTangentLin U) = LinearMap.range (gramDiff75 U) := by
  ext X
  constructor
  · rintro ⟨Y,rfl⟩
    exact makeGram U (project_mem U Y)
  · intro h
    obtain ⟨hs,hT⟩ := (gramCriteria U X).mp h
    refine ⟨X,?_⟩
    change (1/2:ℝ) • (tangentLin U U X + (tangentLin U U X)ᵀ) = X
    rw [project_fixed hu hT,hs,← two_smul ℝ X,smul_smul,one_div,
      inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]


theorem solution : Audit.A10219.claim_75 ↔ Audit.A10219s75.claim_1 := by
  constructor
  · intro h
    constructor
    · intro n
      have hc := upper_card_mul n
      omega
    · intro n r hr A hA
      obtain ⟨B,hB⟩ := hA
      obtain ⟨U,hU⟩ := isoFrame hr
      have dim := (h n r U hU).2.1
      rw [gram_eq hU] at dim
      have gram : gramTangentDim n r A = gramTangentDim n r U :=
        eqDim hB (show Uᵀ * U = 1 from hU)
      rw [gram,measureG]
      have mass := dim.trans (rhs_cast hr).symm
      exact Nat.cast_injective (R := ℝ) mass
  · rintro ⟨_,hG⟩ n r U hu
    have hr := frame_le hu
    have hi : frame (1 : RMat n n) := by simp [frame]
    rw [gram_eq hu, gram_eq hi]
    refine ⟨gramCriteria U,?_,?_⟩
    · rw [← measureG, hG n r hr U ⟨Uᵀ,hu⟩,rhs_cast hr]
    · have full := hG n n le_rfl 1 ⟨1, Matrix.one_mul _⟩
      rw [← measureG,full,rhs_cast (le_refl n)]
      ring

end Sub.S10746
