import Audit.A11234
import Audit.A11234s1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11246

open Audit.A11234 Audit.A11234s1 Matrix Finset
open scoped Matrix
variable {a b r : ℕ}

def flat171 (L : Rect171 a b) : Fin a × Fin b → ℝ := fun p => L p.1 p.2
def mat171 (S : Fin a × Fin b → ℝ) : Rect171 a b := Matrix.of fun i j => S (i,j)

theorem gram171 (L : Rect171 a b) :
    ∃ (V : Rect171 b b) (d : Fin b → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (L * V)ᵀ * (L * V) = diagonal d ∧
      nuc171 L = ∑ j, Real.sqrt (d j) := by
  let G := Matrix.isHermitian_conjTranspose_mul_self L
  let V : Rect171 b b := G.eigenvectorUnitary.val
  have hV : Vᵀ * V = 1 ∧ V * Vᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial V]
    exact G.eigenvectorUnitary.property
  have hG : Lᵀ * L = V * diagonal G.eigenvalues * Vᵀ := by
    have h := G.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    calc
      Lᵀ * L = Lᴴ * L := congrArg (· * L) (Matrix.conjTranspose_eq_transpose_of_trivial L).symm
      _ = V * diagonal G.eigenvalues * Vᴴ := h
      _ = _ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial V]
  refine ⟨V,G.eigenvalues,hV.1,hV.2,?_,rfl⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hG,
    Matrix.mul_assoc (V * _), hV.1, Matrix.mul_one, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]

theorem tens171 (x : Fin a → ℝ) (y : Fin b → ℝ) (Z : Rect171 a b) :
    rcTens x y ⬝ᵥ flat171 Z = x ⬝ᵥ (Z *ᵥ y) := by
  simp only [rcTens, flat171, dotProduct, Fintype.sum_prod_type, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair171 (Z L : Rect171 a b) :
    flat171 Z ⬝ᵥ flat171 L = trace (Zᵀ * L) := by
  simp only [dotProduct, flat171, Fintype.sum_prod_type, trace, diag_apply]
  exact Finset.sum_comm

theorem rotate171 (Z L : Rect171 a b) (V : Rect171 b b) (hv : V * Vᵀ = 1) :
    flat171 Z ⬝ᵥ flat171 L = flat171 (Z * V) ⬝ᵥ flat171 (L * V) := by
  rw [pair171,pair171,transpose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
    hv, Matrix.one_mul]

theorem norm171 (A : Rect171 a b) (y : Fin b → ℝ) :
    (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ * A) *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]

theorem cs171 (x y : Fin a → ℝ) :
    |x ⬝ᵥ y| ≤ rcLen x * rcLen y := by
  unfold rcLen dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  simp only [← sq]
  simpa only [sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |x i|) (fun i => |y i|)

theorem contract171 (P : Rect171 a b) (V : Rect171 b b) (hv : V * Vᵀ = 1)
    {e : Fin b → ℝ} (he : ∀ i, e i ≤ 1) (hp : Pᵀ * P = diagonal e) :
    RcSpec (flat171 (P * Vᵀ)) 1 := by
  intro x y
  rw [tens171, one_mul, ← mulVec_mulVec]
  refine (cs171 x _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  have hyv : (Vᵀ *ᵥ y) ⬝ᵥ (Vᵀ *ᵥ y) = y ⬝ᵥ y := by
    rw [norm171, transpose_transpose, hv, one_mulVec]
  rw [norm171,hp, ← hyv]
  unfold dotProduct
  apply Finset.sum_le_sum
  intro i _
  rw [mulVec_diagonal, mul_left_comm]
  exact mul_le_of_le_one_left (mul_self_nonneg _) (he i)

theorem col171 (W : Rect171 a b) (d : Fin b → ℝ) (hw : Wᵀ * W = diagonal d) (j : Fin b) :
    (fun i => W i j) ⬝ᵥ (fun i => W i j) = d j := by
  change (Wᵀ * W) j j = _
  rw [hw, diagonal_apply_eq]

theorem upper171 (Z L : Rect171 a b) (V : Rect171 b b) (hv : V * Vᵀ = 1)
    (hv' : Vᵀ * V = 1) (d : Fin b → ℝ) (hw : (L * V)ᵀ * (L * V) = diagonal d)
    (hz : RcSpec (flat171 Z) 1) :
    flat171 Z ⬝ᵥ flat171 L ≤ ∑ j, Real.sqrt (d j) := by
  rw [rotate171 Z L V hv,pair171]
  unfold trace
  apply Finset.sum_le_sum
  intro j _
  have hy : rcLen (fun i => V i j) = 1 := by
    unfold rcLen
    change Real.sqrt ((Vᵀ * V) j j) = 1
    rw [hv',one_apply_eq,Real.sqrt_one]
  have h := hz (fun i => (L * V) i j) (fun i => V i j)
  rw [tens171,hy,one_mul,mul_one,rcLen,col171 _ d hw] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [dotProduct_comm]
  exact le_rfl

theorem polar171 (W : Rect171 a b) (d : Fin b → ℝ) (hw : Wᵀ * W = diagonal d) :
    ∃ (P : Rect171 a b) (e : Fin b → ℝ),
      (∀ j, e j ≤ 1) ∧ Pᵀ * P = diagonal e ∧ Pᵀ * W = diagonal (fun i => Real.sqrt (d i)) := by
  let q := fun i => (Real.sqrt (d i))⁻¹
  have hq (i : Fin b) : q i * d i = Real.sqrt (d i) := by
    have hdi : 0 ≤ d i := by
      rw [← col171 W d hw i]
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    change (Real.sqrt (d i))⁻¹ * d i = _
    by_cases hi : d i = 0
    · simp [hi]
    · have hs : 0 < Real.sqrt (d i) := Real.sqrt_pos.2 (lt_of_le_of_ne hdi (Ne.symm hi))
      rw [mul_comm,← div_eq_mul_inv,div_eq_iff hs.ne',← sq,Real.sq_sqrt hdi]
  have hp : (W * diagonal q)ᵀ * W = diagonal (fun i => Real.sqrt (d i)) := by
    rw [transpose_mul,diagonal_transpose, Matrix.mul_assoc,hw,diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hq)
  refine ⟨W * diagonal q,fun i => Real.sqrt (d i) * q i,?_,?_,hp⟩
  · intro i
    by_cases hi : Real.sqrt (d i) = 0
    · simp [hi]
    · exact le_of_eq (mul_inv_cancel₀ hi)
  · rw [← Matrix.mul_assoc,hp,diagonal_mul_diagonal]

theorem dual171 (L : Rect171 a b) : rcNuc (flat171 L) = nuc171 L := by
  obtain ⟨V,d,hv',hv,hw,hn⟩ := gram171 L
  obtain ⟨P,e,he,hp,ht⟩ := polar171 _ d hw
  let D := {v | ∃ Z, RcSpec Z 1 ∧ v = Z ⬝ᵥ flat171 L}
  have hup : ∀ z ∈ D, z ≤ nuc171 L := by
    rintro _ ⟨Z,hz,rfl⟩
    rw [hn]
    exact upper171 (mat171 Z) L V hv hv' d hw hz
  have him : nuc171 L ∈ D := by
    refine ⟨flat171 (P * Vᵀ), contract171 P V hv he hp,?_⟩
    rw [rotate171 _ _ V hv,Matrix.mul_assoc,hv',Matrix.mul_one,pair171,ht,trace_diagonal,hn]
  exact le_antisymm (csSup_le ⟨_, him⟩ hup) (le_csSup ⟨_,hup⟩ him)

theorem flatIso171 (U : Rect171 a r) : RcIso U ↔ Uᵀ * U = 1 := by
  constructor
  · intro hu
    ext i j
    by_cases h : i = j <;> simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_eq_left, ite_eq_right, h] using hu i j
  · intro hu i j
    by_cases h : i = j <;>
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_eq_left, ite_eq_right, h] using congrArg (fun M : Rect171 r r => M i j) hu

theorem flatLow171 (U : Rect171 a r) (V : Rect171 b r) (σ : Fin r → ℝ) :
    rcLow U V σ = flat171 (U * diagonal σ * Vᵀ) := by
  funext p
  rw [flat171,rcLow,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_diagonal,transpose_apply,mul_comm (σ i)]

theorem flatUV171 (U : Rect171 a r) (V : Rect171 b r) (B : ℝ) :
    RcSmall (rcLow U V (fun _ => 1)) B ↔ ∀ i j, |(U * Vᵀ) i j| ≤ B := by
  rw [flatLow171,diagonal_one,Matrix.mul_one]
  exact ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩

theorem rank171 (U : Rect171 a r) (V : Rect171 b r) (σ : Fin r → ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (hs : ∀ i, 0 < σ i) :
    (U * diagonal σ * Vᵀ).rank = r := by
  classical
  have hl : (Uᵀ * (U * diagonal σ * Vᵀ)) * V = diagonal σ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  have hd : (diagonal σ).rank = r := by
    rw [Matrix.rank_diagonal]
    simp [fun i => (hs i).ne']
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hd.le)
  · have h := (Matrix.rank_mul_le_left (Uᵀ * (U * diagonal σ * Vᵀ)) V).trans
      (Matrix.rank_mul_le_right _ _)
    rw [hl,hd] at h
    exact h

theorem costFlat171 (w : ℝ) (L S : Rect171 a b) :
    rcNuc (flat171 L) + w * rcOne (flat171 S) = cost171 w L S := by
  rw [dual171,rcOne,Fintype.sum_prod_type]
  rfl

theorem exactFlat171 (w : ℝ) (L S : Rect171 a b) :
    RcExact (flat171 L) (flat171 S) w ↔ exact171 w L S := by
  constructor
  · intro h H hn
    rw [← costFlat171,← costFlat171]
    exact h (flat171 H) (fun he => hn (congrArg mat171 he))
  · intro h H hn
    have e := h (mat171 H) (fun he => hn (congrArg flat171 he))
    rw [← costFlat171,← costFlat171] at e
    exact e

theorem keep171 (S : Rect171 a b) (Ω : Finset (Fin a × Fin b)) :
    rcKeep (flat171 S) Ω = flat171 (mask171 S Ω) := by
  funext p
  simp [rcKeep,rcMask,rcFlags,flat171,mask171]

theorem support171 (m : ℕ) (hm : m ≤ a*b) :
    0 < ((univ : Finset (Fin a × Fin b)).powersetCard m).card := by
  rw [card_pos, powersetCard_nonempty]
  simpa using hm


theorem complement171 (w : ℝ) (m : ℕ) (hm : m ≤ a*b) (L S : Rect171 a b) :
    prob171 w m L S + rcUniform m (fun A => ¬ RcExact (flat171 L) (rcKeep (flat171 S) A) w)
      = 1 := by
  classical
  have e : (fun A => ¬ RcExact (flat171 L) (rcKeep (flat171 S) A) w) =
      (fun A => ¬ exact171 w L (mask171 S A)) := by
    funext A
    rw [keep171,exactFlat171]
  rw [e]
  let T := (univ : Finset (Fin a × Fin b)).powersetCard m
  have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (support171 m hm)
  unfold prob171 rcUniform
  rw [← add_div, ← Nat.cast_add,Finset.card_filter_add_card_filter_not]
  exact div_self ht.ne'

theorem large171 (a b : ℕ) : rcLong (Fin a) (Fin b) = (max a b : ℕ) := by
  simp [rcLong,Nat.cast_max]

theorem small171 (a b : ℕ) : rcShort (Fin a) (Fin b) = (min a b : ℕ) := by
  simp [rcShort,Nat.cast_min]

theorem scalar171 (a b r : ℕ) (μ ρ : ℝ) (hμ : 0 < μ) (hn : 2 ≤ max a b) :
    (r : ℝ) ≤ ρ * (min a b : ℕ) * μ⁻¹ * ((Real.log (max a b : ℕ))^2)⁻¹ ↔
    μ * r * (Real.log (max a b : ℕ))^2 ≤ ρ * (min a b : ℕ) := by
  have hl : 0 < Real.log (max a b : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < max a b from hn))
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hl), le_div_iff₀ hμ,
    mul_comm _ μ, mul_assoc]

theorem fromOld171 (h : Audit.A11234.claim_1) : Audit.A11234s1.claim_1 := by
  obtain ⟨c,u,v,hc,hu,hv,_,h⟩ := h
  refine ⟨c,u,v,hc,hu,hv,?_⟩
  intro a b ha hb hn μ m L S hμ hm hl hr hs
  obtain ⟨r,U,V,d,hk,hU,hV,hd,rfl,hui,hvi,hcuv⟩ := hl
  rw [hk,scalar171 _ _ _ μ u hμ hn] at hr
  rw [mul_assoc v] at hs
  have hf := h a b r m ha hb U V d μ (flat171 S) ((flatIso171 _).2 hU)
    ((flatIso171 _).2 hV) hd hμ (fun i => by simpa only [dotProduct,sq] using hui i)
    (fun i => by simpa only [dotProduct,sq] using hvi i) ((flatUV171 _ _ _).2 hcuv)
    (by rw [large171,small171]; exact hr) hs
  rw [large171,flatLow171] at hf
  rw [one_div]
  have e := complement171 (Real.sqrt (max a b : ℕ))⁻¹ m hm (U * diagonal d * Vᵀ) S
  exact sub_le_iff_le_add.mpr (e.symm.le.trans (add_le_add_right hf _))

theorem fromNew171 (h : Audit.A11234s1.claim_1) : Audit.A11234.claim_1 := by
  obtain ⟨c,u,v,hc,hu,hv,h⟩ := h
  refine ⟨max c 1,u,min v 1,lt_max_of_lt_left hc,hu,lt_min hv one_pos,min_le_right _ _,?_⟩
  intro a b r m ha hb U V d μ S hU hV hd hμ hui hvi hcuv hr hs
  have hi := (flatIso171 _).1 hU
  have hj := (flatIso171 _).1 hV
  have hk := rank171 U V d hi hj hd
  let L := U * diagonal d * Vᵀ
  have hl : incoh171 L μ := ⟨r,U,V,d,hk,hi,hj,hd,rfl,
    (fun i => by simpa only [dotProduct,sq] using hui i),
    (fun i => by simpa only [dotProduct,sq] using hvi i),(flatUV171 _ _ _).1 hcuv⟩
  have hm : m ≤ a*b := by
    have hle := hs.trans (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
    exact_mod_cast hle
  rw [large171,small171] at hr
  rw [large171,flatLow171]
  have he := complement171 (Real.sqrt (max a b : ℕ))⁻¹ m hm L (mat171 S)
  have result : 1 - max c 1 / (max a b : ℕ)^10 ≤
      prob171 (Real.sqrt (max a b : ℕ))⁻¹ m L (mat171 S) := by
    by_cases hn : 2 ≤ max a b
    · have hr' : (L.rank : ℝ) ≤ u * (min a b : ℕ) * μ⁻¹ * ((Real.log (max a b : ℕ))^2)⁻¹ := by
        change ((U * diagonal d * Vᵀ).rank : ℝ) ≤ _
        rw [hk,scalar171 _ _ _ μ u hμ hn]
        exact hr
      have hs' : (m : ℝ) ≤ v * a * b := by
        rw [mul_assoc]
        exact hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      have hh := h a b ha hb hn μ m L (mat171 S) hμ hm hl hr' hs'
      rw [one_div] at hh
      exact (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left c 1) (by positivity)) _).trans hh
    · have hn' : max a b = 1 := by omega
      rw [hn',Nat.cast_one,one_pow,div_one]
      refine (sub_nonpos.mpr (le_max_right _ _)).trans ?_
      unfold prob171
      positivity
  exact le_of_add_le_add_left (he.le.trans (sub_le_iff_le_add.mp result))

theorem solution : Audit.A11234.claim_1 ↔ Audit.A11234s1.claim_1 := ⟨fromOld171,fromNew171⟩

end Sub.S11246
