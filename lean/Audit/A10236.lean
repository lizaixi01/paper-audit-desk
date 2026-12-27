import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236

open Real Filter Topology MeasureTheory Matrix
open scoped BigOperators Matrix

abbrev Col (n : ℕ) := Fin n → ℝ
abbrev Design (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
variable {n p d m : ℕ}

-- The square root A of the covariance is symmetric, with nonsingular determinant.
def claim_25 : Prop :=
  ∀ (p n : ℕ) (C A : Design p p) (X : Design n p),
    Aᵀ = A → A * A = C → IsUnit A.det →
    A⁻¹ * C * (A⁻¹)ᵀ = 1 ∧ (X * A⁻¹) * A = X

theorem prove_claim_25 : claim_25 := by
  rintro p n _ A X hs rfl h
  rw [transpose_nonsing_inv, hs, ← Matrix.mul_assoc A⁻¹ A A,
    nonsing_inv_mul A h, Matrix.one_mul, mul_nonsing_inv A h,
    Matrix.mul_assoc, nonsing_inv_mul A h, Matrix.mul_one]
  exact ⟨rfl,rfl⟩

def claim_26 : Prop :=
  ∀ (p n : ℕ), n < p → ∀ X : Design n p,
    (Xᵀ * X).det = 0 ∧ ¬Function.Injective X.mulVec

theorem prove_claim_26 : claim_26 := by
  intro p n hp X
  have r : X.rank < p :=
    lt_of_le_of_lt (X.rank_le_card_height.trans (Fintype.card_fin n).le) hp
  constructor
  · by_contra h
    have hh := Matrix.rank_mul_le_right Xᵀ X
    have hu : IsUnit (Xᵀ * X) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    rw [rank_of_isUnit _ hu,Fintype.card_fin] at hh
    exact r.not_ge hh
  · intro hi
    have hl : Function.Injective X.mulVecLin := hi
    have he : X.rank = p := by
      rw [Matrix.rank,LinearMap.finrank_range_of_inj hl]
      simp
    exact r.ne he

def pairChoices (p : ℕ) :=
  ∑ s ∈ (Finset.univ : Finset (Fin p)).powersetCard 2,
    ((Finset.univ \ s).powersetCard 3).card

def claim_27 : Prop :=
  (∀ p : ℕ, pairChoices p = p.choose 2 * (p-2).choose 3) ∧
  ∃ C N : ℕ, 0 < C ∧ ∀ p : ℕ, N ≤ p → pairChoices p ≤ C * p^5

theorem prove_claim_27 : claim_27 := by
  have exactCount (p : ℕ) : pairChoices p = p.choose 2 * (p-2).choose 3 := by
    unfold pairChoices
    calc
      _ = ∑ _s ∈ (Finset.univ : Finset (Fin p)).powersetCard 2, (p-2).choose 3 := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        have h := (Finset.mem_powersetCard.mp hs).2
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ s), h]
        simp
      _ = _ := by simp [Finset.card_powersetCard]
  refine ⟨exactCount,1,0,one_pos,?_⟩
  intro p _
  rw [exactCount,one_mul,show (5:ℕ) = 2+3 by decide,pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_pow p 2)
    ((Nat.choose_le_pow (p-2) 3).trans (Nat.pow_le_pow_left (Nat.sub_le p 2) 3))

noncomputable def centered (x : Col n) (i : Fin n) : ℝ :=
  x i - (∑ j, x j)/n

noncomputable def cross (x y : Col n) := ∑ i, x i * y i

noncomputable def sd (x : Col n) (b : ℝ) :=
  √((∑ i, centered x i ^ 2)/b)

noncomputable def sampleCor (x y : Col n) (b : ℝ) :=
  cross (centered x) (centered y) / (b * sd x b * sd y b)

-- Both SD conventions. The unnormalised cross product has an extra
-- common b compared with the covariance (b=n or n-1).
def claim_28 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (x y : Col n) (b : ℝ), b = n ∨ b = n-1 →
    (∑ i, x i) = 0 → sd x b = 1 → 0 < sd y b →
    cross x y = b * sd y b * sampleCor x y b

theorem prove_claim_28 : claim_28 := by
  intro n hn x y b hb hx hs hy
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hb' : 0 < b := by rcases hb with rfl|rfl <;> linarith
  have hc : centered x = x := by ext i; simp [centered,hx]
  have co : cross x (centered y) = cross x y := by
    simp [cross,centered,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hx]
  unfold sampleCor
  rw [hc,co,hs]
  field_simp

def sisWork (n p d : ℕ) :=
  p * (n+(n-1)) + p + ∑ i ∈ Finset.range d, (p-i-1)

def claim_29 : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n p d : ℕ, N ≤ n → n < p → d ≤ n →
    sisWork n p d ≤ C * n * p

theorem prove_claim_29 : claim_29 := by
  refine ⟨4,1,by decide,?_⟩
  intro n p d hn _ hd
  have h : (∑ i ∈ Finset.range d, (p-i-1)) ≤ n*p := by
    calc
      _ ≤ ∑ _i ∈ Finset.range d, p := Finset.sum_le_sum fun i _ => by omega
      _ = d*p := by simp
      _ ≤ n*p := Nat.mul_le_mul_right _ hd
  unfold sisWork
  have h1 := Nat.mul_le_mul_left p (Nat.sub_le n 1)
  have h2 := Nat.mul_le_mul_left p hn
  nlinarith

def sameRanking (a b : Col p) : Prop :=
  ∀ i j, |a i| ≤ |a j| ↔ |b i| ≤ |b j|

def claim_30 : Prop :=
  ∀ p : ℕ, ∀ (s : Col p) (c : ℝ), c ≠ 0 → sameRanking s (c • s)

theorem prove_claim_30 : claim_30 := by
  intro p s c hc i j
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr hc)).symm

-- An initial segment of a single ranking, with a fixed tie convention.
def coverAt {Ω : Type} (r : Ω → Fin p → ℕ) (S : Finset (Fin p)) (k : ℕ) : Set Ω :=
  {w | ∀ i ∈ S, r w i < k}

def claim_31 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ) (r : Ω → Fin p → ℕ) (S : Finset (Fin p)) (a b : ℕ), a ≤ b →
    P.real (coverAt r S a) ≤ P.real (coverAt r S b)

theorem prove_claim_31 : claim_31 := by
  intro Ω _ P _ p r S a b h
  exact measureReal_mono (fun w hw i hi => lt_of_lt_of_le (hw i hi) h)

noncomputable def ridge (X : Design n p) (y : Col n) (t : ℝ) :=
  (Xᵀ * X + t • (1 : Design p p))⁻¹ *ᵥ (Xᵀ *ᵥ y)

def mp (A B : Design p p) : Prop :=
  A*B*A = A ∧ B*A*B = B ∧ (A*B)ᵀ = A*B ∧ (B*A)ᵀ = B*A

def claim_32 : Prop :=
  ∀ (n p : ℕ), n < p → ∀ (X : Design n p) (y : Col n) (B : Design p p),
    mp (Xᵀ*X) B → Tendsto (ridge X y) (𝓝[>] 0) (𝓝 (B *ᵥ (Xᵀ *ᵥ y)))

def claim_34 : Prop :=
  ∀ (n p : ℕ) (X : Design n p) (y : Col n) (t : ℝ), 0 < t →
    sameRanking (ridge X y t) (t • ridge X y t)

theorem prove_claim_34 : claim_34 := by
  intro n p X y t ht
  exact prove_claim_30 p _ _ ht.ne'

-- Rank is zero based, with the column index as tie-breaker.
noncomputable def rankIn (s : Finset (Fin p)) (a : Col p) (i : Fin p) :=
  (s.filter fun j => |a i| < |a j| ∨ (|a i| = |a j| ∧ j < i)).card

noncomputable def topIn (s : Finset (Fin p)) (a : Col p) (k : ℕ) :=
  s.filter fun i => rankIn s a i < k

theorem rank_down {a : Col p} {i j : Fin p} (s : Finset (Fin p))
    (h : |a i| < |a j| ∨ (|a i| = |a j| ∧ j < i)) : rankIn s a j ≤ rankIn s a i := by
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk,w⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hk,?_⟩
  rcases h with h|⟨h,h'⟩ <;> rcases w with w|⟨w,w'⟩
  · exact Or.inl (h.trans w)
  · exact Or.inl (h.trans_eq w)
  · exact Or.inl (h.trans_lt w)
  · exact Or.inr ⟨h.trans w,lt_trans w' h'⟩

theorem rank_remains (s : Finset (Fin p)) (a : Col p) (k : ℕ)
    (i : Fin p) (hi : i ∈ topIn s a k) : rankIn (topIn s a k) a i = rankIn s a i := by
  unfold rankIn
  apply congrArg Finset.card
  ext j
  rw [Finset.mem_filter,Finset.mem_filter]
  constructor
  · exact fun h => ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
  · rintro ⟨hj,h⟩
    exact ⟨Finset.mem_filter.mpr ⟨hj,lt_of_le_of_lt (rank_down s h)
      (Finset.mem_filter.mp hi).2⟩,h⟩

def claim_35 : Prop :=
  ∀ (p n : ℕ) (X : Design n p) (y : Col n) (s : Finset (Fin p)) (k d : ℕ), d ≤ k →
    let a := Xᵀ *ᵥ y
    (∀ i ∈ topIn s a k, rankIn (topIn s a k) a i = rankIn s a i) ∧
    topIn (topIn s a k) a d = topIn s a d

theorem prove_claim_35 : claim_35 := by
  intro p n X y s k d h a
  refine ⟨rank_remains s a k,?_⟩
  ext i
  change (i ∈ topIn (topIn s a k) a d) ↔ (i ∈ topIn s a d)
  constructor
  · intro hi
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    rw [rank_remains s a k i hi] at hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hr⟩
  · intro hi
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    have ht : i ∈ topIn s a k := Finset.mem_filter.mpr ⟨hi,lt_of_lt_of_le hr h⟩
    exact Finset.mem_filter.mpr ⟨ht,by rw [rank_remains s a k i ht]; exact hr⟩

def claim_36 : Prop :=
  ∀ (p n d k : ℕ) (S : ℕ → Finset (Fin p)), d < n → n < p →
    S 0 = Finset.univ → (S k).card = d →
    (∀ i < k, (S i).card = (S (i+1)).card + 1) → k = p-d

theorem prove_claim_36 : claim_36 := by
  intro p n d k S hd hp h0 hk hs
  have aux (i : ℕ) (hi : i ≤ k) : (S i).card + i = p := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have := hs i hi
      specialize ih (by omega)
      omega
  have := aux k le_rfl
  omega

def claim_37 : Prop :=
  ∀ (n : ℕ) (x y : Col n) (s : ℝ), 0 < s → (∑ i, x i) = 0 →
    (∀ i, y i = 1 ∨ y i = -1) →
    let A := Finset.univ.filter fun i => y i = 1
    let B := Finset.univ.filter fun i => y i = -1
    0 < A.card → 0 < B.card →
    let a := (∑ i ∈ A, x i) / (A.card:ℝ)
    let b := (∑ i ∈ B, x i) / (B.card:ℝ)
    cross (fun i => x i / s) y =
      (∑ i ∈ A, x i / s) - (∑ i ∈ B, x i / s) ∧
    cross (fun i => x i / s) y = (A.card*a-B.card*b)/s

theorem prove_claim_37 : claim_37 := by
  intro n x y s hs _ hy A B ha hb a b
  have h : cross (fun i => x i / s) y =
      (∑ i ∈ A, x i / s) - (∑ i ∈ B, x i / s) := by
    dsimp [A,B,cross]
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hy i with e|e <;> norm_num [e]
  have hA : (A.card:ℝ) ≠ 0 := by positivity
  have hB : (B.card:ℝ) ≠ 0 := by positivity
  refine ⟨h,?_⟩
  rw [h]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  dsimp [a,b]
  field_simp

def claim_40 : Prop :=
  ∀ (p n : ℕ) (X : Design n p) (b : Col p) (e y : Col n) (S : Finset (Fin p)),
    (∀ j, b j ≠ 0 → j ∈ S) → y = X *ᵥ b + e →
    ∀ i, y i = (∑ j ∈ S, X i j * b j) + e i

theorem prove_claim_40 : claim_40 := by
  rintro p n X b e _ S h rfl i
  change (∑ j, X i j * b j) + e i = _
  congr 1
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
    mul_eq_zero_of_right _ (Classical.byContradiction fun hbj => hj (h _ hbj)))

def claim_33 : Prop :=
  ∀ n p : ℕ, n < p → ∀ (X : Design n p) (y : Col n),
    Tendsto (fun t : ℝ => t • ridge X y t) atTop (𝓝 (Xᵀ *ᵥ y))

theorem invContUnit (A : Design p p) (h : A.det ≠ 0) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h

theorem prove_claim_33 : claim_33 := by
  intro n p hn X y
  let G := Xᵀ * X
  let b := Xᵀ *ᵥ y
  let H := fun t : ℝ => t⁻¹ • G + 1
  have ht : Tendsto H atTop (𝓝 1) := by
    simpa [H] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := G))).add
      (tendsto_const_nhds (x := (1 : Design p p)))
  have hi : Tendsto (fun t => (H t)⁻¹) atTop (𝓝 1) := by
    have hu : (1 : Design p p)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul _)
    simpa [Function.comp_def,hu] using (invContUnit (1 : Design p p) (by simp)).tendsto.comp ht
  have hm : Continuous fun A : Design p p => A *ᵥ b :=
    continuous_id.matrix_mulVec continuous_const
  have hres : Tendsto (fun t => (H t)⁻¹ *ᵥ b) atTop (𝓝 b) := by
    simpa [Function.comp_def] using (hm.tendsto 1).comp hi
  have hd : Continuous fun A : Design p p => A.det := continuous_id.matrix_det
  have he := ((hd.tendsto 1).comp ht).eventually_ne (b₂ := (0:ℝ)) (by simp)
  apply hres.congr'
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t hdet hpos
  letI := invertibleOfNonzero hpos.ne'
  have hux : IsUnit (H t).det := isUnit_iff_ne_zero.mpr hdet
  have eq : G + t • (1 : Design p p) = t • H t := by
    dsimp [H]
    rw [smul_add,smul_inv_smul₀ hpos.ne']
  change (H t)⁻¹ *ᵥ b = t • ((G + t • (1 : Design p p))⁻¹ *ᵥ b)
  rw [eq,Matrix.inv_smul _ _ hux,invOf_eq_inv,Matrix.smul_mulVec,
    smul_inv_smul₀ hpos.ne']

theorem ridge_mp_identity (X : Design n p) (y : Col n) (A B : Design p p)
    (ha : A = Xᵀ*X) (hb : mp A B) (t : ℝ) (ht : t ≠ 0)
    (hd : IsUnit (1 + t • B).det) :
    ridge X y t = (B * (1+t • B)⁻¹) *ᵥ (Xᵀ *ᵥ y) := by
  let P := A*B
  let N : Design p p := 1-P
  let K := (1+t • B)⁻¹
  have hpa : P*A = A := hb.1
  have hpb : P*B = B := by
    have hBA : B*A = A*B := by
      have s : Aᵀ = A := by rw [ha,transpose_mul,transpose_transpose]
      have e : A*(A*B) = A := by
        have w := congrArg Matrix.transpose hb.1
        rw [transpose_mul,hb.2.2.1,s] at w
        exact w
      have f : B*A*A = A := by
        have w := congrArg Matrix.transpose (show A*(B*A) = A by rw [← Matrix.mul_assoc,hb.1])
        rw [transpose_mul,hb.2.2.2,s] at w
        exact w
      calc
        B*A = (B*A)*(A*B) := by rw [Matrix.mul_assoc B A,e]
        _ = A*B := by rw [← Matrix.mul_assoc,f]
    dsimp [P]
    rw [← hBA,hb.2.1]
  have hN : Nᵀ = N := by
    unfold N P
    rw [transpose_sub,transpose_one,hb.2.2.1]
  have hn : N*A = 0 := by rw [show N = 1-P from rfl,Matrix.sub_mul,Matrix.one_mul,hpa,sub_self]
  have han : A*N = 0 := by
    have h := congrArg Matrix.transpose hn
    rw [transpose_mul,hN,show Aᵀ=A by rw [ha,transpose_mul,transpose_transpose],transpose_zero] at h
    exact h
  have hx : X*N = 0 := by
    have ht0 : (X*N)ᵀ*(X*N) = 0 := by
      rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,← ha,han,Matrix.mul_zero]
    ext i j
    have hs : ∑ k, (X*N) k j ^ 2 = 0 := by
      simp only [sq]
      exact congrArg (fun D : Design p p => D j j) ht0
    have hr : (X*N) i j ^ 2 ≤ ∑ k, (X*N) k j ^ 2 :=
      Finset.single_le_sum (f := fun k => (X*N) k j ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ _)
    rw [hs] at hr
    change (X*N) i j = 0
    nlinarith
  have hx' : N * Xᵀ = 0 := by
    have h := congrArg Matrix.transpose hx
    rw [transpose_mul,hN,transpose_zero] at h
    exact h
  have hk : (A+t • (1:Design p p))*(B*K) = P := by
    have he : (A+t • (1:Design p p))*B = P*(1+t • B) := by
      rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.one_mul,
        Matrix.mul_one,Matrix.mul_smul,hpb]
    rw [← Matrix.mul_assoc,he,Matrix.mul_assoc]
    change P * ((1+t • B)*(1+t • B)⁻¹) = P
    rw [mul_nonsing_inv _ hd,Matrix.mul_one]
  have hi : (A+t • (1:Design p p))⁻¹ = B*K+t⁻¹ • N := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_add,hk,Matrix.mul_smul,Matrix.add_mul,han,zero_add,
      Matrix.smul_mul,Matrix.one_mul,inv_smul_smul₀ ht]
    unfold N
    abel
  unfold ridge
  rw [← ha,hi,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_mulVec _ N,
    hx',Matrix.zero_mulVec,smul_zero,add_zero]

theorem prove_claim_32 : claim_32 := by
  intro n p hp X y B hb
  let H := fun t : ℝ => 1 + t • B
  have h0 : H 0 = 1 := by simp [H]
  have ht : Tendsto H (𝓝[>] 0) (𝓝 1) := by
    rw [← h0]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
  have hi : Tendsto (fun t => (H t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hu : (1 : Design p p)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul _)
    simpa [Function.comp_def,hu] using (invContUnit (1 : Design p p) (by simp)).tendsto.comp ht
  have hm : Continuous fun A : Design p p => (B*A) *ᵥ (Xᵀ *ᵥ y) :=
    (continuous_const.mul continuous_id).matrix_mulVec continuous_const
  have hd : Continuous fun A : Design p p => A.det := continuous_id.matrix_det
  have he := ((hd.tendsto 1).comp ht).eventually_ne (b₂ := (0:ℝ)) (by simp)
  have hres : Tendsto (fun t => (B*(H t)⁻¹) *ᵥ (Xᵀ *ᵥ y)) (𝓝[>] 0)
      (𝓝 (B *ᵥ (Xᵀ *ᵥ y))) := by simpa [Function.comp_def] using (hm.tendsto 1).comp hi
  apply hres.congr'
  filter_upwards [he,self_mem_nhdsWithin] with t hdet hpos
  exact (ridge_mp_identity X y _ B rfl hb t (ne_of_gt hpos) (isUnit_iff_ne_zero.mpr hdet)).symm

noncomputable def avg (x : Col m) := (∑ j, x j)/(m:ℝ)
noncomputable def withinSS (x y : Col m) :=
  (∑ j, (x j - avg x)^2) + ∑ j, (y j - avg y)^2
noncomputable def totalSS (x y : Col m) :=
  (∑ j, (x j - (avg x + avg y)/2)^2) + ∑ j, (y j - (avg x + avg y)/2)^2
noncomputable def gapSq (x y : Col m) := (avg x - avg y)^2
noncomputable def tSquared (x y : Col m) :=
  (m:ℝ) * (m-1) * gapSq x y / withinSS x y
noncomputable def omegaSquared (x y : Col m) (b : ℝ) :=
  (m:ℝ)^2 * b * gapSq x y / totalSS x y

theorem shiftSS (x : Col m) (hm : 2 ≤ m) (z : ℝ) :
    (∑ j, (x j - z)^2) = (∑ j, (x j - avg x)^2) + (m:ℝ)*(avg x-z)^2 := by
  have h0 : (m:ℝ) ≠ 0 := by positivity
  have hx : (∑ i, x i) = (m:ℝ) * avg x := by
    unfold avg
    field_simp
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hx]
  ring

theorem pooledSS (x y : Col m) (hm : 2 ≤ m) :
    totalSS x y = withinSS x y + (m:ℝ)/2 * gapSq x y := by
  unfold totalSS withinSS gapSq
  rw [shiftSS x hm ((avg x+avg y)/2),shiftSS y hm ((avg x+avg y)/2)]
  ring

-- Scaling constant common to features of a given balanced sample.
def claim_38 : Prop :=
  ∀ (m p : ℕ), 2 ≤ m → ∀ (x y : Fin p → Col m) (b : ℝ),
    (b = 2*m ∨ b = 2*m-1) → (∀ i, 0 < withinSS (x i) (y i)) →
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      omegaSquared (x i) (y i) b = c^2 * tSquared (x i) (y i)

theorem refute_claim_38 : ¬ claim_38 := by
  intro h
  let x : Fin 2 → Col 2 := ![![2,0],![3,1]]
  let y : Fin 2 → Col 2 := ![![0,-2],![-1,-3]]
  obtain ⟨c,_,hc⟩ := h 2 2 le_rfl x y 3 (by norm_num)
    (by intro i; fin_cases i <;> norm_num [withinSS,avg,x,y,Fin.sum_univ_two])
  have he := hc 0
  have hf := hc 1
  norm_num [omegaSquared,tSquared,totalSS,gapSq,withinSS,avg,x,y,Fin.sum_univ_two] at he hf
  nlinarith

def claim_39 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (x y z w : Col m) (b : ℝ), (b = 2*m ∨ b = 2*m-1) →
    0 < withinSS x y → 0 < withinSS z w →
    (omegaSquared x y b ≤ omegaSquared z w b ↔ tSquared x y ≤ tSquared z w)

theorem prove_claim_39 : claim_39 := by
  intro m hm x y z w b hb hx hz
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hb' : 0 < b := by rcases hb with rfl|rfl <;> linarith
  have hp (u v : Col m) (hv : 0 < withinSS u v) : 0 < totalSS u v := by
    rw [pooledSS _ _ hm]
    unfold gapSq
    positivity
  have hq : 0 < (m:ℝ)*((m:ℝ)-1) := mul_pos (by positivity) (by linarith)
  have hr : 0 < (m:ℝ)^2*b := by positivity
  unfold omegaSquared tSquared
  rw [div_le_div_iff₀ (hp x y hx) (hp z w hz),div_le_div_iff₀ hx hz,
    pooledSS x y hm,pooledSS z w hm,mul_assoc ((m:ℝ)^2*b),mul_assoc ((m:ℝ)^2*b),
    mul_le_mul_iff_right₀ hr,mul_assoc ((m:ℝ)*(m-1)),mul_assoc ((m:ℝ)*(m-1)),
    mul_le_mul_iff_right₀ hq]
  constructor <;> intro e <;> linarith

noncomputable def fitLoss (X : Design n d) (y : Col n) (a : Col d) :=
  (∑ i, (y i - (X *ᵥ a) i)^2) / (2*n:ℝ)

noncomputable def weighted (X : Design n d) (y : Col n) (w a : Col d) :=
  fitLoss X y a + ∑ j, w j * |a j|

-- Check the stated constant, without quotienting the objective by additive constants.
def claim_41 : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d → ∀ (X : Design n d) (y : Col n)
    (pen : Fin d → ℝ → ℝ) (b a w : Col d),
    (∀ i, HasDerivAt (pen i) (w i) |b i|) → (∀ i, 0 ≤ w i) →
    weighted X y w a + (∑ i, pen i |b i|) =
      fitLoss X y a + ∑ i, (pen i |b i| + w i * (|a i|-|b i|))

theorem refute_claim_41 : ¬ claim_41 := by
  intro h
  have hc := h 2 1 (by decide) one_pos (![![1],![-1]] : Design 2 1) ![1,-1]
    (fun _ t => t) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => hasDerivAt_id' _) (fun _ => zero_le_one)
  norm_num [weighted] at hc

def claim_42 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (X : Design n d) (y : Col n) (w a b : Col d),
    (∀ i, 0 ≤ w i) → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
    weighted X y w (r • a + s • b) ≤ r * weighted X y w a + s * weighted X y w b

theorem prove_claim_42 : claim_42 := by
  intro n d hn X y w a b hw r s hr hs hrs
  have sqc (u v : ℝ) : (r*u+s*v)^2 ≤ r*u^2 + s*v^2 := by
    have h' : r*u^2 + s*v^2 = (r+s)*(r*u^2 + s*v^2) := by rw [hrs,one_mul]
    rw [h']
    nlinarith [show 0 ≤ r*s*(u-v)^2 by positivity]
  have h : fitLoss X y (r • a + s • b) ≤ r * fitLoss X y a + s * fitLoss X y b := by
    unfold fitLoss
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [show y i - (r*(X *ᵥ a) i + s*(X *ᵥ b) i) =
      r*(y i - (X *ᵥ a) i)+s*(y i - (X *ᵥ b) i) by
        linear_combination -y i * hrs]
    exact sqc _ _
  unfold weighted
  rw [mul_add,mul_add,add_add_add_comm (r*_)]
  refine add_le_add h ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have step := mul_le_mul_of_nonneg_left (abs_add_le (r*a i) (s*b i)) (hw i)
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] at step
  linarith

noncomputable def scadD (a l x : ℝ) :=
  l * ((if x ≤ l then 1 else 0) +
    max (a*l-x) 0 / ((a-1)*l) * (if l < x then 1 else 0))

def claim_43 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (X : Design n d) (y : Col n) (a : ℝ) (l b : Col d),
    2 < a → (∀ i, 0 < l i) →
    weighted X y (fun i => |scadD a (l i) (|(0:Col d) i|)|) b = weighted X y l b

theorem prove_claim_43 : claim_43 := by
  intro n d hn X y a l b ha hl
  have h : (fun i => |scadD a (l i) (|(0:Col d) i|)|) = l := by
    ext i
    simp [scadD,(hl i).le,not_lt.mpr (hl i).le,abs_of_pos (hl i)]
  rw [h]

-- Root-n consistency in probability, coordinatewise in fixed dimension.
def claim_44 : Prop :=
  ∀ g l : ℝ, 0 ≤ g → 0 ≤ l → ∀ (d : ℕ) (b : Col d)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ℕ → Ω → Col d), (∀ n, Measurable (u n)) →
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ (n:ℕ) in atTop,
      P.real {w | ∃ i, K < √(n:ℝ)*|u n w i - b i|} ≤ ε) →
    (∀ n, ∀ᵐ w ∂P, ∀ i, u n w i ≠ 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ᵐ w ∂P, ∀ i,
      c * |deriv (fun x : ℝ => x ^ (1-g)) (|u n w i|)| = l/|u n w i|^g

theorem refute_claim_44 : ¬ claim_44 := by
  intro h
  obtain ⟨c,hc,hw⟩ := h 1 1 zero_le_one zero_le_one 1 (fun _ => 1) ℝ
    (Measure.dirac 0) (fun _ _ _ => 1) (fun _ => measurable_const)
    (by intro ε he; refine ⟨1,one_pos,?_⟩; simp [he.le]) (by simp)
  obtain ⟨w,hn⟩ := (hw 1).exists
  have h1 := hn 0
  norm_num at h1

noncomputable def dsCorr (X : Design n d) (y : Col n) (z : Col d) :=
  Xᵀ *ᵥ (y - X *ᵥ z)

def claim_45 : Prop :=
  ∀ (n d : ℕ) (X : Design n d) (y : Col n) (l s : ℝ), 0 < l → 0 < s →
    ∀ (z : Col d) (t : ℝ),
    ((∀ i, |dsCorr X y z i| ≤ l*s) ∧ (∑ i, |z i|) ≤ t) ↔
      ∃ u : Col d, (∀ i, -u i ≤ z i ∧ z i ≤ u i) ∧
        (∀ i, -(l*s) ≤ dsCorr X y z i ∧ dsCorr X y z i ≤ l*s) ∧ (∑ i, u i) ≤ t

theorem prove_claim_45 : claim_45 := by
  intro n d X y l s hl hs z t
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i => |z i|,fun i => abs_le.mp le_rfl,fun i => abs_le.mp (h i),k⟩
  · rintro ⟨u,h,e,k⟩
    exact ⟨fun i => abs_le.mpr (e i),le_trans (Finset.sum_le_sum fun i _ => abs_le.mpr (h i)) k⟩

def claim_46 : Prop :=
  ∀ (p d : ℕ → ℕ) (ξ : ℝ), 0 < ξ →
    (∀ᶠ n in atTop, 1 ≤ p n ∧ 1 ≤ d n ∧ d n < n) →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ exp (B*(n:ℝ)^ξ)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |log (p n)| ≤ C*(n:ℝ)^ξ ∧ log (d n) < log (n:ℝ)

theorem prove_claim_46 : claim_46 := by
  rintro p d ξ hξ h ⟨B,hB,hp⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hp] with n h h'
  have h1 : (1:ℝ) ≤ p n := by exact_mod_cast h.1
  have hd : (0:ℝ) < d n := by exact_mod_cast (show 0 < d n from h.2.1)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact ⟨(Real.log_le_iff_le_exp (by linarith : (0:ℝ) < p n)).mpr h',
    Real.log_lt_log hd (by exact_mod_cast h.2.2)⟩

-- OLS refitting, with each selected coefficient free to vary.
noncomputable def rss (r : Col n) := ∑ i, r i ^ 2

def claim_50 : Prop :=
  ∀ (n d : ℕ) (X : Design n d) (y : Col n) (a : Col d),
    (∀ b, rss (y - X *ᵥ a) ≤ rss (y - X *ᵥ b)) →
    ∀ j, ∑ i, X i j * (y - X *ᵥ a) i = 0

theorem prove_claim_50 : claim_50 := by
  intro n d X y a ha j
  let r := y - X *ᵥ a
  let u := fun i => X i j
  let v := cross u r
  let w := rss u
  have h0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (t : ℝ) : 0 ≤ t^2*w - 2*t*v := by
    specialize ha (a + Pi.single j t)
    have hx : X *ᵥ Pi.single j t = fun i => X i j * t := by
      ext i
      simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    rw [Matrix.mulVec_add,hx,← sub_sub] at ha
    have he : rss (r - fun i => X i j * t) = rss r + (t^2*w - 2*t*v) := by
      dsimp [w,v,rss,cross,u]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    change rss r ≤ rss (r - fun i => X i j * t) at ha
    rw [he] at ha
    linarith
  specialize h (v/(w+1))
  have hp : 0 < w+1 := by linarith
  field_simp at h
  change v = 0
  nlinarith [sq_nonneg v,mul_nonneg h0 (sq_nonneg v)]

-- Compare the SIS singleton against normalized matching pursuit at every step.
def claim_51 : Prop :=
  ∀ (p n : ℕ) (X : Design n p) (r : Col n) (S : Finset (Fin p)) (b : ℝ),
    0 < b → (∀ j ∈ S, ∑ i, X i j ^ 2 = b) → ∀ j ∈ S,
    (∀ k ∈ S, |(Xᵀ *ᵥ r) k| ≤ |(Xᵀ *ᵥ r) j|) ↔
    (∀ k ∈ S, |∑ i, X i k / √b * r i| ≤ |∑ i, X i j / √b * r i|)

theorem prove_claim_51 : claim_51 := by
  intro p n X r S b hb he j hj
  have hn (i) : ∑ k, X k i / √b * r k = (√b)⁻¹ * (Xᵀ *ᵥ r) i := by
    change _ = _ * ∑ k, X k i * r k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h0 : 0 < |(√b)⁻¹| := by positivity
  simp only [hn,abs_mul,mul_le_mul_iff_right₀ h0]

def claim_52 : Prop :=
  ∃ L : Col 3 ≃ₗ[ℝ] Col 3, ∀ w : Col 3, L w = ![w 0,w 1-w 0,w 2-w 1]

theorem prove_claim_52 : claim_52 := by
  let L : Col 3 ≃ₗ[ℝ] Col 3 :=
    { toFun := fun w => ![w 0,w 1-w 0,w 2-w 1]
      invFun := fun z => ![z 0,z 0+z 1,z 0+z 1+z 2]
      left_inv := by intro w; ext i; fin_cases i <;> simp <;> ring
      right_inv := by intro z; ext i; fin_cases i <;> simp <;> ring
      map_add' := by intro u v; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro a v; ext i; fin_cases i <;> simp <;> ring }
  exact ⟨L,fun w => rfl⟩

-- Table entries: twice the size (to preserve half integers), error in thousandths.
structure SimRow where
  dim : ℕ
  s : ℕ
  screened : ℕ × ℕ
  dsScreened : ℕ × ℕ
  dsScad : ℕ × ℕ
  dsAdaptive : ℕ × ℕ
  raw : Option ((ℕ × ℕ) × (ℕ × ℕ))

def bestSIS (r : SimRow) : Prop :=
  let smaller := fun (a b : ℕ × ℕ) => a.1 < b.1 ∧ a.2 < b.2
  smaller r.screened r.dsScreened ∧ smaller r.screened r.dsScad ∧
  smaller r.screened r.dsAdaptive ∧ r.dsScad.2 < r.dsAdaptive.2 ∧
  match r.raw with
  | none => r.dim = 20000
  | some (ds,lasso) => smaller r.screened ds ∧ smaller r.screened lasso ∧
                       r.dsScreened.2 < ds.2

def simIa : SimRow :=
  ⟨1000,8,(30,374),(74,795),(54,614),(68,1269),some ((2000,1381),(125,895))⟩
def simIb : SimRow := ⟨20000,18,(74,288),(238,732),(121,372),(198,1014),none⟩

def claim_47 : Prop := bestSIS simIa ∧ bestSIS simIb

theorem prove_claim_47 : claim_47 := by
  norm_num [claim_47,bestSIS,simIa,simIb]

def simIIa : SimRow :=
  ⟨1000,5,(42,331),(112,727),(54,476),(104,1204),some ((2000,1256),(182,1257))⟩
def simIIb : SimRow :=
  ⟨1000,8,(36,458),(112,1014),(63,787),(102,1824),some ((2000,1465),(148,1257))⟩
def simIIc : SimRow := ⟨20000,14,(72,367),(238,986),(108,743),(172,1762),none⟩

def claim_48 : Prop := bestSIS simIIa ∧ bestSIS simIIb ∧ bestSIS simIIc ∧
  ∃ raw, simIIa.raw = some raw ∧ simIIa.s < raw.2.1 / 2 ∧ (raw.2.2:ℚ) / 3304 > 1/3

theorem prove_claim_48 : claim_48 := by
  refine ⟨?_,?_,?_,((2000,1256),(182,1257)),rfl,?_⟩ <;> norm_num [bestSIS,simIIa,simIIb,simIIc]

-- (training errors, test errors, genes) in 38 + 34 patients.
def benchLD : ℕ × ℕ × ℕ := (0,1,16)
def benchNB : ℕ × ℕ × ℕ := (4,1,16)
def benchNS : ℕ × ℕ × ℕ := (1,2,21)

def claim_49 : Prop :=
  38 + 34 = (72 : ℕ) ∧ benchLD = (0,1,16) ∧ benchNB = (4,1,16) ∧
  benchNS = (1,2,21) ∧
  ∀ a ∈ [benchLD,benchNB], a.2.2 < benchNS.2.2 ∧
    (a.2.1:ℚ)/34 = (benchNS.2.1:ℚ)/34/2 ∧ a.1 ≤ 38 ∧ a.2.1 ≤ 34

theorem prove_claim_49 : claim_49 := by
  simp [claim_49,benchLD,benchNB,benchNS]
  <;> norm_num

-- n variables collected and n−1 variables compared, when read as a single final set.
def claim_53 : Prop :=
  ∀ p ∈ [100,1000], ∀ n ∈ [(20:ℕ),50,70], (p = 100 → n ≠ 70) →
    ∃ a : Finset (Fin p), a.card = n ∧ a.card = n-1

theorem refute_claim_53 : ¬ claim_53 := by
  intro h
  obtain ⟨a,h₁,h₂⟩ := h 100 (by simp) 20 (by simp) (by decide)
  omega

-- Table 4. p,n,rho (tenths), SIS, Lasso, ISIS (thousandths).
abbrev Rates := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def tabFour : List Rates :=
 [(100,20,0,755,970,1000), (100,20,1,855,990,1000),
  (100,20,5,690,985,1000), (100,20,9,670,870,1000),
  (100,50,0,1000,1000,1000),(100,50,1,1000,1000,1000),
  (100,50,5,1000,1000,1000),(100,50,9,1000,1000,1000),
  (1000,20,0,205,340,1000),(1000,20,1,255,555,1000),
  (1000,20,5,145,556,1000),(1000,20,9,85,220,1000),
  (1000,50,0,990,1000,1000),(1000,50,1,960,1000,1000),
  (1000,50,5,870,1000,1000),(1000,50,9,860,1000,1000),
  (1000,70,0,1000,1000,1000),(1000,70,1,995,1000,1000),
  (1000,70,5,970,1000,1000),(1000,70,9,970,1000,1000)]

def showing200 (x : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 200 ∧ 2000*k ≤ 400*x + 200 ∧ 400*x ≤ 2000*k + 200

def allRates (r : Rates) : Prop :=
  showing200 r.2.2.2.1 ∧ showing200 r.2.2.2.2.1 ∧ showing200 r.2.2.2.2.2

def claim_54 : Prop := ∀ r ∈ tabFour, allRates r

theorem refute_claim_54 : ¬ claim_54 := by
  intro h
  have hm : (1000,20,5,145,556,1000) ∈ tabFour := by decide
  have hw : showing200 556 := (h _ hm).2.1
  obtain ⟨k,hk,u,v⟩ := hw
  omega

def performance (r : Rates) : Prop :=
  r.2.2.2.1 ≤ r.2.2.2.2.1 ∧ r.2.2.2.2.1 ≤ r.2.2.2.2.2 ∧
  r.2.2.2.2.2 = 1000 ∧ (50 ≤ r.2.1 → r.2.2.2.2.1 - r.2.2.2.1 ≤ 140)

def claim_71 : Prop := tabFour.length = 20 ∧ (∀ r ∈ tabFour, performance r) ∧
  (∃ r ∈ tabFour, r.2.2.2.1 < r.2.2.2.2.1 ∧ r.2.2.2.2.1 < r.2.2.2.2.2) ∧
  (∀ r ∈ tabFour, r.1 = 100 → ∃ q ∈ tabFour,
    q.1 = 1000 ∧ q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1 ∧
    q.2.2.2.1 ≤ r.2.2.2.1 ∧ q.2.2.2.2.1 ≤ r.2.2.2.2.1)

theorem prove_claim_71 : claim_71 := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp [tabFour,performance]
  · exact ⟨(100,20,0,755,970,1000),by decide,by decide,by decide⟩
  · simp [tabFour]

def tabFive : List Rates :=
  [(100,20,5,25,0,1000),(100,50,5,490,360,1000),(100,70,5,740,915,1000),
   (1000,20,5,0,0,1000),(1000,50,5,0,0,1000),(1000,70,5,0,0,1000)]
def tabSix : List Rates :=
  [(100,20,5,0,0,1000),(100,50,5,285,310,1000),(100,70,5,645,890,1000),
   (1000,20,5,0,0,1000),(1000,50,5,0,0,1000),(1000,70,5,0,0,1000)]
def winsAll (r : Rates) : Prop :=
  r.2.2.2.2.2 = 1000 ∧ max r.2.2.2.1 r.2.2.2.2.1 < r.2.2.2.2.2

def claim_56 : Prop :=
  (∀ r ∈ tabFive, winsAll r) ∧
  (tabFive.filter fun r => r.2.2.2.2.1 < r.2.2.2.1).length >
  (tabFive.filter fun r => r.2.2.2.1 < r.2.2.2.2.1).length ∧
  (tabFive.map fun r => r.2.2.2.1).sum < (tabFive.map fun r => r.2.2.2.2.1).sum

theorem prove_claim_56 : claim_56 := by
  refine ⟨?_,by decide,by decide⟩
  simp [tabFive,winsAll]

def claim_59 : Prop := ∀ r ∈ tabSix, winsAll r

theorem prove_claim_59 : claim_59 := by
  simp [claim_59,tabSix,winsAll]

def improves (r : SimRow) (size err : ℕ) :=
  size < r.screened.1 ∧ err < r.screened.2

def claim_60 : Prop :=
  improves simIa 26 329 ∧ improves simIb 62 246 ∧ improves simIIa 22 223 ∧
  improves simIIb 27 366 ∧ improves simIIc 54 315 ∧
  (simIa.screened.2-329 < simIIa.screened.2-223) ∧
  (simIa.screened.2-329 < simIIb.screened.2-366) ∧
  (simIb.screened.2-246 < simIIc.screened.2-315)

theorem prove_claim_60 : claim_60 := by
  norm_num [claim_60,improves,simIa,simIb,simIIa,simIIb,simIIc]

-- Section 4.2.  Noise has index 0. Indices 1,...,p are those in print.
noncomputable def rhoRoot := Real.sqrt (1/2)
noncomputable def simCov (third : Bool) (i j : ℕ) : ℝ :=
  if i = j then 1 else
  if i = 0 ∨ j = 0 then 0 else
  if third = true ∧ (i = 5 ∨ j = 5) then 0 else
  if i = 4 ∨ j = 4 then rhoRoot else 1/2

noncomputable def responseCov (third : Bool) (i : ℕ) :=
  let c := simCov third i
  5 * c 1 + 5 * c 2 + 5 * c 3 - 15 * rhoRoot * c 4 +
    (if third then c 5 else 0) + c 0

noncomputable def responseVar (third : Bool) :=
  let c := responseCov third
  5 * c 1 + 5 * c 2 + 5 * c 3 - 15 * rhoRoot * c 4 +
    (if third then c 5 else 0) + c 0

noncomputable def marginal (third : Bool) (i : ℕ) :=
  responseCov third i / Real.sqrt (simCov third i i * responseVar third)

theorem rhoSq : rhoRoot ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem varExample : responseVar false = 77/2 ∧ responseVar true = 79/2 := by
  constructor <;> norm_num [responseVar,responseCov,simCov] <;> nlinarith [rhoSq]

def claim_55 : Prop :=
  ∀ p ∈ [(100:ℕ),1000], 4 ≤ p ∧ 0 < responseVar false ∧
    responseCov false 4 = 0 ∧ marginal false 4 = 0

theorem prove_claim_55 : claim_55 := by
  intro p hp
  have h : responseCov false 4 = 0 := by norm_num [responseCov,simCov] <;> ring
  rw [show marginal false 4 = 0 by simp [marginal,h],h,varExample.1]
  simp at hp
  rcases hp with rfl|rfl <;> norm_num

def claim_57 : Prop :=
  ∀ p ∈ [(100:ℕ),1000], 5 ≤ p ∧ 0 < responseVar true ∧ marginal true 4 = 0 ∧
    simCov true 5 5 / responseVar true = simCov true 0 0 / responseVar true ∧
    marginal true 5 ^ 2 = marginal true 0 ^ 2 ∧
    marginal true 5 ^ 2 = 2/79

theorem prove_claim_57 : claim_57 := by
  intro p hp
  have hp' : 5 ≤ p := by simp at hp; omega
  have h : responseCov true 4 = 0 := by norm_num [responseCov,simCov] <;> ring
  have e : responseCov true 5 = 1 := by norm_num [responseCov,simCov]
  have z : responseCov true 0 = 1 := by norm_num [responseCov,simCov]
  refine ⟨hp',?_,?_,?_,?_,?_⟩ <;>
    norm_num [marginal, h,e,z,simCov,varExample.2,div_pow,Real.sq_sqrt]

def claim_58 : Prop :=
  ∀ p ∈ [(100:ℕ),1000], ∀ j : ℕ, 6 ≤ j → j ≤ p →
    |marginal true 5| < |marginal true j|

theorem refute_claim_58 : ¬ claim_58 := by
  intro h
  have hj : responseCov true 6 = 0 := by
    norm_num [responseCov,simCov]
    nlinarith [rhoSq]
  have z : marginal true 6 = 0 := by simp [marginal,hj]
  have hlt := h 100 (by simp) 6 (by decide) (by decide)
  rw [z,abs_zero] at hlt
  exact (abs_nonneg _).not_gt hlt

theorem directionExampleIII (j : ℕ) (hj : 6 ≤ j) :
    |marginal true j| < |marginal true 5| := by
  have h : responseCov true j = 0 := by
    norm_num [responseCov,simCov,show j≠0 by omega,show j≠1 by omega,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega]
    nlinarith [rhoSq]
  have e : responseCov true 5 = 1 := by norm_num [responseCov,simCov]
  norm_num [marginal,h,e,simCov,varExample.2]
  <;> positivity

-- Population identity under condition 3. C is the predictor covariance;
-- noise is independent and centered, so its cross-covariance is zero.
def claim_62 : Prop :=
  ∀ (p : ℕ) (C : Design p p) (b : Col p),
    (∀ i, C i i = 1) →
    (∀ i j, b i ≠ 0 → b j ≠ 0 → i ≠ j → C i j = 0) →
    (∃ i, b i ≠ 0) →
    IsLeast {x : ℝ | ∃ i, b i ≠ 0 ∧ x = |(C *ᵥ b) i / b i|} 1

theorem prove_claim_62 : claim_62 := by
  rintro p C b hd ho ⟨j,hj⟩
  have h (i) (hi : b i ≠ 0) : |(C *ᵥ b) i / b i| = 1 := by
    have hh : (C *ᵥ b) i = b i := by
      change (∑ k, C i k * b k) = b i
      rw [Finset.sum_eq_single i,hd,one_mul]
      · intro k _ hk
        by_cases hb : b k = 0
        · simp [hb]
        simp [ho i k hi hb (Ne.symm hk)]
      · simp
    simp [hh,hi]
  exact ⟨⟨j,hj,(h j hj).symm⟩,by rintro x ⟨i,hi,rfl⟩; exact (h i hi).ge⟩

def orth (U : Design p p) := Uᵀ * U = 1 ∧ U * Uᵀ = 1

noncomputable def embedMat (R : Design n p) (a : Col n) :=
  Rᵀ * diagonal a * R

theorem embedMul (R : Design n p) (h : R * Rᵀ = 1) (a b : Col n) :
    embedMat R a * embedMat R b = embedMat R (a*b) := by
  unfold embedMat
  rw [Matrix.mul_assoc (Rᵀ * diagonal a) R, ← Matrix.mul_assoc R (Rᵀ * diagonal b),
    ← Matrix.mul_assoc R Rᵀ, h,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc Rᵀ,diagonal_mul_diagonal]
  rfl

theorem embedOne (R : Design n p) : embedMat R 1 = Rᵀ * R := by
  unfold embedMat
  change Rᵀ * diagonal (fun _ => (1:ℝ)) * R = _
  rw [diagonal_one, Matrix.mul_one]

noncomputable def firstRows (h : n ≤ p) : Design n p :=
  Matrix.of fun i j => if i.castLE h = j then 1 else 0

theorem firstOrtho (h : n ≤ p) : firstRows h * (firstRows h)ᵀ = 1 := by
  ext i j
  simp [Matrix.mul_apply,firstRows,Matrix.one_apply]
  <;> simp [Fin.ext_iff,eq_comm]

theorem frameOrtho (E : Design n p) (U : Design p p)
    (he : E*Eᵀ = 1) (hu : orth U) : (E*U)*(E*U)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc U,hu.2,Matrix.one_mul,he]

def claim_67 : Prop :=
  ∀ n p : ℕ, ∀ h : n < p, ∀ (V : Design n n) (U : Design p p) (a : Col n)
    (Z : Design n p), orth V → orth U → (∀ i, 0 < a i) →
    let R := firstRows h.le * U
    Z = V * diagonal (fun i => √(a i)) * R →
    Zᵀ * Z = embedMat R a ∧ mp (Zᵀ*Z) (embedMat R (a⁻¹)) ∧
      embedMat R (a⁻¹) * (Zᵀ*Z) = Uᵀ * (firstRows h.le)ᵀ * firstRows h.le * U

theorem prove_claim_67 : claim_67 := by
  intro n p h V U a Z hv hu ha R H
  have hr : R * Rᵀ = 1 := frameOrtho _ _ (firstOrtho h.le) hu
  have hg : Zᵀ*Z = embedMat R a := by
    rw [H,transpose_mul,transpose_mul V,diagonal_transpose]
    unfold embedMat
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V,hv.1,Matrix.one_mul,← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have he : (fun i => √(a i)*√(a i)) = a := by
      ext i
      exact Real.mul_self_sqrt (ha i).le
    rw [he]
  have ha1 : a*a⁻¹ = 1 := by ext i; simp [(ha i).ne']
  have ha2 : a⁻¹*a = 1 := by ext i; simp [(ha i).ne']
  refine ⟨hg,?_,?_⟩
  · rw [hg]
    unfold mp
    rw [embedMul _ hr a a⁻¹,embedMul _ hr a⁻¹ a,ha1,ha2,embedMul _ hr 1 a,embedMul _ hr 1 a⁻¹,
      one_mul,one_mul,embedOne,transpose_mul,transpose_transpose]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [hg,embedMul _ hr,ha2,embedOne]
    dsimp [R]
    rw [transpose_mul,Matrix.mul_assoc (Uᵀ * _)]

def grass (n : ℕ) (G : Design p p) : Prop :=
  ∃ (h : n ≤ p) (U : Design p p), orth U ∧
    G = Uᵀ * ((firstRows h)ᵀ * firstRows h) * U

def claim_68 : Prop :=
  ∀ n p : ℕ, n < p → ∀ G H : Design p p, grass n G → grass n H →
    ∃ Q : Design p p, orth Q ∧ Qᵀ * G * Q = H

theorem prove_claim_68 : claim_68 := by
  rintro n p hn _ _ ⟨h,U,hu,rfl⟩ ⟨_,V,hv,rfl⟩
  refine ⟨Uᵀ * V,⟨?_,?_⟩,?_⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc U,
      hu.2,Matrix.one_mul,hv.1]
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,
      hv.2,Matrix.one_mul,hu.1]
  · simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ,hu.2,Matrix.one_mul,
      ← Matrix.mul_assoc U Uᵀ,hu.2,Matrix.one_mul]

-- Squared row singular values, including all zero eigenvalues in the row Gram matrix.
def boundsRows {α : Type} [Fintype α] (X : Matrix α (Fin p) ℝ) (a b : ℝ) : Prop :=
  ∀ v : α → ℝ,
    a * (∑ i, v i^2) ≤ (∑ j, (v ᵥ* X) j ^ 2) ∧
    (∑ j, (v ᵥ* X) j ^ 2) ≤ b * (∑ i, v i^2)

def claim_69 : Prop :=
  ∀ (n m p : ℕ), n < p → ∀ (Z : Design n p) (W : Design m p) (a b : ℝ),
    boundsRows (fromRows Z W) a b → boundsRows Z a b

theorem prove_claim_69 : claim_69 := by
  intro n m p _ Z W a b h v
  specialize h (Sum.elim v (0 : Col m))
  rw [sumElim_vecMul_fromRows] at h
  simpa [Fintype.sum_sum_type] using h

noncomputable def kept (p : ℕ) (δ : ℝ) (k : ℕ) : ℕ := ⌊δ^k*p⌋₊
def stopped (n p : ℕ) (δ : ℝ) (k : ℕ) :=
  0 < k ∧ kept p δ k < n ∧ n ≤ kept p δ (k-1)

theorem npow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

-- A permitted tuning. Here q = 1 - 2κ - τ. Both inequalities keep the rounding.
def claim_64 : Prop :=
  ∀ (p : ℕ → ℕ) (q : ℝ), 0 < q → q ≤ 1 → (∀ᶠ n in atTop, n < p n) →
    ∃ (θ : ℝ) (δ : ℕ → ℝ), 0 < θ ∧ θ < q ∧
      Tendsto (fun n : ℕ => δ n * (n:ℝ)^q) atTop atTop ∧
      ∀ᶠ (n : ℕ) in atTop, 0 < δ n ∧ δ n < 1 ∧
        let d := kept (p n) (δ n) 1
        (d:ℝ) ≤ (p n:ℝ)/(n:ℝ)^θ ∧ (p n:ℝ)/(n:ℝ)^θ < (d:ℝ)+1

theorem prove_claim_64 : claim_64 := by
  intro p q hq hq1 hp
  let a := q/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a < q := by dsimp [a]; linarith
  refine ⟨a,fun n => 1/(n:ℝ)^a,ha,hb,?_,?_⟩
  · apply (npow (sub_pos.mpr hb)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.rpow_sub (by positivity : 0 < (n:ℝ))]
    ring
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn1 : (1:ℝ) < n := by exact_mod_cast hn
    have h := Real.one_lt_rpow hn1 ha
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr h,?_⟩
    dsimp [kept]
    rw [pow_one,show (1:ℝ)/(n:ℝ)^a * p n = (p n:ℝ)/(n:ℝ)^a by ring]
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

-- Test the asserted implication for the dimension sequence, independently
-- of the probability of retaining the true support.
def claim_65 : Prop :=
  ∀ (p : ℕ → ℕ) (δ : ℕ → ℝ) (ξ κ τ θ : ℝ),
    (∀ᶠ n in atTop, n < p n ∧ 0 < δ n ∧ δ n < 1) →
    0 ≤ κ → 0 ≤ τ → 2*κ+τ < 1 → 0 < ξ → ξ < 1-2*κ → θ < 1-2*κ-τ →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ (n : ℕ) in atTop, log (p n) ≤ B*(n:ℝ)^ξ) →
    Tendsto (fun n : ℕ => δ n * (n:ℝ)^(1-2*κ-τ)) atTop atTop →
    Tendsto (fun n : ℕ => δ n * (n:ℝ)^θ) atTop atTop →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ (n : ℕ) in atTop, ∃ k : ℕ,
      stopped n (p n) (δ n) k ∧ (k:ℝ) ≤ C * (log (p n)/log n) ∧
        log (p n)/log n ≤ D * (n:ℝ)^ξ

theorem refute_claim_65 : ¬ claim_65 := by
  intro h
  have hd : ∀ᶠ n : ℕ in atTop, n < n^2 ∧ (0:ℝ)<1/2 ∧ (1:ℝ)/2<1 := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    exact ⟨by nlinarith,by norm_num,by norm_num⟩
  have hl : ∀ᶠ n : ℕ in atTop, log (↑(n^2 : ℕ)) ≤ 2*(n:ℝ)^((1:ℝ)/2) := by
    have hu := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hu] with n hn
    rw [Nat.cast_pow,Real.log_pow]
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (show 0 ≤ (n:ℝ)^((1:ℝ)/2) by positivity),one_mul] at hn
    push_cast
    linarith
  obtain ⟨C,D,hC,hD,hk⟩ := h (fun n => n^2) (fun _ => 1/2) (1/2) 0 0 (1/2)
    hd le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨2,by norm_num,hl⟩
    ((npow (show (0:ℝ)<1-2*0-0 by norm_num)).const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    ((npow (show (0:ℝ)<1/2 by norm_num)).const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C)
  have ev : ∀ᶠ (n : ℕ) in atTop, (2:ℝ)^K < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,⟨k,hs,hck,_⟩,hn,h2⟩ := (hk.and ((eventually_gt_atTop 1).and ev)).exists
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have e : Real.log (↑(n^2 : ℕ)) / log n = 2 := by
    rw [Nat.cast_pow,Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos hn').ne']
    norm_num
  rw [e] at hck
  have hkK : k ≤ K := by exact_mod_cast (show (k:ℝ) ≤ K by linarith)
  have ht : (n:ℝ) ≤ (1/2:ℝ)^k * ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,one_div,inv_pow,← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    have hpow : (2:ℝ)^k ≤ (2:ℝ)^K := pow_le_pow_right₀ (by norm_num) hkK
    nlinarith
  exact (not_lt.mpr ht) ((Nat.floor_lt (by positivity : 0 ≤ (1/2:ℝ)^k * ((n^2:ℕ):ℝ))).mp hs.2.1)

open ProbabilityTheory
abbrev Rows (n p : ℕ) := Fin n → Col p
def rows (X : Design n p) : Rows n p := fun i j => X i j

variable {Ω : Type} [MeasurableSpace Ω]

def sphereLaw (ν : Measure (Col p)) : Prop :=
  ∀ Q : Design p p, orth Q → ν.map Q.mulVec = ν

def white (ν : Measure (Col p)) : Prop :=
  IsProbabilityMeasure ν ∧ sphereLaw ν ∧
  (∀ i, Integrable (fun x => x i) ν ∧ (∫ x, x i ∂ν) = 0) ∧
  (∀ i j, Integrable (fun x => x i*x j) ν ∧
    (∫ x, x i*x j ∂ν) = if i = j then 1 else 0)

def iidRows (μ : Measure Ω) (Z : Ω → Design n p) (ν : Measure (Col p)) :=
  (∀ i, HasLaw (fun w => rows (Z w) i) ν μ) ∧
    iIndepFun (fun i w => rows (Z w) i) μ

def sphericalSample (μ : Measure Ω) (Z : Ω → Design n p) :=
  IsProbabilityMeasure μ ∧ ∃ ν, white ν ∧ (ν ≪ (volume : Measure (Col p))) ∧ iidRows μ Z ν

noncomputable def realNormal := gaussianReal 0 1

def normalArray (μ : Measure Ω) (Z : Ω → Design n p) :=
  IsProbabilityMeasure μ ∧ (∀ i j, HasLaw (fun w => Z w i j) realNormal μ) ∧
    iIndepFun (fun a : Fin n × Fin p => fun w => Z w a.1 a.2) μ

def frameLaw (μ : Measure Ω) (R : Ω → Design n p) :=
  IsProbabilityMeasure μ ∧ Measurable (fun w => rows (R w)) ∧
  (∀ᵐ w ∂μ, R w * (R w)ᵀ = 1) ∧
  ∀ Q : Design p p, orth Q →
    μ.map (fun w => rows (R w * Q)) = μ.map (fun w => rows (R w))

def uniformGrass (μ : Measure Ω) (n : ℕ) (G : Ω → Design p p) :=
  IsProbabilityMeasure μ ∧ Measurable (fun w => rows (G w)) ∧
  (∀ᵐ w ∂μ, grass n (G w)) ∧
  ∀ Q : Design p p, orth Q →
    μ.map (fun w => rows (Qᵀ * G w * Q)) = μ.map (fun w => rows (G w))

def projLaw (μ : Measure Ω) (Z : Ω → Design n p) (G : Ω → Design p p) :=
  sphericalSample μ Z ∧ Measurable (fun w => rows (G w)) ∧
    ∀ᵐ w ∂μ, ∃ B : Design p p, mp ((Z w)ᵀ*Z w) B ∧ G w = B*((Z w)ᵀ*Z w)

def claim_70 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ), 0 < n → n < p →
    ∀ Z : Ω → Design n p, sphericalSample μ Z → ∀ᵐ w ∂μ, (Z w).rank = n

def claim_74 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ) (h : n < p)
    (U : Ω → Design p p), frameLaw μ U →
    uniformGrass μ n (fun w => (U w)ᵀ*((firstRows h.le)ᵀ*firstRows h.le)*U w)

def claim_6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ), ∀ hn : 0 < n,
    ∀ (h : n < p) (Z : Ω → Design n p) (V : Ω → Design n n)
      (U : Ω → Design p p) (a : Ω → Col n) (G : Ω → Design p p),
    projLaw μ Z G → Measurable (fun w => rows (V w)) →
    Measurable (fun w => rows (U w)) → Measurable a →
    (∀ᵐ w ∂μ, orth (V w) ∧ orth (U w) ∧ (∀ i, 0 < a w i) ∧
      Z w = V w * diagonal (fun i => √(a w i)) * (firstRows h.le * U w)) →
    let R := fun w => firstRows h.le * U w
    (∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (H : Ω' → Design p p),
      frameLaw ν H → μ.map (fun w => rows (R w)) =
        ν.map (fun w => rows (firstRows h.le * H w))) ∧
    IndepFun a (fun w => rows (R w)) μ ∧ uniformGrass μ n G

def chiSquares (μ : Measure Ω) (z : Ω → Col n) :=
  (∀ i, HasLaw (fun w => z w i) realNormal μ) ∧
    iIndepFun (fun i w => z w i) μ

-- Beta(n/2,(p−n)/2) via the ratio of independent chi-squares.
def claim_7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ),
    0 < n → ∀ (h : n < p) (Z : Ω → Design n p) (G : Ω → Design p p), projLaw μ Z G →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
      (u : Ω' → Col n) (v : Ω' → Col (p-n)), chiSquares ν u → chiSquares ν v →
      IndepFun (fun w => rss (u w)) (fun w => rss (v w)) ν →
      let i : Fin p := ⟨0,by omega⟩
      μ.map (fun w => G w i i) =
        ν.map (fun w => rss (u w)/(rss (u w)+rss (v w)))

def claim_8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ), 0 < n → ∀ z : Ω → Col n, chiSquares μ z →
    (∀ e : ℝ, 0 < e →
      let A := (e - log (1+e))/2
      0 < A ∧ μ.real {w | rss (z w)/n > 1+e} ≤ exp (-A*n)) ∧
    (∀ e : ℝ, 0 < e → e < 1 →
      let B := (-e - log (1-e))/2
      0 < B ∧ μ.real {w | rss (z w)/n < 1-e} ≤ exp (-B*n))

def claim_9 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ),
      0 < n → ∀ (h : n < p) (Z : Ω → Design n p) (G : Ω → Design p p),
      projLaw μ Z G →
      let i : Fin p := ⟨0,by omega⟩
      μ.real {w | G w i i < a*n/p ∨ b*n/p < G w i i} ≤ 4*exp (-C*n)

-- Conditional uniformity via joint invariance under rotations fixing
-- the first coordinate, and concentration on the stated sphere.
def conditionalSphere (μ : Measure Ω) (G : Ω → Design p p) (i : Fin p) : Prop :=
  (∀ᵐ w ∂μ, (∑ j ∈ Finset.univ.erase i, (G w j i)^2) = G w i i - (G w i i)^2) ∧
    ∀ Q : Design p p, orth Q → Q *ᵥ (Pi.single i 1) = Pi.single i 1 →
    μ.map (fun w => (G w i i,Q *ᵥ (G w).col i)) =
      μ.map (fun w => (G w i i,(G w).col i))

def claim_10 : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ), ∀ hn : 0 < n,
    ∀ (h : n < p) (Z : Ω → Design n p) (G : Ω → Design p p), projLaw μ Z G →
      conditionalSphere μ G ⟨0,by omega⟩) ∧
  ∀ C : ℝ, 0 < C → ∃ c : ℝ, 1 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ), ∀ hn : 0 < n,
    ∀ (h : n < p) (Z : Ω → Design n p) (G : Ω → Design p p) (W : Ω → ℝ),
    projLaw μ Z G → HasLaw W realNormal μ →
    IndepFun W (fun w => (G w).col ⟨0,by omega⟩) μ →
      μ.real {w | |G w ⟨1,by omega⟩ ⟨0,by omega⟩| > c*√(n:ℝ)/p*|W w|} ≤
        3*exp (-C*n)

def medianOf (μ : Measure Ω) (v : Ω → ℝ) (m : ℝ) :=
  1/2 ≤ μ.real {w | v w ≤ m} ∧ 1/2 ≤ μ.real {w | m ≤ v w}

def rootSpectrum (μ : Measure Ω) (Z : Ω → Design n p) (s : Ω → Col n) :=
  Measurable s ∧ (∀ i, Integrable (fun w => s w i) μ) ∧
    ∀ᵐ w ∂μ, Monotone (s w) ∧ (∀ i, 0 ≤ s w i) ∧
      ∃ U : Design n n, orth U ∧
        ((p:ℝ)⁻¹ • (Z w * (Z w)ᵀ)) =
          Uᵀ * diagonal (fun i => s w i ^ 2) * U

def claim_11 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (n p : ℕ), 0 < n → n ≤ p → ∀ (Z : Ω → Design n p) (s : Ω → Col n),
    normalArray μ Z → rootSpectrum μ Z s → ∀ (i : Fin n) (r : ℝ),
    0 < r →
    let v := fun w => s w i
    let bound := C*exp (-(p:ℝ)*r^2/C)
    μ.real {w | |v w - ∫ x, v x ∂μ| > r} ≤ bound ∧
      ∀ m : ℝ, medianOf μ v m → μ.real {w | |v w - m| > r} ≤ bound

def extremeLaws (n p : ℕ) (u v : ℝ) : Prop :=
  ∃ (h : 0 < n) (μ : Measure (Rows n p)) (s : Rows n p → Col n),
    normalArray μ Matrix.of ∧ rootSpectrum μ Matrix.of s ∧
    medianOf μ (fun w => s w ⟨n-1, by omega⟩) u ∧
    v = ∫ w, s w ⟨0,h⟩ ∂μ

def claim_12 : Prop :=
  ∀ (p : ℕ → ℕ) (γ : ℝ) (u v : ℕ → ℝ), 1 < γ →
    Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 γ) →
    (∀ᶠ n in atTop, extremeLaws n (p n) (u n) (v n)) →
    Tendsto u atTop (𝓝 (1+γ^(-(1:ℝ)/2))) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, 1-γ^(-(1:ℝ)/2)-e ≤ v n

-- Both extreme events at once, as printed in (16).
noncomputable def ray (Z : Design n p) (J : Finset (Fin p)) (v : Col n) :=
  (∑ j ∈ J, (v ᵥ* Z) j ^ 2) / J.card

def bothBad (Z : Design n p) (J : Finset (Fin p)) (a : ℝ) :=
  (∃ v : Col n, rss v = 1 ∧ a < ray Z J v) ∧
    (∃ v : Col n, rss v = 1 ∧ ray Z J v < 1/a)

def concAt (μ : Measure Ω) (Z : Ω → Design n p) (c a C : ℝ) :=
  ∀ J : Finset (Fin p), c*n < J.card →
    μ.real {w | bothBad (Z w) J a} ≤ exp (-C*n)

def claim_61 : Prop :=
  ∃ c a C : ℝ, 1 < c ∧ 1 < a ∧ 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n p : ℕ),
    0 < n → n < p → ∀ Z : Ω → Design n p, normalArray μ Z → concAt μ Z c a C

abbrev DataSpace (n p : ℕ) := Rows n p × Col n
structure Reg (n p : ℕ) where
  μ : Measure (DataSpace n p)
  A : Design p p
  b : Col p

def zData (w : DataSpace n p) : Design n p := Matrix.of w.1
noncomputable def xData (M : Reg n p) (w : DataSpace n p) := zData w * M.A
noncomputable def yData (M : Reg n p) (w : DataSpace n p) := xData M w *ᵥ M.b + w.2
noncomputable def popCov (M : Reg n p) := M.A * M.A
noncomputable def active (M : Reg n p) := Finset.univ.filter fun i => M.b i ≠ 0

-- Apply p.6 column standardization to observations, keeping the
-- population law in Section 5 distinct from this sample operation.
noncomputable def standard (X : Design n p) : Design n p :=
  Matrix.of fun i j => centered (X.col j) i / sd (X.col j) ((n:ℝ)-1)

noncomputable def sis (M : Reg n p) (k : ℕ) (w : DataSpace n p) :=
  topIn Finset.univ ((standard (xData M w))ᵀ *ᵥ yData M w) k
noncomputable def hit (M : Reg n p) (s : DataSpace n p → Finset (Fin p)) :=
  M.μ.real {w | active M ⊆ s w}

noncomputable def restrictDesign (X : Design n p) (s : Finset (Fin p)) : Design n p :=
  Matrix.of fun i j => if j ∈ s then X i j else 0

noncomputable def itrrs (M : Reg n p) (δ l : ℝ) (w : DataSpace n p) :
    ℕ → Finset (Fin p)
  | 0 => Finset.univ
  | k+1 =>
      let s := itrrs M δ l w k
      let X := restrictDesign (standard (xData M w)) s
      topIn s (ridge X (yData M w) l) (kept p δ (k+1))

def noiseLaw (M : Reg n p) (σ : ℝ) :=
  iIndepFun (fun i (w : DataSpace n p) => w.2 i) M.μ ∧
    (∀ i, HasLaw (fun w : DataSpace n p => w.2 i)
      (gaussianReal 0 (σ^2).toNNReal) M.μ) ∧
    IndepFun Prod.fst Prod.snd M.μ

def modelLaw (M : Reg n p) (σ : ℝ) :=
  IsProbabilityMeasure M.μ ∧ IsUnit M.A.det ∧ M.Aᵀ = M.A ∧
  (∀ x : Col p, 0 ≤ x ⬝ᵥ (M.A *ᵥ x)) ∧
  (∀ i, popCov M i i = 1) ∧
  (∃ ν, white ν ∧ iidRows M.μ zData ν) ∧ noiseLaw M σ ∧
  (∀ᵐ w ∂M.μ, ∀ j, 0 < sd ((xData M w).col j) ((n:ℝ)-1))

def condAt (M : Reg n p) (κ τ ξ σ c a C B L b u v : ℝ) :=
  n < p ∧ log (p:ℝ) ≤ B*(n:ℝ)^ξ ∧ modelLaw M σ ∧ concAt M.μ zData c a C ∧
  M.b ⬝ᵥ (popCov M *ᵥ M.b) + σ^2 ≤ L ∧
  (∀ j ∈ active M, b/(n:ℝ)^κ ≤ |M.b j| ∧ u ≤ |(popCov M *ᵥ M.b) j / M.b j|) ∧
  ∀ x : Col p, rss x = 1 → x ⬝ᵥ (popCov M *ᵥ x) ≤ v*(n:ℝ)^τ

abbrev ArrayReg (p : ℕ → ℕ) := ∀ n : ℕ, Reg n (p n)

def conditions {p : ℕ → ℕ} (M : ArrayReg p) (κ τ : ℝ) :=
  0 ≤ κ ∧ 0 ≤ τ ∧
    ∃ ξ σ c a C B L b u v : ℝ,
      0 < ξ ∧ ξ < 1-2*κ ∧ 0 < σ ∧ 1 < c ∧ 1 < a ∧ 0 < C ∧
      0 < B ∧ 0 < L ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
      ∀ᶠ n in atTop, condAt (M n) κ τ ξ σ c a C B L b u v

noncomputable def speed (κ : ℝ) (n : ℕ) :=
  (n:ℝ)^(1-2*κ)/log n

def overwhelming (κ : ℝ) (P : ℕ → ℝ) :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ᶠ n in atTop, |1 - P n| ≤ K*exp (-C*speed κ n)

def sisRate (γ : ℕ → ℝ) (c θ : ℝ) :=
  (∀ᶠ n in atTop, 0 < γ n ∧ γ n < 1) ∧
    Tendsto (fun n : ℕ => γ n / (c * (n:ℝ)^(-θ))) atTop (𝓝 1)

def tuned (p : ℕ → ℕ) (l δ : ℕ → ℝ) (κ τ : ℝ) :=
  (∀ᶠ n in atTop, 0 < l n ∧ 0 < δ n ∧ δ n < 1) ∧
    Tendsto (fun n : ℕ => l n / ((p n:ℝ)^((3:ℝ)/2)*n)) atTop atTop ∧
    Tendsto (fun n : ℕ => δ n * (n:ℝ)^(1-2*κ-τ)) atTop atTop

def claim_1 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (κ τ : ℝ), conditions M κ τ → 2*κ+τ < 1 →
    ∃ θ : ℝ, 0 < θ ∧ θ < 1-2*κ-τ ∧
      ∀ (c : ℝ) (γ : ℕ → ℝ), 0 < c → sisRate γ c θ →
      overwhelming κ (fun n => hit (M n) (sis (M n) ⌊γ n * n⌋₊))

def claim_2 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (κ τ : ℝ), conditions M κ τ → 2*κ+τ < 1 →
    ∀ l δ : ℕ → ℝ, tuned p l δ κ τ →
      overwhelming κ (fun n => hit (M n) (fun w => itrrs (M n) (δ n) (l n) w 1))

def claim_3 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (κ τ : ℝ), conditions M κ τ → 2*κ+τ < 1 →
    ∀ l δ : ℕ → ℝ, tuned p l δ κ τ →
      (∃ θ : ℝ, θ < 1-2*κ-τ ∧
        Tendsto (fun n : ℕ => δ n * (n:ℝ)^θ) atTop atTop) →
      ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, stopped n (p n) (δ n) (k n) ∧
        ∀ᵐ w ∂(M n).μ, (itrrs (M n) (δ n) (l n) w (k n)).card = kept (p n) (δ n) (k n)) ∧
        overwhelming κ (fun n => hit (M n) (fun w => itrrs (M n) (δ n) (l n) w (k n)))

def claim_63 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (κ τ : ℝ), conditions M κ τ → 2*κ+τ < 1 →
    (∃ θ : ℝ, 0 < θ ∧ θ < 1-2*κ-τ ∧
      ∀ (c : ℝ) (γ : ℕ → ℝ), 0 < c → sisRate γ c θ →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ (n : ℕ) in atTop,
        let d : ℕ := ⌊γ n * n⌋₊
        (active (M n)).card ≤ d ∧ d < n ∧ (d:ℝ) ≤ B*(n:ℝ)^(1-θ)) ∧
    overwhelming κ (fun n => hit (M n) (sis (M n) (n-1))) ∧
    overwhelming κ (fun n => hit (M n) (sis (M n) ⌊(n:ℝ)/log n⌋₊))

def claim_66 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (κ τ : ℝ), conditions M κ τ → 2*κ+τ < 1 →
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n ∧ δ n < 1) →
      Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => δ n * (n:ℝ)^(1-2*κ-τ)) atTop atTop →
        overwhelming κ (fun n => hit (M n) (sis (M n) (kept (p n) (δ n) 1)))

-- Reduced coefficients embedded by zeros outside S.
noncomputable def nz (b : Col p) := Finset.univ.filter fun i => b i ≠ 0

def uup (X : Design n p) (S : Finset (Fin p)) (s : ℕ) (t : ℝ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ t ∧
    (∀ v : Col p, nz v ⊆ S → (nz v).card ≤ 2*s →
      (1-a)*rss v ≤ rss (X *ᵥ v) ∧ rss (X *ᵥ v) ≤ (1+a)*rss v) ∧
    (∀ v w : Col p, nz v ⊆ S → nz w ⊆ S → Disjoint (nz v) (nz w) →
      (nz v).card ≤ s → (nz w).card ≤ 2*s →
      |cross (X *ᵥ v) (X *ᵥ w)| ≤ b*√(rss v)*√(rss w))

def dFeasible (X : Design n p) (y : Col n) (S : Finset (Fin p)) (σ : ℝ) (v : Col p) :=
  nz v ⊆ S ∧ ∀ j ∈ S, |dsCorr X y v j| ≤ √(2*log S.card)*σ

def dMinimum (X : Design n p) (y : Col n) (S : Finset (Fin p)) (σ : ℝ) (v : Col p) :=
  dFeasible X y S σ v ∧ ∀ z : Col p, dFeasible X y S σ z →
    (∑ i, |v i|) ≤ ∑ i, |z i|

abbrev TwoSamples (n p : ℕ) := DataSpace n p × DataSpace n p
structure Fit (n p : ℕ) where
  ν : Measure (TwoSamples n p)
  d : ℕ
  a : TwoSamples n p → Col p

def dsExperiment (M : Reg n p) (F : Fit n p) (σ : ℝ) :=
  0 < σ ∧ 0 < (active M).card ∧ 3*(active M).card ≤ F.d ∧ F.d < n ∧
    modelLaw M σ ∧ IsProbabilityMeasure F.ν ∧
    F.ν.map Prod.fst = M.μ ∧ F.ν.map Prod.snd = M.μ ∧
    ((∀ᵐ w ∂F.ν, w.1 = w.2) ∨ IndepFun Prod.fst Prod.snd F.ν) ∧
    Measurable F.a ∧
    ∀ᵐ w ∂F.ν, (let S := sis M F.d w.1; S.card = F.d ∧ dMinimum (xData M w.2) (yData M w.2) S σ (F.a w))

noncomputable def pUUP (M : Reg n p) (F : Fit n p) (t : ℝ) :=
  F.ν.real {w | uup (xData M w.2) (sis M F.d w.1) (active M).card t}

noncomputable def pGood (M : Reg n p) (F : Fit n p) (t σ : ℝ) :=
  F.ν.real {w | rss (F.a w - M.b) ≤ 32/(1-t)^2 * log F.d * (active M).card * σ^2}

def claim_4 : Prop :=
  ∀ (p : ℕ → ℕ) (M : ArrayReg p) (F : ∀ n, Fit n (p n)) (t σ : ℝ), t < 1 →
    (∀ᶠ n in atTop, dsExperiment (M n) (F n) σ) →
    Tendsto (fun n => hit (M n) (sis (M n) (F n).d)) atTop (𝓝 1) →
    Tendsto (fun n => pUUP (M n) (F n) t) atTop (𝓝 1) →
      Tendsto (fun n => pGood (M n) (F n) t σ) atTop (𝓝 1)

-- A union bound, assuming the polynomial step bound in the preceding sentence.
def claim_75 : Prop :=
  ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (E : ∀ n, ℕ → Set (Ω n))
    (k : ℕ → ℕ) (ξ κ C A B : ℝ), 0 ≤ κ → 0 < ξ → ξ < 1-2*κ →
    0 < C → 0 < A → 0 < B →
    (∀ᶠ (n : ℕ) in atTop, (k n : ℝ) ≤ A*(n:ℝ)^ξ ∧
      ∀ i < k n, (P n).real (E n i) ≤ B*exp (-C*speed κ n)) →
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real (⋃ i ∈ Finset.range (k n), E n i) ≤ K*exp (-D*speed κ n)

theorem absorbRate (ξ κ C : ℝ) (hξ : 0 < ξ) (hκ : ξ < 1-2*κ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^ξ ≤ exp (C/2*speed κ n) := by
  have hd : 0 < 1-2*κ-ξ := by linarith
  have hl := (isLittleO_log_rpow_atTop hd).bound (show 0 < C/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,eventually_gt_atTop (1:ℕ)]
    with n hn h1
  have h1' : (1:ℝ) < n := by exact_mod_cast h1
  have h0 := Real.log_pos h1'
  have hn' : (0:ℝ) < n := by positivity
  simp only [Real.norm_eq_abs,abs_of_pos h0,abs_of_pos (Real.rpow_pos_of_pos hn' _),
    Real.rpow_sub hn' (1-2*κ) ξ] at hn
  unfold speed
  have hs : (n:ℝ)^ξ ≤ C/2 * ((n:ℝ)^(1-2*κ)/log (n:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ h0,mul_comm]
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)^(1-2*κ) / (n:ℝ)^ξ), ← mul_div_assoc] at hn
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^ξ)).mp hn
  exact hs.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem prove_claim_75 : claim_75 := by
  intro Ω mΩ P hP E k ξ κ C A B hk hξ hκ hC hA hB h
  refine ⟨C/2,A*B,by positivity,by positivity,?_⟩
  filter_upwards [h,absorbRate ξ κ C hξ hκ hC] with n he hb
  have h1 := he.1.trans (mul_le_mul_of_nonneg_left hb hA.le)
  calc
    _ ≤ ∑ i ∈ Finset.range (k n), (P n).real (E n i) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k n), B*exp (-C*speed κ n) :=
      Finset.sum_le_sum fun i hi => he.2 i (Finset.mem_range.mp hi)
    _ = (k n : ℝ)*(B*exp (-C*speed κ n)) := by simp
    _ ≤ (A*exp (C/2*speed κ n))*(B*exp (-C*speed κ n)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm,← Real.exp_add]
      congr 2
      ring

theorem prove_claim_74 : claim_74 := by
  intro Ω mΩ μ n p h U hU
  let A := (firstRows h.le)ᵀ * firstRows h.le
  let f := fun X : Rows p p => rows ((Matrix.of X)ᵀ * A * Matrix.of X)
  have mf : Measurable f := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [f,rows,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    fun_prop
  refine ⟨hU.1,mf.comp hU.2.1,?_,?_⟩
  · filter_upwards [hU.2.2.1] with w hw
    have hu := (mul_eq_one_comm.mp hw)
    exact ⟨h.le,U w,⟨hu,hw⟩,rfl⟩
  · intro Q hq
    have mr : Measurable (fun w => rows (U w * Q)) := by
      have mc : Continuous fun X : Rows p p => rows (Matrix.of X * Q) := by
        apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        simp only [rows,Matrix.mul_apply,Matrix.of_apply]
        fun_prop
      exact mc.measurable.comp hU.2.1
    have he := congrArg (Measure.map f) (hU.2.2.2 Q hq)
    rw [Measure.map_map mf mr,Measure.map_map mf hU.2.1] at he
    change μ.map (fun w => rows (Qᵀ * ((U w)ᵀ * A * U w) * Q)) =
      μ.map (f ∘ fun w => rows (U w))
    rw [← he]
    apply congrArg (fun z => μ.map z)
    funext w
    change rows (Qᵀ * ((U w)ᵀ * A * U w) * Q) =
      rows ((U w * Q)ᵀ * A * (U w * Q))
    simp only [transpose_mul,Matrix.mul_assoc]

end Audit.A10236
