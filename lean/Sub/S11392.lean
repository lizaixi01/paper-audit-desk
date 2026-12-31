import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Audit.A10903
import Audit.A10903s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11392

open Audit.A10903 Audit.A10903s13 Matrix Real
open scoped Classical Matrix BigOperators
variable {m n d r k : ℕ}

theorem qLifted (g : Arc d r) (hg : g.valid) : lqLifted g.U (g.X 1) g.θ := by
  obtain ⟨-, -, -, hU, hL, ⟨hr, hr'⟩, hb, hz⟩ := hg
  unfold frame at hU hL
  let c := fun j => cos (g.θ j)
  let s := fun j => sin (g.θ j)
  let P := g.U * g.R * diagonal c
  let Q := g.L * diagonal s
  have hx : g.X 1 = (P + Q) * g.Rᵀ := by simp [Arc.X, Arc.mix, Arc.axes, Arc.A, P, Q, c, s]
  have hu : g.Uᵀ * Q = 0 := by
    unfold Q
    rw [← Matrix.mul_assoc]
    ext i j
    by_cases h : g.θ j = 0
    · simp [s, h]
    · simp [hz j h i]
  have hm : (P + Q)ᵀ * g.U = (d : ℝ) • (diagonal c * g.Rᵀ) := by
    have hq : Qᵀ * g.U = 0 := by simpa using congrArg Matrix.transpose hu
    rw [transpose_add, Matrix.add_mul, hq, add_zero]
    simp [P, Matrix.mul_assoc, hU]
  have hp : (P + Q)ᵀ * P = (d : ℝ) • (diagonal c * diagonal c) := by
    change (P + Q)ᵀ * (g.U * g.R * diagonal c) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, smul_mul, Matrix.mul_assoc, hr]
    simp
  have hq : (P + Q)ᵀ * Q = (d : ℝ) • (diagonal s * diagonal s) := by
    have hpq : Pᵀ * Q = 0 := by simp [P, Matrix.mul_assoc, hu]
    rw [transpose_add, Matrix.add_mul, hpq, zero_add]
    unfold Q
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.Lᵀ, hL]
    simp
  rw [hx]
  refine ⟨?_, hb, g.R, hr, ?_⟩
  · have hf : (P + Q)ᵀ * (P + Q) = (d : ℝ) • (1 : RMat r r) := by
      rw [Matrix.mul_add, hp, hq, ← smul_add, diagonal_mul_diagonal,
        diagonal_mul_diagonal, diagonal_add]
      simp only [c, s, ← sq, cos_sq_add_sin_sq, diagonal_one]
    unfold lqFrame
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc g.R, hf]
    simp [hr']
  · have hmu : g.Uᵀ * (P + Q) = (d : ℝ) • (g.R * diagonal c) := by
      simpa only [transpose_mul, transpose_transpose, transpose_smul, diagonal_transpose]
        using congrArg Matrix.transpose hm
    rw [← Matrix.mul_assoc, hmu, Matrix.smul_mul]

theorem qRealize (U X : RMat d r) (θ : GridV r) (hd : 0 < d) (hr : 0 < r)
    (hrd : r ≤ d) (hU : frame U) (hx : lqLifted U X θ) :
    ∃ g : Arc d r, g.valid ∧ g.U = U ∧ g.θ = θ ∧ g.X 1 = X := by
  obtain ⟨hX, ht, R, hRR, hdiag⟩ := hx
  have hR : rotM R := ⟨hRR, mul_eq_one_comm.mp hRR⟩
  let c := fun i => cos (θ i)
  -- Rotating both frames by R keeps the final representative fixed.
  let A := U * R
  let B := X * R
  let D := B - A * diagonal c
  have hcross : Aᵀ * B = (d : ℝ) • diagonal c := by
    unfold A B
    change Uᵀ * X = (d : ℝ) • (R * diagonal c * Rᵀ) at hdiag
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hdiag,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (R * diagonal c),
      hRR, Matrix.mul_one, ← Matrix.mul_assoc, hRR, Matrix.one_mul]
  have sn (i) (h : θ i ≠ 0) : sin (θ i) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (ht i).1 (Ne.symm h))
      (by linarith [(ht i).2, pi_pos])).ne'
  have fr (Y : RMat d r) (Z : RMat r r) (hy : frame Y) (hz : rotM Z) :
      (Y * Z)ᵀ * (Y * Z) = (d : ℝ) • (1 : RMat r r) := by
    unfold frame at hy
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hy,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hz.1]
  have aa := fr U R hU hR
  have ad : Aᵀ * D = 0 := by
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Aᵀ A, hcross, aa, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have dd (i j) : Dᵀ i ⬝ᵥ Dᵀ j = (d : ℝ) * (1 : RMat r r) i j * sin (θ j) ^ 2 := by
    have ba : Bᵀ * A = (d : ℝ) • diagonal c := by
      rw [← transpose_transpose A, ← transpose_mul, hcross, transpose_smul, diagonal_transpose]
    change (Dᵀ * D) i j = _
    rw [show Dᵀ = Bᵀ - diagonal c * Aᵀ by simp [D, transpose_mul], Matrix.sub_mul,
      Matrix.mul_assoc, ad, Matrix.mul_zero, sub_zero]
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Bᵀ A, ba, fr X R hX hR, Matrix.smul_mul, sin_sq]
    unfold c
    by_cases h : i = j
    · subst i
      simp
      ring
    · simp [h]
  -- At zero angle the residual vanishes. Reuse the corresponding axis of A.
  let L : RMat d r := (Matrix.of fun i =>
    if θ i = 0 then Aᵀ i else (sin (θ i))⁻¹ • Dᵀ i)ᵀ
  have li (i) : Lᵀ i = if θ i = 0 then Aᵀ i else (sin (θ i))⁻¹ • Dᵀ i := rfl
  have az (i j) : Aᵀ i ⬝ᵥ Dᵀ j = 0 := congrArg (fun M => M i j) ad
  have fl : frame L := by
    ext i j
    change Lᵀ i ⬝ᵥ Lᵀ j = _
    rw [li, li, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi hj hj
    · exact congrArg (fun M => M i j) aa
    · simp [dotProduct_smul, az, show i ≠ j from fun h => hj (h ▸ hi)]
    · rw [smul_dotProduct, dotProduct_comm, az]
      simp [show i ≠ j from fun h => hi (h.symm ▸ hj)]
    · rw [smul_dotProduct, dotProduct_smul, dd, smul_eq_mul, smul_eq_mul]
      by_cases h : i = j
      · subst i
        field_simp [sn j hj]
      · simp [h]
  refine ⟨⟨U,L,R,θ⟩, ⟨hd,hr,hrd,hU,fl,hR,ht,?_⟩, rfl, rfl, ?_⟩
  · intro j hj i
    have ud : Uᵀ * D = 0 := by
      have e := congrArg (R * ·) ad
      simpa only [A, transpose_mul, ← Matrix.mul_assoc, hR.2, Matrix.one_mul, Matrix.mul_zero] using e
    change Uᵀ i ⬝ᵥ Lᵀ j = 0
    rw [li, ite_eq_right hj, dotProduct_smul, show Uᵀ i ⬝ᵥ Dᵀ j = 0 from
      congrArg (fun M => M i j) ud, smul_zero]
  · change (A * diagonal (fun i => cos (θ i * 1)) + L * diagonal (fun i => sin (θ i * 1))) * Rᵀ = _
    conv_rhs => rw [← Matrix.mul_one X, ← hR.2, ← Matrix.mul_assoc]
    congr 1
    ext i j
    rw [Matrix.add_apply, mul_diagonal, mul_diagonal, mul_one, ← transpose_apply L j i, li]
    split_ifs with h
    · have dz : Dᵀ j = 0 := dotProduct_self_eq_zero.mp (by rw [dd, h]; simp)
      have z := congrFun dz i
      simp only [D, transpose_apply, Matrix.sub_apply, mul_diagonal, Pi.zero_apply] at z
      rw [show sin (θ j) = 0 by rw [h, sin_zero], mul_zero, add_zero]
      exact (sub_eq_zero.mp z).symm
    · simp only [Pi.smul_apply, smul_eq_mul, transpose_apply, D, Matrix.sub_apply, mul_diagonal, B, c]
      rw [mul_comm ((sin _)⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ (sn j h)]
      ring

def qEvent (U : RMat m r) (V : RMat n r) (s : GridV r)
    (μ ε δ lo hi C₁ C₂ : ℝ) (E : Obs m n) : Prop :=
  ∀ g f, localLift U V μ δ g f →
    twoSided (makeM U s V) s E g f ε lo hi C₁ C₂

def qBridge : Prop :=
  ∀ {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : GridV r)
    (μ ε δ lo hi C₁ C₂ : ℝ) (E : Obs m n),
    sizeOK m n r → frame U → frame V → 0 < μ → tube U μ → tube V μ → 0 ≤ δ →
    (qEvent U V s μ ε δ lo hi C₁ C₂ E ↔
      lqGood U V (diagonal s) μ lo hi (asp m n) ε δ C₁ C₂ E)

private theorem qParamMu {V : RMat n r} {μ : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hv : frame V) (ht : tube V μ) : 0 < μ := by
  by_contra! h
  let j : Fin r := ⟨0, hr⟩
  have e := congrArg (fun M : RMat r r => M j j) hv
  simp [Matrix.mul_apply, ← sq] at e
  have hsum : ∑ i, (V i j)^2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => le_trans ?_
      ((ht i).trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
    exact Finset.single_le_sum (f := fun a => (V i a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [e] at hsum
  exact (not_le.mpr (Nat.cast_pos.mpr hn)) hsum

private theorem qParamAux (hr : 0 < r) (f : Fin m → Fin n → ℝ) :
    ∃ b : ℝ, ∀ i j, |f i j| ≤ b * √r := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun p : Fin m × Fin n => |f p.1 p.2|)).bddAbove
  refine ⟨b / √r, fun i j => ?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  exact h ⟨(i,j), rfl⟩

private theorem qParamScale (m n r : ℕ) (C₀ lo hi μ : ℝ) :
    C₀ * μ * √((m:ℝ)/n) * r * max (log n) (μ*r*√((m:ℝ)/n)*(hi/lo)^4) =
      C₀ * regScale m n r lo hi μ := by
  unfold regScale asp
  ac_rfl

private theorem qParamK {C₀ lo hi μ : ℝ} (sz : sizeOK m n r) (hc : 0 < C₀)
    (hl : 0 < lo) (lh : lo ≤ hi) (hm : 0 < μ)
    (ht : C₀ * regScale m n r lo hi μ ≤ density m n k) : 0 < k := by
  have hh := hl.trans_le lh
  have hn := sz.1.1
  have hp := hn.trans_le sz.1.2
  have hr := sz.2.1
  have hs : 0 < regScale m n r lo hi μ := by
    unfold regScale asp
    exact mul_pos (by positivity) (lt_max_of_lt_right (by positivity))
  have hε := (mul_pos hc hs).trans_le ht
  by_contra! h
  simp [density, Nat.eq_zero_of_le_zero h] at hε

private theorem qParamProb (bridge : qBridge) {U : RMat m r} {V : RMat n r}
    {s : GridV r} {lo hi μ δ : ℝ} (C₁ C₂ : ℝ) (p : regParams U s V lo hi μ k)
    (hd : 0 ≤ δ) :
    pFixed m n k (qEvent U V s μ (density m n k) δ lo hi C₁ C₂) =
      pFixed m n k (lqGood U V (diagonal s) μ lo hi (asp m n) (density m n k) δ C₁ C₂) := by
  rcases p with ⟨⟨sz,u,v,_⟩,_,hm,tu,tv,_⟩
  rw [funext fun E => propext
    (bridge U V s μ (density m n k) δ lo hi C₁ C₂ E sz u v hm tu tv hd)]

theorem qParams (bridge : qBridge) : Audit.A10903.claim_13 ↔ Audit.A10903s13.claim_1 := by
  constructor
  · rintro ⟨C₀,C₁,C₂,hc,h₁,h₂,H⟩
    refine ⟨C₀,C₁,C₂,hc,h₁,h₂,?_⟩
    intro B _ m n r k hr rn nm km U V s μ _ lo hi δ u v hs hl h tu tv _
    dsimp only
    intro _ _ _ ht d0 hd
    have hn := hr.trans_le rn
    have sz : sizeOK m n r := ⟨⟨hn,nm⟩,hr,rn⟩
    have lh := (h ⟨0,hr⟩).1.trans (h ⟨0,hr⟩).2
    have hm := qParamMu hn hr v tv
    rw [qParamScale] at ht
    have hk := qParamK sz hc hl lh hm ht
    have p : regParams U s V lo hi μ k :=
      ⟨⟨sz,u,v,hs,fun j => hl.trans_le (h j).1⟩,⟨hl,lh,h⟩,hm,tu,tv,hk,km⟩
    change _ ≤ pFixed m n k
      (lqGood U V (diagonal s) μ lo hi (asp m n) (density m n k) δ C₁ C₂)
    rw [← qParamProb bridge C₁ C₂ p d0]
    exact H m n r k U s V lo hi μ δ p d0 hd ht
  · rintro ⟨C₀,C₁,C₂,hc,h₁,h₂,H⟩
    refine ⟨C₀,C₁,C₂,hc,h₁,h₂,?_⟩
    intro m n r k U s V lo hi μ δ p d0 hd ht
    change _ ≤ pFixed m n k (qEvent U V s μ (density m n k) δ lo hi C₁ C₂)
    rw [qParamProb bridge C₁ C₂ p d0]
    obtain ⟨⟨sz,u,v,hs,_⟩,⟨hl,_,h⟩,_,tu,tv,_,km⟩ := p
    obtain ⟨b,hb⟩ := qParamAux sz.2.1 (fun i : Fin m => fun j : Fin n =>
      ∑ z, U i z * (s z / s ⟨0,sz.2.1⟩) * V j z)
    let B := max (max 1 (asp m n)) (max (1/lo) hi)
    have hB : 1 ≤ B := le_max_of_le_left (le_max_left _ _)
    have hα : asp m n ≤ B := le_max_of_le_left (le_max_right _ _)
    have hhi : hi ≤ B := le_max_of_le_right (le_max_right _ _)
    have hlo : 1 / B ≤ lo := by
      have hbnd : 1 / lo ≤ B := le_max_of_le_right (le_max_left _ _)
      rw [div_le_iff₀ (zero_lt_one.trans_le hB), mul_comm]
      exact (div_le_iff₀ hl).mp hbnd
    rw [← qParamScale] at ht
    exact H B hB m n r k sz.2.1 sz.2.2 sz.1.2 km U V s μ b lo hi δ
      u v hs hl h tu tv hb hα hlo hhi ht d0 hd

private theorem qMin {M : RMat m n} {X : RMat m r} {Y : RMat n r}
    {E : Obs m n} {S : RMat r r} (h : optF M E X Y S) :
    costF M E X Y = lossF M E X Y S := by
  have hl : IsLeast (Set.range (lossF M E X Y)) (lossF M E X Y S) := by
    refine ⟨⟨S,rfl⟩, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact h T
  exact hl.csInf_eq

theorem qComplete : qBridge := by
  intro m n r U V s μ ε δ lo hi C₁ C₂ E sz hU hV hμ tu tv hδ
  obtain ⟨⟨hn,hm⟩,hr,hrn⟩ := sz
  constructor
  · intro h X Y θ φ hx hy tx ty
    dsimp only
    intro hd
    obtain ⟨g,vg,gu,gt,gx⟩ := qRealize U X θ (hn.trans_le hm) hr (hrn.trans hm) hU hx
    obtain ⟨f,vf,fv,ft,fy⟩ := qRealize V Y φ hn hr hrn hV hy
    subst X Y θ φ
    have localPair : localLift U V μ δ g f :=
      ⟨gu, fv, hm, vg, vf, hμ, (Real.sqrt_le_iff.mp hd).2,
        gu.symm ▸ tu, fv.symm ▸ tv, tx, ty⟩
    obtain ⟨hex,hbounds⟩ := h g f localPair
    refine ⟨hex,fun S hs => ?_⟩
    have b := hbounds S hs
    rw [qMin (S := S) (M := makeM U s V) (X := g.X 1) (Y := f.X 1) (E := E) hs] at b
    exact b
  · intro h g f pair
    obtain ⟨gu,fv,_,vg,vf,_,hs,_,_,tx,ty⟩ := pair
    have hx := qLifted g vg
    have hy := qLifted f vf
    rw [gu] at hx
    rw [fv] at hy
    obtain ⟨hex,hbounds⟩ := h (g.X 1) (f.X 1) g.θ f.θ hx hy tx ty
      (Real.sqrt_le_iff.mpr ⟨hδ,hs⟩)
    refine ⟨hex,fun S opt => ?_⟩
    rw [qMin opt]
    exact hbounds S opt

theorem solution : Audit.A10903.claim_13 ↔ Audit.A10903s13.claim_1 :=
  qParams qComplete

end Sub.S11392
