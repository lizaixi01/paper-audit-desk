import Mathlib
import Audit.A3776

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9211

open Audit.A3776

open scoped BigOperators
open scoped Matrix

/-- Bilinear form of a matrix. -/
noncomputable def w498_B {n : ℕ} (L : GrMatrix n) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * L i j * y j

/-- Plain dot product, as a sum. -/
noncomputable def w498_D {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

theorem w498_quad_eq_B {n : ℕ} (L : GrMatrix n) (x : Fin n → ℝ) :
    grQuadratic L x = w498_B L x x := rfl

theorem w498_B_add_left {n : ℕ} (L : GrMatrix n) (x y z : Fin n → ℝ) :
    w498_B L (x + y) z = w498_B L x z + w498_B L y z := by
  simp [w498_B, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem w498_B_add_right {n : ℕ} (L : GrMatrix n) (x y z : Fin n → ℝ) :
    w498_B L x (y + z) = w498_B L x y + w498_B L x z := by
  simp [w498_B, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem w498_B_smul_left {n : ℕ} (L : GrMatrix n) (t : ℝ) (x y : Fin n → ℝ) :
    w498_B L (t • x) y = t * w498_B L x y := by
  simp only [w498_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem w498_B_smul_right {n : ℕ} (L : GrMatrix n) (t : ℝ) (x y : Fin n → ℝ) :
    w498_B L x (t • y) = t * w498_B L x y := by
  simp only [w498_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem w498_B_symm {n : ℕ} {L : GrMatrix n} (hsymm : ∀ i j, L i j = L j i)
    (x y : Fin n → ℝ) : w498_B L x y = w498_B L y x := by
  simp only [w498_B]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hsymm i j]
  ring

theorem w498_B_eq_D {n : ℕ} (L : GrMatrix n) (x y : Fin n → ℝ) :
    w498_B L x y = w498_D x (L *ᵥ y) := by
  simp only [w498_B, w498_D, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem w498_D_symm {n : ℕ} (x y : Fin n → ℝ) : w498_D x y = w498_D y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem w498_D_mulVec_transpose {n : ℕ} (A : GrMatrix n) (x y : Fin n → ℝ) :
    w498_D (A *ᵥ x) y = w498_D x (A.transpose *ᵥ y) := by
  simp only [w498_D, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem w498_D_sub_const {n : ℕ} (b x : Fin n → ℝ) (c : ℝ) :
    w498_D b (x - (fun _ => c)) = w498_D b x - c * ∑ i, b i := by
  have hterm : ∀ i, b i * ((x - (fun _ => c) : Fin n → ℝ) i) = b i * x i - c * b i := by
    intro i
    simp [Pi.sub_apply]
    ring
  simp only [w498_D, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Laplacian entries are symmetric. -/
theorem w498_lap_symm {n : ℕ} (G : GrGraph n) (i j : Fin n) :
    grLaplacian G i j = grLaplacian G j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [grLaplacian, h, Ne.symm h, G.symmetric i j]

theorem w498_lap_transpose {n : ℕ} (G : GrGraph n) :
    (grLaplacian G).transpose = grLaplacian G := by
  ext i j
  rw [Matrix.transpose_apply]
  exact w498_lap_symm G j i

theorem w498_lap_entry {n : ℕ} (G : GrGraph n) (i j : Fin n) :
    grLaplacian G i j = (if i = j then ∑ v, G.weight i v else 0) - G.weight i j := by
  by_cases h : i = j
  · subst j
    simp [grLaplacian, G.zeroLoop]
  · simp [grLaplacian, h]

theorem w498_lap_row_sum {n : ℕ} (G : GrGraph n) (i : Fin n) :
    ∑ j, grLaplacian G i j = 0 := by
  simp only [w498_lap_entry, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq Finset.univ i (fun _ => ∑ v, G.weight i v)]
  simp

theorem w498_lap_col_sum {n : ℕ} (G : GrGraph n) (j : Fin n) :
    ∑ i, grLaplacian G i j = 0 := by
  have h : (∑ i, grLaplacian G i j) = ∑ i, grLaplacian G j i := by
    apply Finset.sum_congr rfl
    intro i _
    exact w498_lap_symm G i j
  rw [h]
  exact w498_lap_row_sum G j

theorem w498_lap_mulVec_one {n : ℕ} (G : GrGraph n) :
    grLaplacian G *ᵥ (fun _ => 1) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
  exact w498_lap_row_sum G i

theorem w498_sum_lap_mulVec {n : ℕ} (G : GrGraph n) (z : Fin n → ℝ) :
    ∑ i, (grLaplacian G *ᵥ z) i = 0 := by
  have hterm : ∀ i, (grLaplacian G *ᵥ z) i = ∑ j, grLaplacian G i j * z j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp only [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, w498_lap_col_sum, zero_mul]

/-- Doubled edge energy. -/
noncomputable def w498_doubledEnergy {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, G.weight i j * (x i - x j)^2

theorem w498_quad_expand {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x =
      (∑ i, ∑ j, G.weight i j * x i^2) -
      (∑ i, ∑ j, G.weight i j * x i * x j) := by
  simp only [grQuadratic, w498_lap_entry, mul_sub, sub_mul, Finset.sum_sub_distrib,
    mul_ite, zero_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem w498_quad_doubled {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grQuadratic (grLaplacian G) x = w498_doubledEnergy G x / 2 := by
  rw [w498_quad_expand]
  have hswap : (∑ i, ∑ j, G.weight i j * x j^2) =
      ∑ i, ∑ j, G.weight i j * x i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [G.symmetric j i]
  have hterm (i j : Fin n) :
      G.weight i j * (x i - x j)^2 =
      G.weight i j * x i^2 - 2 * (G.weight i j * x i * x j) + G.weight i j * x j^2 := by
    ring
  simp only [w498_doubledEnergy, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hswap]
  ring

theorem w498_lap_psd {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    0 ≤ grQuadratic (grLaplacian G) x := by
  rw [w498_quad_doubled]
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.nonnegative i j) (sq_nonneg (x i - x j))

theorem w498_const_of_quad_zero {n : ℕ} {G : GrGraph n} (hconn : grGraphConnected G)
    {x : Fin n → ℝ} (hx : grQuadratic (grLaplacian G) x = 0) :
    ∀ i j, x i = x j := by
  rw [w498_quad_doubled] at hx
  have nn (i j : Fin n) : 0 ≤ G.weight i j * (x i - x j)^2 :=
    mul_nonneg (G.nonnegative i j) (sq_nonneg _)
  have hsum : w498_doubledEnergy G x = 0 := by linarith
  have hlocal {u v : Fin n} (h : 0 < G.weight u v) : x u = x v := by
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun j _ => nn i j))).mp hsum
    have hout := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => nn u j)).mp
      (hinner u (Finset.mem_univ _)) v (Finset.mem_univ _)
    rcases mul_eq_zero.mp hout with hw | hx2
    · exact (h.ne' hw).elim
    · have hd : x u - x v = 0 := by nlinarith [hx2]
      exact sub_eq_zero.mp hd
  intro i j
  induction hconn.2 i j with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (hlocal edge)

/-- Cauchy--Schwarz for a symmetric positive semidefinite quadratic form. -/
theorem w498_cauchy {n : ℕ} {L : GrMatrix n} (hsymm : ∀ i j, L i j = L j i)
    (hpsd : ∀ y, 0 ≤ grQuadratic L y) (a b : Fin n → ℝ) :
    (w498_B L b a)^2 ≤ grQuadratic L b * grQuadratic L a := by
  have hexp : ∀ t : ℝ, grQuadratic L (a + t • b) =
      grQuadratic L a + 2 * t * w498_B L b a + t^2 * grQuadratic L b := by
    intro t
    have hsymm' : w498_B L a b = w498_B L b a := w498_B_symm hsymm a b
    simp only [w498_quad_eq_B, w498_B_add_left, w498_B_add_right,
      w498_B_smul_left, w498_B_smul_right, hsymm']
    ring
  have hQb : 0 ≤ grQuadratic L b := hpsd b
  by_cases hzero : grQuadratic L b = 0
  · rw [hzero, zero_mul]
    by_contra hcon
    push_neg at hcon
    have hB : w498_B L b a ≠ 0 := by
      intro hB
      rw [hB] at hcon
      simp at hcon
    set t : ℝ := -(grQuadratic L a + 1) / (2 * w498_B L b a) with ht
    have h := hpsd (a + t • b)
    rw [hexp t, hzero, mul_zero, add_zero] at h
    have hteq : 2 * t * w498_B L b a = -(grQuadratic L a + 1) := by
      rw [ht]
      field_simp [hB]
    rw [hteq] at h
    linarith
  · have hQbpos : 0 < grQuadratic L b := lt_of_le_of_ne hQb (Ne.symm hzero)
    set t : ℝ := -w498_B L b a / grQuadratic L b with ht
    have h := hpsd (a + t • b)
    rw [hexp t] at h
    have hmul : 0 ≤ (grQuadratic L a + 2 * t * w498_B L b a +
        t^2 * grQuadratic L b) * grQuadratic L b :=
      mul_nonneg h hQb
    have hid : (grQuadratic L a + 2 * t * w498_B L b a +
        t^2 * grQuadratic L b) * grQuadratic L b =
        grQuadratic L a * grQuadratic L b - (w498_B L b a)^2 := by
      rw [ht]
      field_simp [hzero]
      ring
    rw [hid] at hmul
    have : (w498_B L b a)^2 ≤ grQuadratic L a * grQuadratic L b := by linarith
    rwa [mul_comm] at this

/-- Key facts about a Moore--Penrose pseudoinverse of a connected Laplacian:
`L (P x)` is `x` minus its mean, `P x` has mean zero, and the quadratic
form of `P` equals the Laplacian energy of `P x`. -/
theorem w498_key {n : ℕ} {G : GrGraph n} {P : GrMatrix n}
    (hconn : grGraphConnected G) (hMP : grMoorePenrose (grLaplacian G) P)
    (x : Fin n → ℝ) :
    grLaplacian G *ᵥ (P *ᵥ x) = x - (fun _ => (∑ i, x i) / (n : ℝ)) ∧
    ∑ i, (P *ᵥ x) i = 0 ∧
    grQuadratic P x = grQuadratic (grLaplacian G) (P *ᵥ x) ∧
    0 ≤ grQuadratic P x := by
  set L := grLaplacian G with hLdef
  -- `Pᵀ 1 = 0`, hence `P x` has sum zero.
  have hLPt : L * P.transpose = P * L := by
    calc L * P.transpose = L.transpose * P.transpose := by
          rw [hLdef, w498_lap_transpose]
      _ = (P * L).transpose := by rw [Matrix.transpose_mul]
      _ = P * L := hMP.2.2.2
  have hPtL : P.transpose * L * P.transpose = P.transpose := by
    have h := congrArg Matrix.transpose hMP.2.1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hLdef, w498_lap_transpose] at h
    -- h : P.transpose * (L * P.transpose) = P.transpose
    rwa [← Matrix.mul_assoc] at h
  have hLone : L *ᵥ (fun _ => (1 : ℝ)) = 0 := w498_lap_mulVec_one G
  have hLPt_one : L *ᵥ (P.transpose *ᵥ (fun _ => (1 : ℝ))) = 0 := by
    rw [Matrix.mulVec_mulVec, hLPt, ← Matrix.mulVec_mulVec, hLone, Matrix.mulVec_zero]
  have hPt_one : P.transpose *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    calc P.transpose *ᵥ (fun _ => (1 : ℝ))
        = (P.transpose * L * P.transpose) *ᵥ (fun _ => (1 : ℝ)) := by rw [hPtL]
      _ = P.transpose *ᵥ (L *ᵥ (P.transpose *ᵥ (fun _ => (1 : ℝ)))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hLPt_one, Matrix.mulVec_zero]
  have hsumPx : ∑ i, (P *ᵥ x) i = 0 := by
    have h : (∑ i, (P *ᵥ x) i) = w498_D (P.transpose *ᵥ (fun _ => (1 : ℝ))) x := by
      rw [w498_D_mulVec_transpose, Matrix.transpose_transpose]
      simp [w498_D]
    rw [hPt_one] at h
    simpa [w498_D] using h
  -- The residual `w = x - L P x` is in the kernel of `L`, hence constant.
  set w : Fin n → ℝ := x - (L * P) *ᵥ x with hwdef
  have hBw : ∀ z : Fin n → ℝ, w498_B L w z = 0 := by
    intro z
    have hsub : w498_B L w z = w498_B L x z - w498_B L ((L * P) *ᵥ x) z := by
      have : w = x + (-1 : ℝ) • ((L * P) *ᵥ x) := by
        funext i
        simp only [hwdef, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, w498_B_add_left, w498_B_smul_left]
      ring
    rw [hsub]
    have hcross : w498_B L ((L * P) *ᵥ x) z = w498_B L x z := by
      rw [w498_B_eq_D, w498_B_eq_D, w498_D_mulVec_transpose, hMP.2.2.1,
        Matrix.mulVec_mulVec, hMP.1]
    rw [hcross, sub_self]
  have hLw : L *ᵥ w = 0 := by
    have hD : w498_D (L *ᵥ w) (L *ᵥ w) = 0 := by
      have h1 : w498_B L w (L *ᵥ w) = 0 := hBw (L *ᵥ w)
      rw [w498_B_symm (w498_lap_symm G), w498_B_eq_D] at h1
      exact h1
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (L *ᵥ w) i * (L *ᵥ w) i :=
      fun i _ => mul_self_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hD
    funext i
    have hi := hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h | h <;> simpa using h
  have hquadw : grQuadratic L w = 0 := by
    rw [w498_quad_eq_B, w498_B_eq_D, hLw]
    simp [w498_D]
  have hconst : ∀ i j, w i = w j := w498_const_of_quad_zero hconn hquadw
  -- Determine the constant from the sum.
  have hn : (0 : ℝ) < n := by exact_mod_cast hconn.1
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hconn.1⟩⟩
  have hsumLPx : ∑ i, ((L * P) *ᵥ x) i = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact w498_sum_lap_mulVec G (P *ᵥ x)
  have hsumw : ∑ i, w i = ∑ i, x i := by
    have hterm : ∀ i, w i = x i - ((L * P) *ᵥ x) i := by
      intro i
      simp [hwdef, Pi.sub_apply]
    simp only [hterm]
    rw [Finset.sum_sub_distrib, hsumLPx, sub_zero]
  have hwval : w i0 = (∑ i, x i) / (n : ℝ) := by
    have hsumconst : ∑ i, w i = (n : ℝ) * w i0 := by
      rw [Finset.sum_congr rfl (g := fun _ => w i0) (fun i _ => hconst i i0)]
      simp [Finset.sum_const, Finset.card_univ]
    rw [hsumw] at hsumconst
    rw [eq_div_iff hn.ne', mul_comm]
    exact hsumconst.symm
  have hproj : L *ᵥ (P *ᵥ x) = x - (fun _ => (∑ i, x i) / (n : ℝ)) := by
    funext i
    have hwi : w i = (∑ i, x i) / (n : ℝ) := by
      rw [hconst i i0, hwval]
    have hi : w i = x i - ((L * P) *ᵥ x) i := by
      simp [hwdef, Pi.sub_apply]
    rw [Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply]
    linarith [hwi, hi]
  have hquad : grQuadratic P x = grQuadratic L (P *ᵥ x) := by
    have h1 : grQuadratic P x = w498_D x (P *ᵥ x) := by
      rw [w498_quad_eq_B, w498_B_eq_D]
    have h2 : grQuadratic L (P *ᵥ x) = w498_D (P *ᵥ x) x := by
      rw [w498_quad_eq_B, w498_B_eq_D, hproj, w498_D_sub_const, hsumPx,
        mul_zero, sub_zero]
    rw [h1, h2, w498_D_symm]
  refine ⟨hproj, hsumPx, hquad, ?_⟩
  rw [hquad]
  exact w498_lap_psd G (P *ᵥ x)

/-- Cross term: `B_L (Q x) (P x) = grQuadratic Q x` when `L (P x)` is
`x` minus its mean and `Q x` has mean zero. -/
theorem w498_cross {n : ℕ} {G : GrGraph n} {P Q : GrMatrix n} {x : Fin n → ℝ}
    (hproj : grLaplacian G *ᵥ (P *ᵥ x) = x - (fun _ => (∑ i, x i) / (n : ℝ)))
    (hsum : ∑ i, (Q *ᵥ x) i = 0) :
    w498_B (grLaplacian G) (Q *ᵥ x) (P *ᵥ x) = grQuadratic Q x := by
  rw [w498_B_eq_D, hproj, w498_D_sub_const,
    hsum, mul_zero, sub_zero, w498_D_symm, ← w498_B_eq_D, ← w498_quad_eq_B]

theorem prove_claim_18 : Audit.A3776.claim_18 := by
  intro n G H P Q ε hG hH hε0 hε1 hMP hMQ happrox x
  obtain ⟨hprojG, hsumP, hquadP, hqp_nonneg⟩ := w498_key hG hMP x
  obtain ⟨hprojH, hsumQ, hquadQ, hqq_nonneg⟩ := w498_key hH hMQ x
  set a : Fin n → ℝ := P *ᵥ x with ha
  set b : Fin n → ℝ := Q *ᵥ x with hb
  set qp : ℝ := grQuadratic P x with hqp
  set qq : ℝ := grQuadratic Q x with hqq
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have h1ε' : (0 : ℝ) < 1 + ε := by linarith
  -- Upper bound: Cauchy--Schwarz in the `G`-form.
  have hcrossG : w498_B (grLaplacian G) b a = qq :=
    w498_cross hprojG hsumQ
  have hcauchyG : qq^2 ≤ grQuadratic (grLaplacian G) b * qp := by
    have h := w498_cauchy (w498_lap_symm G) (w498_lap_psd G) a b
    rw [hcrossG, ← hquadP] at h
    exact h
  have happrox_b : (1 - ε) * grQuadratic (grLaplacian G) b ≤ qq := by
    have h := (happrox b).1
    rw [← hquadQ] at h
    exact h
  have hupper_aux : (1 - ε) * qq ≤ qp := by
    by_cases hqq0 : qq = 0
    · rw [hqq0, mul_zero]
      exact hqp_nonneg
    · have hqqpos : 0 < qq := lt_of_le_of_ne hqq_nonneg (Ne.symm hqq0)
      have hmul : (1 - ε) * qq^2 ≤ qq * qp := by
        calc (1 - ε) * qq^2 ≤ (1 - ε) * (grQuadratic (grLaplacian G) b * qp) :=
              mul_le_mul_of_nonneg_left hcauchyG (by linarith)
          _ = ((1 - ε) * grQuadratic (grLaplacian G) b) * qp := by ring
          _ ≤ qq * qp := mul_le_mul_of_nonneg_right happrox_b hqp_nonneg
      have hfactor : qq * ((1 - ε) * qq) ≤ qq * qp := by
        have : qq * ((1 - ε) * qq) = (1 - ε) * qq^2 := by ring
        rw [this]
        exact hmul
      exact le_of_mul_le_mul_left hfactor hqqpos
  have hupper : qq ≤ (1 / (1 - ε)) * qp := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1ε]
    linarith [hupper_aux]
  -- Lower bound: Cauchy--Schwarz in the `H`-form.
  have hcrossH : w498_B (grLaplacian H) a b = qp :=
    w498_cross hprojH hsumP
  have hcauchyH : qp^2 ≤ grQuadratic (grLaplacian H) a * qq := by
    have h := w498_cauchy (w498_lap_symm H) (w498_lap_psd H) b a
    rw [hcrossH, ← hquadQ] at h
    exact h
  have happrox_a : grQuadratic (grLaplacian H) a ≤ (1 + ε) * qp := by
    have h := (happrox a).2
    rw [← hquadP] at h
    exact h
  have hlower_aux : qp ≤ (1 + ε) * qq := by
    by_cases hqp0 : qp = 0
    · rw [hqp0]
      exact mul_nonneg (by linarith) hqq_nonneg
    · have hqppos : 0 < qp := lt_of_le_of_ne hqp_nonneg (Ne.symm hqp0)
      have hmul : qp^2 ≤ qp * ((1 + ε) * qq) := by
        calc qp^2 ≤ grQuadratic (grLaplacian H) a * qq := hcauchyH
          _ ≤ ((1 + ε) * qp) * qq :=
              mul_le_mul_of_nonneg_right happrox_a hqq_nonneg
          _ = qp * ((1 + ε) * qq) := by ring
      have hfactor : qp * qp ≤ qp * ((1 + ε) * qq) := by
        have : qp * qp = qp^2 := by ring
        rw [this]
        exact hmul
      exact le_of_mul_le_mul_left hfactor hqppos
  have hlower : (1 / (1 + ε)) * qp ≤ qq := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h1ε']
    linarith [hlower_aux]
  exact ⟨hlower, hupper⟩

end Sub.S9211
