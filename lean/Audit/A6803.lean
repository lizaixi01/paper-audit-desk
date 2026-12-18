import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6803

-- Formalisation and verification of arXiv:1309.2388v2:
-- Mark Schmidt, Nicolas Le Roux, Francis Bach,
-- Minimizing Finite Sums with the Stochastic Average Gradient

-- ============================================================================
-- Core definitions for SAG (Theorem 1, Lemma 1, Lemma 2)
-- ============================================================================

noncomputable def sagG {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

noncomputable def sagGradG {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, grad i x

def sagSmoothConvex {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : ℝ) : Prop :=
  ∀ i : Fin n,
    ConvexOn ℝ Set.univ (f i) ∧
    (∀ x, HasGradientAt (f i) (grad i x) x) ∧
    (∀ x y, ‖grad i x - grad i y‖ ≤ L * ‖x - y‖)

def sagStronglyConvex {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => g x - (μ / 2) * ‖x‖ ^ 2)

noncomputable def sagSigmaSq {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ‖grad i xStar‖ ^ 2

noncomputable def sagStep {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (y : Fin n → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) (idx : Fin n) :
    (Fin n → EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin p) :=
  let y' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => if i = idx then grad i x else y i
  let x' : EuclideanSpace ℝ (Fin p) := x - (α / (n : ℝ)) • ∑ i : Fin n, y' i
  (y', x')

noncomputable def sagState {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (y0 : Fin n → EuclideanSpace ℝ (Fin p))
    (x0 : EuclideanSpace ℝ (Fin p)) :
    ∀ k : ℕ, (Fin k → Fin n) →
      (Fin n → EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin p)
  | 0, _ => (y0, x0)
  | k + 1, ω =>
    let prev := sagState grad α y0 x0 k (fun t => ω t.castSucc)
    sagStep grad α prev.1 prev.2 (ω (Fin.last k))

noncomputable def sagAvgX {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (y0 : Fin n → EuclideanSpace ℝ (Fin p))
    (x0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Fin k → Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (1 / (k : ℝ)) • ∑ t : Fin k,
    (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2

noncomputable def sagExpect {n k : ℕ} (F : (Fin k → Fin n) → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ k)) * ∑ ω : Fin k → Fin n, F ω

def sagE (n p : ℕ) : Matrix (Fin n × Fin p) (Fin p) ℝ :=
  fun ij k => if ij.2 = k then 1 else 0

def sagBlockDiag {n p : ℕ} (S : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  fun a b => if a.1 = b.1 then S a b else 0

def sagPack {n p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin p)) : Fin n × Fin p → ℝ :=
  fun ij => y ij.1 ij.2

def sagTheta {n p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : (Fin n × Fin p) ⊕ Fin p → ℝ :=
  Sum.elim (sagPack y) (fun j => x j)

-- ============================================================================
-- Formal statements of all 3 numbered claims in arXiv:1309.2388v2
-- ============================================================================

-- Theorem 1
def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (L : ℝ), 0 < L →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)),
    sagSmoothConvex f grad L →
  ∀ (xStar : EuclideanSpace ℝ (Fin p)),
    (∀ x, sagG f xStar ≤ sagG f x) →
  ∀ (x0 : EuclideanSpace ℝ (Fin p)) (k : ℕ), 1 ≤ k →
    let α : ℝ := 1 / (16 * L)
    let y0Zero : Fin n → EuclideanSpace ℝ (Fin p) := fun _ => 0
    let C0Zero : ℝ :=
      sagG f x0 - sagG f xStar + (4 * L / (n : ℝ)) * ‖x0 - xStar‖ ^ 2 +
        sagSigmaSq grad xStar / (16 * L)
    let y0Cent : Fin n → EuclideanSpace ℝ (Fin p) := fun i => grad i x0 - sagGradG grad x0
    let C0Cent : ℝ :=
      (3 / 2 : ℝ) * (sagG f x0 - sagG f xStar) + (4 * L / (n : ℝ)) * ‖x0 - xStar‖ ^ 2
    (sagExpect (fun ω : Fin k → Fin n => sagG f (sagAvgX grad α y0Zero x0 k ω)) -
        sagG f xStar ≤ (32 * (n : ℝ) / (k : ℝ)) * C0Zero) ∧
    (sagExpect (fun ω : Fin k → Fin n => sagG f (sagAvgX grad α y0Cent x0 k ω)) -
        sagG f xStar ≤ (32 * (n : ℝ) / (k : ℝ)) * C0Cent) ∧
    (∀ μ : ℝ, 0 < μ → sagStronglyConvex (sagG f) μ →
      (sagExpect (fun ω : Fin k → Fin n => sagG f (sagState grad α y0Zero x0 k ω).2) -
          sagG f xStar ≤ (1 - min (μ / (16 * L)) (1 / (8 * (n : ℝ)))) ^ k * C0Zero) ∧
      (sagExpect (fun ω : Fin k → Fin n => sagG f (sagState grad α y0Cent x0 k ω).2) -
          sagG f xStar ≤ (1 - min (μ / (16 * L)) (1 / (8 * (n : ℝ)))) ^ k * C0Cent))

-- Lemma 1
def claim_2 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (α : ℝ)
    (A : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (B : Matrix (Fin n × Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin p) ℝ),
    A.IsHermitian →
    C.IsHermitian →
  ∀ (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)),
    (∑ i : Fin n, grad i xStar = 0) →
  ∀ (yPrev : Fin n → EuclideanSpace ℝ (Fin p))
    (xPrev : EuclideanSpace ℝ (Fin p)),
    let P : Matrix ((Fin n × Fin p) ⊕ Fin p) ((Fin n × Fin p) ⊕ Fin p) ℝ :=
      Matrix.fromBlocks A B B.transpose C
    let e := sagE n p
    let S : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
      A - (α / (n : ℝ)) • (B * e.transpose) - (α / (n : ℝ)) • (e * B.transpose) +
        (α ^ 2 / ((n : ℝ) ^ 2)) • (e * C * e.transpose)
    let dyPrev : Fin n × Fin p → ℝ := sagPack (fun i => yPrev i - grad i xStar)
    let dfPrev : Fin n × Fin p → ℝ := sagPack (fun i => grad i xPrev - grad i xStar)
    let dxPrev : Fin p → ℝ := fun j => (xPrev - xStar) j
    let θStar : (Fin n × Fin p) ⊕ Fin p → ℝ := sagTheta (fun i => grad i xStar) xStar
    ((1 / (n : ℝ)) * ∑ r : Fin n,
        let st := sagStep grad α yPrev xPrev r
        let dθ := sagTheta st.1 st.2 - θStar
        dθ ⬝ᵥ P.mulVec dθ) =
      dyPrev ⬝ᵥ (((1 - 2 / (n : ℝ)) • S + (1 / (n : ℝ)) • sagBlockDiag S).mulVec dyPrev) +
      (1 / (n : ℝ)) * (dfPrev ⬝ᵥ (sagBlockDiag S).mulVec dfPrev) +
      (2 / (n : ℝ)) * (dyPrev ⬝ᵥ (S - sagBlockDiag S).mulVec dfPrev) +
      2 * (1 - 1 / (n : ℝ)) * (dyPrev ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev) +
      (2 / (n : ℝ)) * (dfPrev ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev) +
      dxPrev ⬝ᵥ C.mulVec dxPrev

-- Lemma 2
def claim_3 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (α β : ℝ), α ≠ 0 → β ≠ 0 →
    let e := sagE n p
    let P : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ := (1 / (n : ℝ)) • (e * e.transpose)
    (α • ((1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) - P) + β • P)⁻¹ =
      α⁻¹ • ((1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) - P) + β⁻¹ • P

-- ============================================================================
-- Proof of claim_3 (Lemma 2)
-- ============================================================================

private lemma sagE_mul_transpose {n p : ℕ} (a b : Fin n × Fin p) :
    (sagE n p * (sagE n p).transpose) a b = if a.2 = b.2 then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sagE]
  rw [Finset.sum_eq_single a.2]
  · by_cases h : b.2 = a.2
    · rw [h]; simp
    · simp [h, Ne.symm h]
  · intro k _ hka
    simp [Ne.symm hka]
  · intro h; exact (h (Finset.mem_univ a.2)).elim

private lemma sagProj_idempotent {n p : ℕ} (hn : 0 < n) :
    let P : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
      (1 / (n : ℝ)) • (sagE n p * (sagE n p).transpose)
    P * P = P := by
  intro P
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext a b
  rw [Matrix.mul_apply]
  simp only [P, Matrix.smul_apply, smul_eq_mul, sagE_mul_transpose]
  rw [Fintype.sum_prod_type]
  have hinner :
      ∑ j : Fin p, (1 / (n : ℝ) * if a.2 = j then (1 : ℝ) else 0) *
        (1 / (n : ℝ) * if j = b.2 then (1 : ℝ) else 0) =
      (1 / (n : ℝ)) * (1 / (n : ℝ)) * (if a.2 = b.2 then 1 else 0) := by
    rw [Finset.sum_eq_single a.2]
    · by_cases h : a.2 = b.2 <;> simp [h]
    · intro j _ hja; simp [Ne.symm hja]
    · intro h; exact (h (Finset.mem_univ a.2)).elim
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : a.2 = b.2
  · simp only [h, ↓reduceIte, mul_one]; field_simp [hn_ne]
  · simp only [h, ↓reduceIte, mul_zero]

theorem prove_claim_3 : claim_3 := by
  intro n p hn α β hα hβ
  dsimp only
  set P : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    (1 / (n : ℝ)) • (sagE n p * (sagE n p).transpose)
  have hP2 : P * P = P := sagProj_idempotent hn
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hP2]
    abel
  have h2 : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP2, sub_self]
  have h3 : P * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hP2, sub_self]
  have hmul : (α • (1 - P) + β • P) * (α⁻¹ • (1 - P) + β⁻¹ • P) = 1 := by
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2, h3, hP2, smul_zero,
      add_zero, zero_add, mul_inv_cancel₀ hα, mul_inv_cancel₀ hβ, inv_mul_cancel₀ hα,
      inv_mul_cancel₀ hβ, one_smul]
    exact sub_add_cancel 1 P
  exact Matrix.inv_eq_right_inv hmul

-- ============================================================================
-- Proof of claim_2 (Lemma 1)
-- ============================================================================

private lemma sagIsHermitian_transpose {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : M.transpose = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

private lemma sagEuclid_sum_apply {n p : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (∑ i : Fin n, v i) j = ∑ i : Fin n, v i j := by
  have h := map_sum (WithLp.addEquiv 2 (Fin p → ℝ)) v Finset.univ
  have hj := congrFun h j
  simpa using hj

private lemma sagET_mulVec {n p : ℕ} (v : Fin n × Fin p → ℝ) (k : Fin p) :
    ((sagE n p).transpose.mulVec v) k = ∑ i : Fin n, v (i, k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sagE]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ k)).elim

theorem prove_claim_2 : claim_2 := by
  intro n p hn α A B C hAH hCH grad xStar hgrad0 yPrev xPrev
  dsimp only
  set e := sagE n p
  set S : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    A - (α / (n : ℝ)) • (B * e.transpose) - (α / (n : ℝ)) • (e * B.transpose) +
      (α ^ 2 / ((n : ℝ) ^ 2)) • (e * C * e.transpose)
  set dyPrev : Fin n × Fin p → ℝ := sagPack (fun i => yPrev i - grad i xStar)
  set dfPrev : Fin n × Fin p → ℝ := sagPack (fun i => grad i xPrev - grad i xStar)
  set dxPrev : Fin p → ℝ := fun j => (xPrev - xStar) j
  have hAT : A.transpose = A := sagIsHermitian_transpose hAH
  have hCT : C.transpose = C := sagIsHermitian_transpose hCH
  have hST : S.transpose = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hAT, hCT, Matrix.mul_assoc]
    abel
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let dyStep : Fin n → Fin n × Fin p → ℝ :=
    fun r ij => if ij.1 = r then dfPrev ij else dyPrev ij
  have hstep_quad : ∀ r : Fin n,
      let st := sagStep grad α yPrev xPrev r
      let dθ := sagTheta st.1 st.2 - sagTheta (fun i => grad i xStar) xStar
      dθ ⬝ᵥ (Matrix.fromBlocks A B B.transpose C).mulVec dθ =
        dyStep r ⬝ᵥ S.mulVec (dyStep r) +
        2 * (dyStep r ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev) +
        dxPrev ⬝ᵥ C.mulVec dxPrev := by
    intro r
    dsimp only [sagStep]
    set y' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => if i = r then grad i xPrev else yPrev i
    set x' : EuclideanSpace ℝ (Fin p) := xPrev - (α / (n : ℝ)) • ∑ i : Fin n, y' i
    have hdy_eq : (fun ij : Fin n × Fin p =>
        (sagTheta y' x' - sagTheta (fun i => grad i xStar) xStar) (Sum.inl ij)) = dyStep r := by
      ext ⟨i, j⟩
      simp only [Pi.sub_apply, sagTheta, Sum.elim_inl, sagPack, dyStep, dfPrev, dyPrev, y']
      by_cases hi : i = r
      · subst hi; simp
      · simp [hi]
    have hdx_eq : (fun j : Fin p =>
        (sagTheta y' x' - sagTheta (fun i => grad i xStar) xStar) (Sum.inr j)) =
        dxPrev - (α / (n : ℝ)) • e.transpose.mulVec (dyStep r) := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sagTheta, Sum.elim_inr, dxPrev,
        sagET_mulVec, x', e]
      have hsum_y' : (∑ i : Fin n, y' i) j = ∑ i : Fin n, dyStep r (i, j) := by
        rw [sagEuclid_sum_apply]
        have h0 : ∑ i : Fin n, grad i xStar j = 0 := by
          have := congrArg (fun z : EuclideanSpace ℝ (Fin p) => z j) hgrad0
          rw [sagEuclid_sum_apply] at this
          simpa using this
        have hdiff : ∑ i : Fin n, dyStep r (i, j) =
            ∑ i : Fin n, y' i j - ∑ i : Fin n, grad i xStar j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [dyStep, dfPrev, dyPrev, sagPack, y']
          by_cases hi : i = r <;> simp [hi]
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_y']
      ring
    set u := dyStep r
    set v := dxPrev - (α / (n : ℝ)) • e.transpose.mulVec u
    have hblock :
        (sagTheta y' x' - sagTheta (fun i => grad i xStar) xStar) ⬝ᵥ
          (Matrix.fromBlocks A B B.transpose C).mulVec
            (sagTheta y' x' - sagTheta (fun i => grad i xStar) xStar) =
        u ⬝ᵥ A.mulVec u + u ⬝ᵥ B.mulVec v + v ⬝ᵥ B.transpose.mulVec u + v ⬝ᵥ C.mulVec v := by
      have hdecomp : sagTheta y' x' - sagTheta (fun i => grad i xStar) xStar = Sum.elim u v := by
        ext s; cases s with
        | inl ij => simpa [u] using congrFun hdy_eq ij
        | inr j => simpa [v] using congrFun hdx_eq j
      rw [hdecomp, Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hblock]
    have hsym_B : dxPrev ⬝ᵥ B.transpose.mulVec u = u ⬝ᵥ B.mulVec dxPrev := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hBeT : u ⬝ᵥ B.mulVec (e.transpose.mulVec u) = u ⬝ᵥ (B * e.transpose).mulVec u := by
      rw [← Matrix.mulVec_mulVec]
    have heBT : (e.transpose.mulVec u) ⬝ᵥ B.transpose.mulVec u =
        u ⬝ᵥ (e * B.transpose).mulVec u := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm]
    have heC1 : dxPrev ⬝ᵥ C.mulVec (e.transpose.mulVec u) = u ⬝ᵥ (e * C).mulVec dxPrev := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCT,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        ← Matrix.mulVec_mulVec, dotProduct_comm]
    have heC2 : (e.transpose.mulVec u) ⬝ᵥ C.mulVec dxPrev = u ⬝ᵥ (e * C).mulVec dxPrev := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm]
    have heCeT : (e.transpose.mulVec u) ⬝ᵥ C.mulVec (e.transpose.mulVec u) =
        u ⬝ᵥ (e * C * e.transpose).mulVec u := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_comm]
    have hS_exp : u ⬝ᵥ S.mulVec u =
        u ⬝ᵥ A.mulVec u - (α / (n : ℝ)) * (u ⬝ᵥ (B * e.transpose).mulVec u) -
        (α / (n : ℝ)) * (u ⬝ᵥ (e * B.transpose).mulVec u) +
        (α ^ 2 / (n : ℝ) ^ 2) * (u ⬝ᵥ (e * C * e.transpose).mulVec u) := by
      simp only [S, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hBC_exp : u ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev =
        u ⬝ᵥ B.mulVec dxPrev - (α / (n : ℝ)) * (u ⬝ᵥ (e * C).mulVec dxPrev) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_B, hBeT, heBT, heC1, heC2, heCeT]
    rw [hS_exp, hBC_exp]
    ring
  simp_rw [hstep_quad]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hlin_avg : ∀ w : Fin n × Fin p → ℝ,
      (1 / (n : ℝ)) * ∑ r : Fin n, dyStep r ⬝ᵥ w =
        (1 - 1 / (n : ℝ)) * (dyPrev ⬝ᵥ w) + (1 / (n : ℝ)) * (dfPrev ⬝ᵥ w) := by
    intro w
    simp only [dotProduct]
    rw [Finset.sum_comm]
    have hpt : ∀ ij : Fin n × Fin p,
        ∑ r : Fin n, dyStep r ij * w ij =
          ((n : ℝ) - 1) * (dyPrev ij * w ij) + dfPrev ij * w ij := by
      intro ij
      have hsplit : ∑ r : Fin n, dyStep r ij * w ij =
          dyStep ij.1 ij * w ij + ∑ r ∈ Finset.univ.erase ij.1, dyStep r ij * w ij :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ ij.1)).symm
      rw [hsplit]
      have h1 : dyStep ij.1 ij = dfPrev ij := by simp [dyStep]
      have h2 : ∑ r ∈ Finset.univ.erase ij.1, dyStep r ij * w ij =
          ((n : ℝ) - 1) * (dyPrev ij * w ij) := by
        have hcongr : ∑ r ∈ Finset.univ.erase ij.1, dyStep r ij * w ij =
            ∑ _r ∈ Finset.univ.erase ij.1, dyPrev ij * w ij := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : ij.1 ≠ r := (Finset.ne_of_mem_erase hr).symm
          simp [dyStep, hne]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
        simp
      rw [h1, h2]; ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hn_ne]
  have hquad_avg :
      (1 / (n : ℝ)) * ∑ r : Fin n, dyStep r ⬝ᵥ S.mulVec (dyStep r) =
        dyPrev ⬝ᵥ (((1 - 2 / (n : ℝ)) • S + (1 / (n : ℝ)) • sagBlockDiag S).mulVec dyPrev) +
        (1 / (n : ℝ)) * (dfPrev ⬝ᵥ (sagBlockDiag S).mulVec dfPrev) +
        (2 / (n : ℝ)) * (dyPrev ⬝ᵥ (S - sagBlockDiag S).mulVec dfPrev) := by
    have hS_sym : ∀ a b : Fin n × Fin p, S b a = S a b := fun a b => by
      have := congrFun (congrFun hST a) b
      simpa [Matrix.transpose_apply] using this
    have hLHS : ∑ r : Fin n, dyStep r ⬝ᵥ S.mulVec (dyStep r) =
        ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          S a b * ∑ r : Fin n, dyStep r a * dyStep r b := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    have hinner : ∀ a b : Fin n × Fin p,
        ∑ r : Fin n, dyStep r a * dyStep r b =
          if a.1 = b.1 then
            ((n : ℝ) - 1) * (dyPrev a * dyPrev b) + dfPrev a * dfPrev b
          else
            ((n : ℝ) - 2) * (dyPrev a * dyPrev b) +
              dyPrev a * dfPrev b + dfPrev a * dyPrev b := by
      intro a b
      by_cases hab : a.1 = b.1
      · simp only [hab, ↓reduceIte]
        have hsplit := (Finset.add_sum_erase Finset.univ
          (fun r => dyStep r a * dyStep r b) (Finset.mem_univ a.1)).symm
        rw [hsplit]
        have h1 : dyStep a.1 a * dyStep a.1 b = dfPrev a * dfPrev b := by
          simp [dyStep, hab]
        have h2 : ∑ r ∈ Finset.univ.erase a.1, dyStep r a * dyStep r b =
            ((n : ℝ) - 1) * (dyPrev a * dyPrev b) := by
          have hcongr : ∑ r ∈ Finset.univ.erase a.1, dyStep r a * dyStep r b =
              ∑ _r ∈ Finset.univ.erase a.1, dyPrev a * dyPrev b := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hne : a.1 ≠ r := (Finset.ne_of_mem_erase hr).symm
            have hne2 : b.1 ≠ r := hab ▸ hne
            simp [dyStep, hne, hne2]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
          simp
        rw [h1, h2]; ring
      · simp only [hab, ↓reduceIte]
        have ha_mem : a.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        have hb_mem : b.1 ∈ (Finset.univ.erase a.1) :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
        have hsplit1 := (Finset.add_sum_erase Finset.univ
          (fun r => dyStep r a * dyStep r b) ha_mem).symm
        have hsplit2 := (Finset.add_sum_erase (Finset.univ.erase a.1)
          (fun r => dyStep r a * dyStep r b) hb_mem).symm
        rw [hsplit1, hsplit2]
        have h1 : dyStep a.1 a * dyStep a.1 b = dfPrev a * dyPrev b := by
          simp [dyStep, Ne.symm hab]
        have h2 : dyStep b.1 a * dyStep b.1 b = dyPrev a * dfPrev b := by
          simp [dyStep, hab]
        have hcard : ((Finset.univ.erase a.1).erase b.1).card = n - 2 := by
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
            Finset.card_univ, Fintype.card_fin]
          omega
        have hn2 : 2 ≤ n := by
          have hcard_ge : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
            have hsub : ({a.1, b.1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have h2c : ({a.1, b.1} : Finset (Fin n)).card = 2 := Finset.card_pair hab
            exact h2c ▸ Finset.card_le_card hsub
          simpa using hcard_ge
        have h3 : ∑ r ∈ (Finset.univ.erase a.1).erase b.1, dyStep r a * dyStep r b =
            ((n : ℝ) - 2) * (dyPrev a * dyPrev b) := by
          have hcongr : ∑ r ∈ (Finset.univ.erase a.1).erase b.1, dyStep r a * dyStep r b =
              ∑ _r ∈ (Finset.univ.erase a.1).erase b.1, dyPrev a * dyPrev b := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrb : r ≠ b.1 := Finset.ne_of_mem_erase hr
            have hra : r ≠ a.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [dyStep, Ne.symm hra, Ne.symm hrb]
          rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn2]
          simp
        rw [h1, h2, h3]; ring
    have hcross_sym :
        ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          (if a.1 = b.1 then (0 : ℝ) else S a b * (dfPrev a * dyPrev b)) =
        ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          (if a.1 = b.1 then (0 : ℝ) else S a b * (dyPrev a * dfPrev b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a.1 = b.1
      · rw [if_pos hab, if_pos hab.symm]
      · simp only [hab, Ne.symm hab, ↓reduceIte]
        rw [hS_sym a b]; ring
    rw [hLHS]
    simp only [hinner]
    have hRHS_expand :
        dyPrev ⬝ᵥ (((1 - 2 / (n : ℝ)) • S + (1 / (n : ℝ)) • sagBlockDiag S).mulVec dyPrev) +
        (1 / (n : ℝ)) * (dfPrev ⬝ᵥ (sagBlockDiag S).mulVec dfPrev) +
        (2 / (n : ℝ)) * (dyPrev ⬝ᵥ (S - sagBlockDiag S).mulVec dfPrev) =
        (1 / (n : ℝ)) * ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          (if a.1 = b.1 then
            S a b * (((n : ℝ) - 1) * (dyPrev a * dyPrev b) + dfPrev a * dfPrev b)
          else
            S a b * (((n : ℝ) - 2) * (dyPrev a * dyPrev b) + 2 * (dyPrev a * dfPrev b))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, sagBlockDiag, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a.1 = b.1
      · simp only [hab, ↓reduceIte]; field_simp [hn_ne]; ring
      · simp only [hab, ↓reduceIte]; field_simp [hn_ne]; ring
    rw [hRHS_expand]
    congr 1
    have hsplit_LHS :
        ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          S a b * (if a.1 = b.1 then ((n : ℝ) - 1) * (dyPrev a * dyPrev b) + dfPrev a * dfPrev b
            else ((n : ℝ) - 2) * (dyPrev a * dyPrev b) + dyPrev a * dfPrev b + dfPrev a * dyPrev b) =
        (∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          if a.1 = b.1 then S a b * (((n : ℝ) - 1) * (dyPrev a * dyPrev b) + dfPrev a * dfPrev b)
          else S a b * (((n : ℝ) - 2) * (dyPrev a * dyPrev b) + dyPrev a * dfPrev b)) +
        (∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p,
          if a.1 = b.1 then (0 : ℝ) else S a b * (dfPrev a * dyPrev b)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a.1 = b.1 <;> simp [hab] <;> ring
    rw [hsplit_LHS, hcross_sym]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a.1 = b.1 <;> simp [hab] <;> ring
  have hlin := hlin_avg ((B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev)
  have hconst : (1 / (n : ℝ)) * ((n : ℝ) * (dxPrev ⬝ᵥ C.mulVec dxPrev)) =
      dxPrev ⬝ᵥ C.mulVec dxPrev := by field_simp [hn_ne]
  have hlin2 : (1 / (n : ℝ)) * (2 * ∑ r : Fin n,
      dyStep r ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev) =
      2 * ((1 / (n : ℝ)) * ∑ r : Fin n,
        dyStep r ⬝ᵥ (B - (α / (n : ℝ)) • (e * C)).mulVec dxPrev) := by ring
  rw [mul_add, mul_add, hquad_avg, hlin2, hlin, hconst]
  ring

-- ============================================================================
-- Helper lemmas for Theorem 1: Convexity, Strong Convexity, Smoothness, Expectation
-- ============================================================================

private lemma sagHasDerivAt_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hg : ∀ z, HasGradientAt f (g z) z) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (g (x + t • d)) d) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    have := (hasDerivAt_id t).smul_const d
    simpa using this.const_add x
  have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g (x + t • d))) (x + t • d) :=
    (hg (x + t • d)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => f (x + s • d))
      ((InnerProductSpace.toDual ℝ E (g (x + t • d))) d) t :=
    h2.comp_hasDerivAt t h1
  rwa [InnerProductSpace.toDual_apply_apply] at h3

private lemma sagConvex_first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ z, HasGradientAt f (g z) z) (x y : E) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  let φ : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hderiv : HasDerivAt φ (inner ℝ (g x) (y - x)) 0 := by
    simpa [φ] using sagHasDerivAt_line hg x (y - x) 0
  have hslope : Filter.Tendsto (fun t : ℝ => (φ t - φ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ (g x) (y - x))) := by
    have := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ t - φ 0) / t ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcx := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : (0 : ℝ) ≤ 1 - t)
      ht0.le (by ring)
    rw [← hcomb] at hcx
    simp only [smul_eq_mul] at hcx
    have hφ0 : φ 0 = f x := by simp [φ]
    have hnum : φ t - φ 0 ≤ t * (f y - f x) := by
      rw [hφ0]; dsimp only [φ]; linarith
    exact (div_le_iff₀ ht0).mpr (by linarith)
  have hlim : inner ℝ (g x) (y - x) ≤ f y - f x := le_of_tendsto hslope hle
  linarith

private lemma sagSmooth_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : E) :
    f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let d := y - x
  let φ : ℝ → ℝ := fun t => f (x + t • d)
  let φ' : ℝ → ℝ := fun t => inner ℝ (g (x + t • d)) d
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t _ => sagHasDerivAt_line hg x d t
  have hcont_g : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun v hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖g v - g u‖ ≤ L * ‖v - u‖ := hlip v u
      _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcont_φ' : Continuous φ' :=
    Continuous.inner (hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_φ'.intervalIntegrable 0 1)
  have hφ1 : φ 1 = f y := by simp [φ, d]
  have hφ0 : φ 0 = f x := by simp [φ]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ' t ≤ inner ℝ (g x) d + L * ‖d‖ ^ 2 * t := by
    intro t ht
    have hdiff : φ' t - inner ℝ (g x) d = inner ℝ (g (x + t • d) - g x) d := by
      simp [φ', inner_sub_left]
    have hcs : inner ℝ (g (x + t • d) - g x) d ≤ ‖g (x + t • d) - g x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_t : ‖g (x + t • d) - g x‖ ≤ L * (t * ‖d‖) := by
      have h1 := hlip (x + t • d) x
      have h2 : x + t • d - x = t • d := by abel
      rw [h2, norm_smul, Real.norm_of_nonneg ht.1] at h1
      exact h1
    have hmul : ‖g (x + t • d) - g x‖ * ‖d‖ ≤ L * (t * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
    linarith [hdiff, hcs, hmul, show L * (t * ‖d‖) * ‖d‖ = L * ‖d‖ ^ 2 * t by ring]
  have hint_le : ∫ t in (0 : ℝ)..1, φ' t ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_φ'.intervalIntegrable 0 1) ?_ hbound
    exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_rhs : ∫ t in (0 : ℝ)..1, (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) =
      inner ℝ (g x) d + (L / 2) * ‖d‖ ^ 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => inner ℝ (g x) d * s + (L * ‖d‖ ^ 2 / 2) * s ^ 2)
          (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ (g x) d * s) (inner ℝ (g x) d) t := by
        simpa using (hasDerivAt_id t).const_mul (inner ℝ (g x) d)
      have h2 : HasDerivAt (fun s : ℝ => (L * ‖d‖ ^ 2 / 2) * s ^ 2)
          ((L * ‖d‖ ^ 2 / 2) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (L * ‖d‖ ^ 2 / 2)
      have h3 := h1.add h2
      convert h3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    ring
  rw [hφ1, hφ0] at hftc
  linarith

private lemma sagSmooth_bregman_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (a b : E) :
    (1 / (2 * L)) * ‖g b - g a‖ ^ 2 ≤ f b - f a - inner ℝ (g a) (b - a) := by
  let φ : E → ℝ := fun z => f z - inner ℝ (g a) z
  let gφ : E → E := fun z => g z - g a
  have hgφ : ∀ z, HasGradientAt φ (gφ z) z := by
    intro z
    have hlin : HasGradientAt (fun z : E => inner ℝ (g a) z) (g a) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ E (g a)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun w : E => f w - inner ℝ (g a) w)
        (InnerProductSpace.toDual ℝ E (g z) - InnerProductSpace.toDual ℝ E (g a)) z :=
      (hg z).hasFDerivAt.sub hlin.hasFDerivAt
    simpa [φ, gφ, map_sub] using hsub
  have hlipφ : ∀ u v, ‖gφ u - gφ v‖ ≤ L * ‖u - v‖ := by
    intro u v
    have : gφ u - gφ v = g u - g v := by simp [gφ]
    rw [this]; exact hlip u v
  have hmin : ∀ z, φ a ≤ φ z := by
    intro z
    have hfo := sagConvex_first_order hconv hg a z
    have hlin : inner ℝ (g a) (z - a) = inner ℝ (g a) z - inner ℝ (g a) a :=
      inner_sub_right _ _ _
    dsimp only [φ]; linarith
  let z0 := b - (1 / L) • gφ b
  have hdesc := sagSmooth_descent hL.le hgφ hlipφ b z0
  have hz0 : z0 - b = -(1 / L) • gφ b := by simp [z0, neg_smul]
  rw [hz0, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos (div_pos one_pos hL)] at hdesc
  have hsimpl : -(1 / L) * ‖gφ b‖ ^ 2 + L / 2 * (1 / L * ‖gφ b‖) ^ 2 =
      -(1 / (2 * L)) * ‖gφ b‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have hle1 : φ a ≤ φ z0 := hmin z0
  have hφdiff : φ b - φ a = f b - f a - inner ℝ (g a) (b - a) := by
    simp only [φ, inner_sub_right]; ring
  linarith [hle1, hdesc, hsimpl, hφdiff]

private lemma sagBaillonHaddad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : E) :
    (1 / L) * ‖g y - g x‖ ^ 2 ≤ inner ℝ (g y - g x) (y - x) := by
  have h1 := sagSmooth_bregman_lower hL hconv hg hlip x y
  have h2 := sagSmooth_bregman_lower hL hconv hg hlip y x
  rw [norm_sub_rev] at h2
  have hinner : inner ℝ (g x) (y - x) + inner ℝ (g y) (x - y) =
      -inner ℝ (g y - g x) (y - x) := by
    have : x - y = -(y - x) := by abel
    rw [this, inner_neg_right, inner_sub_left]; ring
  have hsum : (1 / (2 * L)) * ‖g y - g x‖ ^ 2 + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 =
      (1 / L) * ‖g y - g x‖ ^ 2 := by
    field_simp [hL.ne']; ring
  linarith

private lemma sagStrongConvex_first_order {p : ℕ} {g : EuclideanSpace ℝ (Fin p) → ℝ}
    {dg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {μ : ℝ}
    (hsc : sagStronglyConvex g μ) (hdg : ∀ z, HasGradientAt g (dg z) z)
    (x y : EuclideanSpace ℝ (Fin p)) :
    g x + inner ℝ (dg x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
  let ψ : EuclideanSpace ℝ (Fin p) → ℝ := fun z => g z - (μ / 2) * ‖z‖ ^ 2
  let dψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z => dg z - μ • z
  have hdψ : ∀ z, HasGradientAt ψ (dψ z) z := by
    intro z
    have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) => (μ / 2) * ‖w‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (μ • z)) z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hrem : (fun h : EuclideanSpace ℝ (Fin p) =>
          (μ / 2) * ‖z + h‖ ^ 2 - (μ / 2) * ‖z‖ ^ 2 -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (μ • z)) h) =
          (fun h => (μ / 2) * ‖h‖ ^ 2) := by
        ext h
        rw [norm_add_sq_real, InnerProductSpace.toDual_apply_apply, inner_smul_left]
        simp only [conj_trivial]; ring
      rw [hrem]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hpos : 0 < c / (|μ / 2| + 1) := div_pos hc (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin p)) hpos] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
      have h1 : |μ / 2| * ‖h‖ ≤ c := by
        have hlt : (|μ / 2| + 1) * ‖h‖ < c := by
          have := mul_lt_mul_of_pos_left hh (by positivity : (0 : ℝ) < |μ / 2| + 1)
          rwa [mul_div_cancel₀ _ (by positivity : |μ / 2| + 1 ≠ 0)] at this
        nlinarith [norm_nonneg h]
      calc |μ / 2| * ‖h‖ ^ 2 = (|μ / 2| * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub := (hdg z).hasFDerivAt.fun_sub hquad
    simpa [ψ, dψ, map_sub] using hsub
  have hfo := sagConvex_first_order hsc hdψ x y
  dsimp only [ψ, dψ] at hfo
  have hnorm_diff : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ x y + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hlin : inner ℝ (dg x - μ • x) (y - x) =
      inner ℝ (dg x) (y - x) - μ * (inner ℝ x y - ‖x‖ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    ring
  rw [hlin] at hfo
  rw [hnorm_diff]
  linarith

private lemma sagStrongConvex_weaken {p : ℕ} {g : EuclideanSpace ℝ (Fin p) → ℝ}
    {μ1 μ2 : ℝ} (h12 : μ2 ≤ μ1) (hsc : sagStronglyConvex g μ1) :
    sagStronglyConvex g μ2 := by
  have hconv_sq : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin p) => ((μ1 - μ2) / 2) * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hnorm : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg (a • x + b • y),
          add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))]
      have h3 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
            = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab]; ring
          _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    have hcoeff : 0 ≤ (μ1 - μ2) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hnorm hcoeff]
  have hsum := hsc.add hconv_sq
  have heq : (fun x : EuclideanSpace ℝ (Fin p) => g x - (μ2 / 2) * ‖x‖ ^ 2) =
      (fun x => (g x - (μ1 / 2) * ‖x‖ ^ 2) + ((μ1 - μ2) / 2) * ‖x‖ ^ 2) := by
    ext x; ring
  unfold sagStronglyConvex
  rw [heq]; exact hsum

private lemma sagG_convex {n p : ℕ} (hn : 0 < n) {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (sagG f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold sagG
  simp only [smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [smul_eq_mul] using (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hinv : 0 ≤ (1 / (n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hinv]

private lemma sagG_hasGradientAt {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i x, HasGradientAt (f i) (grad i x) x) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (sagG f) (sagGradG grad x) x := by
  have hsum : HasGradientAt (fun y => ∑ i : Fin n, f i y) (∑ i : Fin n, grad i x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hg i x).hasFDerivAt
    simpa [map_sum] using h1
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := hsum.hasFDerivAt.const_mul (1 / (n : ℝ))
  have hfn : sagG f = fun y => (1 / (n : ℝ)) * ∑ i : Fin n, f i y := rfl
  rw [hfn]
  simpa [sagGradG, map_smul] using h2

private lemma sagGradG_lipschitz {n p : ℕ} (hn : 0 < n)
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {L : ℝ}
    (hlip : ∀ i x y, ‖grad i x - grad i y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin p)) :
    ‖sagGradG grad x - sagGradG grad y‖ ≤ L * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : sagGradG grad x - sagGradG grad y =
      (1 / (n : ℝ)) • ∑ i : Fin n, (grad i x - grad i y) := by
    unfold sagGradG
    rw [← smul_sub, Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (grad i x - grad i y)‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖grad i x - grad i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, L * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hlip i x y) (by positivity)
    _ = L * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma sagGradG_eq_zero_of_min {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i x, HasGradientAt (f i) (grad i x) x)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x) :
    sagGradG grad xStar = 0 := by
  set g0 := sagGradG grad xStar
  have hderiv : HasDerivAt (fun s : ℝ => sagG f (xStar + s • g0)) (inner ℝ g0 g0) 0 := by
    simpa [g0] using sagHasDerivAt_line (sagG_hasGradientAt hg) xStar g0 0
  have hloc : IsLocalMin (fun s : ℝ => sagG f (xStar + s • g0)) 0 :=
    Filter.Eventually.of_forall fun s => by simpa using hmin (xStar + s • g0)
  exact inner_self_eq_zero.mp (hloc.hasDerivAt_eq_zero hderiv)

-- Expectation tower property and marginalization over Fin k → Fin n

private lemma sagExpect_zero {n : ℕ} (F : (Fin 0 → Fin n) → ℝ) :
    sagExpect F = F Fin.elim0 := by
  unfold sagExpect
  have huniv : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim ω Fin.elim0
  rw [huniv, Finset.sum_singleton, pow_zero, div_one, one_mul]

private lemma sagExpect_succ {n k : ℕ} (hn : 0 < n) (F : (Fin (k + 1) → Fin n) → ℝ) :
    sagExpect F = sagExpect (fun ω : Fin k → Fin n =>
      (1 / (n : ℝ)) * ∑ r : Fin n, F (Fin.snoc ω r)) := by
  unfold sagExpect
  let e : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ω => (fun t => ω t.castSucc, ω (Fin.last k))
      left_inv := fun ⟨ω, r⟩ => by
        ext t
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun ω => by
        ext t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  have hsum : ∑ ω : Fin (k + 1) → Fin n, F ω =
      ∑ ω : Fin k → Fin n, ∑ r : Fin n, F (Fin.snoc ω r) := by
    rw [← Fintype.sum_equiv e (fun p => F (Fin.snoc p.1 p.2)) F (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
  rw [hsum, ← Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [pow_succ]
  field_simp [hn_ne]

private lemma sagExpect_const {n k : ℕ} (hn : 0 < n) (c : ℝ) :
    sagExpect (n := n) (k := k) (fun _ => c) = c := by
  unfold sagExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have hn_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne')
  field_simp [hn_ne]

private lemma sagExpect_sub {n k : ℕ} (F G : (Fin k → Fin n) → ℝ) :
    sagExpect (fun ω => F ω - G ω) = sagExpect F - sagExpect G := by
  unfold sagExpect
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma sagExpect_add {n k : ℕ} (F G : (Fin k → Fin n) → ℝ) :
    sagExpect (fun ω => F ω + G ω) = sagExpect F + sagExpect G := by
  unfold sagExpect
  rw [Finset.sum_add_distrib, mul_add]

private lemma sagExpect_mul_const {n k : ℕ} (c : ℝ) (F : (Fin k → Fin n) → ℝ) :
    sagExpect (fun ω => c * F ω) = c * sagExpect F := by
  unfold sagExpect
  rw [← Finset.mul_sum]; ring

private lemma sagExpect_mono {n k : ℕ} {F G : (Fin k → Fin n) → ℝ}
    (h : ∀ ω, F ω ≤ G ω) : sagExpect F ≤ sagExpect G := by
  unfold sagExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private lemma sagExpect_restrict {n k t : ℕ} (hn : 0 < n) (ht : t ≤ k)
    (F : (Fin t → Fin n) → ℝ) :
    sagExpect (fun ω : Fin k → Fin n => F (fun s => ω ⟨s.1, lt_of_lt_of_le s.2 ht⟩)) =
      sagExpect F := by
  induction k with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simp [sagExpect_zero]
  | succ k ih =>
    by_cases htk : t ≤ k
    · rw [sagExpect_succ hn]
      have hinner : ∀ ω : Fin k → Fin n,
          (1 / (n : ℝ)) * ∑ r : Fin n,
            F (fun s => Fin.snoc (α := fun _ => Fin n) ω r ⟨s.1, lt_of_lt_of_le s.2 ht⟩) =
          F (fun s => ω ⟨s.1, lt_of_lt_of_le s.2 htk⟩) := by
        intro ω
        have hcongr : ∀ r : Fin n,
            F (fun s => Fin.snoc (α := fun _ => Fin n) ω r ⟨s.1, lt_of_lt_of_le s.2 ht⟩) =
            F (fun s => ω ⟨s.1, lt_of_lt_of_le s.2 htk⟩) := fun r => by
          congr 1; ext s
          have hlt : s.1 < k := lt_of_lt_of_le s.2 htk
          have hidx : (⟨s.1, lt_of_lt_of_le s.2 ht⟩ : Fin (k + 1)) = Fin.castSucc ⟨s.1, hlt⟩ := by
            ext; rfl
          rw [hidx, Fin.snoc_castSucc]
        simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn_ne]
      simp only [hinner]
      exact ih htk
    · have hteq : t = k + 1 := by omega
      subst hteq
      congr 1

-- ============================================================================
-- Exact Bernstein-basis polynomial certificates (dimensionless, L = 1)
-- ============================================================================

private noncomputable def sagB3u (u y : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let a1 := (1 / 32 : ℝ) * x * (1 - x / 2)
  let a2 := 2 * a1
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let δ := u * y / 16
  let S1 := a1 - 2 * α * x * b + α ^ 2 * x ^ 2 * c
  (0 : ℝ) - ((1 - 2 * x) * a2 + x * (a2 + S1) - (1 - δ) * a2)

private noncomputable def sagB4u (u y : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let a1 := (1 / 32 : ℝ) * x * (1 - x / 2)
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let δ := u * y / 16
  let S1 := a1 - 2 * α * x * b + α ^ 2 * x ^ 2 * c
  sagB3u u y - ((1 - 2 * x) * S1 - (1 - δ) * a1) / x

private noncomputable def sagB5u (u y : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let δ := u * y / 16
  2 * ((δ - x) * b - α * x * (1 - x) * c)

private noncomputable def sagB6u (u : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let a1 := (1 / 32 : ℝ) * x * (1 - x / 2)
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let S1 := a1 - 2 * α * x * b + α ^ 2 * x ^ 2 * c
  (0 : ℝ) - 2 * x * S1

private noncomputable def sagB7u (u y : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let d := α * x
  let a1 := (1 / 32 : ℝ) * x * (1 - x / 2)
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let h := (1 / 2 : ℝ) - x
  let δ := u * y / 16
  let S1 := a1 - 2 * α * x * b + α ^ 2 * x ^ 2 * c
  2 * S1 - 2 * h * (1 - δ) * d

private noncomputable def sagB8u (u : ℝ) : ℝ :=
  let x := u / 2
  let α := (1 / 16 : ℝ)
  let a1 := (1 / 32 : ℝ) * x * (1 - x / 2)
  let a2 := 2 * a1
  let b := -(1 / 4 : ℝ) * x * (1 - x)
  let c := 4 * x
  let S1 := a1 - 2 * α * x * b + α ^ 2 * x ^ 2 * c
  x * (a2 + S1)

private lemma sagB3u_pos {u y : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < sagB3u u y := by
  have h1u : 0 ≤ 1 - u := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hcert : sagB3u u y =
      u ^ 2 * (
    (1 / 128 : ℝ) * (1 - u) ^ 2 * (1 - y) +
    (3 / 512 : ℝ) * (1 - u) ^ 2 * y +
    (5 / 512 : ℝ) * u * (1 - u) * (1 - y) +
    (13 / 2048 : ℝ) * u * (1 - u) * y +
    (3 / 1024 : ℝ) * u ^ 2 * (1 - y) +
    (3 / 2048 : ℝ) * u ^ 2 * y) := by
    unfold sagB3u; ring
  have hsum : 0 < (1 - u) ^ 2 * (1 - y) + (1 - u) ^ 2 * y + u * (1 - u) * (1 - y) +
      u * (1 - u) * y + u ^ 2 * (1 - y) + u ^ 2 * y := by
    have : (1 - u) ^ 2 * (1 - y) + (1 - u) ^ 2 * y + u * (1 - u) * (1 - y) +
        u * (1 - u) * y + u ^ 2 * (1 - y) + u ^ 2 * y = (1 - u) ^ 2 + u * (1 - u) + u ^ 2 := by
      ring
    rw [this]
    nlinarith [sq_pos_of_pos hu0, sq_nonneg (1 - u), mul_nonneg hu0.le h1u]
  have hmin : (1 / 1000 : ℝ) * ((1 - u) ^ 2 * (1 - y) + (1 - u) ^ 2 * y +
      u * (1 - u) * (1 - y) + u * (1 - u) * y + u ^ 2 * (1 - y) + u ^ 2 * y) ≤
      sagB3u u y / u ^ 2 := by
    rw [hcert]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0.ne'
    rw [mul_div_cancel_left₀ _ hu2]
    nlinarith [sq_nonneg (1 - u), sq_nonneg u, mul_nonneg hu0.le h1u,
      mul_nonneg (sq_nonneg (1 - u)) h1y, mul_nonneg (sq_nonneg (1 - u)) hy0,
      mul_nonneg (mul_nonneg hu0.le h1u) h1y, mul_nonneg (mul_nonneg hu0.le h1u) hy0,
      mul_nonneg (sq_nonneg u) h1y, mul_nonneg (sq_nonneg u) hy0]
  have hdiv_pos : 0 < sagB3u u y / u ^ 2 := by linarith
  have := mul_pos hdiv_pos (sq_pos_of_pos hu0)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hu0.ne')] at this

private lemma sagB4u_pos {u y : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < sagB4u u y := by
  have h1u : 0 ≤ 1 - u := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hcert : sagB4u u y =
      u * (
    (1 / 64 : ℝ) * (1 - u) ^ 3 * (1 - y) +
    (7 / 512 : ℝ) * (1 - u) ^ 3 * y +
    (17 / 256 : ℝ) * u * (1 - u) ^ 2 * (1 - y) +
    (121 / 2048 : ℝ) * u * (1 - u) ^ 2 * y +
    (39 / 512 : ℝ) * u ^ 2 * (1 - u) * (1 - y) +
    (139 / 2048 : ℝ) * u ^ 2 * (1 - u) * y +
    (27 / 1024 : ℝ) * u ^ 3 * (1 - y) +
    (3 / 128 : ℝ) * u ^ 3 * y) := by
    unfold sagB4u sagB3u
    field_simp [hu0.ne']
    ring
  have hsum : 0 < (1 - u) ^ 3 * (1 - y) + (1 - u) ^ 3 * y + u * (1 - u) ^ 2 * (1 - y) +
      u * (1 - u) ^ 2 * y + u ^ 2 * (1 - u) * (1 - y) + u ^ 2 * (1 - u) * y +
      u ^ 3 * (1 - y) + u ^ 3 * y := by
    have : (1 - u) ^ 3 * (1 - y) + (1 - u) ^ 3 * y + u * (1 - u) ^ 2 * (1 - y) +
        u * (1 - u) ^ 2 * y + u ^ 2 * (1 - u) * (1 - y) + u ^ 2 * (1 - u) * y +
        u ^ 3 * (1 - y) + u ^ 3 * y =
        ((1 - u) + u) * ((1 - u) ^ 2 + u ^ 2) := by ring
    rw [this]
    have : (1 - u) + u = 1 := by ring
    rw [this, one_mul]
    nlinarith [sq_pos_of_pos hu0, sq_nonneg (1 - u)]
  have hmin : (1 / 100 : ℝ) * ((1 - u) ^ 3 * (1 - y) + (1 - u) ^ 3 * y +
      u * (1 - u) ^ 2 * (1 - y) + u * (1 - u) ^ 2 * y + u ^ 2 * (1 - u) * (1 - y) +
      u ^ 2 * (1 - u) * y + u ^ 3 * (1 - y) + u ^ 3 * y) ≤
      sagB4u u y / u := by
    rw [hcert, mul_div_cancel_left₀ _ hu0.ne']
    nlinarith [pow_nonneg h1u 3, mul_nonneg hu0.le (sq_nonneg (1 - u)),
      mul_nonneg (sq_nonneg u) h1u, pow_nonneg hu0.le 3,
      mul_nonneg (pow_nonneg h1u 3) h1y, mul_nonneg (pow_nonneg h1u 3) hy0,
      mul_nonneg (mul_nonneg hu0.le (sq_nonneg (1 - u))) h1y,
      mul_nonneg (mul_nonneg hu0.le (sq_nonneg (1 - u))) hy0,
      mul_nonneg (mul_nonneg (sq_nonneg u) h1u) h1y,
      mul_nonneg (mul_nonneg (sq_nonneg u) h1u) hy0,
      mul_nonneg (pow_nonneg hu0.le 3) h1y, mul_nonneg (pow_nonneg hu0.le 3) hy0]
  have hdiv_pos : 0 < sagB4u u y / u := by linarith
  have := mul_pos hdiv_pos hu0
  rwa [div_mul_cancel₀ _ hu0.ne'] at this

private lemma sagP7u_nonneg {u y : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (sagB6u u) ^ 2 * sagB4u u y - (sagB6u u + sagB7u u y) ^ 2 * sagB3u u y := by
  have h1u : 0 ≤ 1 - u := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hcert : (sagB6u u) ^ 2 * sagB4u u y - (sagB6u u + sagB7u u y) ^ 2 * sagB3u u y =
      u ^ 5 * (
    (1 / 262144 : ℝ) * (1 - u) ^ 6 * (1 - y) ^ 3 +
    (23 / 2097152 : ℝ) * (1 - u) ^ 6 * y * (1 - y) ^ 2 +
    (11 / 1048576 : ℝ) * (1 - u) ^ 6 * y ^ 2 * (1 - y) +
    (7 / 2097152 : ℝ) * (1 - u) ^ 6 * y ^ 3 +
    (53 / 2097152 : ℝ) * u * (1 - u) ^ 5 * (1 - y) ^ 3 +
    (305 / 4194304 : ℝ) * u * (1 - u) ^ 5 * y * (1 - y) ^ 2 +
    (2341 / 33554432 : ℝ) * u * (1 - u) ^ 5 * y ^ 2 * (1 - y) +
    (2997 / 134217728 : ℝ) * u * (1 - u) ^ 5 * y ^ 3 +
    (625 / 8388608 : ℝ) * u ^ 2 * (1 - u) ^ 4 * (1 - y) ^ 3 +
    (3619 / 16777216 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y * (1 - y) ^ 2 +
    (27977 / 134217728 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y ^ 2 * (1 - y) +
    (36111 / 536870912 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y ^ 3 +
    (485 / 4194304 : ℝ) * u ^ 3 * (1 - u) ^ 3 * (1 - y) ^ 3 +
    (45185 / 134217728 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y * (1 - y) ^ 2 +
    (87819 / 268435456 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y ^ 2 * (1 - y) +
    (14247 / 134217728 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y ^ 3 +
    (3261 / 33554432 : ℝ) * u ^ 4 * (1 - u) ^ 2 * (1 - y) ^ 3 +
    (19065 / 67108864 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y * (1 - y) ^ 2 +
    (9297 / 33554432 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y ^ 2 * (1 - y) +
    (48411 / 536870912 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y ^ 3 +
    (351 / 8388608 : ℝ) * u ^ 5 * (1 - u) * (1 - y) ^ 3 +
    (65853 / 536870912 : ℝ) * u ^ 5 * (1 - u) * y * (1 - y) ^ 2 +
    (4023 / 33554432 : ℝ) * u ^ 5 * (1 - u) * y ^ 2 * (1 - y) +
    (20979 / 536870912 : ℝ) * u ^ 5 * (1 - u) * y ^ 3 +
    (243 / 33554432 : ℝ) * u ^ 6 * (1 - y) ^ 3 +
    (11421 / 536870912 : ℝ) * u ^ 6 * y * (1 - y) ^ 2 +
    (5589 / 268435456 : ℝ) * u ^ 6 * y ^ 2 * (1 - y) +
    (3645 / 536870912 : ℝ) * u ^ 6 * y ^ 3) := by
    unfold sagB6u sagB7u sagB4u sagB3u
    field_simp [hu0.ne']
    ring
  rw [hcert]
  positivity

private lemma sagP8u_nonneg {u y : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let x := u / 2
    let α := (1 / 16 : ℝ)
    let b := -(1 / 4 : ℝ) * x * (1 - x)
    let c := 4 * x
    let h := (1 / 2 : ℝ) - x
    let δ := u * y / 16
    let B0 := 2 * δ * h
    let B1 := 2 * (b - α * x * c)
    let C3 := (1 / 32 : ℝ) * x
    0 ≤ -(4 * x * sagB3u u y * sagB4u u y * (B0 + B1 + C3 + sagB8u u / x) +
          (sagB6u u) ^ 2 * sagB4u u y +
          2 * sagB5u u y * (sagB6u u + sagB7u u y) * sagB3u u y) := by
  have h1u : 0 ≤ 1 - u := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  dsimp only
  have hcert :
      -(4 * (u / 2) * sagB3u u y * sagB4u u y *
          (2 * (u * y / 16) * (1 / 2 - u / 2) +
            2 * (-(1 / 4) * (u / 2) * (1 - u / 2) - 1 / 16 * (u / 2) * (4 * (u / 2))) +
            1 / 32 * (u / 2) + sagB8u u / (u / 2)) +
        sagB6u u ^ 2 * sagB4u u y +
        2 * sagB5u u y * (sagB6u u + sagB7u u y) * sagB3u u y) =
      u ^ 5 * (
    (11 / 262144 : ℝ) * (1 - u) ^ 6 * (1 - y) ^ 3 +
    (197 / 2097152 : ℝ) * (1 - u) ^ 6 * y * (1 - y) ^ 2 +
    (145 / 2097152 : ℝ) * (1 - u) ^ 6 * y ^ 2 * (1 - y) +
    (35 / 2097152 : ℝ) * (1 - u) ^ 6 * y ^ 3 +
    (141 / 524288 : ℝ) * u * (1 - u) ^ 5 * (1 - y) ^ 3 +
    (2589 / 4194304 : ℝ) * u * (1 - u) ^ 5 * y * (1 - y) ^ 2 +
    (15721 / 33554432 : ℝ) * u * (1 - u) ^ 5 * y ^ 2 * (1 - y) +
    (3941 / 33554432 : ℝ) * u * (1 - u) ^ 5 * y ^ 3 +
    (2731 / 4194304 : ℝ) * u ^ 2 * (1 - u) ^ 4 * (1 - y) ^ 3 +
    (50989 / 33554432 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y * (1 - y) ^ 2 +
    (39383 / 33554432 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y ^ 2 * (1 - y) +
    (2511 / 8388608 : ℝ) * u ^ 2 * (1 - u) ^ 4 * y ^ 3 +
    (825 / 1048576 : ℝ) * u ^ 3 * (1 - u) ^ 3 * (1 - y) ^ 3 +
    (62107 / 33554432 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y * (1 - y) ^ 2 +
    (770221 / 536870912 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y ^ 2 * (1 - y) +
    (195653 / 536870912 : ℝ) * u ^ 3 * (1 - u) ^ 3 * y ^ 3 +
    (4257 / 8388608 : ℝ) * u ^ 4 * (1 - u) ^ 2 * (1 - y) ^ 3 +
    (79963 / 67108864 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y * (1 - y) ^ 2 +
    (979049 / 1073741824 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y ^ 2 * (1 - y) +
    (241305 / 1073741824 : ℝ) * u ^ 4 * (1 - u) ^ 2 * y ^ 3 +
    (5589 / 33554432 : ℝ) * u ^ 5 * (1 - u) * (1 - y) ^ 3 +
    (51729 / 134217728 : ℝ) * u ^ 5 * (1 - u) * y * (1 - y) ^ 2 +
    (305637 / 1073741824 : ℝ) * u ^ 5 * (1 - u) * y ^ 2 * (1 - y) +
    (70029 / 1073741824 : ℝ) * u ^ 5 * (1 - u) * y ^ 3 +
    (729 / 33554432 : ℝ) * u ^ 6 * (1 - y) ^ 3 +
    (26109 / 536870912 : ℝ) * u ^ 6 * y * (1 - y) ^ 2 +
    (17901 / 536870912 : ℝ) * u ^ 6 * y ^ 2 * (1 - y) +
    (27 / 4194304 : ℝ) * u ^ 6 * y ^ 3) := by
    unfold sagB4u sagB5u sagB6u sagB7u sagB8u sagB3u
    field_simp [hu0.ne']
    ring
  rw [hcert]
  positivity

private lemma sagP9u_nonneg {u y : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let x := u / 2
    let α := (1 / 16 : ℝ)
    let b := -(1 / 4 : ℝ) * x * (1 - x)
    let c := 4 * x
    let h := (1 / 2 : ℝ) - x
    let μ := u * y
    let δ := u * y / 16
    let B0 := 2 * δ * h
    let B1 := 2 * (b - α * x * c)
    let B9 := c * δ
    let C3 := (1 / 32 : ℝ) * x
    let P7 := (sagB6u u) ^ 2 * sagB4u u y - (sagB6u u + sagB7u u y) ^ 2 * sagB3u u y
    let P8 := -(4 * x * sagB3u u y * sagB4u u y * (B0 + B1 + C3 + sagB8u u / x) +
          (sagB6u u) ^ 2 * sagB4u u y +
          2 * sagB5u u y * (sagB6u u + sagB7u u y) * sagB3u u y)
    let C0s := 4 * x * sagB3u u y * sagB4u u y * (-(1 / 2 : ℝ) * B0 * μ + B9) +
          (sagB5u u y) ^ 2 * sagB3u u y
    0 ≤ μ * P8 - C0s + μ ^ 2 * P7 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  dsimp only
  have hcert :
      u * y *
          -(4 * (u / 2) * sagB3u u y * sagB4u u y *
              (2 * (u * y / 16) * (1 / 2 - u / 2) +
                2 * (-(1 / 4) * (u / 2) * (1 - u / 2) - 1 / 16 * (u / 2) * (4 * (u / 2))) +
                1 / 32 * (u / 2) + sagB8u u / (u / 2)) +
            sagB6u u ^ 2 * sagB4u u y +
            2 * sagB5u u y * (sagB6u u + sagB7u u y) * sagB3u u y) -
        (4 * (u / 2) * sagB3u u y * sagB4u u y *
            (-(1 / 2) * (2 * (u * y / 16) * (1 / 2 - u / 2)) * (u * y) +
              4 * (u / 2) * (u * y / 16)) +
          sagB5u u y ^ 2 * sagB3u u y) +
        (u * y) ^ 2 * (sagB6u u ^ 2 * sagB4u u y - (sagB6u u + sagB7u u y) ^ 2 * sagB3u u y) =
      u ^ 6 * y * (
    (3 / 262144 : ℝ) * (1 - u) ^ 7 * (1 - y) ^ 4 +
    (65 / 2097152 : ℝ) * (1 - u) ^ 7 * y * (1 - y) ^ 3 +
    (59 / 2097152 : ℝ) * (1 - u) ^ 7 * y ^ 2 * (1 - y) ^ 2 +
    (37 / 4194304 : ℝ) * (1 - u) ^ 7 * y ^ 3 * (1 - y) +
    (1 / 4194304 : ℝ) * (1 - u) ^ 7 * y ^ 4 +
    (43 / 524288 : ℝ) * u * (1 - u) ^ 6 * (1 - y) ^ 4 +
    (997 / 4194304 : ℝ) * u * (1 - u) ^ 6 * y * (1 - y) ^ 3 +
    (8221 / 33554432 : ℝ) * u * (1 - u) ^ 6 * y ^ 2 * (1 - y) ^ 2 +
    (1733 / 16777216 : ℝ) * u * (1 - u) ^ 6 * y ^ 3 * (1 - y) +
    (469 / 33554432 : ℝ) * u * (1 - u) ^ 6 * y ^ 4 +
    (971 / 4194304 : ℝ) * u ^ 2 * (1 - u) ^ 5 * (1 - y) ^ 4 +
    (23645 / 33554432 : ℝ) * u ^ 2 * (1 - u) ^ 5 * y * (1 - y) ^ 3 +
    (26333 / 33554432 : ℝ) * u ^ 2 * (1 - u) ^ 5 * y ^ 2 * (1 - y) ^ 2 +
    (25309 / 67108864 : ℝ) * u ^ 2 * (1 - u) ^ 5 * y ^ 3 * (1 - y) +
    (8795 / 134217728 : ℝ) * u ^ 2 * (1 - u) ^ 5 * y ^ 4 +
    (1423 / 4194304 : ℝ) * u ^ 3 * (1 - u) ^ 4 * (1 - y) ^ 4 +
    (9081 / 8388608 : ℝ) * u ^ 3 * (1 - u) ^ 4 * y * (1 - y) ^ 3 +
    (691709 / 536870912 : ℝ) * u ^ 3 * (1 - u) ^ 4 * y ^ 2 * (1 - y) ^ 2 +
    (182647 / 268435456 : ℝ) * u ^ 3 * (1 - u) ^ 4 * y ^ 3 * (1 - y) +
    (18159 / 134217728 : ℝ) * u ^ 3 * (1 - u) ^ 4 * y ^ 4 +
    (2345 / 8388608 : ℝ) * u ^ 4 * (1 - u) ^ 3 * (1 - y) ^ 4 +
    (63221 / 67108864 : ℝ) * u ^ 4 * (1 - u) ^ 3 * y * (1 - y) ^ 3 +
    (1290299 / 1073741824 : ℝ) * u ^ 4 * (1 - u) ^ 3 * y ^ 2 * (1 - y) ^ 2 +
    (371089 / 536870912 : ℝ) * u ^ 4 * (1 - u) ^ 3 * y ^ 3 * (1 - y) +
    (163275 / 1073741824 : ℝ) * u ^ 4 * (1 - u) ^ 3 * y ^ 4 +
    (4305 / 33554432 : ℝ) * u ^ 5 * (1 - u) ^ 2 * (1 - y) ^ 4 +
    (62383 / 134217728 : ℝ) * u ^ 5 * (1 - u) ^ 2 * y * (1 - y) ^ 3 +
    (345115 / 536870912 : ℝ) * u ^ 5 * (1 - u) ^ 2 * y ^ 2 * (1 - y) ^ 2 +
    (108177 / 268435456 : ℝ) * u ^ 5 * (1 - u) ^ 2 * y ^ 3 * (1 - y) +
    (25947 / 268435456 : ℝ) * u ^ 5 * (1 - u) ^ 2 * y ^ 4 +
    (495 / 16777216 : ℝ) * u ^ 6 * (1 - u) * (1 - y) ^ 4 +
    (64033 / 536870912 : ℝ) * u ^ 6 * (1 - u) * y * (1 - y) ^ 3 +
    (196379 / 1073741824 : ℝ) * u ^ 6 * (1 - u) * y ^ 2 * (1 - y) ^ 2 +
    (33763 / 268435456 : ℝ) * u ^ 6 * (1 - u) * y ^ 3 * (1 - y) +
    (35059 / 1073741824 : ℝ) * u ^ 6 * (1 - u) * y ^ 4 +
    (81 / 33554432 : ℝ) * u ^ 7 * (1 - y) ^ 4 +
    (6429 / 536870912 : ℝ) * u ^ 7 * y * (1 - y) ^ 3 +
    (11415 / 536870912 : ℝ) * u ^ 7 * y ^ 2 * (1 - y) ^ 2 +
    (8727 / 536870912 : ℝ) * u ^ 7 * y ^ 3 * (1 - y) +
    (2445 / 536870912 : ℝ) * u ^ 7 * y ^ 4) := by
    unfold sagB4u sagB5u sagB6u sagB7u sagB8u sagB3u
    field_simp [hu0.ne']
    ring
  rw [hcert]
  positivity

-- ============================================================================
-- Lyapunov function and one-step contraction for n ≥ 2
-- ============================================================================

private noncomputable def sagLyap {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : ℝ) (xStar : EuclideanSpace ℝ (Fin p))
    (y : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  let a1 : ℝ := (1 / (32 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  let a2 : ℝ := (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  let b : ℝ := -(1 / (4 * (n : ℝ))) * (1 - 1 / (n : ℝ))
  let c : ℝ := 4 * L / (n : ℝ)
  let h : ℝ := 1 / 2 - 1 / (n : ℝ)
  let d : ℝ := 1 / (16 * (n : ℝ) * L)
  let w : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y i - grad i xStar
  let sw : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w i
  2 * h * (sagG f (x + d • ∑ i : Fin n, y i) - sagG f xStar) +
    a1 * ‖sw‖ ^ 2 + a2 * ∑ i : Fin n, ‖w i‖ ^ 2 +
    2 * b * inner ℝ sw (x - xStar) + c * ‖x - xStar‖ ^ 2

private lemma sagLyap_dominates {n p : ℕ} (hn2 : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (y : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    sagG f x - sagG f xStar ≤ sagLyap f grad L xStar y x := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set a1 : ℝ := (1 / (32 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  set a2 : ℝ := (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  set b : ℝ := -(1 / (4 * (n : ℝ))) * (1 - 1 / (n : ℝ))
  set c : ℝ := 4 * L / (n : ℝ)
  set h : ℝ := 1 / 2 - 1 / (n : ℝ)
  set d : ℝ := 1 / (16 * (n : ℝ) * L)
  set w : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y i - grad i xStar
  set sw : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w i
  have hgrad0 : sagGradG grad xStar = 0 := sagGradG_eq_zero_of_min (fun i z => (hSC i).2.1 z) hmin
  have hsum_fstar : ∑ i : Fin n, grad i xStar = 0 := by
    unfold sagGradG at hgrad0
    have hinv : (1 / (n : ℝ)) ≠ 0 := by positivity
    exact (smul_eq_zero.mp hgrad0).resolve_left hinv
  have hsum_y_eq : ∑ i : Fin n, y i = sw := by
    dsimp only [sw, w]
    rw [Finset.sum_sub_distrib, hsum_fstar, sub_zero]
  have hG_conv : ConvexOn ℝ Set.univ (sagG f) := sagG_convex hn (fun i => (hSC i).1)
  have hG_grad : ∀ z, HasGradientAt (sagG f) (sagGradG grad z) z :=
    sagG_hasGradientAt (fun i z => (hSC i).2.1 z)
  have hG_lip : ∀ u v, ‖sagGradG grad u - sagGradG grad v‖ ≤ L * ‖u - v‖ :=
    sagGradG_lipschitz hn (fun i u v => (hSC i).2.2 u v)
  have hh_nn : 0 ≤ h := by
    dsimp only [h]
    have : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have hconv_lb : sagG f x + d * inner ℝ (sagGradG grad x) sw ≤ sagG f (x + d • sw) := by
    have hfo := sagConvex_first_order hG_conv hG_grad x (x + d • sw)
    have hdiff : x + d • sw - x = d • sw := by abel
    rw [hdiff, inner_smul_right] at hfo
    exact hfo
  have hvar : (1 / (n : ℝ)) * ‖sw‖ ^ 2 ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := by
    let wbar : EuclideanSpace ℝ (Fin p) := (1 / (n : ℝ)) • sw
    have hnn : 0 ≤ ∑ i : Fin n, ‖w i - wbar‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ‖w i - wbar‖ ^ 2 =
        (∑ i : Fin n, ‖w i‖ ^ 2) - (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
      have hterm : ∀ i : Fin n, ‖w i - wbar‖ ^ 2 =
          ‖w i‖ ^ 2 - 2 * inner ℝ (w i) wbar + ‖wbar‖ ^ 2 := fun i => norm_sub_sq_real _ _
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : inner ℝ sw wbar = (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
        dsimp only [wbar]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 : (n : ℝ) * ‖wbar‖ ^ 2 = (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
        dsimp only [wbar]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        field_simp [hn_pos.ne']
      rw [h1, h2]; ring
    linarith
  have ha2_nn : 0 ≤ a2 := by
    dsimp only [a2]
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact mul_nonneg (by positivity) (by linarith)
  set M : ℝ := a1 + a2 / (n : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M, a1, a2]
    have h1 : 0 < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    positivity
  set v : EuclideanSpace ℝ (Fin p) := (h * d) • sagGradG grad x + b • (x - xStar)
  have hcs_sw : -((1 / M) * ‖v‖ ^ 2) ≤ M * ‖sw‖ ^ 2 + 2 * inner ℝ sw v := by
    have hnn : 0 ≤ ‖M • sw + v‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hM_pos.le, inner_smul_left] at hnn
    simp only [conj_trivial] at hnn
    have h1 : 0 ≤ M * (M * ‖sw‖ ^ 2 + 2 * inner ℝ sw v) + ‖v‖ ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left (show -‖v‖ ^ 2 ≤ M * (M * ‖sw‖ ^ 2 + 2 * inner ℝ sw v) by linarith)
      (inv_nonneg.mpr hM_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at h2
    have heq : M⁻¹ * -‖v‖ ^ 2 = -(1 / M * ‖v‖ ^ 2) := by ring
    linarith
  have hv_bound : ‖v‖ ^ 2 ≤ ((h * d * L) ^ 2 + b ^ 2) * ‖x - xStar‖ ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hgd_lip : ‖sagGradG grad x‖ ≤ L * ‖x - xStar‖ := by
      have := hG_lip x xStar
      rwa [hgrad0, sub_zero] at this
    have hgd_sq : ‖sagGradG grad x‖ ^ 2 ≤ L ^ 2 * ‖x - xStar‖ ^ 2 := by
      nlinarith [norm_nonneg (sagGradG grad x), mul_nonneg hL.le (norm_nonneg (x - xStar))]
    have hmono : 0 ≤ inner ℝ (sagGradG grad x) (x - xStar) := by
      have h1 := sagConvex_first_order hG_conv hG_grad x xStar
      have h2 := hmin x
      have hneg : xStar - x = -(x - xStar) := by abel
      rw [hneg, inner_neg_right] at h1
      linarith
    have hb_le : b ≤ 0 := by
      dsimp only [b]
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn_pos.le)]
    have hhd_nn : 0 ≤ h * d := mul_nonneg hh_nn (by positivity)
    have hcross_le : 2 * (h * d * (b * inner ℝ (sagGradG grad x) (x - xStar))) ≤ 0 := by
      have : h * d * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hhd_nn hb_le
      nlinarith
    have h1 : (‖h * d‖ * ‖sagGradG grad x‖) ^ 2 = (h * d) ^ 2 * ‖sagGradG grad x‖ ^ 2 := by
      rw [Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : (‖b‖ * ‖x - xStar‖) ^ 2 = b ^ 2 * ‖x - xStar‖ ^ 2 := by
      rw [Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, h2]
    nlinarith [sq_nonneg (h * d)]
  have hg_ub : sagG f x - sagG f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
    have hdesc := sagSmooth_descent hL.le hG_grad hG_lip xStar x
    rw [hgrad0, inner_zero_left, add_zero] at hdesc
    linarith
  have hcoeff_nn : 0 ≤ (L / 2) * (2 * h - 1) + c - ((h * d * L) ^ 2 + b ^ 2) / M := by
    have hM_lb : 3 / (128 * (n : ℝ) * L) ≤ M := by
      dsimp only [M, a1, a2]
      have h1 : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by
        have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
        linarith
      have h2 : (1 / (32 * (n : ℝ) * L)) * (3 / 4 : ℝ) ≤
          (1 / (32 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ))) / (n : ℝ) := by
        have : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by linarith
        positivity
      have h4 : (1 / (32 * (n : ℝ) * L)) * (3 / 4 : ℝ) = 3 / (128 * (n : ℝ) * L) := by ring
      linarith
    have hnum_ub : (h * d * L) ^ 2 + b ^ 2 ≤ (17 / (256 * (n : ℝ) ^ 2)) := by
      have hh_ub : h ≤ 1 / 2 := by dsimp only [h]; linarith [div_pos one_pos hn_pos]
      have hhdL : h * d * L ≤ 1 / (16 * (n : ℝ)) := by
        have : h * d * L = h / (16 * (n : ℝ)) := by dsimp only [d]; field_simp [hn_pos.ne', hL.ne']
        rw [this]
        have : h ≤ 1 := by linarith
        exact div_le_div_of_nonneg_right this (by positivity)
      have hhdL_nn : 0 ≤ h * d * L := mul_nonneg (mul_nonneg hh_nn (by positivity)) hL.le
      have hsq1 : (h * d * L) ^ 2 ≤ (1 / (16 * (n : ℝ))) ^ 2 := pow_le_pow_left₀ hhdL_nn hhdL 2
      have hb_abs : |b| ≤ 1 / (4 * (n : ℝ)) := by
        dsimp only [b]
        have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
          have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
          linarith
        have h2 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [div_pos one_pos hn_pos]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg h1]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * (n : ℝ)))
        linarith
      have hsq2 : b ^ 2 ≤ (1 / (4 * (n : ℝ))) ^ 2 := by
        rw [← sq_abs b]
        exact pow_le_pow_left₀ (abs_nonneg b) hb_abs 2
      have hsum_eq : (1 / (16 * (n : ℝ))) ^ 2 + (1 / (4 * (n : ℝ))) ^ 2 = 17 / (256 * (n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      linarith
    have hdiv_ub : ((h * d * L) ^ 2 + b ^ 2) / M ≤ (17 / 6 : ℝ) * (L / (n : ℝ)) := by
      have h1 : ((h * d * L) ^ 2 + b ^ 2) / M ≤ (17 / (256 * (n : ℝ) ^ 2)) / (3 / (128 * (n : ℝ) * L)) := by
        calc ((h * d * L) ^ 2 + b ^ 2) / M
            ≤ (17 / (256 * (n : ℝ) ^ 2)) / M := div_le_div_of_nonneg_right hnum_ub hM_pos.le
          _ ≤ (17 / (256 * (n : ℝ) ^ 2)) / (3 / (128 * (n : ℝ) * L)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
      have h2 : (17 / (256 * (n : ℝ) ^ 2)) / (3 / (128 * (n : ℝ) * L)) = (17 / 6 : ℝ) * (L / (n : ℝ)) := by
        field_simp [hn_pos.ne', hL.ne']; ring
      linarith
    have hlin_eq : (L / 2) * (2 * h - 1) + c = 3 * (L / (n : ℝ)) := by
      dsimp only [h, c]; field_simp [hn_pos.ne']; ring
    rw [hlin_eq]
    have : 0 ≤ L / (n : ℝ) := by positivity
    linarith
  have hlyap_form : sagLyap f grad L xStar y x =
      2 * h * (sagG f (x + d • sw) - sagG f xStar) +
      (a1 * ‖sw‖ ^ 2 + a2 * ∑ i : Fin n, ‖w i‖ ^ 2 + 2 * b * inner ℝ sw (x - xStar) +
        c * ‖x - xStar‖ ^ 2) := by
    unfold sagLyap
    dsimp only [h, d, a1, a2, b, c, sw, w]
    rw [hsum_y_eq]
    ring
  rw [hlyap_form]
  have h2h_sub : 2 * h - 1 ≤ 0 := by dsimp only [h]; linarith [div_pos one_pos hn_pos]
  have hinner_v : 2 * inner ℝ sw v =
      2 * h * d * inner ℝ (sagGradG grad x) sw + 2 * b * inner ℝ sw (x - xStar) := by
    dsimp only [v]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm sw (sagGradG grad x)]
    ring
  have hM_bound : M * ‖sw‖ ^ 2 ≤ a1 * ‖sw‖ ^ 2 + a2 * ∑ i : Fin n, ‖w i‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar ha2_nn
    have h2 : M * ‖sw‖ ^ 2 = a1 * ‖sw‖ ^ 2 + a2 * (1 / (n : ℝ) * ‖sw‖ ^ 2) := by
      dsimp only [M]; ring
    linarith only [h1, h2]
  have hdiv_v : (1 / M) * ‖v‖ ^ 2 ≤ (((h * d * L) ^ 2 + b ^ 2) / M) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_bound (by positivity : 0 ≤ 1 / M)
    have h2 : 1 / M * (((h * d * L) ^ 2 + b ^ 2) * ‖x - xStar‖ ^ 2) =
        ((h * d * L) ^ 2 + b ^ 2) / M * ‖x - xStar‖ ^ 2 := by ring
    linarith only [h1, h2]
  have hstep1 : (2 * h - 1) * (sagG f x - sagG f xStar) ≥
      (2 * h - 1) * ((L / 2) * ‖x - xStar‖ ^ 2) :=
    mul_le_mul_of_nonpos_left hg_ub h2h_sub
  have hconv2h := mul_le_mul_of_nonneg_left hconv_lb (by linarith only [hh_nn] : 0 ≤ 2 * h)
  have hcoeff_sq := mul_nonneg hcoeff_nn (sq_nonneg ‖x - xStar‖)
  have hid1 : (2 * h) * (sagG f x - sagG f xStar) =
      (sagG f x - sagG f xStar) + (2 * h - 1) * (sagG f x - sagG f xStar) := by ring
  have hid2 : ((L / 2) * (2 * h - 1) + c - ((h * d * L) ^ 2 + b ^ 2) / M) * ‖x - xStar‖ ^ 2 =
      (2 * h - 1) * ((L / 2) * ‖x - xStar‖ ^ 2) + c * ‖x - xStar‖ ^ 2 -
      (((h * d * L) ^ 2 + b ^ 2) / M) * ‖x - xStar‖ ^ 2 := by ring
  have hid3 : 2 * h * (sagG f x - sagG f xStar + d * inner ℝ (sagGradG grad x) sw) =
      (2 * h) * (sagG f x - sagG f xStar) + 2 * h * d * inner ℝ (sagGradG grad x) sw := by ring
  linarith only [hconv2h, hM_bound, hcs_sw, hinner_v, hdiv_v, hstep1, hcoeff_sq, hid1, hid2, hid3]

private lemma sagQuad_step_expect {n p : ℕ} (hn : 0 < n) (α a1 a2 b c : ℝ)
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin p)} (hsum_fstar : ∑ i : Fin n, grad i xStar = 0)
    (y : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    let w : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y i - grad i xStar
    let v : Fin n → EuclideanSpace ℝ (Fin p) := fun i => grad i x - grad i xStar
    let sw : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w i
    let sv : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, v i
    let S1 : ℝ := a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c
    (1 / (n : ℝ)) * ∑ r : Fin n,
      (let st := sagStep grad α y x r
       let w' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => st.1 i - grad i xStar
       let sw' : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w' i
       a1 * ‖sw'‖ ^ 2 + a2 * ∑ i : Fin n, ‖w' i‖ ^ 2 +
         2 * b * inner ℝ sw' (st.2 - xStar) + c * ‖st.2 - xStar‖ ^ 2) =
      (1 - 2 / (n : ℝ)) * S1 * ‖sw‖ ^ 2 +
      ((1 - 1 / (n : ℝ)) * a2 + (1 / (n : ℝ)) * S1) * ∑ i : Fin n, ‖w i‖ ^ 2 +
      (1 / (n : ℝ)) * (a2 + S1) * ∑ i : Fin n, ‖v i‖ ^ 2 +
      (2 / (n : ℝ)) * S1 * (inner ℝ sw sv - ∑ i : Fin n, inner ℝ (w i) (v i)) +
      2 * (1 - 1 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) * inner ℝ sw (x - xStar) +
      (2 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) * inner ℝ sv (x - xStar) +
      c * ‖x - xStar‖ ^ 2 := by
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set w : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y i - grad i xStar
  set v : Fin n → EuclideanSpace ℝ (Fin p) := fun i => grad i x - grad i xStar
  set sw : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w i
  set sv : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, v i
  set S1 : ℝ := a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c
  have hpt : ∀ r : Fin n,
      (let st := sagStep grad α y x r
       let w' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => st.1 i - grad i xStar
       let sw' : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w' i
       a1 * ‖sw'‖ ^ 2 + a2 * ∑ i : Fin n, ‖w' i‖ ^ 2 +
         2 * b * inner ℝ sw' (st.2 - xStar) + c * ‖st.2 - xStar‖ ^ 2) =
      S1 * (‖sw‖ ^ 2 + 2 * inner ℝ sw (v r - w r) + ‖v r - w r‖ ^ 2) +
      a2 * ((∑ i : Fin n, ‖w i‖ ^ 2) + ‖v r‖ ^ 2 - ‖w r‖ ^ 2) +
      2 * (b - (α / (n : ℝ)) * c) * (inner ℝ sw (x - xStar) + inner ℝ (v r - w r) (x - xStar)) +
      c * ‖x - xStar‖ ^ 2 := by
    intro r
    dsimp only [sagStep]
    set y' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => if i = r then grad i x else y i
    set w' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y' i - grad i xStar
    set sw' : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w' i
    have hsw' : sw' = sw + (v r - w r) := by
      have h1 : sw' = w' r + ∑ i ∈ Finset.univ.erase r, w' i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      have h2 : sw = w r + ∑ i ∈ Finset.univ.erase r, w i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      have hwr : w' r = v r := by simp [w', y', v]
      have herase : ∑ i ∈ Finset.univ.erase r, w' i = ∑ i ∈ Finset.univ.erase r, w i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ r := Finset.ne_of_mem_erase hi
        simp [w', y', w, hne]
      rw [h1, h2, hwr, herase]; abel
    have hsum_sq : ∑ i : Fin n, ‖w' i‖ ^ 2 = (∑ i : Fin n, ‖w i‖ ^ 2) + ‖v r‖ ^ 2 - ‖w r‖ ^ 2 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun i => ‖w' i‖ ^ 2) (Finset.mem_univ r)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun i => ‖w i‖ ^ 2) (Finset.mem_univ r)).symm
      have hwr : w' r = v r := by simp [w', y', v]
      have herase : ∑ i ∈ Finset.univ.erase r, ‖w' i‖ ^ 2 =
          ∑ i ∈ Finset.univ.erase r, ‖w i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ r := Finset.ne_of_mem_erase hi
        simp [w', y', w, hne]
      rw [h1, h2, hwr, herase]; ring
    have hsum_y' : ∑ i : Fin n, y' i = sw' := by
      dsimp only [sw', w']
      rw [Finset.sum_sub_distrib, hsum_fstar, sub_zero]
    have hx' : x - (α / (n : ℝ)) • ∑ i : Fin n, y' i - xStar =
        (x - xStar) - (α / (n : ℝ)) • sw' := by
      rw [hsum_y']; abel
    have hnorm_x' : ‖(x - xStar) - (α / (n : ℝ)) • sw'‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * (α / (n : ℝ)) * inner ℝ sw' (x - xStar) +
          (α / (n : ℝ)) ^ 2 * ‖sw'‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (x - xStar) sw']
      ring
    rw [hx', hsum_sq, hnorm_x', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_sw' : ‖sw'‖ ^ 2 = ‖sw‖ ^ 2 + 2 * inner ℝ sw (v r - w r) + ‖v r - w r‖ ^ 2 := by
      rw [hsw', norm_add_sq_real]
    have hinner_sw' : inner ℝ sw' (x - xStar) =
        inner ℝ sw (x - xStar) + inner ℝ (v r - w r) (x - xStar) := by
      rw [hsw', inner_add_left]
    rw [hnorm_sw', hinner_sw']
    dsimp only [S1]
    ring
  simp_rw [hpt]
  have hsum_vw : ∑ r : Fin n, (v r - w r) = sv - sw := by
    rw [Finset.sum_sub_distrib]
  have hsum_diff_sq : ∑ r : Fin n, ‖v r - w r‖ ^ 2 =
      (∑ r : Fin n, ‖v r‖ ^ 2) - 2 * (∑ r : Fin n, inner ℝ (w r) (v r)) +
        (∑ r : Fin n, ‖w r‖ ^ 2) := by
    have h : ∀ r : Fin n, ‖v r - w r‖ ^ 2 =
        ‖v r‖ ^ 2 - 2 * inner ℝ (w r) (v r) + ‖w r‖ ^ 2 := fun r => by
      rw [norm_sub_sq_real, real_inner_comm]
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_inner1 : ∑ r : Fin n, inner ℝ sw (v r - w r) = inner ℝ sw sv - ‖sw‖ ^ 2 := by
    rw [← inner_sum, hsum_vw, inner_sub_right, real_inner_self_eq_norm_sq]
  have hsum_inner2 : ∑ r : Fin n, inner ℝ (v r - w r) (x - xStar) =
      inner ℝ sv (x - xStar) - inner ℝ sw (x - xStar) := by
    rw [← sum_inner, hsum_vw, inner_sub_left]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsum_inner1, hsum_inner2, hsum_diff_sq]
  field_simp [hn_ne]
  ring

private lemma sagLyap_step_decrease {n p : ℕ} (hn2 : 2 ≤ n) {L μ : ℝ}
    (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμ_ub : μ ≤ 2 * L / (n : ℝ))
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    (hstr : sagStronglyConvex (sagG f) μ)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (y : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    let α : ℝ := 1 / (16 * L)
    let δ : ℝ := μ / (16 * L)
    (1 / (n : ℝ)) * ∑ r : Fin n,
        (let st := sagStep grad α y x r; sagLyap f grad L xStar st.1 st.2) -
      (1 - δ) * sagLyap f grad L xStar y x ≤
      -(1 / (32 * (n : ℝ))) * inner ℝ (sagGradG grad x) (x - xStar) := by
  dsimp only
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set α : ℝ := 1 / (16 * L)
  set δ : ℝ := μ / (16 * L)
  set a1 : ℝ := (1 / (32 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  set a2 : ℝ := (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ)))
  set b : ℝ := -(1 / (4 * (n : ℝ))) * (1 - 1 / (n : ℝ))
  set c : ℝ := 4 * L / (n : ℝ)
  set h : ℝ := 1 / 2 - 1 / (n : ℝ)
  set d : ℝ := 1 / (16 * (n : ℝ) * L)
  set u : ℝ := 2 / (n : ℝ)
  set ypar : ℝ := (n : ℝ) * μ / (2 * L)
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one hn_pos]; exact hn2_r
  have hy0 : 0 ≤ ypar := by dsimp only [ypar]; positivity
  have hy1 : ypar ≤ 1 := by
    dsimp only [ypar]
    rw [div_le_one (by positivity)]
    have := (le_div_iff₀ hn_pos).mp hμ_ub
    linarith
  have hh_nn : 0 ≤ h := by
    dsimp only [h]
    have : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  have h1δ_nn : 0 ≤ 1 - δ := by
    dsimp only [δ]
    have : μ ≤ L := le_trans hμ_ub (by rw [div_le_iff₀ hn_pos]; nlinarith)
    have : μ / (16 * L) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hgrad0 : sagGradG grad xStar = 0 := sagGradG_eq_zero_of_min (fun i z => (hSC i).2.1 z) hmin
  have hsum_fstar : ∑ i : Fin n, grad i xStar = 0 := by
    unfold sagGradG at hgrad0
    exact (smul_eq_zero.mp hgrad0).resolve_left (by positivity)
  have hG_grad : ∀ z, HasGradientAt (sagG f) (sagGradG grad z) z :=
    sagG_hasGradientAt (fun i z => (hSC i).2.1 z)
  set w : Fin n → EuclideanSpace ℝ (Fin p) := fun i => y i - grad i xStar
  set v : Fin n → EuclideanSpace ℝ (Fin p) := fun i => grad i x - grad i xStar
  set sw : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w i
  set sv : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, v i
  have hsum_y_eq : ∑ i : Fin n, y i = sw := by
    dsimp only [sw, w]; rw [Finset.sum_sub_distrib, hsum_fstar, sub_zero]
  have hsv_eq : sv = (n : ℝ) • sagGradG grad x := by
    dsimp only [sv, v, sagGradG]
    rw [Finset.sum_sub_distrib, hsum_fstar, sub_zero, smul_smul]
    have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [this, one_smul]
  have hstep_arg : ∀ r : Fin n,
      (sagStep grad α y x r).2 + d • ∑ i : Fin n, (sagStep grad α y x r).1 i = x := by
    intro r
    dsimp only [sagStep, d, α]
    have hda : 1 / (16 * (n : ℝ) * L) = 1 / (16 * L) / (n : ℝ) := by
      field_simp [hn_pos.ne', hL.ne']
    rw [hda]; abel
  have hsc_lb : sagG f x + d * inner ℝ (sagGradG grad x) sw ≤ sagG f (x + d • sw) := by
    have hfo := sagStrongConvex_first_order hstr hG_grad x (x + d • sw)
    have hdiff : x + d • sw - x = d • sw := by abel
    rw [hdiff, inner_smul_right] at hfo
    have hnn : 0 ≤ (μ / 2) * ‖d • sw‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hg_diff_ub : sagG f x - sagG f xStar ≤
      inner ℝ (sagGradG grad x) (x - xStar) - (μ / 2) * ‖x - xStar‖ ^ 2 := by
    have hfo := sagStrongConvex_first_order hstr hG_grad x xStar
    have hneg : xStar - x = -(x - xStar) := by abel
    rw [hneg, inner_neg_right, norm_neg] at hfo
    linarith
  have hbh_sum : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * L * inner ℝ (sagGradG grad x) (x - xStar) := by
    have h1 : (1 / L) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ inner ℝ sv (x - xStar) := by
      rw [Finset.mul_sum, sum_inner]
      refine Finset.sum_le_sum fun i _ => ?_
      exact sagBaillonHaddad hL (hSC i).1 (hSC i).2.1 (hSC i).2.2 xStar x
    rw [hsv_eq, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hL.le
    rw [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hmul
    linarith
  set B3 : ℝ := sagB3u u ypar / L
  set B4 : ℝ := sagB4u u ypar / L
  set B5 : ℝ := sagB5u u ypar
  set B6 : ℝ := sagB6u u / L
  set B7 : ℝ := sagB7u u ypar / L
  set B8 : ℝ := sagB8u u / L
  set B0 : ℝ := 2 * δ * h
  set B1 : ℝ := 2 * (b - (α / (n : ℝ)) * c)
  set B9 : ℝ := c * δ
  have hB3_pos : 0 < B3 := div_pos (sagB3u_pos hu0 hu1 hy0 hy1) hL
  have hB4_pos : 0 < B4 := div_pos (sagB4u_pos hu0 hu1 hy0 hy1) hL
  let wbar : EuclideanSpace ℝ (Fin p) := (1 / (n : ℝ)) • sw
  let vbar : EuclideanSpace ℝ (Fin p) := sagGradG grad x
  have hdev_w : ∑ i : Fin n, ‖w i - wbar‖ ^ 2 =
      (∑ i : Fin n, ‖w i‖ ^ 2) - (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
    have hterm : ∀ i : Fin n, ‖w i - wbar‖ ^ 2 =
        ‖w i‖ ^ 2 - 2 * inner ℝ (w i) wbar + ‖wbar‖ ^ 2 := fun i => norm_sub_sq_real _ _
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : inner ℝ sw wbar = (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
      dsimp only [wbar]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : (n : ℝ) * ‖wbar‖ ^ 2 = (1 / (n : ℝ)) * ‖sw‖ ^ 2 := by
      dsimp only [wbar]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      field_simp [hn_pos.ne']
    rw [h1, h2]; ring
  have hdev_v : ∑ i : Fin n, ‖v i - vbar‖ ^ 2 =
      (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
    have hterm : ∀ i : Fin n, ‖v i - vbar‖ ^ 2 =
        ‖v i‖ ^ 2 - 2 * inner ℝ (v i) vbar + ‖vbar‖ ^ 2 := fun i => norm_sub_sq_real _ _
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ i : Fin n, v i = (n : ℝ) • vbar from hsv_eq, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring
  have hdev_wv : ∑ i : Fin n, inner ℝ (w i - wbar) (v i - vbar) =
      (∑ i : Fin n, inner ℝ (w i) (v i)) - inner ℝ sw vbar := by
    have hterm : ∀ i : Fin n, inner ℝ (w i - wbar) (v i - vbar) =
        inner ℝ (w i) (v i) - inner ℝ (w i) vbar - inner ℝ wbar (v i) + inner ℝ wbar vbar :=
      fun i => by simp only [inner_sub_left, inner_sub_right]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_inner, ← inner_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ i : Fin n, w i = sw from rfl, show ∑ i : Fin n, v i = (n : ℝ) • vbar from hsv_eq,
      inner_smul_right]
    dsimp only [wbar]
    rw [inner_smul_left, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hn_pos.ne',
      one_smul]
    simp only [conj_trivial]
    field_simp [hn_pos.ne']; ring
  have hcs_dev :
      -B3 * ∑ i : Fin n, ‖w i - wbar‖ ^ 2 + B6 * ∑ i : Fin n, inner ℝ (w i - wbar) (v i - vbar) ≤
        (B6 ^ 2 / (4 * B3)) * ∑ i : Fin n, ‖v i - vbar‖ ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖(2 * B3) • (w i - wbar) - B6 • (v i - vbar)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ‖(2 * B3) • (w i - wbar) - B6 • (v i - vbar)‖ ^ 2 =
        4 * B3 ^ 2 * ∑ i : Fin n, ‖w i - wbar‖ ^ 2 -
        4 * B3 * B6 * ∑ i : Fin n, inner ℝ (w i - wbar) (v i - vbar) +
        B6 ^ 2 * ∑ i : Fin n, ‖v i - vbar‖ ^ 2 := by
      have hterm : ∀ i : Fin n, ‖(2 * B3) • (w i - wbar) - B6 • (v i - vbar)‖ ^ 2 =
          4 * B3 ^ 2 * ‖w i - wbar‖ ^ 2 - 4 * B3 * B6 * inner ℝ (w i - wbar) (v i - vbar) +
          B6 ^ 2 * ‖v i - vbar‖ ^ 2 := fun i => by
        rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        simp only [conj_trivial]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h4B3 : 0 < 4 * B3 := by positivity
    have h1 : 4 * B3 * (-B3 * ∑ i : Fin n, ‖w i - wbar‖ ^ 2 +
        B6 * ∑ i : Fin n, inner ℝ (w i - wbar) (v i - vbar)) ≤
        B6 ^ 2 * ∑ i : Fin n, ‖v i - vbar‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h4B3.le)
    rw [← mul_assoc, inv_mul_cancel₀ h4B3.ne', one_mul] at h2
    linarith [show (4 * B3)⁻¹ * (B6 ^ 2 * ∑ i : Fin n, ‖v i - vbar‖ ^ 2) =
      B6 ^ 2 / (4 * B3) * ∑ i : Fin n, ‖v i - vbar‖ ^ 2 by ring]
  set qvec : EuclideanSpace ℝ (Fin p) := B5 • (x - xStar) + (B6 + B7) • vbar
  have hcs_mean :
      -(B4 / (n : ℝ)) * ‖sw‖ ^ 2 + inner ℝ sw qvec ≤ ((n : ℝ) / (4 * B4)) * ‖qvec‖ ^ 2 := by
    have hnn : 0 ≤ ‖(2 * B4) • sw - (n : ℝ) • qvec‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hnn
    simp only [conj_trivial] at hnn
    have h4nB4 : 0 < 4 * (n : ℝ) * B4 := by positivity
    have h1 : (4 * (n : ℝ) * B4) * (-(B4 / (n : ℝ)) * ‖sw‖ ^ 2 + inner ℝ sw qvec) ≤
        (n : ℝ) ^ 2 * ‖qvec‖ ^ 2 := by
      have : (4 * (n : ℝ) * B4) * (B4 / (n : ℝ)) = 4 * B4 ^ 2 := by field_simp [hn_pos.ne']
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h4nB4.le)
    rw [← mul_assoc, inv_mul_cancel₀ h4nB4.ne', one_mul] at h2
    have heq : (4 * (n : ℝ) * B4)⁻¹ * ((n : ℝ) ^ 2 * ‖qvec‖ ^ 2) =
        (n : ℝ) / (4 * B4) * ‖qvec‖ ^ 2 := by
      field_simp [hn_pos.ne', hB4_pos.ne']
    linarith
  have hqvec_sq : ‖qvec‖ ^ 2 =
      B5 ^ 2 * ‖x - xStar‖ ^ 2 + 2 * B5 * (B6 + B7) * inner ℝ vbar (x - xStar) +
        (B6 + B7) ^ 2 * ‖vbar‖ ^ 2 := by
    dsimp only [qvec]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_comm (x - xStar) vbar]
    simp only [conj_trivial]; ring
  have hquad := sagQuad_step_expect hn α a1 a2 b c hsum_fstar y x
  have hlyap_step :
      (1 / (n : ℝ)) * ∑ r : Fin n,
          (let st := sagStep grad α y x r; sagLyap f grad L xStar st.1 st.2) -
        (1 - δ) * sagLyap f grad L xStar y x ≤
      B0 * (sagG f x - sagG f xStar) + B9 * ‖x - xStar‖ ^ 2 +
        B1 * inner ℝ vbar (x - xStar) +
        (-B3 * ∑ i : Fin n, ‖w i - wbar‖ ^ 2 + B6 * ∑ i : Fin n, inner ℝ (w i - wbar) (v i - vbar)) +
        (-(B4 / (n : ℝ)) * ‖sw‖ ^ 2 + inner ℝ sw qvec) +
        B8 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have havg_g : (1 / (n : ℝ)) * ∑ r : Fin n,
        (2 * h * (sagG f ((sagStep grad α y x r).2 + d • ∑ i : Fin n, (sagStep grad α y x r).1 i) -
          sagG f xStar)) = 2 * h * (sagG f x - sagG f xStar) := by
      simp only [hstep_arg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hsplit_lyap : (1 / (n : ℝ)) * ∑ r : Fin n,
        (let st := sagStep grad α y x r; sagLyap f grad L xStar st.1 st.2) =
        2 * h * (sagG f x - sagG f xStar) +
        (1 / (n : ℝ)) * ∑ r : Fin n,
          (let st := sagStep grad α y x r
           let w' : Fin n → EuclideanSpace ℝ (Fin p) := fun i => st.1 i - grad i xStar
           let sw' : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, w' i
           a1 * ‖sw'‖ ^ 2 + a2 * ∑ i : Fin n, ‖w' i‖ ^ 2 +
             2 * b * inner ℝ sw' (st.2 - xStar) + c * ‖st.2 - xStar‖ ^ 2) := by
      unfold sagLyap
      simp only [Finset.sum_add_distrib, mul_add]
      have hsub := havg_g
      dsimp only [h, d, a1, a2, b, c] at hsub ⊢
      linarith
    have hlyap_cur : sagLyap f grad L xStar y x =
        2 * h * (sagG f (x + d • sw) - sagG f xStar) +
        (a1 * ‖sw‖ ^ 2 + a2 * ∑ i : Fin n, ‖w i‖ ^ 2 + 2 * b * inner ℝ sw (x - xStar) +
          c * ‖x - xStar‖ ^ 2) := by
      unfold sagLyap
      dsimp only [h, d, a1, a2, b, c, sw, w]
      rw [hsum_y_eq]
      ring
    rw [hsplit_lyap, hquad, hlyap_cur]
    have hinner_q : inner ℝ sw qvec =
        B5 * inner ℝ sw (x - xStar) + (B6 + B7) * inner ℝ sw vbar := by
      dsimp only [qvec]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hsw_f : ∑ i : Fin n, (y i - grad i xStar) = sw := rfl
    have hsv_f : ∑ i : Fin n, (grad i x - grad i xStar) = (n : ℝ) • vbar := hsv_eq
    have hw_sq_f : ∑ i : Fin n, ‖y i - grad i xStar‖ ^ 2 = ∑ i : Fin n, ‖w i‖ ^ 2 := rfl
    have hv_sq_f : ∑ i : Fin n, ‖grad i x - grad i xStar‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := rfl
    have hwv_f : ∑ i : Fin n, inner ℝ (y i - grad i xStar) (grad i x - grad i xStar) =
        ∑ i : Fin n, inner ℝ (w i) (v i) := rfl
    dsimp only
    rw [hsw_f, hsv_f, hw_sq_f, hv_sq_f, hwv_f, hdev_w, hdev_wv, hinner_q,
      inner_smul_right, inner_smul_left]
    simp only [conj_trivial]
    have hc_sw : (1 - 2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) -
        (1 - δ) * a1 = B3 / (n : ℝ) - B4 / (n : ℝ) := by
      dsimp only [B3, B4, sagB4u, sagB3u, a1, α, b, c, δ, u, ypar]
      field_simp [hn_pos.ne', hL.ne']; ring
    have hc_wsq : (1 - 1 / (n : ℝ)) * a2 +
        (1 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) - (1 - δ) * a2 =
        -B3 := by
      dsimp only [B3, sagB3u, a1, a2, α, b, c, δ, u, ypar]
      field_simp [hn_pos.ne', hL.ne']; ring
    have hc_vsq : (1 / (n : ℝ)) * (a2 + (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c)) =
        B8 := by
      dsimp only [B8, sagB8u, a1, a2, α, b, c, u]
      field_simp [hn_pos.ne', hL.ne']; ring
    have hc_wv : -(2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) = B6 := by
      dsimp only [B6, sagB6u, a1, α, b, c, u]
      field_simp [hn_pos.ne', hL.ne']; ring
    have hc_swv : (2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) * (n : ℝ) -
        2 * h * (1 - δ) * d = B7 := by
      dsimp only [B7, sagB7u, a1, α, b, c, h, δ, d, u, ypar]
      field_simp [hn_pos.ne', hL.ne']
    have hc_swx : 2 * (1 - 1 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) - (1 - δ) * (2 * b) = B5 := by
      dsimp only [B5, sagB5u, α, b, c, δ, u, ypar]
      field_simp [hn_pos.ne', hL.ne']; ring
    have hc_vx : (2 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) * (n : ℝ) = B1 := by
      dsimp only [B1]; field_simp [hn_pos.ne']
    have hc_xsq : c - (1 - δ) * c = B9 := by dsimp only [B9]; ring
    have hc_g : 2 * h - (1 - δ) * (2 * h) = B0 := by dsimp only [B0]; ring
    have hlow : (1 - δ) * (2 * h * (sagG f x - sagG f xStar + d * inner ℝ vbar sw)) ≤
        (1 - δ) * (2 * h * (sagG f (x + d • sw) - sagG f xStar)) := by
      have h1 := mul_le_mul_of_nonneg_left hsc_lb (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * h) h1δ_nn)
      have hl : (1 - δ) * (2 * h * (sagG f x - sagG f xStar + d * inner ℝ vbar sw)) =
          2 * h * (1 - δ) * (sagG f x - sagG f xStar + d * inner ℝ vbar sw) := by ring
      have hr : (1 - δ) * (2 * h * (sagG f (x + d • sw) - sagG f xStar)) =
          2 * h * (1 - δ) * (sagG f (x + d • sw) - sagG f xStar) := by ring
      linarith only [h1, hl, hr]
    have hsym_v : inner ℝ vbar sw = inner ℝ sw vbar := real_inner_comm _ _
    have h_diff_ident :
        (2 * h * (sagG f x - sagG f xStar) +
          ((1 - 2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) * ‖sw‖ ^ 2 +
            ((1 - 1 / (n : ℝ)) * a2 +
              (1 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c)) *
              ∑ i : Fin n, ‖w i‖ ^ 2 +
            (1 / (n : ℝ)) * (a2 + (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c)) *
              ∑ i : Fin n, ‖v i‖ ^ 2 -
            (2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) *
              ∑ i : Fin n, inner ℝ (w i) (v i) +
            (2 / (n : ℝ)) * (a1 - 2 * (α / (n : ℝ)) * b + (α / (n : ℝ)) ^ 2 * c) *
              ((n : ℝ) * inner ℝ sw vbar) +
            2 * (1 - 1 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) * inner ℝ sw (x - xStar) +
            (2 / (n : ℝ)) * (b - (α / (n : ℝ)) * c) * ((n : ℝ) * inner ℝ vbar (x - xStar)) +
            c * ‖x - xStar‖ ^ 2)) -
        (1 - δ) * (2 * h * (sagG f x - sagG f xStar + d * inner ℝ vbar sw) +
          (a1 * ‖sw‖ ^ 2 + a2 * ∑ i : Fin n, ‖w i‖ ^ 2 + 2 * b * inner ℝ sw (x - xStar) +
            c * ‖x - xStar‖ ^ 2)) =
        B0 * (sagG f x - sagG f xStar) + B9 * ‖x - xStar‖ ^ 2 +
          B1 * inner ℝ vbar (x - xStar) +
          (-B3 * (∑ i : Fin n, ‖w i‖ ^ 2 - 1 / (n : ℝ) * ‖sw‖ ^ 2) +
            B6 * (∑ i : Fin n, inner ℝ (w i) (v i) - inner ℝ sw vbar)) +
          (-(B4 / (n : ℝ)) * ‖sw‖ ^ 2 +
            (B5 * inner ℝ sw (x - xStar) + (B6 + B7) * inner ℝ sw vbar)) +
          B8 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      rw [hsym_v]
      linear_combination
        ‖sw‖ ^ 2 * hc_sw +
        (∑ i : Fin n, ‖w i‖ ^ 2) * hc_wsq +
        (∑ i : Fin n, ‖v i‖ ^ 2) * hc_vsq +
        (∑ i : Fin n, inner ℝ (w i) (v i)) * hc_wv +
        (inner ℝ sw vbar) * hc_swv +
        (inner ℝ sw (x - xStar)) * hc_swx +
        (inner ℝ vbar (x - xStar)) * hc_vx +
        ‖x - xStar‖ ^ 2 * hc_xsq +
        (sagG f x - sagG f xStar) * hc_g
    linarith only [h_diff_ident, hlow]
  set C0 : ℝ := -B0 * (μ / 2) + B9 + ((n : ℝ) / (4 * B4)) * B5 ^ 2
  set C1 : ℝ := B0 + B1 + ((n : ℝ) * L * B6 ^ 2 / (4 * B3)) +
    ((n : ℝ) * B5 * (B6 + B7) / (2 * B4)) + (n : ℝ) * L * B8
  set C2 : ℝ := -(n : ℝ) * B6 ^ 2 / (4 * B3) + (n : ℝ) * (B6 + B7) ^ 2 / (4 * B4)
  set C3 : ℝ := 1 / (32 * (n : ℝ))
  have hB8_nn : 0 ≤ B8 := by
    dsimp only [B8, sagB8u]
    have h2 : 0 ≤ 1 - (u / 2) / 2 := by linarith
    have h3 : 0 ≤ 1 - u / 2 := by linarith
    have hS1_eq : (1 / 32 : ℝ) * (u / 2) * (1 - (u / 2) / 2) -
        2 * (1 / 16 : ℝ) * (u / 2) * (-(1 / 4 : ℝ) * (u / 2) * (1 - u / 2)) +
        (1 / 16 : ℝ) ^ 2 * (u / 2) ^ 2 * (4 * (u / 2)) =
        (1 / 32 : ℝ) * (u / 2) * (1 - (u / 2) / 2) +
        (1 / 32 : ℝ) * (u / 2) ^ 2 * (1 - u / 2) +
        (1 / 64 : ℝ) * (u / 2) ^ 3 := by ring
    rw [hS1_eq]
    have hS1_nn : 0 ≤ (1 / 32 : ℝ) * (u / 2) * (1 - (u / 2) / 2) +
        (1 / 32 : ℝ) * (u / 2) ^ 2 * (1 - u / 2) + (1 / 64 : ℝ) * (u / 2) ^ 3 := by positivity
    have ha2_nn : 0 ≤ 2 * ((1 / 32 : ℝ) * (u / 2) * (1 - (u / 2) / 2)) := by positivity
    positivity
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0, δ]; positivity
  have hC_bound :
      (1 / (n : ℝ)) * ∑ r : Fin n,
          (let st := sagStep grad α y x r; sagLyap f grad L xStar st.1 st.2) -
        (1 - δ) * sagLyap f grad L xStar y x ≤
      C0 * ‖x - xStar‖ ^ 2 + C1 * inner ℝ vbar (x - xStar) + C2 * ‖vbar‖ ^ 2 := by
    have h1 := hlyap_step
    have h2 := hcs_dev
    have h3 := hcs_mean
    have h4 := mul_le_mul_of_nonneg_left hg_diff_ub hB0_nn
    have h5 := mul_le_mul_of_nonneg_left hbh_sum
      (add_nonneg (div_nonneg (sq_nonneg B6) (by positivity : 0 ≤ 4 * B3)) hB8_nn)
    rw [hdev_v] at h2
    rw [hqvec_sq] at h3
    have hcomb_eq :
        B0 * (inner ℝ vbar (x - xStar) - μ / 2 * ‖x - xStar‖ ^ 2) +
        B9 * ‖x - xStar‖ ^ 2 + B1 * inner ℝ vbar (x - xStar) +
        (B6 ^ 2 / (4 * B3)) * (∑ i : Fin n, ‖v i‖ ^ 2 - (n : ℝ) * ‖vbar‖ ^ 2) +
        ((n : ℝ) / (4 * B4)) * (B5 ^ 2 * ‖x - xStar‖ ^ 2 +
          2 * B5 * (B6 + B7) * inner ℝ vbar (x - xStar) + (B6 + B7) ^ 2 * ‖vbar‖ ^ 2) +
        B8 * ∑ i : Fin n, ‖v i‖ ^ 2 +
        ((B6 ^ 2 / (4 * B3) + B8) * ((n : ℝ) * L * inner ℝ vbar (x - xStar)) -
          (B6 ^ 2 / (4 * B3) + B8) * ∑ i : Fin n, ‖v i‖ ^ 2) =
        C0 * ‖x - xStar‖ ^ 2 + C1 * inner ℝ vbar (x - xStar) + C2 * ‖vbar‖ ^ 2 := by
      dsimp only [C0, C1, C2]; ring
    linarith only [h1, h2, h3, h4, h5, hcomb_eq]
  have hC2_le : C2 ≤ 0 := by
    have hP7 := sagP7u_nonneg hu0 hu1 hy0 hy1
    have hden : 0 < 4 * B3 * B4 := by positivity
    have hnum : -(4 * B3 * B4 * C2) =
        ((n : ℝ) / L ^ 3) * (sagB6u u ^ 2 * sagB4u u ypar - (sagB6u u + sagB7u u ypar) ^ 2 * sagB3u u ypar) := by
      dsimp only [C2, B3, B4, B6, B7]
      have hB3u : sagB3u u ypar ≠ 0 := (sagB3u_pos hu0 hu1 hy0 hy1).ne'
      have hB4u : sagB4u u ypar ≠ 0 := (sagB4u_pos hu0 hu1 hy0 hy1).ne'
      field_simp [hL.ne', hB3u, hB4u]; ring
    have hnn : 0 ≤ -(4 * B3 * B4 * C2) := by rw [hnum]; exact mul_nonneg (by positivity) hP7
    by_contra hlt; push_neg at hlt
    linarith only [hnn, mul_pos hden hlt]
  have hC13_le : C1 + C3 ≤ 0 := by
    have hP8 := sagP8u_nonneg hu0 hu1 hy0 hy1
    have hden : 0 < 4 * (1 / (n : ℝ)) * B3 * B4 := by positivity
    have hnum : -(4 * (1 / (n : ℝ)) * B3 * B4 * (C1 + C3)) =
        (1 / L ^ 2) * (-(4 * (u / 2) * sagB3u u ypar * sagB4u u ypar *
          (2 * (u * ypar / 16) * (1 / 2 - u / 2) +
            2 * (-(1 / 4) * (u / 2) * (1 - u / 2) - 1 / 16 * (u / 2) * (4 * (u / 2))) +
            1 / 32 * (u / 2) + sagB8u u / (u / 2)) +
          sagB6u u ^ 2 * sagB4u u ypar +
          2 * sagB5u u ypar * (sagB6u u + sagB7u u ypar) * sagB3u u ypar)) := by
      have hB3u : sagB3u u ypar ≠ 0 := (sagB3u_pos hu0 hu1 hy0 hy1).ne'
      have hB4u : sagB4u u ypar ≠ 0 := (sagB4u_pos hu0 hu1 hy0 hy1).ne'
      dsimp only [C1, C3, B0, B1, B3, B4, B5, B6, B7, B8, α, b, c, h, δ]
      set b3 := sagB3u u ypar
      set b4 := sagB4u u ypar
      set b5 := sagB5u u ypar
      set b6 := sagB6u u
      set b7 := sagB7u u ypar
      set b8 := sagB8u u
      dsimp only [u, ypar]
      field_simp [hn_pos.ne', hL.ne', hB3u, hB4u]; ring
    have hnn : 0 ≤ -(4 * (1 / (n : ℝ)) * B3 * B4 * (C1 + C3)) := by
      rw [hnum]; exact mul_nonneg (by positivity) hP8
    by_contra hlt; push_neg at hlt
    linarith only [hnn, mul_pos hden hlt]
  have hC9_le : C0 + μ * (C1 + C3) + μ ^ 2 * C2 ≤ 0 := by
    have hP9 := sagP9u_nonneg hu0 hu1 hy0 hy1
    have hden : 0 < 4 * (1 / (n : ℝ)) * B3 * B4 := by positivity
    have hnum : -(4 * (1 / (n : ℝ)) * B3 * B4 * (C0 + μ * (C1 + C3) + μ ^ 2 * C2)) =
        (1 / L) * (u * ypar *
          -(4 * (u / 2) * sagB3u u ypar * sagB4u u ypar *
              (2 * (u * ypar / 16) * (1 / 2 - u / 2) +
                2 * (-(1 / 4) * (u / 2) * (1 - u / 2) - 1 / 16 * (u / 2) * (4 * (u / 2))) +
                1 / 32 * (u / 2) + sagB8u u / (u / 2)) +
            sagB6u u ^ 2 * sagB4u u ypar +
            2 * sagB5u u ypar * (sagB6u u + sagB7u u ypar) * sagB3u u ypar) -
        (4 * (u / 2) * sagB3u u ypar * sagB4u u ypar *
            (-(1 / 2) * (2 * (u * ypar / 16) * (1 / 2 - u / 2)) * (u * ypar) +
              4 * (u / 2) * (u * ypar / 16)) +
          sagB5u u ypar ^ 2 * sagB3u u ypar) +
        (u * ypar) ^ 2 *
          (sagB6u u ^ 2 * sagB4u u ypar - (sagB6u u + sagB7u u ypar) ^ 2 * sagB3u u ypar)) := by
      have hB3u : sagB3u u ypar ≠ 0 := (sagB3u_pos hu0 hu1 hy0 hy1).ne'
      have hB4u : sagB4u u ypar ≠ 0 := (sagB4u_pos hu0 hu1 hy0 hy1).ne'
      dsimp only [C0, C1, C2, C3, B0, B1, B3, B4, B5, B6, B7, B8, B9, α, b, c, h, δ]
      set b3 := sagB3u u ypar
      set b4 := sagB4u u ypar
      set b5 := sagB5u u ypar
      set b6 := sagB6u u
      set b7 := sagB7u u ypar
      set b8 := sagB8u u
      dsimp only [u, ypar]
      field_simp [hn_pos.ne', hL.ne', hB3u, hB4u]; ring
    have hnn : 0 ≤ -(4 * (1 / (n : ℝ)) * B3 * B4 * (C0 + μ * (C1 + C3) + μ ^ 2 * C2)) := by
      rw [hnum]; exact mul_nonneg (by positivity) hP9
    by_contra hlt; push_neg at hlt
    linarith only [hnn, mul_pos hden hlt]
  have hsc_inner : μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ vbar (x - xStar) := by
    have h1 := sagStrongConvex_first_order hstr hG_grad xStar x
    have h2 := sagStrongConvex_first_order hstr hG_grad x xStar
    rw [hgrad0, inner_zero_left, add_zero] at h1
    have hneg : xStar - x = -(x - xStar) := by abel
    rw [hneg, inner_neg_right, norm_neg] at h2
    linarith
  have hsc_norm : μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖vbar‖ ^ 2 := by
    have hcs : inner ℝ vbar (x - xStar) ≤ ‖vbar‖ * ‖x - xStar‖ := real_inner_le_norm _ _
    have h1 : μ * ‖x - xStar‖ ^ 2 ≤ ‖vbar‖ * ‖x - xStar‖ := le_trans hsc_inner hcs
    by_cases hx0 : ‖x - xStar‖ = 0
    · rw [hx0]; simp [sq_nonneg]
    · have hxpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have h2 : μ * ‖x - xStar‖ ≤ ‖vbar‖ := by
        have h1' : (μ * ‖x - xStar‖) * ‖x - xStar‖ ≤ ‖vbar‖ * ‖x - xStar‖ := by
          linarith only [h1, show (μ * ‖x - xStar‖) * ‖x - xStar‖ = μ * ‖x - xStar‖ ^ 2 by ring]
        exact le_of_mul_le_mul_right h1' hxpos
      have hsq := pow_le_pow_left₀ (mul_nonneg hμ0 (norm_nonneg _)) h2 2
      linarith only [hsq, show (μ * ‖x - xStar‖) ^ 2 = μ ^ 2 * ‖x - xStar‖ ^ 2 by ring]
  have hfinal : C0 * ‖x - xStar‖ ^ 2 + (C1 + C3) * inner ℝ vbar (x - xStar) + C2 * ‖vbar‖ ^ 2 ≤ 0 := by
    have h1 : (C1 + C3) * inner ℝ vbar (x - xStar) ≤ (C1 + C3) * (μ * ‖x - xStar‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hsc_inner hC13_le
    have h2 : C2 * ‖vbar‖ ^ 2 ≤ C2 * (μ ^ 2 * ‖x - xStar‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hsc_norm hC2_le
    have h3 : (C0 + μ * (C1 + C3) + μ ^ 2 * C2) * ‖x - xStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC9_le (sq_nonneg _)
    have hid : C0 * ‖x - xStar‖ ^ 2 + (C1 + C3) * (μ * ‖x - xStar‖ ^ 2) +
        C2 * (μ ^ 2 * ‖x - xStar‖ ^ 2) = (C0 + μ * (C1 + C3) + μ ^ 2 * C2) * ‖x - xStar‖ ^ 2 := by ring
    linarith only [h1, h2, h3, hid]
  have hid_c3 : (C1 + C3) * inner ℝ vbar (x - xStar) =
      C1 * inner ℝ vbar (x - xStar) + (1 / (32 * (n : ℝ))) * inner ℝ vbar (x - xStar) := by
    dsimp only [C3]; ring
  have hid_neg : -(1 / (32 * (n : ℝ))) * inner ℝ vbar (x - xStar) =
      -((1 / (32 * (n : ℝ))) * inner ℝ vbar (x - xStar)) := by ring
  change _ ≤ -(1 / (32 * (n : ℝ))) * inner ℝ vbar (x - xStar)
  linarith only [hC_bound, hfinal, hid_c3, hid_neg]

-- Initial Lyapunov bounds for n ≥ 2
private lemma sagLyap_init_zero {n p : ℕ} (hn2 : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (x0 : EuclideanSpace ℝ (Fin p)) :
    sagLyap f grad L xStar (fun _ => 0) x0 ≤
      sagG f x0 - sagG f xStar + (4 * L / (n : ℝ)) * ‖x0 - xStar‖ ^ 2 +
        sagSigmaSq grad xStar / (16 * L) := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgrad0 : sagGradG grad xStar = 0 := sagGradG_eq_zero_of_min (fun i z => (hSC i).2.1 z) hmin
  have hsum_fstar : ∑ i : Fin n, grad i xStar = 0 := by
    unfold sagGradG at hgrad0
    exact (smul_eq_zero.mp hgrad0).resolve_left (by positivity)
  unfold sagLyap sagSigmaSq
  simp only [Finset.sum_const_zero, smul_zero, add_zero, zero_sub, norm_neg,
    Finset.sum_neg_distrib, hsum_fstar, neg_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, inner_zero_left]
  have hg_nn : 0 ≤ sagG f x0 - sagG f xStar := sub_nonneg.mpr (hmin x0)
  have h1 : 2 * (1 / 2 - 1 / (n : ℝ)) ≤ 1 := by linarith [div_pos one_pos hn_pos]
  have h2 : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by linarith [div_pos one_pos (by positivity : 0 < 2 * (n : ℝ))]
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖grad i xStar‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ))) * ∑ i : Fin n, ‖grad i xStar‖ ^ 2 ≤
      (1 / (n : ℝ)) * (∑ i : Fin n, ‖grad i xStar‖ ^ 2) / (16 * L) := by
    have heq : (1 / (n : ℝ)) * (∑ i : Fin n, ‖grad i xStar‖ ^ 2) / (16 * L) =
        (1 / (16 * (n : ℝ) * L)) * 1 * ∑ i : Fin n, ‖grad i xStar‖ ^ 2 := by
      field_simp [hn_pos.ne', hL.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hsum_nn
  nlinarith

private lemma sagLyap_init_cent {n p : ℕ} (hn2 : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (x0 : EuclideanSpace ℝ (Fin p)) :
    sagLyap f grad L xStar (fun i => grad i x0 - sagGradG grad x0) x0 ≤
      (3 / 2 : ℝ) * (sagG f x0 - sagG f xStar) + (4 * L / (n : ℝ)) * ‖x0 - xStar‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgrad0 : sagGradG grad xStar = 0 := sagGradG_eq_zero_of_min (fun i z => (hSC i).2.1 z) hmin
  have hsum_fstar : ∑ i : Fin n, grad i xStar = 0 := by
    unfold sagGradG at hgrad0
    exact (smul_eq_zero.mp hgrad0).resolve_left (by positivity)
  have hsum_cent : ∑ i : Fin n, (grad i x0 - sagGradG grad x0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    unfold sagGradG
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [this, one_smul, sub_self]
  have hsum_w : ∑ i : Fin n, (grad i x0 - sagGradG grad x0 - grad i xStar) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_cent, hsum_fstar, sub_zero]
  have hvar : ∑ i : Fin n, ‖grad i x0 - sagGradG grad x0 - grad i xStar‖ ^ 2 ≤
      2 * (n : ℝ) * L * (sagG f x0 - sagG f xStar) := by
    have h1 : ∑ i : Fin n, ‖grad i x0 - sagGradG grad x0 - grad i xStar‖ ^ 2 ≤
        ∑ i : Fin n, ‖grad i x0 - grad i xStar‖ ^ 2 := by
      have hexp : ∑ i : Fin n, ‖(grad i x0 - grad i xStar) - sagGradG grad x0‖ ^ 2 =
          (∑ i : Fin n, ‖grad i x0 - grad i xStar‖ ^ 2) - (n : ℝ) * ‖sagGradG grad x0‖ ^ 2 := by
        have hterm : ∀ i : Fin n, ‖(grad i x0 - grad i xStar) - sagGradG grad x0‖ ^ 2 =
            ‖grad i x0 - grad i xStar‖ ^ 2 - 2 * inner ℝ (grad i x0 - grad i xStar) (sagGradG grad x0) +
              ‖sagGradG grad x0‖ ^ 2 := fun i => norm_sub_sq_real _ _
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsv : ∑ i : Fin n, grad i x0 - ∑ i : Fin n, grad i xStar =
            (n : ℝ) • sagGradG grad x0 := by
          rw [hsum_fstar, sub_zero]
          unfold sagGradG
          rw [smul_smul, show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], one_smul]
        rw [hsv, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]; ring
      have heq_sub : ∀ i : Fin n, grad i x0 - sagGradG grad x0 - grad i xStar =
          (grad i x0 - grad i xStar) - sagGradG grad x0 := fun _ => by abel
      simp only [heq_sub, hexp]
      nlinarith [mul_nonneg hn_pos.le (sq_nonneg ‖sagGradG grad x0‖)]
    have h2 : ∑ i : Fin n, ‖grad i x0 - grad i xStar‖ ^ 2 ≤
        2 * (n : ℝ) * L * (sagG f x0 - sagG f xStar) := by
      have hbreg : (1 / (2 * L)) * ∑ i : Fin n, ‖grad i x0 - grad i xStar‖ ^ 2 ≤
          ∑ i : Fin n, (f i x0 - f i xStar - inner ℝ (grad i xStar) (x0 - xStar)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ =>
          sagSmooth_bregman_lower hL (hSC i).1 (hSC i).2.1 (hSC i).2.2 xStar x0
      have hrhs : ∑ i : Fin n, (f i x0 - f i xStar - inner ℝ (grad i xStar) (x0 - xStar)) =
          (n : ℝ) * (sagG f x0 - sagG f xStar) := by
        simp only [Finset.sum_sub_distrib, ← sum_inner, hsum_fstar, inner_zero_left, sub_zero]
        unfold sagG
        field_simp [hn_pos.ne']
      rw [hrhs] at hbreg
      have hmul := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 2 * L)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul
      linarith
    exact le_trans h1 h2
  unfold sagLyap
  dsimp only
  rw [hsum_cent, hsum_w, smul_zero, add_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, inner_zero_left, mul_zero, add_zero, add_zero]
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h1 : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h2 : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by linarith [div_pos one_pos (by positivity : 0 < 2 * (n : ℝ))]
  have ha2_le : (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ))) *
      ∑ i : Fin n, ‖grad i x0 - sagGradG grad x0 - grad i xStar‖ ^ 2 ≤
      (1 / 8 : ℝ) * (sagG f x0 - sagG f xStar) := by
    have h3 := mul_le_mul_of_nonneg_left hvar
      (mul_nonneg (by positivity : 0 ≤ 1 / (16 * (n : ℝ) * L)) h1)
    have h4 : (1 / (16 * (n : ℝ) * L)) * (1 - 1 / (2 * (n : ℝ))) *
        (2 * (n : ℝ) * L * (sagG f x0 - sagG f xStar)) =
        (1 / 8 : ℝ) * (1 - 1 / (2 * (n : ℝ))) * (sagG f x0 - sagG f xStar) := by
      field_simp [hn_pos.ne', hL.ne']; ring
    have hg_nn : 0 ≤ sagG f x0 - sagG f xStar := sub_nonneg.mpr (hmin x0)
    nlinarith
  have hhh : 2 * (1 / 2 - 1 / (n : ℝ)) ≤ 1 := by linarith [div_pos one_pos hn_pos]
  have hg_nn : 0 ≤ sagG f x0 - sagG f xStar := sub_nonneg.mpr (hmin x0)
  nlinarith

-- ============================================================================
-- Case n = 1 (deterministic gradient descent with α = 1/(16L))
-- ============================================================================

private lemma sagThm1_n1 {p : ℕ} {L : ℝ} (hL : 0 < L)
    {f : Fin 1 → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin 1 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (y0 : Fin 1 → EuclideanSpace ℝ (Fin p)) (x0 : EuclideanSpace ℝ (Fin p))
    {k : ℕ} (hk : 1 ≤ k) :
    let α : ℝ := 1 / (16 * L)
    (sagExpect (fun ω : Fin k → Fin 1 => sagG f (sagAvgX grad α y0 x0 k ω)) -
        sagG f xStar ≤ (32 * (1 : ℝ) / (k : ℝ)) *
          (sagG f x0 - sagG f xStar + (4 * L / (1 : ℝ)) * ‖x0 - xStar‖ ^ 2)) ∧
    (∀ μ : ℝ, 0 < μ → sagStronglyConvex (sagG f) μ →
      sagExpect (fun ω : Fin k → Fin 1 => sagG f (sagState grad α y0 x0 k ω).2) -
        sagG f xStar ≤ (1 - min (μ / (16 * L)) (1 / (8 * (1 : ℝ)))) ^ k *
          (sagG f x0 - sagG f xStar + (4 * L / (1 : ℝ)) * ‖x0 - xStar‖ ^ 2)) := by
  dsimp only
  set α : ℝ := 1 / (16 * L)
  have hG_conv : ConvexOn ℝ Set.univ (sagG f) := sagG_convex zero_lt_one (fun i => (hSC i).1)
  have hG_grad : ∀ z, HasGradientAt (sagG f) (sagGradG grad z) z :=
    sagG_hasGradientAt (fun i z => (hSC i).2.1 z)
  have hG_lip : ∀ u v, ‖sagGradG grad u - sagGradG grad v‖ ≤ L * ‖u - v‖ :=
    sagGradG_lipschitz zero_lt_one (fun i u v => (hSC i).2.2 u v)
  have hgrad0 : sagGradG grad xStar = 0 := sagGradG_eq_zero_of_min (fun i z => (hSC i).2.1 z) hmin
  let gd : ℕ → EuclideanSpace ℝ (Fin p) :=
    Nat.rec x0 (fun _ prev => prev - α • sagGradG grad prev)
  have hstate_gd : ∀ (t : ℕ) (ω : Fin t → Fin 1), (sagState grad α y0 x0 t ω).2 = gd t := by
    intro t
    induction t with
    | zero => intro ω; rfl
    | succ t ih =>
      intro ω
      simp only [sagState, sagStep, Fin.sum_univ_one]
      have hidx : ω (Fin.last t) = 0 := Subsingleton.elim _ _
      rw [hidx, if_pos rfl, ih]
      have hg_eq : sagGradG grad (gd t) = grad 0 (gd t) := by
        unfold sagGradG; simp [Fin.sum_univ_one]
      simp [gd, hg_eq]
  have hgd_dist : ∀ t : ℕ,
      ‖gd (t + 1) - xStar‖ ^ 2 ≤
        ‖gd t - xStar‖ ^ 2 - (1 / (16 * L)) * (sagG f (gd t) - sagG f xStar) := by
    intro t
    have hstep : gd (t + 1) - xStar = (gd t - xStar) - α • sagGradG grad (gd t) := by
      simp [gd]; abel
    rw [hstep, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfo : sagG f (gd t) - sagG f xStar ≤ inner ℝ (sagGradG grad (gd t)) (gd t - xStar) := by
      have h := sagConvex_first_order hG_conv hG_grad (gd t) xStar
      have hneg : xStar - gd t = -(gd t - xStar) := by abel
      rw [hneg, inner_neg_right] at h; linarith
    have hbreg : ‖sagGradG grad (gd t)‖ ^ 2 ≤ 2 * L * (sagG f (gd t) - sagG f xStar) := by
      have h := sagSmooth_bregman_lower hL hG_conv hG_grad hG_lip xStar (gd t)
      rw [hgrad0, sub_zero, inner_zero_left, sub_zero] at h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * L)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul
      exact hmul
    rw [real_inner_comm (sagGradG grad (gd t)) (gd t - xStar), mul_pow]
    have hcoeff : α ^ 2 * (2 * L) = 1 / (128 * L) := by
      dsimp only [α]; field_simp [hL.ne']; ring
    have hg_nn : 0 ≤ sagG f (gd t) - sagG f xStar := sub_nonneg.mpr (hmin (gd t))
    dsimp only [α] at hcoeff ⊢
    have h1 := mul_le_mul_of_nonneg_left hfo (by positivity : 0 ≤ 1 / (16 * L))
    have h2 : (1 / (16 * L)) ^ 2 * ‖sagGradG grad (gd t)‖ ^ 2 ≤
        (1 / (128 * L)) * (sagG f (gd t) - sagG f xStar) := by
      have hm := mul_le_mul_of_nonneg_left hbreg (sq_nonneg (1 / (16 * L)))
      have heq : (1 / (16 * L)) ^ 2 * (2 * L * (sagG f (gd t) - sagG f xStar)) =
          (1 / (128 * L)) * (sagG f (gd t) - sagG f xStar) := by
        rw [← mul_assoc, hcoeff]
      linarith only [hm, heq]
    have h3 : (1 / (128 * L)) * (sagG f (gd t) - sagG f xStar) ≤
        (1 / (16 * L)) * (sagG f (gd t) - sagG f xStar) := by
      have h128 : 1 / (128 * L) ≤ 1 / (16 * L) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_right h128 hg_nn
    linarith only [h1, h2, h3]
  have hgd_desc : ∀ t : ℕ,
      sagG f (gd (t + 1)) - sagG f xStar ≤
        sagG f (gd t) - sagG f xStar - (1 / (32 * L)) * ‖sagGradG grad (gd t)‖ ^ 2 := by
    intro t
    have hdesc := sagSmooth_descent hL.le hG_grad hG_lip (gd t) (gd (t + 1))
    have hdiff : gd (t + 1) - gd t = (-α) • sagGradG grad (gd t) := by
      simp [gd, neg_smul]
    rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by positivity : 0 < α), mul_pow] at hdesc
    have hcoeff : -α + L / 2 * α ^ 2 = -(31 / (512 * L)) := by
      dsimp only [α]; field_simp [hL.ne']; ring
    have hle : -(31 / (512 * L)) * ‖sagGradG grad (gd t)‖ ^ 2 ≤
        -(1 / (32 * L)) * ‖sagGradG grad (gd t)‖ ^ 2 := by
      have : (1 / (32 * L)) ≤ 31 / (512 * L) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith [sq_nonneg ‖sagGradG grad (gd t)‖]
    have hcomb : -α * ‖sagGradG grad (gd t)‖ ^ 2 + L / 2 * (α ^ 2 * ‖sagGradG grad (gd t)‖ ^ 2) =
        -(31 / (512 * L)) * ‖sagGradG grad (gd t)‖ ^ 2 := by
      rw [← hcoeff]; ring
    linarith [hdesc, hcomb, hle]
  constructor
  · have havg_eq : ∀ ω : Fin k → Fin 1,
        sagAvgX grad α y0 x0 k ω = (1 / (k : ℝ)) • ∑ t : Fin k, gd t.1 := by
      intro ω; unfold sagAvgX; congr 1; refine Finset.sum_congr rfl fun t _ => hstate_gd _ _
    simp only [havg_eq, sagExpect_const zero_lt_one]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
    have hjensen : sagG f ((1 / (k : ℝ)) • ∑ t : Fin k, gd t.1) ≤
        (1 / (k : ℝ)) * ∑ t : Fin k, sagG f (gd t.1) := by
      have hcomb : (1 / (k : ℝ)) • ∑ t : Fin k, gd t.1 =
          ∑ t : Fin k, (1 / (k : ℝ)) • gd t.1 := by rw [Finset.smul_sum]
      rw [hcomb]
      have hsum1 : ∑ _t : Fin k, (1 / (k : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']
      have h := hG_conv.map_sum_le (t := Finset.univ) (w := fun _ : Fin k => (1 / (k : ℝ)))
        (p := fun t : Fin k => gd t.1) (fun _ _ => by positivity) hsum1 (fun _ _ => Set.mem_univ _)
      simpa [smul_eq_mul, ← Finset.mul_sum] using h
    have htel_all : ∀ m : ℕ, (1 / (16 * L)) * ∑ t ∈ Finset.range m, (sagG f (gd t) - sagG f xStar) ≤
        ‖gd 0 - xStar‖ ^ 2 - ‖gd m - xStar‖ ^ 2 := by
      intro m
      rw [Finset.mul_sum]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have := hgd_dist m
        linarith
    have htel : (1 / (16 * L)) * ∑ t ∈ Finset.range k, (sagG f (gd t) - sagG f xStar) ≤
        ‖x0 - xStar‖ ^ 2 := by
      have h1 := htel_all k
      have : 0 ≤ ‖gd k - xStar‖ ^ 2 := sq_nonneg _
      have hgd0 : gd 0 = x0 := rfl
      rw [hgd0] at h1; linarith
    have hsum_fin : ∑ t : Fin k, (sagG f (gd t.1) - sagG f xStar) =
        ∑ t ∈ Finset.range k, (sagG f (gd t) - sagG f xStar) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => sagG f (gd t) - sagG f xStar)]
    have havg_sub : (1 / (k : ℝ)) * ∑ t : Fin k, sagG f (gd t.1) - sagG f xStar =
        (1 / (k : ℝ)) * ∑ t : Fin k, (sagG f (gd t.1) - sagG f xStar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [hk_pos.ne']
    have hsum_le : ∑ t ∈ Finset.range k, (sagG f (gd t) - sagG f xStar) ≤
        16 * L * ‖x0 - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ 16 * L)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : 16 * L ≠ 0), one_mul] at hmul
      exact hmul
    have hg0_nn : 0 ≤ sagG f x0 - sagG f xStar := sub_nonneg.mpr (hmin x0)
    have hbound1 : (1 / (k : ℝ)) * (16 * L * ‖x0 - xStar‖ ^ 2) ≤
        (32 * (1 : ℝ) / (k : ℝ)) * (sagG f x0 - sagG f xStar + (4 * L / (1 : ℝ)) * ‖x0 - xStar‖ ^ 2) := by
      have h1 : 16 * L * ‖x0 - xStar‖ ^ 2 ≤
          32 * (sagG f x0 - sagG f xStar + 4 * L * ‖x0 - xStar‖ ^ 2) := by
        nlinarith [mul_nonneg hL.le (sq_nonneg ‖x0 - xStar‖)]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (k : ℝ))
      linarith [show 1 / (k : ℝ) * (32 * (sagG f x0 - sagG f xStar + 4 * L * ‖x0 - xStar‖ ^ 2)) =
        32 * (1 : ℝ) / (k : ℝ) * (sagG f x0 - sagG f xStar + 4 * L / (1 : ℝ) * ‖x0 - xStar‖ ^ 2) by ring]
    have hle2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (k : ℝ))
    rw [← hsum_fin] at hle2
    linarith [hjensen, havg_sub, hle2, hbound1]
  · intro μ hμ hstr
    simp only [hstate_gd, sagExpect_const zero_lt_one]
    have hpl : ∀ x, 2 * μ * (sagG f x - sagG f xStar) ≤ ‖sagGradG grad x‖ ^ 2 := by
      intro x
      have hfo := sagStrongConvex_first_order hstr hG_grad x xStar
      have hsq : 0 ≤ ‖μ • (xStar - x) + sagGradG grad x‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, inner_smul_left,
        real_inner_comm (sagGradG grad x) (xStar - x), mul_pow] at hsq
      simp only [conj_trivial] at hsq
      have hmul := mul_le_mul_of_nonneg_left hfo (by positivity : 0 ≤ 2 * μ)
      have hid : 2 * μ * (sagG f x + inner ℝ (sagGradG grad x) (xStar - x) +
          μ / 2 * ‖xStar - x‖ ^ 2) =
          2 * μ * sagG f x + 2 * (μ * inner ℝ (sagGradG grad x) (xStar - x)) +
          μ ^ 2 * ‖xStar - x‖ ^ 2 := by ring
      linarith only [hmul, hsq, hid,
        show 2 * μ * (sagG f x - sagG f xStar) = 2 * μ * sagG f x - 2 * μ * sagG f xStar by ring]
    set r : ℝ := 1 - min (μ / (16 * L)) (1 / (8 * (1 : ℝ)))
    have hr_nn : 0 ≤ r := by
      dsimp only [r]
      have : min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) ≤ 1 / (8 * (1 : ℝ)) := min_le_right _ _
      linarith
    have hstep_lin : ∀ t : ℕ, sagG f (gd (t + 1)) - sagG f xStar ≤ r * (sagG f (gd t) - sagG f xStar) := by
      intro t
      have hd := hgd_desc t
      have hp := hpl (gd t)
      have h1 : (μ / (16 * L)) * (sagG f (gd t) - sagG f xStar) ≤
          (1 / (32 * L)) * ‖sagGradG grad (gd t)‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (32 * L))
        linarith [show 1 / (32 * L) * (2 * μ * (sagG f (gd t) - sagG f xStar)) =
          μ / (16 * L) * (sagG f (gd t) - sagG f xStar) by ring]
      have hmin_le : min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) ≤ μ / (16 * L) := min_le_left _ _
      have hg_nn : 0 ≤ sagG f (gd t) - sagG f xStar := sub_nonneg.mpr (hmin (gd t))
      dsimp only [r]
      nlinarith
    have hind : ∀ t : ℕ, sagG f (gd t) - sagG f xStar ≤ r ^ t * (sagG f x0 - sagG f xStar) := by
      intro t
      induction t with
      | zero => simp [gd]
      | succ t ih =>
        calc sagG f (gd (t + 1)) - sagG f xStar
            ≤ r * (sagG f (gd t) - sagG f xStar) := hstep_lin t
          _ ≤ r * (r ^ t * (sagG f x0 - sagG f xStar)) := mul_le_mul_of_nonneg_left ih hr_nn
          _ = r ^ (t + 1) * (sagG f x0 - sagG f xStar) := by rw [pow_succ]; ring
    have hC0_ge : sagG f x0 - sagG f xStar ≤
        sagG f x0 - sagG f xStar + (4 * L / (1 : ℝ)) * ‖x0 - xStar‖ ^ 2 := by
      nlinarith [mul_nonneg hL.le (sq_nonneg ‖x0 - xStar‖)]
    exact le_trans (hind k) (mul_le_mul_of_nonneg_left hC0_ge (pow_nonneg hr_nn k))

-- ============================================================================
-- Proof of claim_1 (Theorem 1)
-- ============================================================================

private lemma sagThm1_from_lyap {n p : ℕ} (hn2 : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSC : sagSmoothConvex f grad L)
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : ∀ x, sagG f xStar ≤ sagG f x)
    (y0 : Fin n → EuclideanSpace ℝ (Fin p)) (x0 : EuclideanSpace ℝ (Fin p))
    {k : ℕ} (hk : 1 ≤ k) {C0 : ℝ}
    (hinit : sagLyap f grad L xStar y0 x0 ≤ C0) :
    let α : ℝ := 1 / (16 * L)
    (sagExpect (fun ω : Fin k → Fin n => sagG f (sagAvgX grad α y0 x0 k ω)) -
        sagG f xStar ≤ (32 * (n : ℝ) / (k : ℝ)) * C0) ∧
    (∀ μ : ℝ, 0 < μ → sagStronglyConvex (sagG f) μ →
      sagExpect (fun ω : Fin k → Fin n => sagG f (sagState grad α y0 x0 k ω).2) -
        sagG f xStar ≤ (1 - min (μ / (16 * L)) (1 / (8 * (n : ℝ)))) ^ k * C0) := by
  dsimp only
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  set α : ℝ := 1 / (16 * L)
  have hG_conv : ConvexOn ℝ Set.univ (sagG f) := sagG_convex hn (fun i => (hSC i).1)
  have hG_grad : ∀ z, HasGradientAt (sagG f) (sagGradG grad z) z :=
    sagG_hasGradientAt (fun i z => (hSC i).2.1 z)
  have hstr0 : sagStronglyConvex (sagG f) 0 := by
    unfold sagStronglyConvex; simpa using hG_conv
  have hEL_nn : ∀ t : ℕ, 0 ≤ sagExpect (fun ω : Fin t → Fin n =>
      let st := sagState grad α y0 x0 t ω; sagLyap f grad L xStar st.1 st.2) := fun t => by
    have h0 : sagExpect (n := n) (k := t) (fun _ => (0 : ℝ)) = 0 := sagExpect_const hn 0
    rw [← h0]
    refine sagExpect_mono fun ω => ?_
    have hdom := sagLyap_dominates hn2 hL hSC hmin (sagState grad α y0 x0 t ω).1
      (sagState grad α y0 x0 t ω).2
    have hnn := sub_nonneg.mpr (hmin (sagState grad α y0 x0 t ω).2)
    linarith
  constructor
  · have hstep0 : ∀ t : ℕ,
        (1 / (32 * (n : ℝ))) *
          sagExpect (fun ω : Fin t → Fin n =>
            sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar) ≤
        sagExpect (fun ω : Fin t → Fin n =>
          let st := sagState grad α y0 x0 t ω; sagLyap f grad L xStar st.1 st.2) -
        sagExpect (fun ω : Fin (t + 1) → Fin n =>
          let st := sagState grad α y0 x0 (t + 1) ω; sagLyap f grad L xStar st.1 st.2) := by
      intro t
      rw [sagExpect_succ hn, ← sagExpect_sub, ← sagExpect_mul_const]
      refine sagExpect_mono fun ω => ?_
      set st := sagState grad α y0 x0 t ω
      have hdec := sagLyap_step_decrease hn2 hL le_rfl (by positivity : (0 : ℝ) ≤ 2 * L / (n : ℝ))
        hSC hstr0 hmin st.1 st.2
      have hsnoc : ∀ r : Fin n,
          sagState grad α y0 x0 (t + 1) (Fin.snoc ω r) = sagStep grad α st.1 st.2 r := fun r => by
        simp only [sagState, Fin.snoc_last, st]
        have hcast : (fun s : Fin t => Fin.snoc (α := fun _ => Fin n) ω r s.castSucc) = ω := by
          ext s; simp [Fin.snoc_castSucc]
        rw [hcast]
      simp only [hsnoc]
      have hfo : sagG f st.2 - sagG f xStar ≤ inner ℝ (sagGradG grad st.2) (st.2 - xStar) := by
        have h := sagConvex_first_order hG_conv hG_grad st.2 xStar
        have hneg : xStar - st.2 = -(st.2 - xStar) := by abel
        rw [hneg, inner_neg_right] at h; linarith
      dsimp only at hdec
      rw [zero_div, sub_zero, one_mul] at hdec
      nlinarith [mul_le_mul_of_nonneg_left hfo (by positivity : 0 ≤ 1 / (32 * (n : ℝ)))]
    have htel_all : ∀ m : ℕ, (1 / (32 * (n : ℝ))) *
        ∑ t ∈ Finset.range m, sagExpect (fun ω : Fin t → Fin n =>
          sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar) ≤
        sagExpect (fun ω : Fin 0 → Fin n =>
          let st := sagState grad α y0 x0 0 ω; sagLyap f grad L xStar st.1 st.2) -
        sagExpect (fun ω : Fin m → Fin n =>
          let st := sagState grad α y0 x0 m ω; sagLyap f grad L xStar st.1 st.2) := by
      intro m
      rw [Finset.mul_sum]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have := hstep0 m
        linarith
    have htel : (1 / (32 * (n : ℝ))) *
        ∑ t ∈ Finset.range k, sagExpect (fun ω : Fin t → Fin n =>
          sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar) ≤
        sagLyap f grad L xStar y0 x0 := by
      have hsum := htel_all k
      rw [sagExpect_zero] at hsum
      have hnn := hEL_nn k
      dsimp only [sagState] at hsum
      linarith
    have hjensen : sagExpect (fun ω : Fin k → Fin n => sagG f (sagAvgX grad α y0 x0 k ω)) -
        sagG f xStar ≤
        (1 / (k : ℝ)) * ∑ t ∈ Finset.range k, sagExpect (fun ω : Fin t → Fin n =>
          sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar) := by
      have hpt : ∀ ω : Fin k → Fin n,
          sagG f (sagAvgX grad α y0 x0 k ω) - sagG f xStar ≤
          (1 / (k : ℝ)) * ∑ t : Fin k,
            (sagG f (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2 -
              sagG f xStar) := by
        intro ω
        unfold sagAvgX
        have hcomb : (1 / (k : ℝ)) • ∑ t : Fin k,
            (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2 =
            ∑ t : Fin k, (1 / (k : ℝ)) •
              (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2 := by
          rw [Finset.smul_sum]
        rw [hcomb]
        have hsum1 : ∑ _t : Fin k, (1 / (k : ℝ)) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk_pos.ne']
        have hj := hG_conv.map_sum_le (t := Finset.univ) (w := fun _ : Fin k => (1 / (k : ℝ)))
          (p := fun t : Fin k =>
            (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2)
          (fun _ _ => by positivity) hsum1 (fun _ _ => Set.mem_univ _)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hj
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        have : (1 / (k : ℝ)) * ((k : ℝ) * sagG f xStar) = sagG f xStar := by
          field_simp [hk_pos.ne']
        linarith
      have hE_le : sagExpect (fun ω : Fin k → Fin n =>
          sagG f (sagAvgX grad α y0 x0 k ω) - sagG f xStar) ≤
          sagExpect (fun ω : Fin k → Fin n =>
            (1 / (k : ℝ)) * ∑ t : Fin k,
              (sagG f (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2 -
                sagG f xStar)) := sagExpect_mono hpt
      rw [sagExpect_sub, sagExpect_const hn, sagExpect_mul_const] at hE_le
      have hswap : sagExpect (fun ω : Fin k → Fin n =>
          ∑ t : Fin k,
            (sagG f (sagState grad α y0 x0 t.1 (fun s => ω ⟨s.1, lt_trans s.2 t.2⟩)).2 -
              sagG f xStar)) =
          ∑ t : Fin k, sagExpect (fun ω : Fin t.1 → Fin n =>
            sagG f (sagState grad α y0 x0 t.1 ω).2 - sagG f xStar) := by
        have hlin : ∀ (s : Finset (Fin k)),
            sagExpect (fun ω : Fin k → Fin n =>
              ∑ t ∈ s,
                (sagG f (sagState grad α y0 x0 t.1 (fun r => ω ⟨r.1, lt_trans r.2 t.2⟩)).2 -
                  sagG f xStar)) =
            ∑ t ∈ s, sagExpect (fun ω : Fin k → Fin n =>
              sagG f (sagState grad α y0 x0 t.1 (fun r => ω ⟨r.1, lt_trans r.2 t.2⟩)).2 -
                sagG f xStar) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using sagExpect_const (n := n) (k := k) hn 0
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            rw [sagExpect_add, ih]
        rw [hlin Finset.univ]
        refine Finset.sum_congr rfl fun t _ =>
          sagExpect_restrict hn (le_of_lt t.2)
            (fun ω : Fin t.1 → Fin n => sagG f (sagState grad α y0 x0 t.1 ω).2 - sagG f xStar)
      rw [hswap, Fin.sum_univ_eq_sum_range (fun t =>
        sagExpect (fun ω : Fin t → Fin n => sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar))] at hE_le
      exact hE_le
    have hmul := mul_le_mul_of_nonneg_left (le_trans htel hinit)
      (by positivity : 0 ≤ 32 * (n : ℝ) / (k : ℝ))
    have hlhs_eq : (32 * (n : ℝ) / (k : ℝ)) *
        ((1 / (32 * (n : ℝ))) * ∑ t ∈ Finset.range k,
          sagExpect (fun ω : Fin t → Fin n =>
            sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar)) =
        (1 / (k : ℝ)) * ∑ t ∈ Finset.range k,
          sagExpect (fun ω : Fin t → Fin n =>
            sagG f (sagState grad α y0 x0 t ω).2 - sagG f xStar) := by
      field_simp [hn_pos.ne', hk_pos.ne']
    linarith
  · intro μ hμ hstr
    set μ' : ℝ := min μ (2 * L / (n : ℝ))
    have hμ'_pos : 0 < μ' := lt_min hμ (by positivity)
    have hμ'_ub : μ' ≤ 2 * L / (n : ℝ) := min_le_right _ _
    have hstr' : sagStronglyConvex (sagG f) μ' := sagStrongConvex_weaken (min_le_left _ _) hstr
    have hδ_eq : μ' / (16 * L) = min (μ / (16 * L)) (1 / (8 * (n : ℝ))) := by
      have h2eq : (2 * L / (n : ℝ)) / (16 * L) = 1 / (8 * (n : ℝ)) := by
        field_simp [hn_pos.ne', hL.ne']; ring
      dsimp only [μ']
      rcases le_total μ (2 * L / (n : ℝ)) with hle | hge
      · rw [min_eq_left hle, min_eq_left (by rw [← h2eq]; exact div_le_div_of_nonneg_right hle (by positivity))]
      · rw [min_eq_right hge, h2eq, min_eq_right (by rw [← h2eq]; exact div_le_div_of_nonneg_right hge (by positivity))]
    set δ : ℝ := μ' / (16 * L)
    have h1δ_nn : 0 ≤ 1 - δ := by
      rw [hδ_eq]
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have : min (μ / (16 * L)) (1 / (8 * (n : ℝ))) ≤ 1 / (8 * (n : ℝ)) := min_le_right _ _
      have : 1 / (8 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hstep_sc : ∀ t : ℕ,
        sagExpect (fun ω : Fin (t + 1) → Fin n =>
          let st := sagState grad α y0 x0 (t + 1) ω; sagLyap f grad L xStar st.1 st.2) ≤
        (1 - δ) * sagExpect (fun ω : Fin t → Fin n =>
          let st := sagState grad α y0 x0 t ω; sagLyap f grad L xStar st.1 st.2) := by
      intro t
      rw [sagExpect_succ hn, ← sagExpect_mul_const]
      refine sagExpect_mono fun ω => ?_
      set st := sagState grad α y0 x0 t ω
      have hdec := sagLyap_step_decrease hn2 hL hμ'_pos.le hμ'_ub hSC hstr' hmin st.1 st.2
      have hsnoc : ∀ r : Fin n,
          sagState grad α y0 x0 (t + 1) (Fin.snoc ω r) = sagStep grad α st.1 st.2 r := fun r => by
        simp only [sagState, Fin.snoc_last, st]
        have hcast : (fun s : Fin t => Fin.snoc (α := fun _ => Fin n) ω r s.castSucc) = ω := by
          ext s; simp [Fin.snoc_castSucc]
        rw [hcast]
      simp only [hsnoc]
      have hinner_nn : 0 ≤ inner ℝ (sagGradG grad st.2) (st.2 - xStar) := by
        have h := sagConvex_first_order hG_conv hG_grad st.2 xStar
        have hneg : xStar - st.2 = -(st.2 - xStar) := by abel
        rw [hneg, inner_neg_right] at h
        linarith [hmin st.2]
      dsimp only [δ] at hdec ⊢
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / (32 * (n : ℝ))) hinner_nn]
    have hind : ∀ t : ℕ,
        sagExpect (fun ω : Fin t → Fin n =>
          let st := sagState grad α y0 x0 t ω; sagLyap f grad L xStar st.1 st.2) ≤
        (1 - δ) ^ t * sagLyap f grad L xStar y0 x0 := by
      intro t
      induction t with
      | zero => simp [sagExpect_zero, sagState]
      | succ t ih =>
        calc sagExpect (fun ω : Fin (t + 1) → Fin n =>
              let st := sagState grad α y0 x0 (t + 1) ω; sagLyap f grad L xStar st.1 st.2)
            ≤ (1 - δ) * sagExpect (fun ω : Fin t → Fin n =>
              let st := sagState grad α y0 x0 t ω; sagLyap f grad L xStar st.1 st.2) := hstep_sc t
          _ ≤ (1 - δ) * ((1 - δ) ^ t * sagLyap f grad L xStar y0 x0) :=
              mul_le_mul_of_nonneg_left ih h1δ_nn
          _ = (1 - δ) ^ (t + 1) * sagLyap f grad L xStar y0 x0 := by rw [pow_succ]; ring
    have hdom_E : sagExpect (fun ω : Fin k → Fin n => sagG f (sagState grad α y0 x0 k ω).2) -
        sagG f xStar ≤
        sagExpect (fun ω : Fin k → Fin n =>
          let st := sagState grad α y0 x0 k ω; sagLyap f grad L xStar st.1 st.2) := by
      rw [← sagExpect_const hn (sagG f xStar), ← sagExpect_sub]
      refine sagExpect_mono fun ω => sagLyap_dominates hn2 hL hSC hmin _ _
    rw [← hδ_eq]
    exact le_trans hdom_E (le_trans (hind k) (mul_le_mul_of_nonneg_left hinit (pow_nonneg h1δ_nn k)))

theorem prove_claim_1 : claim_1 := by
  intro n p hn L hL f grad hSC xStar hmin x0 k hk
  dsimp only
  by_cases hn1 : n = 1
  · subst hn1
    have hZ := sagThm1_n1 hL hSC hmin (fun _ => 0) x0 hk
    have hC := sagThm1_n1 hL hSC hmin (fun i => grad i x0 - sagGradG grad x0) x0 hk
    have hsig_nn : 0 ≤ sagSigmaSq grad xStar / (16 * L) := by
      unfold sagSigmaSq
      have : 0 ≤ ∑ i : Fin 1, ‖grad i xStar‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hg0_nn : 0 ≤ sagG f x0 - sagG f xStar := sub_nonneg.mpr (hmin x0)
    have hC0Z_ge : sagG f x0 - sagG f xStar + 4 * L / (1 : ℝ) * ‖x0 - xStar‖ ^ 2 ≤
        sagG f x0 - sagG f xStar + 4 * L / (1 : ℝ) * ‖x0 - xStar‖ ^ 2 +
          sagSigmaSq grad xStar / (16 * L) := by linarith
    have hC0C_ge : sagG f x0 - sagG f xStar + 4 * L / (1 : ℝ) * ‖x0 - xStar‖ ^ 2 ≤
        (3 / 2 : ℝ) * (sagG f x0 - sagG f xStar) + 4 * L / (1 : ℝ) * ‖x0 - xStar‖ ^ 2 := by
      linarith
    refine ⟨?_, ?_, fun μ hμ hstr => ⟨?_, ?_⟩⟩
    · simpa using le_trans hZ.1 (mul_le_mul_of_nonneg_left hC0Z_ge (by positivity))
    · simpa using le_trans hC.1 (mul_le_mul_of_nonneg_left hC0C_ge (by positivity))
    · have hr_nn : 0 ≤ 1 - min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) := by
        have : min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) ≤ 1 / (8 * (1 : ℝ)) := min_le_right _ _
        linarith
      simpa using le_trans (hZ.2 μ hμ hstr)
        (mul_le_mul_of_nonneg_left hC0Z_ge (pow_nonneg hr_nn k))
    · have hr_nn : 0 ≤ 1 - min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) := by
        have : min (μ / (16 * L)) (1 / (8 * (1 : ℝ))) ≤ 1 / (8 * (1 : ℝ)) := min_le_right _ _
        linarith
      simpa using le_trans (hC.2 μ hμ hstr)
        (mul_le_mul_of_nonneg_left hC0C_ge (pow_nonneg hr_nn k))
  · have hn2 : 2 ≤ n := by omega
    have hZ := sagThm1_from_lyap hn2 hL hSC hmin (fun _ => 0) x0 hk
      (sagLyap_init_zero hn2 hL hSC hmin x0)
    have hC := sagThm1_from_lyap hn2 hL hSC hmin (fun i => grad i x0 - sagGradG grad x0) x0 hk
      (sagLyap_init_cent hn2 hL hSC hmin x0)
    exact ⟨hZ.1, hC.1, fun μ hμ hstr => ⟨hZ.2 μ hμ hstr, hC.2 μ hμ hstr⟩⟩

end Audit.A6803
