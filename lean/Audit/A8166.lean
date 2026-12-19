import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8166

open Matrix Complex MeasureTheory
open scoped BigOperators ENNReal Matrix

-- Core definitions for quantum data-encoding models (arXiv:2008.08605v7)

def isUnitaryMat {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Wᴴ * W = 1 ∧ W * Wᴴ = 1

noncomputable def qEncode {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp ((-Complex.I * (x : ℂ)) • H)

noncomputable def qSeqUnitary {d : ℕ} :
    ∀ {L : ℕ}, Matrix (Fin d) (Fin d) ℂ →
    (Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ) → ℝ → Matrix (Fin d) (Fin d) ℂ
  | 0, _, W, _ => W 0
  | L + 1, H, W, x =>
    W (Fin.last (L + 1)) * qEncode H x * qSeqUnitary H (fun l => W l.castSucc) x

noncomputable def qUnivariateModel {d L : ℕ}
    (H : Matrix (Fin d) (Fin d) ℂ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (x : ℝ) : ℝ :=
  let U := qSeqUnitary H W x
  let e0 : Fin d → ℂ := fun i => if i.val = 0 then 1 else 0
  (dotProduct (star (U.mulVec e0)) (M.mulVec (U.mulVec e0))).re

noncomputable def qProdEncode {N D : ℕ}
    (H : Fin N → Matrix (Fin D) (Fin D) ℂ) (x : Fin N → ℝ) :
    Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ :=
  Matrix.of fun j k => ∏ l : Fin N, qEncode (H l) (x l) (j l) (k l)

noncomputable def qMultiModel {N D : ℕ}
    (H : Fin N → Matrix (Fin D) (Fin D) ℂ)
    (Γ : (Fin N → Fin D) → ℂ)
    (M : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ)
    (x : Fin N → ℝ) : ℝ :=
  let ψ := (qProdEncode H x).mulVec Γ
  (dotProduct (star ψ) (M.mulVec ψ)).re

def qFreqSpec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) : Set ℝ :=
  {ω | ∃ j k : Fin d, hH.eigenvalues j - hH.eigenvalues k = ω}

def isUniversalHamFamily (d : ℕ)
    (H : ∀ m : ℕ, Matrix (Fin (d ^ m)) (Fin (d ^ m)) ℂ) : Prop :=
  ∃ hH : ∀ m, (H m).IsHermitian,
    ∀ K : ℕ, ∃ m : ℕ, ∀ n : ℤ, -(K : ℤ) ≤ n → n ≤ K →
      (n : ℝ) ∈ qFreqSpec (H m) (hH m)

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def isPauliMat (σ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  σ = pauliX ∨ σ = pauliY ∨ σ = pauliZ

noncomputable def pauliParHam {r : ℕ}
    (σ : Fin r → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ :=
  Matrix.of fun j k => ∑ q : Fin r, (1 / 2 : ℂ) * σ q (j q) (k q) *
    ∏ q' ∈ Finset.univ.erase q, if j q' = k q' then (1 : ℂ) else 0

noncomputable def qSingleQubitExtEncode {d_env : ℕ}
    (H : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ :=
  Matrix.of fun p q => qEncode H x p.1 q.1 * if p.2 = q.2 then (1 : ℂ) else 0

noncomputable def qSeqExtUnitary {d_env : ℕ} :
    ∀ {L : ℕ}, (Fin L → Matrix (Fin 2) (Fin 2) ℂ) →
    (Fin (L + 1) → Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ) → ℝ →
    Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ
  | 0, _, W, _ => W 0
  | L + 1, Hs, W, x =>
    W (Fin.last (L + 1)) *
      qSingleQubitExtEncode ((1 / 2 : ℂ) • Hs (Fin.last L)) x *
      qSeqExtUnitary (fun l => Hs l.castSucc) (fun l => W l.castSucc) x

-- Statements (claims 1 through 7)

/-- Theorem (Section 3, thm:universality; Appendix C, thm:universality_app):
    Asymptotic L2([0, 2*pi]^N) universality of quantum models for any universal
    Hamiltonian family. -/
def claim_1 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (H : ∀ m : ℕ, Matrix (Fin (d ^ m)) (Fin (d ^ m)) ℂ),
  isUniversalHamFamily d H →
  ∀ (g : (Fin N → ℝ) → ℝ),
  MeasureTheory.MemLp g 2
    (MeasureTheory.volume.restrict
      (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi))) →
  ∀ ε : ℝ, 0 < ε →
  ∃ (m' : ℕ) (Γ : (Fin N → Fin (d ^ m')) → ℂ)
    (M : Matrix (Fin N → Fin (d ^ m')) (Fin N → Fin (d ^ m')) ℂ),
    (∑ j : Fin N → Fin (d ^ m'), ‖Γ j‖ ^ 2 = 1) ∧
    M.IsHermitian ∧
    MeasureTheory.eLpNorm
      (fun x => qMultiModel (fun _ => H m') Γ M x - g x)
      2
      (MeasureTheory.volume.restrict
        (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi)))
    ≤ ENNReal.ofReal ε

/-- Section 1, Eq. (eq:fourier_sum) and Eq. (eq:model_fourier_coefficients):
    Univariate L-layer quantum model as a finite Fourier series. -/
def claim_2 : Prop :=
  ∀ (d L : ℕ), 0 < d → 0 < L →
  ∀ (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ),
  (∀ l, isUnitaryMat (W l)) →
  ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.IsHermitian →
  let Ω : Finset ℝ :=
    Finset.univ.image fun p : (Fin L → Fin d) × (Fin L → Fin d) =>
      (∑ l : Fin L, hH.eigenvalues (p.1 l)) - (∑ l : Fin L, hH.eigenvalues (p.2 l))
  (0 : ℝ) ∈ Ω ∧
  (∀ ω ∈ Ω, -ω ∈ Ω) ∧
  ∃ c : ℝ → ℂ,
    (∀ ω ∈ Ω, c ω = star (c (-ω))) ∧
    (∀ x : ℝ, (qUnivariateModel H W M x : ℂ) =
      ∑ ω ∈ Ω, c ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))

/-- Section 2.1, Eq. (eq:single_qubit_encoding):
    A single-qubit encoding (with arbitrary environment and unitaries) only
    produces a single sine function with frequency 2 * gamma = |lambda_0 - lambda_1|. -/
def claim_3 : Prop :=
  ∀ (d_env : ℕ), 0 < d_env →
  ∀ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
    (W1 W2 : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ),
  W1ᴴ * W1 = 1 → W1 * W1ᴴ = 1 →
  W2ᴴ * W2 = 1 → W2 * W2ᴴ = 1 →
  ∀ (M : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ), M.IsHermitian →
  let γ : ℝ := |hH.eigenvalues 0 - hH.eigenvalues 1| / 2
  let e0 : Fin 2 × Fin d_env → ℂ := fun p => if p.1.val = 0 ∧ p.2.val = 0 then 1 else 0
  let f : ℝ → ℝ := fun x =>
    let U := W2 * qSingleQubitExtEncode H x * W1
    (dotProduct (star (U.mulVec e0)) (M.mulVec (U.mulVec e0))).re
  ∃ A B C : ℝ, ∀ x : ℝ, f x = A * Real.sin (2 * γ * x + B) + C

/-- Section 2.2 (parallel Pauli encodings):
    r parallel single-qubit Pauli rotations have generator eigenvalues {p - r/2}
    and frequency spectrum {-r, ..., r}, matching the product encoding unitary. -/
def claim_4 : Prop :=
  ∀ (r : ℕ) (σ : Fin r → Matrix (Fin 2) (Fin 2) ℂ),
  (∀ q, isPauliMat (σ q)) →
  (∀ x : ℝ, qProdEncode (fun q => (1 / 2 : ℂ) • σ q) (fun _ => x) =
    NormedSpace.exp ((-Complex.I * (x : ℂ)) • pauliParHam σ)) ∧
  ∃ hH : (pauliParHam σ).IsHermitian,
    (∀ μ : ℝ, (∃ j : Fin r → Fin 2, hH.eigenvalues j = μ) ↔
      ∃ p : ℕ, p ≤ r ∧ μ = (p : ℝ) - (r : ℝ) / 2) ∧
    (∀ ω : ℝ, (∃ j k : Fin r → Fin 2, hH.eigenvalues j - hH.eigenvalues k = ω) ↔
      ∃ n : ℤ, -(r : ℤ) ≤ n ∧ n ≤ r ∧ ω = (n : ℝ))

/-- Section 2.2 (sequential Pauli encodings):
    r sequential single-qubit Pauli rotations yield the same spectrum {-r, ..., r}
    and any r-layer circuit with them is a truncated Fourier series of degree r. -/
def claim_5 : Prop :=
  ∀ (r : ℕ), 0 < r →
  ∀ (σ : Fin r → Matrix (Fin 2) (Fin 2) ℂ),
  (∀ q, isPauliMat (σ q)) →
  (∀ ω : ℝ,
    (∃ k j : Fin r → Bool,
      ω = (∑ l : Fin r, if k l then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
          (∑ l : Fin r, if j l then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) ↔
    ∃ n : ℤ, -(r : ℤ) ≤ n ∧ n ≤ r ∧ ω = (n : ℝ)) ∧
  ∀ (d_env : ℕ), 0 < d_env →
  ∀ (W : Fin (r + 1) → Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ),
  (∀ l, (W l)ᴴ * W l = 1 ∧ W l * (W l)ᴴ = 1) →
  ∀ (M : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ), M.IsHermitian →
  let e0 : Fin 2 × Fin d_env → ℂ := fun p => if p.1.val = 0 ∧ p.2.val = 0 then 1 else 0
  let f : ℝ → ℝ := fun x =>
    let U := qSeqExtUnitary σ W x
    (dotProduct (star (U.mulVec e0)) (M.mulVec (U.mulVec e0))).re
  ∃ c : ℤ → ℂ,
    (∀ n : ℤ, -(r : ℤ) ≤ n → n ≤ r → c n = star (c (-n))) ∧
    (∀ x : ℝ, (f x : ℂ) =
      ∑ n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))

/-- Section 2.3, Eq. (eq:bound):
    Upper bound K <= d^(2L)/2 - 1 on the spectrum size K = (|Omega| - 1)/2
    for L layers of a d-dimensional encoding gate (non-degenerate: d >= 2, L >= 1). -/
def claim_6 : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 1 ≤ L →
  ∀ (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian),
  let Ω : Finset ℝ :=
    Finset.univ.image fun p : (Fin L → Fin d) × (Fin L → Fin d) =>
      (∑ l : Fin L, hH.eigenvalues (p.1 l)) - (∑ l : Fin L, hH.eigenvalues (p.2 l))
  ((Ω.card - 1 : ℕ) : ℝ) / 2 ≤ ((d ^ (2 * L) : ℕ) : ℝ) / 2 - 1

/-- Appendix A, Eq. (eq:multivariate_FS):
    Multivariate single-layer quantum model as a finite multivariate Fourier series. -/
def claim_7 : Prop :=
  ∀ (N D : ℕ), 0 < N → 0 < D →
  ∀ (H : Fin N → Matrix (Fin D) (Fin D) ℂ) (hH : ∀ l, (H l).IsHermitian)
    (Γ : (Fin N → Fin D) → ℂ)
    (M : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ),
  (∑ j : Fin N → Fin D, ‖Γ j‖ ^ 2 = 1) →
  M.IsHermitian →
  let Ω : Finset (Fin N → ℝ) :=
    Finset.univ.image fun p : (Fin N → Fin D) × (Fin N → Fin D) =>
      fun l : Fin N => (hH l).eigenvalues (p.1 l) - (hH l).eigenvalues (p.2 l)
  (0 ∈ Ω) ∧
  (∀ ω ∈ Ω, -ω ∈ Ω) ∧
  ∃ c : (Fin N → ℝ) → ℂ,
    (∀ ω ∈ Ω, c ω = star (c (-ω))) ∧
    (∀ x : Fin N → ℝ, (qMultiModel H Γ M x : ℂ) =
      ∑ ω ∈ Ω, c ω * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (ω l : ℂ)))

-- Auxiliary lemmas and proofs

lemma isUnit_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (V : Matrix α α ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) :
    IsUnit V :=
  ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩

lemma mat_exp_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    (V A : Matrix α α ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) :
    NormedSpace.exp (V * A * Vᴴ) = V * NormedSpace.exp A * Vᴴ := by
  let u : (Matrix α α ℂ)ˣ := ⟨V, Vᴴ, h2, h1⟩
  have := Matrix.exp_units_conj u A
  simpa [u] using this

lemma dot_hermitian_pull {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (M : Matrix α α ℂ) (u : β → ℂ) :
    dotProduct (star (A.mulVec u)) (M.mulVec (A.mulVec u)) =
    dotProduct (star u) ((Aᴴ * M * A).mulVec u) := by
  calc dotProduct (star (A.mulVec u)) (M.mulVec (A.mulVec u))
      = dotProduct (Matrix.vecMul (star u) Aᴴ) (M.mulVec (A.mulVec u)) := by
        rw [Matrix.star_mulVec]
    _ = dotProduct (star u) (Aᴴ.mulVec (M.mulVec (A.mulVec u))) :=
        (Matrix.dotProduct_mulVec (star u) Aᴴ (M.mulVec (A.mulVec u))).symm
    _ = dotProduct (star u) ((Aᴴ * M * A).mulVec u) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma dot_hermitian_real {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (hM : M.IsHermitian) (ψ : α → ℂ) :
    ((dotProduct (star ψ) (M.mulVec ψ)).re : ℂ) = dotProduct (star ψ) (M.mulVec ψ) := by
  have hconj : star (dotProduct (star ψ) (M.mulVec ψ)) = dotProduct (star ψ) (M.mulVec ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hMab : star (M b a) = M a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq a) b
    rw [hMab]; ring
  have him : (dotProduct (star ψ) (M.mulVec ψ)).im = 0 := by
    have h := congr_arg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext <;> simp [him]

lemma mat_exp_diagonal_complex {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun j => Complex.exp (v j)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext j
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • v ^ n)
      (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • v ^ n) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℚ) v).hasSum
  have h1 : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • (v j) ^ n)
      ((∑' n : ℕ, (n.factorial : ℚ)⁻¹ • v ^ n) j) :=
    (Pi.hasSum.mp hsum) j
  exact h1.tsum_eq.symm

lemma qEncode_spectral {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (x : ℝ) :
    let V : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    qEncode H x = V * Matrix.diagonal
      (fun j => Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))) * Vᴴ := by
  intro V
  have hV1 : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [V, Matrix.star_eq_conjTranspose] using this
  have hV2 : V * Vᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [V, Matrix.star_eq_conjTranspose] using this
  have hspec : H = V * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Vᴴ := by
    have hs := hH.spectral_theorem
    have hd : (RCLike.ofReal ∘ hH.eigenvalues : Fin d → ℂ) = fun j => (hH.eigenvalues j : ℂ) := by
      funext j; simp
    rw [hd] at hs
    exact hs
  rw [qEncode]
  conv_lhs => rw [hspec]
  have hsmul :
      (-Complex.I * (x : ℂ)) • (V * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Vᴴ) =
      V * Matrix.diagonal (fun j => -Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ)) * Vᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hsmul, mat_exp_unitary_conj V _ hV1 hV2, mat_exp_diagonal_complex]

lemma qEncode_conjTranspose {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (x : ℝ) :
    (qEncode H x)ᴴ =
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun j => Complex.exp (Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  set V : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  rw [qEncode_spectral H hH x]
  have hD : (Matrix.diagonal
      (fun j => Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))))ᴴ =
      Matrix.diagonal (fun j => Complex.exp (Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext j
    simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
    congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  calc (V * Matrix.diagonal (fun j => Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))) * Vᴴ)ᴴ
      = V * (Matrix.diagonal (fun j => Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ))))ᴴ * Vᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hD]

lemma qEncode_unitary {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (x : ℝ) :
    (qEncode H x)ᴴ * qEncode H x = 1 ∧ qEncode H x * (qEncode H x)ᴴ = 1 := by
  set V : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D1 : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun j => Complex.exp (Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ)))
  set D2 : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun j => Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ)))
  have hV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hV2 : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hd1 : D1 * D2 = 1 := by
    simp only [D1, D2, Matrix.diagonal_mul_diagonal]
    rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from Matrix.diagonal_one.symm]
    congr 1; funext j
    rw [← Complex.exp_add]
    have : Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ) +
        -Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hd2 : D2 * D1 = 1 := by
    simp only [D1, D2, Matrix.diagonal_mul_diagonal]
    rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from Matrix.diagonal_one.symm]
    congr 1; funext j
    rw [← Complex.exp_add]
    have : -Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ) +
        Complex.I * (x : ℂ) * (hH.eigenvalues j : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  constructor
  · rw [qEncode_conjTranspose H hH x, qEncode_spectral H hH x]
    calc (V * D1 * Vᴴ) * (V * D2 * Vᴴ)
        = V * D1 * (Vᴴ * V) * D2 * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (D1 * D2) * Vᴴ := by rw [hV1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hd1, Matrix.mul_one]
      _ = 1 := hV2
  · rw [qEncode_conjTranspose H hH x, qEncode_spectral H hH x]
    calc (V * D2 * Vᴴ) * (V * D1 * Vᴴ)
        = V * D2 * (Vᴴ * V) * D1 * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (D2 * D1) * Vᴴ := by rw [hV1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hd2, Matrix.mul_one]
      _ = 1 := hV2

lemma prod_mat_unitary {N D : ℕ} (V : Fin N → Matrix (Fin D) (Fin D) ℂ)
    (h1 : ∀ l, (V l)ᴴ * V l = 1) (h2 : ∀ l, V l * (V l)ᴴ = 1) :
    let Vt : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ :=
      Matrix.of fun j k => ∏ l : Fin N, V l (j l) (k l)
    Vtᴴ * Vt = 1 ∧ Vt * Vtᴴ = 1 := by
  intro Vt
  constructor
  · ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vt, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    have : ∑ a : Fin N → Fin D, (∏ l : Fin N, star (V l (a l) (j l))) *
        (∏ l : Fin N, V l (a l) (k l)) =
        ∏ l : Fin N, ∑ b : Fin D, star (V l b (j l)) * V l b (k l) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun l b => star (V l b (j l)) * V l b (k l)).symm
    rw [this]
    have heq : ∀ l : Fin N,
        ∑ b : Fin D, star (V l b (j l)) * V l b (k l) =
          if j l = k l then (1 : ℂ) else 0 := by
      intro l
      have := congr_fun (congr_fun (h1 l) (j l)) (k l)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [heq]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg hjk]
      have ⟨l, hl⟩ : ∃ l, j l ≠ k l := by
        by_contra hall
        push Not at hall
        exact hjk (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)
  · ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vt, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    have : ∑ a : Fin N → Fin D, (∏ l : Fin N, V l (j l) (a l)) *
        (∏ l : Fin N, star (V l (k l) (a l))) =
        ∏ l : Fin N, ∑ b : Fin D, V l (j l) b * star (V l (k l) b) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun l b => V l (j l) b * star (V l (k l) b)).symm
    rw [this]
    have heq : ∀ l : Fin N,
        ∑ b : Fin D, V l (j l) b * star (V l (k l) b) =
          if j l = k l then (1 : ℂ) else 0 := by
      intro l
      have := congr_fun (congr_fun (h2 l) (j l)) (k l)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [heq]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg hjk]
      have ⟨l, hl⟩ : ∃ l, j l ≠ k l := by
        by_contra hall
        push Not at hall
        exact hjk (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

lemma qProdEncode_spectral {N D : ℕ}
    (H : Fin N → Matrix (Fin D) (Fin D) ℂ) (hH : ∀ l, (H l).IsHermitian)
    (x : Fin N → ℝ) :
    let V : Fin N → Matrix (Fin D) (Fin D) ℂ := fun l => (hH l).eigenvectorUnitary
    let Vt : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ :=
      Matrix.of fun j k => ∏ l : Fin N, V l (j l) (k l)
    let lam : (Fin N → Fin D) → Fin N → ℝ := fun a l => (hH l).eigenvalues (a l)
    qProdEncode H x =
      Vt * Matrix.diagonal
        (fun a => Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (lam a l : ℂ))) * Vtᴴ := by
  intro V Vt lam
  ext j k
  rw [qProdEncode, Matrix.of_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Vt, Matrix.of_apply, star_prod]
  have hrhs :
      ∑ a : Fin N → Fin D,
        (∏ l : Fin N, V l (j l) (a l)) *
        Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (lam a l : ℂ)) *
        (∏ l : Fin N, star (V l (k l) (a l))) =
      ∏ l : Fin N, ∑ b : Fin D,
        V l (j l) b *
        Complex.exp (-Complex.I * (x l : ℂ) * ((hH l).eigenvalues b : ℂ)) *
        star (V l (k l) b) := by
    have hterm : ∀ a : Fin N → Fin D,
        (∏ l : Fin N, V l (j l) (a l)) *
        Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (lam a l : ℂ)) *
        (∏ l : Fin N, star (V l (k l) (a l))) =
        ∏ l : Fin N,
          V l (j l) (a l) *
          Complex.exp (-Complex.I * (x l : ℂ) * ((hH l).eigenvalues (a l) : ℂ)) *
          star (V l (k l) (a l)) := by
      intro a
      rw [Finset.mul_sum, Complex.exp_sum]
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [lam, mul_assoc]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun l b =>
      V l (j l) b *
      Complex.exp (-Complex.I * (x l : ℂ) * ((hH l).eigenvalues b : ℂ)) *
      star (V l (k l) b)).symm
  rw [hrhs]
  refine Finset.prod_congr rfl fun l _ => ?_
  have := congr_fun (congr_fun (qEncode_spectral (H l) (hH l) (x l)) (j l)) (k l)
  simpa [V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using this

lemma qMultiModel_expand {N D : ℕ}
    (H : Fin N → Matrix (Fin D) (Fin D) ℂ) (hH : ∀ l, (H l).IsHermitian)
    (Γ : (Fin N → Fin D) → ℂ)
    (M : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ) (hM : M.IsHermitian)
    (x : Fin N → ℝ) :
    let V : Fin N → Matrix (Fin D) (Fin D) ℂ := fun l => (hH l).eigenvectorUnitary
    let Vt : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ :=
      Matrix.of fun j k => ∏ l : Fin N, V l (j l) (k l)
    let γ : (Fin N → Fin D) → ℂ := Vtᴴ.mulVec Γ
    let M' : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ := Vtᴴ * M * Vt
    (qMultiModel H Γ M x : ℂ) =
      ∑ j : Fin N → Fin D, ∑ k : Fin N → Fin D,
        star (γ j) * M' j k * γ k *
        Complex.exp (Complex.I * ∑ l : Fin N,
          (x l : ℂ) * (((hH l).eigenvalues (j l) - (hH l).eigenvalues (k l) : ℝ) : ℂ)) := by
  intro V Vt γ M'
  set dvec : (Fin N → Fin D) → ℂ := fun a =>
    Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * ((hH l).eigenvalues (a l) : ℂ))
  have hS : qProdEncode H x = Vt * Matrix.diagonal dvec * Vtᴴ :=
    qProdEncode_spectral H hH x
  have hψ : (qProdEncode H x).mulVec Γ = Vt.mulVec (fun a => dvec a * γ a) := by
    rw [hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext a
    simp [Matrix.mulVec_diagonal, γ]
  have hdot :
      dotProduct (star ((qProdEncode H x).mulVec Γ)) (M.mulVec ((qProdEncode H x).mulVec Γ)) =
      ∑ j : Fin N → Fin D, ∑ k : Fin N → Fin D,
        star (γ j) * M' j k * γ k *
        Complex.exp (Complex.I * ∑ l : Fin N,
          (x l : ℂ) * (((hH l).eigenvalues (j l) - (hH l).eigenvalues (k l) : ℝ) : ℂ)) := by
    rw [hψ]
    set u : (Fin N → Fin D) → ℂ := fun a => dvec a * γ a
    rw [dot_hermitian_pull Vt M u]
    simp only [M', dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, u, star_mul']
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hexp : star (dvec j) * dvec k =
        Complex.exp (Complex.I * ∑ l : Fin N,
          (x l : ℂ) * (((hH l).eigenvalues (j l) - (hH l).eigenvalues (k l) : ℝ) : ℂ)) := by
      simp only [dvec, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal, neg_neg,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
    calc star (dvec j) * star (γ j) * ((Vtᴴ * M * Vt) j k * (dvec k * γ k))
        = star (γ j) * (Vtᴴ * M * Vt) j k * γ k * (star (dvec j) * dvec k) := by ring
      _ = star (γ j) * (Vtᴴ * M * Vt) j k * γ k *
          Complex.exp (Complex.I * ∑ l : Fin N,
            (x l : ℂ) * (((hH l).eigenvalues (j l) - (hH l).eigenvalues (k l) : ℝ) : ℂ)) := by
          rw [hexp]
      _ = _ := by
          simp only [Complex.ofReal_sub, Finset.mul_sum]
  rw [qMultiModel, dot_hermitian_real M hM, hdot]

lemma qMultiModel_real_of_hermitian {N D : ℕ}
    (M : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ) (hM : M.IsHermitian)
    (ψ : (Fin N → Fin D) → ℂ) :
    ((dotProduct (star ψ) (M.mulVec ψ)).re : ℂ) = dotProduct (star ψ) (M.mulVec ψ) := by
  have hconj : star (dotProduct (star ψ) (M.mulVec ψ)) = dotProduct (star ψ) (M.mulVec ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hMab : star (M b a) = M a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq a) b
    rw [hMab]
    ring
  have him : (dotProduct (star ψ) (M.mulVec ψ)).im = 0 := by
    have := congr_arg Complex.im hconj
    simp [Complex.conj_im] at this
    linarith
  apply Complex.ext <;> simp [him]

-- Proof of claim_7 (Appendix A)

theorem prove_claim_7 : claim_7 := by
  intro N D hN hD H hH Γ M hΓ hM Ω
  have hposN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hposD : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set fpair : (Fin N → Fin D) × (Fin N → Fin D) → (Fin N → ℝ) :=
    fun p l => (hH l).eigenvalues (p.1 l) - (hH l).eigenvalues (p.2 l)
  have hΩ_eq : Ω = Finset.univ.image fpair := rfl
  constructor
  · rw [hΩ_eq, Finset.mem_image]
    refine ⟨(fun _ => ⟨0, hD⟩, fun _ => ⟨0, hD⟩), Finset.mem_univ _, ?_⟩
    ext l
    simp [fpair]
  constructor
  · intro ω hω
    rw [hΩ_eq, Finset.mem_image] at hω ⊢
    obtain ⟨⟨j, k⟩, _, rfl⟩ := hω
    refine ⟨(k, j), Finset.mem_univ _, ?_⟩
    ext l
    simp [fpair]
  · set V : Fin N → Matrix (Fin D) (Fin D) ℂ := fun l => (hH l).eigenvectorUnitary
    set Vt : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ :=
      Matrix.of fun j k => ∏ l : Fin N, V l (j l) (k l)
    set γ : (Fin N → Fin D) → ℂ := Vtᴴ.mulVec Γ
    set M' : Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ := Vtᴴ * M * Vt
    set a : (Fin N → Fin D) × (Fin N → Fin D) → ℂ :=
      fun p => star (γ p.1) * M' p.1 p.2 * γ p.2
    have hM' : M'.IsHermitian := by
      show (Vtᴴ * M * Vt)ᴴ = Vtᴴ * M * Vt
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hM.eq]
    have ha_symm : ∀ j k, star (a (j, k)) = a (k, j) := by
      intro j k
      have hMjk : star (M' j k) = M' k j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM'.eq k) j
      simp only [a, star_mul', star_star, hMjk]
      ring
    let c : (Fin N → ℝ) → ℂ :=
      fun ω => ∑ p ∈ Finset.univ.filter (fun p => fpair p = ω), a p
    refine ⟨c, ?_, ?_⟩
    · intro ω _
      have hswap : ∀ p ∈ Finset.univ.filter (fun p => fpair p = -ω),
          (p.2, p.1) ∈ Finset.univ.filter (fun q => fpair q = ω) := by
        intro ⟨j, k⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        ext l
        have := congr_fun hp l
        simp only [fpair, Pi.neg_apply] at this ⊢
        linarith
      change ∑ p ∈ Finset.univ.filter (fun p => fpair p = ω), a p =
        star (∑ p ∈ Finset.univ.filter (fun p => fpair p = -ω), a p)
      rw [star_sum]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨j, k⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        ext l
        have := congr_fun hp l
        simp only [fpair, Pi.neg_apply] at this ⊢
        linarith
      · intro p1 _ p2 _ hp
        cases p1; cases p2
        simp only [Prod.mk.injEq] at hp
        exact Prod.ext hp.2 hp.1
      · intro q hq
        refine ⟨(q.2, q.1), hswap q hq, by simp⟩
      · intro ⟨j, k⟩ _
        exact (ha_symm k j).symm
    · intro x
      rw [qMultiModel_expand H hH Γ M hM x]
      have hsum_prod :
          ∑ j : Fin N → Fin D, ∑ k : Fin N → Fin D,
            star (γ j) * M' j k * γ k *
            Complex.exp (Complex.I * ∑ l : Fin N,
              (x l : ℂ) * (((hH l).eigenvalues (j l) - (hH l).eigenvalues (k l) : ℝ) : ℂ)) =
          ∑ p : (Fin N → Fin D) × (Fin N → Fin D),
            a p * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * ((fpair p l : ℝ) : ℂ)) := by
        rw [Fintype.sum_prod_type]
      rw [hsum_prod]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin N → Fin D) × (Fin N → Fin D))))
        (t := Ω)
        (g := fpair)
        (fun p _ => Finset.mem_image_of_mem fpair (Finset.mem_univ p))
        (fun p => a p * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * ((fpair p l : ℝ) : ℂ)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]

-- Proof of claim_2 (Section 1)

lemma dot_expand_fourier {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℂ) (b : β → (α → ℂ)) (lam : β → ℝ) (x : ℝ) :
    dotProduct (star (fun i => ∑ k : β, Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ)) * b k i))
      (M.mulVec (fun i => ∑ j : β, Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j i)) =
    ∑ p : β × β, dotProduct (star (b p.1)) (M.mulVec (b p.2)) *
      Complex.exp (Complex.I * ((lam p.1 - lam p.2 : ℝ) : ℂ) * (x : ℂ)) := by
  rw [Fintype.sum_prod_type]
  have hstep1 :
      dotProduct (star (fun i => ∑ k : β, Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ)) * b k i))
        (M.mulVec (fun i => ∑ j : β, Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j i)) =
      ∑ k : β, ∑ j : β,
        (star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) *
          Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ))) *
        dotProduct (star (b k)) (M.mulVec (b j)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : α, ∑ r : α, ∑ j : β, ∑ k : β,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r))
        = ∑ i : α, ∑ j : β, ∑ r : α, ∑ k : β,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : α, ∑ j : β, ∑ k : β, ∑ r : α,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : β, ∑ i : α, ∑ k : β, ∑ r : α,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r)) :=
          Finset.sum_comm
      _ = ∑ j : β, ∑ k : β, ∑ i : α, ∑ r : α,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k : β, ∑ j : β, ∑ i : α, ∑ r : α,
            star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) * star (b k i) *
              (M i r * (Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j r)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hstep1]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hexp :
      star (Complex.exp (-Complex.I * (lam k : ℂ) * (x : ℂ))) *
        Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((lam k - lam j : ℝ) : ℂ) * (x : ℂ)) := by
    simp only [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    push_cast; ring
  rw [hexp, mul_comm]

lemma qSeqState_expand {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    ∀ {L : ℕ} (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℂ) (x : ℝ),
    let V : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    ∃ b : (Fin L → Fin d) → (Fin d → ℂ),
      (∀ x' : ℝ,
        ∀ i : Fin d,
        (qSeqUnitary H W x').mulVec (fun r => if r.val = 0 then (1 : ℂ) else 0) i =
          ∑ j : Fin L → Fin d,
            Complex.exp (-Complex.I * (∑ l : Fin L, (hH.eigenvalues (j l) : ℂ)) * (x' : ℂ)) *
            b j i) := by
  intro L
  induction L with
  | zero =>
    intro W _
    refine ⟨fun _ i => (W 0).mulVec (fun r => if r.val = 0 then (1 : ℂ) else 0) i, ?_⟩
    intro x' i
    simp [qSeqUnitary]
  | succ L' ih =>
    intro W x
    set V : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    obtain ⟨b, hb⟩ := ih (fun l => W l.castSucc) x
    set Wtop := W (Fin.last (L' + 1)) * V
    refine ⟨fun j i =>
      Wtop i (j (Fin.last L')) *
        ∑ m : Fin d, star (V m (j (Fin.last L'))) * b (fun l => j l.castSucc) m, ?_⟩
    intro x' i
    rw [qSeqUnitary, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qEncode_spectral H hH x']
    have hstep :
        (W (Fin.last (L' + 1))).mulVec ((V * Matrix.diagonal
            (fun a => Complex.exp (-Complex.I * (x' : ℂ) * (hH.eigenvalues a : ℂ))) * Vᴴ).mulVec
          ((qSeqUnitary H (fun l => W l.castSucc) x').mulVec
            (fun r => if r.val = 0 then (1 : ℂ) else 0))) i =
        ∑ a : Fin d,
          Wtop i a *
          Complex.exp (-Complex.I * (x' : ℂ) * (hH.eigenvalues a : ℂ)) *
          ∑ m : Fin d, star (V m a) *
            ((qSeqUnitary H (fun l => W l.castSucc) x').mulVec
              (fun r => if r.val = 0 then (1 : ℂ) else 0) m) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      have hWtop : W (Fin.last (L' + 1)) * (V * Matrix.diagonal
            (fun a => Complex.exp (-Complex.I * (x' : ℂ) * (hH.eigenvalues a : ℂ)))) =
          Wtop * Matrix.diagonal
            (fun a => Complex.exp (-Complex.I * (x' : ℂ) * (hH.eigenvalues a : ℂ))) := by
        simp [Wtop, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, hWtop]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Finset.mul_sum]
    rw [hstep]
    simp_rw [hb x']
    conv_rhs =>
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (L' + 1) => Fin d) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Fin.sum_univ_castSucc, Fin.snocEquiv, Equiv.coe_fn_mk,
      Fin.snoc_last, Fin.snoc_castSucc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp :
        Complex.exp (-Complex.I * (x' : ℂ) * (hH.eigenvalues a : ℂ)) *
        Complex.exp (-Complex.I * (∑ l : Fin L', (hH.eigenvalues (j' l) : ℂ)) * (x' : ℂ)) =
        Complex.exp (-Complex.I *
          (∑ l : Fin L', (hH.eigenvalues (j' l) : ℂ) + (hH.eigenvalues a : ℂ)) * (x' : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [← hexp, ← Finset.mul_sum]
    ring

theorem prove_claim_2 : claim_2 := by
  intro d L hd hL H hH W _ M hM Ω
  obtain ⟨b, hb⟩ := qSeqState_expand H hH W 0
  set fpair : (Fin L → Fin d) × (Fin L → Fin d) → ℝ :=
    fun p => (∑ l : Fin L, hH.eigenvalues (p.1 l)) - (∑ l : Fin L, hH.eigenvalues (p.2 l))
  have hΩ_eq : Ω = Finset.univ.image fpair := rfl
  constructor
  · rw [hΩ_eq, Finset.mem_image]
    refine ⟨(fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩), Finset.mem_univ _, ?_⟩
    simp [fpair]
  constructor
  · intro ω hω
    rw [hΩ_eq, Finset.mem_image] at hω ⊢
    obtain ⟨⟨k, j⟩, _, rfl⟩ := hω
    exact ⟨(j, k), Finset.mem_univ _, by simp [fpair]⟩
  · set a : (Fin L → Fin d) × (Fin L → Fin d) → ℂ :=
      fun p => dotProduct (star (b p.1)) (M.mulVec (b p.2))
    have ha_symm : ∀ k j, star (a (k, j)) = a (j, k) := by
      intro k j
      simp only [a, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hMrs : star (M s r) = M r s := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq r) s
      rw [hMrs]
      ring
    let c : ℝ → ℂ := fun ω => ∑ p ∈ Finset.univ.filter (fun p => fpair p = ω), a p
    refine ⟨c, ?_, ?_⟩
    · intro ω _
      change ∑ p ∈ Finset.univ.filter (fun p => fpair p = ω), a p =
        star (∑ p ∈ Finset.univ.filter (fun p => fpair p = -ω), a p)
      rw [star_sum]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simp only [fpair] at hp ⊢
        linarith
      · intro p1 _ p2 _ hp
        cases p1; cases p2
        simp only [Prod.mk.injEq] at hp
        exact Prod.ext hp.2 hp.1
      · intro ⟨k, j⟩ hq
        refine ⟨(j, k), ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fpair] at hq ⊢
        linarith
      · intro ⟨k, j⟩ _
        exact (ha_symm j k).symm
    · intro x
      rw [qUnivariateModel, dot_hermitian_real M hM]
      let lam : (Fin L → Fin d) → ℝ := fun j => ∑ l : Fin L, hH.eigenvalues (j l)
      have hbx : (qSeqUnitary H W x).mulVec (fun r => if r.val = 0 then (1 : ℂ) else 0) =
          fun i => ∑ j : Fin L → Fin d,
            Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j i := by
        funext i
        simpa [lam, Complex.ofReal_sum] using hb x i
      rw [hbx, dot_expand_fourier M b lam x]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin L → Fin d) × (Fin L → Fin d))))
        (t := Ω)
        (g := fpair)
        (fun p _ => Finset.mem_image_of_mem fpair (Finset.mem_univ p))
        (fun p => a p * Complex.exp (Complex.I * (fpair p : ℂ) * (x : ℂ)))
      have hlam_eq : ∀ p, lam p.1 - lam p.2 = fpair p := fun _ => rfl
      simp_rw [hlam_eq]
      rw [← hfib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]

-- Proof of claim_3 (Section 2.1)

lemma qSingleQubitExt_fourier {d_env : ℕ} (hd : 0 < d_env)
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
    (W1 W2 : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ)
    (M : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ) (hM : M.IsHermitian) :
    let e0 : Fin 2 × Fin d_env → ℂ := fun p => if p.1.val = 0 ∧ p.2.val = 0 then 1 else 0
    let f : ℝ → ℝ := fun x =>
      let U := W2 * qSingleQubitExtEncode H x * W1
      (dotProduct (star (U.mulVec e0)) (M.mulVec (U.mulVec e0))).re
    ∃ c : Fin 2 × Fin 2 → ℂ,
      (∀ k j, star (c (k, j)) = c (j, k)) ∧
      ∀ x : ℝ, (f x : ℂ) =
        ∑ k : Fin 2, ∑ j : Fin 2,
          c (k, j) * Complex.exp (Complex.I * ((hH.eigenvalues k - hH.eigenvalues j : ℝ) : ℂ) * (x : ℂ)) := by
  intro e0 f
  set V : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  set Vt : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ :=
    Matrix.of fun p q => V p.1 q.1 * if p.2 = q.2 then (1 : ℂ) else 0
  set γ : Fin 2 × Fin d_env → ℂ := (Vtᴴ * W1).mulVec e0
  set M' : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ := Vtᴴ * W2ᴴ * M * W2 * Vt
  have hM' : M'.IsHermitian := by
    show (Vtᴴ * W2ᴴ * M * W2 * Vt)ᴴ = Vtᴴ * W2ᴴ * M * W2 * Vt
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hM.eq]
  let c : Fin 2 × Fin 2 → ℂ := fun p =>
    ∑ r : Fin d_env, ∑ s : Fin d_env, star (γ (p.1, r)) * M' (p.1, r) (p.2, s) * γ (p.2, s)
  refine ⟨c, ?_, ?_⟩
  · intro k j
    simp only [c, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    have hM'eq : star (M' (k, r) (j, s)) = M' (j, s) (k, r) := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM'.eq (j, s)) (k, r)
    rw [hM'eq]
    ring
  · intro x
    have hS : qSingleQubitExtEncode H x =
        Vt * Matrix.diagonal (fun p : Fin 2 × Fin d_env =>
          Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues p.1 : ℂ))) * Vtᴴ := by
      ext p q
      have hsp := congr_fun (congr_fun (qEncode_spectral H hH x) p.1) q.1
      rw [qSingleQubitExtEncode, Matrix.of_apply, hsp, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Vt, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases hpq : p.2 = q.2
      · rw [hpq]
        simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single q.2]
        · simp [V, Matrix.IsHermitian.eigenvectorUnitary_apply]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [if_neg hpq, mul_zero]
        refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_).symm
        by_cases hpb : p.2 = b
        · rw [hpb] at hpq ⊢; simp [hpq, Ne.symm hpq]
        · simp [hpb]
    set dvec : Fin 2 × Fin d_env → ℂ := fun p =>
      Complex.exp (-Complex.I * (x : ℂ) * (hH.eigenvalues p.1 : ℂ))
    have hψ : (W2 * qSingleQubitExtEncode H x * W1).mulVec e0 =
        (W2 * Vt).mulVec (fun p => dvec p * γ p) := by
      rw [hS]
      calc (W2 * (Vt * Matrix.diagonal dvec * Vtᴴ) * W1).mulVec e0
          = (W2 * Vt).mulVec ((Matrix.diagonal dvec).mulVec ((Vtᴴ * W1).mulVec e0)) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = (W2 * Vt).mulVec (fun p => dvec p * γ p) := by
            congr 1; funext p; simp [Matrix.mulVec_diagonal, γ]
    have hdot :
        dotProduct (star ((W2 * qSingleQubitExtEncode H x * W1).mulVec e0))
          (M.mulVec ((W2 * qSingleQubitExtEncode H x * W1).mulVec e0)) =
        ∑ k : Fin 2, ∑ j : Fin 2,
          c (k, j) *
            Complex.exp (Complex.I * ((hH.eigenvalues k - hH.eigenvalues j : ℝ) : ℂ) * (x : ℂ)) := by
      rw [hψ]
      set u : Fin 2 × Fin d_env → ℂ := fun p => dvec p * γ p
      have hpull : dotProduct (star ((W2 * Vt).mulVec u)) (M.mulVec ((W2 * Vt).mulVec u)) =
          dotProduct (star u) (M'.mulVec u) := by
        have hM'eq : M' = (W2 * Vt)ᴴ * M * (W2 * Vt) := by
          simp [M', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hM'eq]
        exact dot_hermitian_pull (W2 * Vt) M u
      rw [hpull]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, u, star_mul', Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext k
        arg 2; ext r
        rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => ?_
      have hexp : star (dvec (k, r)) * dvec (j, s) =
          Complex.exp (Complex.I * ((hH.eigenvalues k - hH.eigenvalues j : ℝ) : ℂ) * (x : ℂ)) := by
        simp only [dvec, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        push_cast
        ring
      rw [← hexp]
      ring
    dsimp only [f]
    rw [dot_hermitian_real M hM, hdot]

theorem prove_claim_3 : claim_3 := by
  intro d_env hd H hH W1 W2 _ _ _ _ M hM γ e0 f
  obtain ⟨c, hcs, hf⟩ := qSingleQubitExt_fourier hd H hH W1 W2 M hM
  have hf_eq : ∀ x : ℝ, f x =
      (c (0, 0) + c (1, 1)).re +
      2 * (c (0, 1) * Complex.exp (Complex.I * ((hH.eigenvalues 0 - hH.eigenvalues 1 : ℝ) : ℂ) * (x : ℂ))).re := by
    intro x
    have hfx := congr_arg Complex.re (hf x)
    simp only [Complex.ofReal_re, Fin.sum_univ_two, sub_self, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, Complex.add_re] at hfx
    have hconj :
        c (1, 0) * Complex.exp (Complex.I * ((hH.eigenvalues 1 - hH.eigenvalues 0 : ℝ) : ℂ) * (x : ℂ)) =
        star (c (0, 1) * Complex.exp (Complex.I * ((hH.eigenvalues 0 - hH.eigenvalues 1 : ℝ) : ℂ) * (x : ℂ))) := by
      rw [star_mul', ← hcs 0 1, RCLike.star_def, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj, RCLike.star_def, Complex.conj_re] at hfx
    show f x = _
    have hfx' : f x = _ := hfx
    rw [hfx']
    simp only [Complex.add_re]
    ring
  set Δ : ℝ := hH.eigenvalues 0 - hH.eigenvalues 1
  set z : ℂ := if Δ ≥ 0 then c (0, 1) else star (c (0, 1))
  have hΔ : 2 * γ = |Δ| := by
    simp only [γ, Δ]; ring
  have hre_eq : ∀ x : ℝ,
      (c (0, 1) * Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ))).re =
      (z * Complex.exp (Complex.I * ((2 * γ * x : ℝ) : ℂ))).re := by
    intro x
    by_cases hsign : Δ ≥ 0
    · simp only [z, if_pos hsign, hΔ, abs_of_nonneg hsign]
      congr 2; push_cast; ring
    · simp only [z, if_neg hsign, hΔ, abs_of_neg (lt_of_not_ge hsign)]
      have : (star (c (0, 1)) * Complex.exp (Complex.I * ((-Δ * x : ℝ) : ℂ))) =
          star (c (0, 1) * Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ))) := by
        rw [star_mul', RCLike.star_def, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      rw [this, RCLike.star_def, Complex.conj_re]
  refine ⟨2 * ‖z‖, Real.pi / 2 + Complex.arg z, (c (0, 0) + c (1, 1)).re, ?_⟩
  intro x
  rw [hf_eq x, hre_eq x]
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    simpa [mul_comm Complex.I] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hprod : (z * Complex.exp (Complex.I * ((2 * γ * x : ℝ) : ℂ))).re =
      ‖z‖ * Real.cos (2 * γ * x + Complex.arg z) := by
    conv_lhs => rw [hz]
    rw [mul_assoc, ← Complex.exp_add]
    have hsum : Complex.I * (Complex.arg z : ℂ) + Complex.I * ((2 * γ * x : ℝ) : ℂ) =
        ((2 * γ * x + Complex.arg z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
  rw [hprod]
  have hsin : Real.sin (2 * γ * x + (Real.pi / 2 + Complex.arg z)) =
      Real.cos (2 * γ * x + Complex.arg z) := by
    rw [show 2 * γ * x + (Real.pi / 2 + Complex.arg z) =
        (2 * γ * x + Complex.arg z) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  rw [hsin]
  ring

-- Proof of claim_4 (Section 2.2, parallel Pauli encodings)

lemma pauli_hermitian (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : isPauliMat σ) :
    σ.IsHermitian := by
  rcases hσ with rfl | rfl | rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply, Complex.conj_I]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma pauli_diag_exists (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : isPauliMat σ) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V * pauliZ * Vᴴ = σ := by
  rcases hσ with rfl | rfl | rfl
  · let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hs2 : s * s = (1 / 2 : ℂ) := by
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      have hc := congr_arg (fun t : ℝ => (t : ℂ)) this
      simpa [s] using hc
    have hsc : (starRingEnd ℂ) s = s := by simp [s, Complex.conj_ofReal]
    refine ⟨!![s, s; s, -s], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc] <;>
        linear_combination 2 * hs2
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc] <;>
        linear_combination 2 * hs2
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc] <;>
        linear_combination 2 * hs2
  · let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hs2 : s * s = (1 / 2 : ℂ) := by
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      have hc := congr_arg (fun t : ℝ => (t : ℂ)) this
      simpa [s] using hc
    have hsc : (starRingEnd ℂ) s = s := by simp [s, Complex.conj_ofReal]
    refine ⟨!![s, s; Complex.I * s, -Complex.I * s], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc,
          Complex.conj_I, hs2,
          show Complex.I * s * (Complex.I * s) = -(s * s) by
            rw [mul_mul_mul_comm, Complex.I_mul_I]; ring] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsc,
          Complex.conj_I, hs2,
          show Complex.I * s * (Complex.I * s) = -(s * s) by
            rw [mul_mul_mul_comm, Complex.I_mul_I]; ring] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hsc, Complex.conj_I, hs2,
          show Complex.I * s * (Complex.I * s) = -(s * s) by
            rw [mul_mul_mul_comm, Complex.I_mul_I]; ring] <;>
        (try rw [show s * (Complex.I * s) = Complex.I * (s * s) by ring]) <;>
        (try rw [mul_assoc Complex.I s s]) <;>
        simp only [hs2] <;> ring
  · refine ⟨1, by simp, by simp, by simp⟩

lemma pauliZ_encode (x : ℝ) :
    qEncode ((1 / 2 : ℂ) • pauliZ) x =
      Matrix.diagonal (fun b : Fin 2 =>
        Complex.exp (-Complex.I * (x : ℂ) * if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) := by
  have hd : (1 / 2 : ℂ) • pauliZ =
      Matrix.diagonal (fun b : Fin 2 => if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [qEncode, hd, ← Matrix.diagonal_smul, mat_exp_diagonal_complex]
  rfl

lemma bool_sum_half_range (r : ℕ) (b : Fin r → Fin 2) :
    ∃ p : ℕ, p ≤ r ∧
      (∑ q : Fin r, if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = (p : ℝ) - (r : ℝ) / 2 := by
  set S : Finset (Fin r) := Finset.univ.filter (fun q => b q = 0)
  refine ⟨S.card, ?_, ?_⟩
  · calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by simp
  · have hsplit :
        ∑ q : Fin r, (if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
        (∑ q ∈ S, (1 / 2 : ℝ)) + (∑ q ∈ Sᶜ, -(1 / 2 : ℝ)) := by
      have := (Finset.sum_add_sum_compl S
        (fun q : Fin r => if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))).symm
      rw [this]
      congr 1
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq]
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : S.card + Sᶜ.card = r := by
      have := Finset.card_add_card_compl S
      simpa using this
    have hcast : (Sᶜ.card : ℝ) = (r : ℝ) - (S.card : ℝ) := by
      have : (S.card : ℝ) + (Sᶜ.card : ℝ) = (r : ℝ) := by exact_mod_cast hcard
      linarith
    rw [hcast]
    ring

lemma exists_bool_sum_half (r p : ℕ) (hp : p ≤ r) :
    ∃ b : Fin r → Fin 2,
      (∑ q : Fin r, if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = (p : ℝ) - (r : ℝ) / 2 := by
  let b : Fin r → Fin 2 := fun q => if q.val < p then 0 else 1
  refine ⟨b, ?_⟩
  set S : Finset (Fin r) := Finset.univ.filter (fun q => q.val < p)
  have hScard : S.card = p := by
    have : S.card = (Finset.range p).card := by
      refine Finset.card_bij (fun q _ => q.val) ?_ ?_ ?_
      · intro q hq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact Finset.mem_range.mpr hq
      · intro q1 _ q2 _ h; exact Fin.ext h
      · intro m hm
        have hmp : m < p := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmp hp⟩, by simp [S, hmp], rfl⟩
    rw [this, Finset.card_range]
  have hsplit :
      ∑ q : Fin r, (if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      (∑ q ∈ S, (1 / 2 : ℝ)) + (∑ q ∈ Sᶜ, -(1 / 2 : ℝ)) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [b, hq]
    · refine Finset.sum_congr rfl fun q hq => ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [b, hq]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hScard]
  have hcard : p + Sᶜ.card = r := by
    have := Finset.card_add_card_compl S
    rw [hScard] at this
    simpa using this
  have hcast : (Sᶜ.card : ℝ) = (r : ℝ) - (p : ℝ) := by
    have : (p : ℝ) + (Sᶜ.card : ℝ) = (r : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcast]
  ring

theorem prove_claim_4 : claim_4 := by
  intro r σ hσ
  have hdiag : ∀ q : Fin r, ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V * pauliZ * Vᴴ = σ q :=
    fun q => pauli_diag_exists (σ q) (hσ q)
  choose V hV1 hV2 hVσ using hdiag
  let Vt : Matrix (Fin r → Fin 2) (Fin r → Fin 2) ℂ :=
    Matrix.of fun j k => ∏ q : Fin r, V q (j q) (k q)
  have ⟨hVt1, hVt2⟩ := prod_mat_unitary V hV1 hV2
  let dval : (Fin r → Fin 2) → ℝ :=
    fun b => ∑ q : Fin r, if b q = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  have hHdiag : pauliParHam σ =
      Vt * Matrix.diagonal (fun b => (dval b : ℂ)) * Vtᴴ := by
    ext j k
    rw [pauliParHam, Matrix.of_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Vt, Matrix.of_apply, star_prod]
    have hsum :
        ∑ a : Fin r → Fin 2,
          (∏ q : Fin r, V q (j q) (a q)) * (dval a : ℂ) *
          (∏ q : Fin r, star (V q (k q) (a q))) =
        ∑ q : Fin r, ∑ a : Fin r → Fin 2,
          ∏ q' : Fin r,
            if q' = q then
              V q' (j q') (a q') *
                (if a q' = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
                star (V q' (k q') (a q'))
            else
              V q' (j q') (a q') * star (V q' (k q') (a q')) := by
      have hdcast : ∀ a : Fin r → Fin 2, (dval a : ℂ) =
          ∑ q : Fin r, if a q = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
        intro a; simp only [dval, Complex.ofReal_sum]; congr 1; ext q; split_ifs <;> simp
      simp_rw [hdcast, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
      have hterm :
          (∏ q' : Fin r,
            if q' = q then
              V q' (j q') (a q') *
                (if a q' = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
                star (V q' (k q') (a q'))
            else
              V q' (j q') (a q') * star (V q' (k q') (a q'))) =
          (if a q = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
          ∏ q' : Fin r, V q' (j q') (a q') * star (V q' (k q') (a q')) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun q' => V q' (j q') (a q') * star (V q' (k q') (a q'))) (Finset.mem_univ q)]
        have hrest :
            ∏ q' ∈ Finset.univ.erase q,
              (if q' = q then
                V q' (j q') (a q') *
                  (if a q' = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
                  star (V q' (k q') (a q'))
              else
                V q' (j q') (a q') * star (V q' (k q') (a q'))) =
            ∏ q' ∈ Finset.univ.erase q,
              V q' (j q') (a q') * star (V q' (k q') (a q')) := by
          refine Finset.prod_congr rfl fun q' hq' => ?_
          rw [if_neg (Finset.ne_of_mem_erase hq')]
        rw [if_pos rfl, hrest]
        ring
      rw [hterm, Finset.prod_mul_distrib]
      ring
    rw [hsum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(Fintype.prod_sum fun q' b =>
      if q' = q then
        V q' (j q') b *
          (if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
          star (V q' (k q') b)
      else
        V q' (j q') b * star (V q' (k q') b)).symm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    have hq_eq :
        ∑ b : Fin 2, V q (j q) b *
          (if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * star (V q (k q) b) =
        (1 / 2 : ℂ) * σ q (j q) (k q) := by
      have := congr_fun (congr_fun (hVσ q) (j q)) (k q)
      have hs : (1 / 2 : ℂ) * (V q * pauliZ * (V q)ᴴ) (j q) (k q) =
          (1 / 2 : ℂ) * σ q (j q) (k q) := by rw [this]
      rw [← hs]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      norm_num
      ring
    have hother :
        ∏ q' ∈ Finset.univ.erase q,
          ∑ b : Fin 2,
            (if q' = q then
              V q' (j q') b *
                (if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
                star (V q' (k q') b)
            else
              V q' (j q') b * star (V q' (k q') b)) =
        ∏ q' ∈ Finset.univ.erase q, if j q' = k q' then (1 : ℂ) else 0 := by
      refine Finset.prod_congr rfl fun q' hq' => ?_
      have hne : q' ≠ q := Finset.ne_of_mem_erase hq'
      simp_rw [if_neg hne]
      have := congr_fun (congr_fun (hV2 q') (j q')) (k q')
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hq_simp :
        ∑ b : Fin 2, (if q = q then
          V q (j q) b * (if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * star (V q (k q) b)
        else V q (j q) b * star (V q (k q) b)) =
        ∑ b : Fin 2, V q (j q) b * (if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
          star (V q (k q) b) := by simp
    rw [hq_simp, hq_eq, hother]
  constructor
  · intro x
    have hexp_par :
        NormedSpace.exp ((-Complex.I * (x : ℂ)) • pauliParHam σ) =
        Vt * Matrix.diagonal
          (fun a => Complex.exp (-Complex.I * (x : ℂ) * (dval a : ℂ))) * Vtᴴ := by
      rw [hHdiag]
      have hsmul :
          (-Complex.I * (x : ℂ)) • (Vt * Matrix.diagonal (fun a => (dval a : ℂ)) * Vtᴴ) =
          Vt * Matrix.diagonal (fun a => -Complex.I * (x : ℂ) * (dval a : ℂ)) * Vtᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        rfl
      rw [hsmul, mat_exp_unitary_conj Vt _ hVt1 hVt2, mat_exp_diagonal_complex]
    rw [hexp_par]
    ext j k
    rw [qProdEncode, Matrix.of_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Vt, Matrix.of_apply, star_prod]
    have hlhs :
        ∏ q : Fin r, qEncode ((1 / 2 : ℂ) • σ q) x (j q) (k q) =
        ∏ q : Fin r, ∑ b : Fin 2,
          V q (j q) b *
          Complex.exp (-Complex.I * (x : ℂ) * if b = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
          star (V q (k q) b) := by
      refine Finset.prod_congr rfl fun q _ => ?_
      have hq : qEncode ((1 / 2 : ℂ) • σ q) x =
          V q * qEncode ((1 / 2 : ℂ) • pauliZ) x * (V q)ᴴ := by
        rw [qEncode, qEncode, ← hVσ q]
        have : (-Complex.I * (x : ℂ)) • ((1 / 2 : ℂ) • (V q * pauliZ * (V q)ᴴ)) =
            V q * ((-Complex.I * (x : ℂ)) • ((1 / 2 : ℂ) • pauliZ)) * (V q)ᴴ := by
          simp [Matrix.smul_mul, Matrix.mul_smul]
        rw [this, mat_exp_unitary_conj (V q) _ (hV1 q) (hV2 q)]
      rw [hq, pauliZ_encode]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlhs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdexp :
        Complex.exp (-Complex.I * (x : ℂ) * (dval a : ℂ)) =
        ∏ q : Fin r,
          Complex.exp (-Complex.I * (x : ℂ) * if a q = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) := by
      have : (dval a : ℂ) = ∑ q : Fin r, if a q = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
        simp only [dval, Complex.ofReal_sum]; congr 1; funext q; split_ifs <;> simp
      rw [this, Finset.mul_sum, Complex.exp_sum]
    rw [hdexp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  · have hH : (pauliParHam σ).IsHermitian := by
      show (pauliParHam σ)ᴴ = pauliParHam σ
      rw [hHdiag]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2
    have hchar : (pauliParHam σ).charpoly =
        ∏ a : Fin r → Fin 2, (Polynomial.X - Polynomial.C (dval a : ℂ)) := by
      rw [hHdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVt1, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    have hroots : ∀ μ : ℝ, (∃ j : Fin r → Fin 2, hH.eigenvalues j = μ) ↔
        ∃ a : Fin r → Fin 2, dval a = μ := by
      intro μ
      have hcp := hH.charpoly_eq.symm.trans hchar
      have hev := congr_arg (fun P => Polynomial.eval (μ : ℂ) P = 0) hcp
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Complex.ofReal_inj] at hev
      have hev' : (∃ j : Fin r → Fin 2, μ = hH.eigenvalues j) ↔
          (∃ a : Fin r → Fin 2, μ = dval a) := by
        simpa [Complex.ofReal_inj] using hev
      simp_rw [eq_comm (a := μ)] at hev'
      exact hev'
    have heig : ∀ μ : ℝ, (∃ j : Fin r → Fin 2, hH.eigenvalues j = μ) ↔
        ∃ p : ℕ, p ≤ r ∧ μ = (p : ℝ) - (r : ℝ) / 2 := by
      intro μ
      rw [hroots μ]
      constructor
      · rintro ⟨a, rfl⟩
        exact bool_sum_half_range r a
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨a, ha⟩ := exists_bool_sum_half r p hp
        exact ⟨a, ha⟩
    refine ⟨hH, heig, ?_⟩
    intro ω
    constructor
    · rintro ⟨j, k, rfl⟩
      obtain ⟨p, hp, hp_eq⟩ := (heig (hH.eigenvalues j)).mp ⟨j, rfl⟩
      obtain ⟨q, hq, hq_eq⟩ := (heig (hH.eigenvalues k)).mp ⟨k, rfl⟩
      refine ⟨(p : ℤ) - (q : ℤ), by omega, by omega, ?_⟩
      rw [hp_eq, hq_eq]
      push_cast
      ring
    · rintro ⟨n, hn1, hn2, rfl⟩
      have hex : ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ (p : ℤ) - (q : ℤ) = n := by
        by_cases h0 : 0 ≤ n
        · exact ⟨n.toNat, 0, by omega, by omega, by omega⟩
        · exact ⟨0, (-n).toNat, by omega, by omega, by omega⟩
      obtain ⟨p, q, hp, hq, hpq⟩ := hex
      obtain ⟨j, hj⟩ := (heig ((p : ℝ) - (r : ℝ) / 2)).mpr ⟨p, hp, rfl⟩
      obtain ⟨k, hk⟩ := (heig ((q : ℝ) - (r : ℝ) / 2)).mpr ⟨q, hq, rfl⟩
      refine ⟨j, k, ?_⟩
      rw [hj, hk]
      have : (p : ℝ) - (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq
      linarith

-- Proof of claim_5 (Section 2.2, sequential Pauli encodings)

lemma seq_pauli_state_expand {d_env : ℕ} :
    ∀ {L : ℕ} (σ : Fin L → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ q, isPauliMat (σ q)) →
    ∀ (W : Fin (L + 1) → Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ),
    let e0 : Fin 2 × Fin d_env → ℂ := fun p => if p.1.val = 0 ∧ p.2.val = 0 then 1 else 0
    ∃ b : (Fin L → Fin 2) → (Fin 2 × Fin d_env → ℂ),
      ∀ x : ℝ, ∀ p : Fin 2 × Fin d_env,
        (qSeqExtUnitary σ W x).mulVec e0 p =
          ∑ j : Fin L → Fin 2,
            Complex.exp (-Complex.I *
              (∑ l : Fin L, if j l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) *
            b j p := by
  intro L
  induction L with
  | zero =>
    intro σ _ W e0
    refine ⟨fun _ p => (W 0).mulVec e0 p, ?_⟩
    intro x p
    simp [qSeqExtUnitary]
  | succ L' ih =>
    intro σ hσ W e0
    obtain ⟨b, hb⟩ := ih (fun l => σ l.castSucc) (fun l => hσ l.castSucc) (fun l => W l.castSucc)
    obtain ⟨V, hV1, hV2, hVσ⟩ := pauli_diag_exists (σ (Fin.last L')) (hσ (Fin.last L'))
    set Vt : Matrix (Fin 2 × Fin d_env) (Fin 2 × Fin d_env) ℂ :=
      Matrix.of fun p q => V p.1 q.1 * if p.2 = q.2 then (1 : ℂ) else 0
    set Wtop := W (Fin.last (L' + 1)) * Vt
    refine ⟨fun j p =>
      ∑ r : Fin d_env,
        Wtop p (j (Fin.last L'), r) *
        ∑ m : Fin 2 × Fin d_env,
          star (Vt m (j (Fin.last L'), r)) * b (fun l => j l.castSucc) m, ?_⟩
    intro x p
    have hS : qSingleQubitExtEncode ((1 / 2 : ℂ) • σ (Fin.last L')) x =
        Vt * Matrix.diagonal (fun q : Fin 2 × Fin d_env =>
          Complex.exp (-Complex.I * (x : ℂ) * if q.1 = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) *
        Vtᴴ := by
      have hq : qEncode ((1 / 2 : ℂ) • σ (Fin.last L')) x =
          V * Matrix.diagonal (fun a : Fin 2 =>
            Complex.exp (-Complex.I * (x : ℂ) * if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) *
          Vᴴ := by
        rw [qEncode, ← hVσ]
        have : (-Complex.I * (x : ℂ)) • ((1 / 2 : ℂ) • (V * pauliZ * Vᴴ)) =
            V * ((-Complex.I * (x : ℂ)) • ((1 / 2 : ℂ) • pauliZ)) * Vᴴ := by
          simp [Matrix.smul_mul, Matrix.mul_smul]
        rw [this, mat_exp_unitary_conj V _ hV1 hV2]
        have hdd : (-Complex.I * (x : ℂ)) • ((1 / 2 : ℂ) • pauliZ) =
            Matrix.diagonal (fun a : Fin 2 =>
              -Complex.I * (x : ℂ) * if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
        rw [hdd, mat_exp_diagonal_complex]
      ext u v
      rw [qSingleQubitExtEncode, Matrix.of_apply, hq, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Vt, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases huv : u.2 = v.2
      · rw [huv]
        simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single v.2]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [if_neg huv, mul_zero]
        refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ => ?_).symm
        by_cases hub : u.2 = b'
        · rw [hub] at huv ⊢; simp [huv, Ne.symm huv]
        · simp [hub]
    change (W (Fin.last (L' + 1)) * qSingleQubitExtEncode ((1 / 2 : ℂ) • σ (Fin.last L')) x *
        qSeqExtUnitary (fun l => σ l.castSucc) (fun l => W l.castSucc) x).mulVec e0 p = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hWtop : W (Fin.last (L' + 1)) * (Vt * Matrix.diagonal (fun q : Fin 2 × Fin d_env =>
          Complex.exp (-Complex.I * (x : ℂ) * if q.1 = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)))) =
        Wtop * Matrix.diagonal (fun q : Fin 2 × Fin d_env =>
          Complex.exp (-Complex.I * (x : ℂ) * if q.1 = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) := by
      simp [Wtop, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, hWtop]
    have hbm : (qSeqExtUnitary (fun l => σ l.castSucc) (fun l => W l.castSucc) x).mulVec e0 =
        fun m => ∑ j : Fin L' → Fin 2,
          Complex.exp (-Complex.I *
            (∑ l : Fin L', if j l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) *
          b j m := funext (hb x)
    rw [hbm]
    conv_lhs =>
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (L' + 1) => Fin 2) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.snocEquiv,
      Equiv.coe_fn_mk, Fin.snoc_last, Fin.snoc_castSucc]
    have hsw :
        ∑ r : Fin d_env, ∑ m : Fin 2 × Fin d_env, ∑ j' : Fin L' → Fin 2,
          Wtop p (a, r) *
            Complex.exp (-Complex.I * (x : ℂ) * if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
            (star (Vt m (a, r)) *
              (Complex.exp (-Complex.I *
                (∑ l : Fin L', if j' l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) *
              b j' m)) =
        ∑ j' : Fin L' → Fin 2, ∑ r : Fin d_env, ∑ m : Fin 2 × Fin d_env,
          Wtop p (a, r) *
            Complex.exp (-Complex.I * (x : ℂ) * if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
            (star (Vt m (a, r)) *
              (Complex.exp (-Complex.I *
                (∑ l : Fin L', if j' l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) *
              b j' m)) := by
      calc ∑ r : Fin d_env, ∑ m : Fin 2 × Fin d_env, ∑ j' : Fin L' → Fin 2, _
          = ∑ r : Fin d_env, ∑ j' : Fin L' → Fin 2, ∑ m : Fin 2 × Fin d_env, _ :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hcexp_eq : ∀ j' : Fin L' → Fin 2,
        (∑ i : Fin L', (-Complex.I * if j' i = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) =
        (-Complex.I * ∑ l : Fin L', if j' l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ) :=
      fun j' => by rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hcexp_eq]
    rw [hsw]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun m _ => ?_
    have hexp :
        Complex.exp (-Complex.I * (x : ℂ) * if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
        Complex.exp (-Complex.I *
          (∑ l : Fin L', if j' l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) =
        Complex.exp (-Complex.I *
          ((∑ l : Fin L', if j' l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) +
            if a = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← hexp]; ring

theorem prove_claim_5 : claim_5 := by
  intro r hr σ hσ
  constructor
  · intro ω
    constructor
    · rintro ⟨k, j, rfl⟩
      obtain ⟨p, hp, hp_eq⟩ := bool_sum_half_range r (fun l => if k l then 0 else 1)
      obtain ⟨q, hq, hq_eq⟩ := bool_sum_half_range r (fun l => if j l then 0 else 1)
      have hk : (∑ l : Fin r, if k l then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          (p : ℝ) - (r : ℝ) / 2 := by
        rw [← hp_eq]; refine Finset.sum_congr rfl fun l _ => by cases k l <;> simp
      have hj : (∑ l : Fin r, if j l then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          (q : ℝ) - (r : ℝ) / 2 := by
        rw [← hq_eq]; refine Finset.sum_congr rfl fun l _ => by cases j l <;> simp
      refine ⟨(p : ℤ) - (q : ℤ), by omega, by omega, ?_⟩
      rw [hk, hj]
      push_cast
      ring
    · rintro ⟨n, hn1, hn2, rfl⟩
      have hex : ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ (p : ℤ) - (q : ℤ) = n := by
        by_cases h0 : 0 ≤ n
        · exact ⟨n.toNat, 0, by omega, by omega, by omega⟩
        · exact ⟨0, (-n).toNat, by omega, by omega, by omega⟩
      obtain ⟨p, q, hp, hq, hpq⟩ := hex
      obtain ⟨bk, hbk⟩ := exists_bool_sum_half r p hp
      obtain ⟨bj, hbj⟩ := exists_bool_sum_half r q hq
      refine ⟨fun l => decide (bk l = 0), fun l => decide (bj l = 0), ?_⟩
      have hk : (∑ l : Fin r, if decide (bk l = 0) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          (p : ℝ) - (r : ℝ) / 2 := by
        rw [← hbk]; refine Finset.sum_congr rfl fun l _ => by by_cases h : bk l = 0 <;> simp [h]
      have hj : (∑ l : Fin r, if decide (bj l = 0) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          (q : ℝ) - (r : ℝ) / 2 := by
        rw [← hbj]; refine Finset.sum_congr rfl fun l _ => by by_cases h : bj l = 0 <;> simp [h]
      rw [hk, hj]
      have : (p : ℝ) - (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq
      linarith
  · intro d_env hd W hW M hM e0 f
    obtain ⟨b, hb⟩ := seq_pauli_state_expand (d_env := d_env) σ hσ W
    let lam : (Fin r → Fin 2) → ℝ :=
      fun j => ∑ l : Fin r, if j l = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let fpair : (Fin r → Fin 2) × (Fin r → Fin 2) → ℝ := fun p => lam p.1 - lam p.2
    have hfp_int : ∀ p, ∃ n : ℤ, -(r : ℤ) ≤ n ∧ n ≤ r ∧ fpair p = (n : ℝ) := by
      intro ⟨k, j⟩
      obtain ⟨p, hp, hpe⟩ := bool_sum_half_range r k
      obtain ⟨q, hq, hqe⟩ := bool_sum_half_range r j
      refine ⟨(p : ℤ) - (q : ℤ), by omega, by omega, ?_⟩
      simp only [fpair, lam, hpe, hqe]
      push_cast
      ring
    set a : (Fin r → Fin 2) × (Fin r → Fin 2) → ℂ :=
      fun p => dotProduct (star (b p.1)) (M.mulVec (b p.2))
    have ha_symm : ∀ k j, star (a (k, j)) = a (j, k) := by
      intro k j
      simp only [a, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hMvu : star (M v u) = M u v := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq u) v
      rw [hMvu]; ring
    let c : ℤ → ℂ := fun n => ∑ p ∈ Finset.univ.filter (fun p => fpair p = (n : ℝ)), a p
    refine ⟨c, ?_, ?_⟩
    · intro n _ _
      change ∑ p ∈ Finset.univ.filter (fun p => fpair p = (n : ℝ)), a p =
        star (∑ p ∈ Finset.univ.filter (fun p => fpair p = ((-n : ℤ) : ℝ)), a p)
      rw [star_sum]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_neg] at hp ⊢
        simp only [fpair] at hp ⊢; linarith
      · intro p1 _ p2 _ hp
        cases p1; cases p2
        simp only [Prod.mk.injEq] at hp
        exact Prod.ext hp.2 hp.1
      · intro ⟨k, j⟩ hq
        refine ⟨(j, k), ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_neg] at hq ⊢
        simp only [fpair] at hq ⊢
        linarith
      · intro ⟨k, j⟩ _; exact (ha_symm j k).symm
    · intro x
      have hreal : (f x : ℂ) =
          dotProduct (star ((qSeqExtUnitary σ W x).mulVec e0)) (M.mulVec ((qSeqExtUnitary σ W x).mulVec e0)) :=
        dot_hermitian_real M hM ((qSeqExtUnitary σ W x).mulVec e0)
      rw [hreal]
      have hbx : (qSeqExtUnitary σ W x).mulVec e0 =
          fun u => ∑ j : Fin r → Fin 2,
            Complex.exp (-Complex.I * (lam j : ℂ) * (x : ℂ)) * b j u := by
        funext u
        have hlc : ∀ t : Fin r → Fin 2,
            (∑ l : Fin r, if t l = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) = (lam t : ℂ) := by
          intro t; simp only [lam, Complex.ofReal_sum]; congr 1; funext l; split_ifs <;> simp
        rw [hb x u]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlc j]
      rw [hbx, dot_expand_fourier M b lam x]
      let g : (Fin r → Fin 2) × (Fin r → Fin 2) → ℤ := fun p => (hfp_int p).choose
      have hg : ∀ p, fpair p = (g p : ℝ) := fun p => (hfp_int p).choose_spec.2.2
      have hgm : ∀ p ∈ (Finset.univ : Finset ((Fin r → Fin 2) × (Fin r → Fin 2))),
          g p ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
        intro p _
        exact Finset.mem_Icc.mpr ⟨(hfp_int p).choose_spec.1, (hfp_int p).choose_spec.2.1⟩
      have hfib := Finset.sum_fiberwise_of_maps_to hgm
        (fun p => a p * Complex.exp (Complex.I * (fpair p : ℂ) * (x : ℂ)))
      have hlam_eq : ∀ p, lam p.1 - lam p.2 = fpair p := fun _ => rfl
      simp_rw [hlam_eq]
      rw [← hfib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfset :
          Finset.univ.filter (fun p => g p = n) =
          Finset.univ.filter (fun p => fpair p = (n : ℝ)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg p]
        exact ⟨fun h => by rw [h], fun h => Int.cast_injective h⟩
      rw [hfset]
      simp only [c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]; push_cast; rfl

-- Proof of claim_6 (Section 2.3, Eq. (eq:bound))

theorem prove_claim_6 : claim_6 := by
  intro d L hd hL H hH Ω
  set fpair : (Fin L → Fin d) × (Fin L → Fin d) → ℝ :=
    fun p => (∑ l : Fin L, hH.eigenvalues (p.1 l)) - (∑ l : Fin L, hH.eigenvalues (p.2 l))
  set off : Finset ((Fin L → Fin d) × (Fin L → Fin d)) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  set diag : Finset ((Fin L → Fin d) × (Fin L → Fin d)) :=
    Finset.univ.filter (fun p => p.1 = p.2)
  have hsub : Ω.erase 0 ⊆ off.image fpair := by
    intro ω hω
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hω
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    refine Finset.mem_image.mpr ⟨p, ?_, hp⟩
    simp only [off, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    apply hne
    rw [← hp]
    simp [fpair, heq]
  have h0_mem : (0 : ℝ) ∈ Ω := by
    refine Finset.mem_image.mpr ⟨(fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩),
      Finset.mem_univ _, by simp [fpair]⟩
  have hcard_erase : Ω.card - 1 = (Ω.erase 0).card := (Finset.card_erase_of_mem h0_mem).symm
  have hoff_card : off.card + diag.card = d ^ (2 * L) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((Fin L → Fin d) × (Fin L → Fin d))))
      (p := fun p => p.1 ≠ p.2)
    have h2 : Finset.univ.filter (fun p : (Fin L → Fin d) × (Fin L → Fin d) => ¬ p.1 ≠ p.2) = diag := by
      ext p; simp [diag]
    rw [h2] at h1
    rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_add, ← two_mul]
  have hdiag_card : diag.card = d ^ L := by
    have : diag.card = (Finset.univ : Finset (Fin L → Fin d)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h (hp1.symm.trans (h.trans hp2))
      · intro k _; exact ⟨(k, k), by simp [diag], rfl⟩
    rw [this]; simp
  have hdL : 2 ≤ d ^ L := by
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ L := Nat.pow_le_pow_right (by omega) hL
  have hbound_nat : Ω.card - 1 ≤ d ^ (2 * L) - 2 := by
    rw [hcard_erase]
    calc (Ω.erase 0).card ≤ (off.image fpair).card := Finset.card_le_card hsub
      _ ≤ off.card := Finset.card_image_le
      _ = d ^ (2 * L) - diag.card := by omega
      _ = d ^ (2 * L) - d ^ L := by rw [hdiag_card]
      _ ≤ d ^ (2 * L) - 2 := Nat.sub_le_sub_left hdL _
  have hd2L : 2 ≤ d ^ (2 * L) := by
    calc 2 ≤ d ^ L := hdL
      _ ≤ d ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hreal : ((Ω.card - 1 : ℕ) : ℝ) ≤ ((d ^ (2 * L) : ℕ) : ℝ) - 2 := by
    have hcast : ((d ^ (2 * L) - 2 : ℕ) : ℝ) = ((d ^ (2 * L) : ℕ) : ℝ) - 2 := by
      exact_mod_cast (Nat.cast_sub hd2L (R := ℝ))
    calc ((Ω.card - 1 : ℕ) : ℝ) ≤ ((d ^ (2 * L) - 2 : ℕ) : ℝ) := by exact_mod_cast hbound_nat
      _ = ((d ^ (2 * L) : ℕ) : ℝ) - 2 := hcast
  linarith

-- Proof of claim_1 (Main Universality Theorem, Section 3 & Appendix C)

lemma trig_poly_density (N : ℕ) (hN : 0 < N)
    (g : (Fin N → ℝ) → ℝ)
    (hg : MeasureTheory.MemLp g 2
      (MeasureTheory.volume.restrict
        (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : ℕ) (c : (Fin N → ℤ) → ℂ),
      (∀ n, c n = star (c (-n))) ∧
      MeasureTheory.eLpNorm
        (fun x => (∑ n ∈ Finset.univ.image (fun t : Fin N → Fin (2 * K + 1) =>
            fun l => (t l : ℤ) - (K : ℤ)),
          c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ))).re - g x)
        2
        (MeasureTheory.volume.restrict
          (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi)))
      ≤ ENNReal.ofReal ε := by
  set box2pi : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi)
  set μ : Measure (Fin N → ℝ) := MeasureTheory.volume.restrict box2pi
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbox_meas : MeasurableSet box2pi :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hμ_val : μ Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ N) := by
    simp only [μ, Measure.restrict_apply_univ, box2pi]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow h2pi_pos.le]
  have hvol_pos : (0 : ℝ) < (2 * Real.pi) ^ N := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ N) := Real.sqrt_pos.mpr hvol_pos
  -- Step 1: approximate indicator of box2pi * g by a continuous compactly supported function h
  set g0 : (Fin N → ℝ) → ℝ := box2pi.indicator g
  have hg0 : MemLp g0 2 volume := by
    rw [memLp_indicator_iff_restrict hbox_meas.nullMeasurableSet]
    exact hg
  have hε4_pos : (0 : ℝ) < ε / 4 := by linarith
  have hε4_ne : ENNReal.ofReal (ε / 4) ≠ 0 := by positivity
  obtain ⟨h, _, hh_dist, hh_cont, hh_mem⟩ :=
    hg0.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε4_ne
  have hh_dist_μ : eLpNorm (fun x => h x - g x) 2 μ ≤ ENNReal.ofReal (ε / 4) := by
    have hae' : (fun x => h x - g x) =ᵐ[μ] -(g0 - h) := by
      filter_upwards [ae_restrict_mem hbox_meas] with x hx
      simp [g0, Set.indicator_of_mem hx]
    rw [eLpNorm_congr_ae hae', eLpNorm_neg]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hh_dist
  -- Step 2: multiply h by a continuous tent cutoff vanishing on the boundary of [0, 2*pi]^N
  have hB_ex : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ box2pi, |h x| ≤ B := by
    have hcomp : IsCompact box2pi := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨B0, hB0⟩ := hcomp.exists_bound_of_continuousOn hh_cont.continuousOn
    refine ⟨max B0 1, by positivity, fun x hx => ?_⟩
    exact (hB0 x hx).trans (le_max_left _ _)
  obtain ⟨B, hB_pos, hB⟩ := hB_ex
  -- Choose δ ∈ (0, π/2) small enough that the boundary collar has tiny volume
  have hstrip_vol : ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      (μ (box2pi \ Set.pi Set.univ fun _ : Fin N => Set.Icc δ (2 * Real.pi - δ))).toReal ≤
      2 * (N : ℝ) * δ * (2 * Real.pi) ^ (N - 1) := by
    intro δ hδ0 hδpi
    set inner : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N => Set.Icc δ (2 * Real.pi - δ)
    have hsub : box2pi \ inner ⊆
        ⋃ i : Fin N,
          Set.pi Set.univ fun j : Fin N =>
            if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
            else Set.Icc (0 : ℝ) (2 * Real.pi) := by
      intro x ⟨hxbox, hxnot⟩
      simp only [inner, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, not_forall] at hxnot
      obtain ⟨i, hi⟩ := hxnot
      refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Set.mem_union, Set.mem_Icc]
        have hxi := hxbox j (Set.mem_univ j)
        by_cases hle : x j ≤ δ
        · left; exact ⟨hxi.1, hle⟩
        · right
          have : ¬ (x j ≤ 2 * Real.pi - δ) := fun h => hi ⟨le_of_not_ge hle, h⟩
          exact ⟨le_of_not_ge this, hxi.2⟩
      · simp only [if_neg hji]
        exact hxbox j (Set.mem_univ j)
    have hμ_le : μ (box2pi \ inner) ≤
        ∑ i : Fin N, volume (Set.pi Set.univ fun j : Fin N =>
          if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
          else Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      calc μ (box2pi \ inner)
          ≤ volume (box2pi \ inner) := Measure.restrict_le_self _
        _ ≤ volume (⋃ i : Fin N, Set.pi Set.univ fun j : Fin N =>
              if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
              else Set.Icc (0 : ℝ) (2 * Real.pi)) := measure_mono hsub
        _ ≤ _ := measure_iUnion_fintype_le _ _
    have hterm : ∀ i : Fin N,
        volume (Set.pi Set.univ fun j : Fin N =>
          if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
          else Set.Icc (0 : ℝ) (2 * Real.pi)) ≤
        ENNReal.ofReal (2 * δ * (2 * Real.pi) ^ (N - 1)) := by
      intro i
      rw [MeasureTheory.volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_vol : volume (Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) ≤
          ENNReal.ofReal (2 * δ) := by
        calc volume (Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi))
            ≤ volume (Set.Icc (0 : ℝ) δ) + volume (Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) :=
              measure_union_le _ _
          _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by
              simp [Real.volume_Icc]
          _ = ENNReal.ofReal (2 * δ) := by
              rw [← ENNReal.ofReal_add hδ0.le hδ0.le]; ring_nf
      have hrest_vol : ∏ j ∈ Finset.univ.erase i,
          volume (if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
                  else Set.Icc (0 : ℝ) (2 * Real.pi)) =
          ENNReal.ofReal ((2 * Real.pi) ^ (N - 1)) := by
        have : ∀ j ∈ Finset.univ.erase i,
            volume (if j = i then Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
                    else Set.Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
          intro j hj; simp [Finset.ne_of_mem_erase hj, Real.volume_Icc]
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2pi_pos.le]
      rw [if_pos rfl, hrest_vol]
      calc volume (Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) *
            ENNReal.ofReal ((2 * Real.pi) ^ (N - 1))
          ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal ((2 * Real.pi) ^ (N - 1)) :=
            mul_le_mul_of_nonneg_right hi_vol (by positivity)
        _ = ENNReal.ofReal (2 * δ * (2 * Real.pi) ^ (N - 1)) :=
            (ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ)).symm
    have hsum_le : μ (box2pi \ inner) ≤
        ENNReal.ofReal (2 * (N : ℝ) * δ * (2 * Real.pi) ^ (N - 1)) := by
      calc μ (box2pi \ inner)
          ≤ ∑ _i : Fin N, ENNReal.ofReal (2 * δ * (2 * Real.pi) ^ (N - 1)) :=
            hμ_le.trans (Finset.sum_le_sum fun i _ => hterm i)
        _ = (N : ENNReal) * ENNReal.ofReal (2 * δ * (2 * Real.pi) ^ (N - 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (2 * (N : ℝ) * δ * (2 * Real.pi) ^ (N - 1)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsum_le
  set η : ℝ := min (Real.pi / 2)
    ((ε / (4 * B)) ^ 2 / (2 * (N : ℝ) * (2 * Real.pi) ^ (N - 1) + 1))
  have hη_pos : 0 < η := by positivity
  have hη_lt_pi : η < Real.pi := by
    calc η ≤ Real.pi / 2 := min_le_left _ _
      _ < Real.pi := by linarith [Real.pi_pos]
  let bump1 (t : ℝ) : ℝ :=
    max 0 (min 1 (min ((t - η / 2) / (η / 2)) ((2 * Real.pi - η / 2 - t) / (η / 2))))
  have hbump1_cont : Continuous bump1 := by fun_prop
  have hbump1_nonneg : ∀ t, 0 ≤ bump1 t := fun _ => le_max_left _ _
  have hbump1_le_one : ∀ t, bump1 t ≤ 1 := fun _ => max_le (by norm_num) (min_le_left _ _)
  have hbump1_zero : ∀ t, t ≤ η / 2 ∨ 2 * Real.pi - η / 2 ≤ t → bump1 t = 0 := by
    intro t ht
    have hη2_pos : 0 < η / 2 := by linarith
    rcases ht with ht | ht
    · have : (t - η / 2) / (η / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη2_pos.le
      simp [bump1, le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_left _ _).trans this)))
        (le_max_left _ _)]
    · have : (2 * Real.pi - η / 2 - t) / (η / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hη2_pos.le
      simp [bump1, le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans this)))
        (le_max_left _ _)]
  have hbump1_one : ∀ t, η ≤ t → t ≤ 2 * Real.pi - η → bump1 t = 1 := by
    intro t h1 h2
    have hη2_pos : 0 < η / 2 := by linarith
    have h1' : 1 ≤ (t - η / 2) / (η / 2) := (one_le_div hη2_pos).mpr (by linarith)
    have h2' : 1 ≤ (2 * Real.pi - η / 2 - t) / (η / 2) := (one_le_div hη2_pos).mpr (by linarith)
    simp [bump1, min_eq_left (le_min h1' h2')]
  let hcut : (Fin N → ℝ) → ℝ := fun x => h x * ∏ l : Fin N, bump1 (x l)
  have hhcut_cont : Continuous hcut := by fun_prop
  set inner : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N => Set.Icc η (2 * Real.pi - η)
  set collar : Set (Fin N → ℝ) := box2pi \ inner
  have hhcut_dist : eLpNorm (fun x => hcut x - h x) 2 μ ≤ ENNReal.ofReal (ε / 4) := by
    have hpt : ∀ x ∈ box2pi, |hcut x - h x| ≤ collar.indicator (fun _ => B) x := by
      intro x hx
      by_cases hi : x ∈ inner
      · have hnotc : x ∉ collar := fun hc => hc.2 hi
        have hprod1 : ∏ l : Fin N, bump1 (x l) = 1 := by
          refine Finset.prod_eq_one fun l _ => ?_
          have hl := hi l (Set.mem_univ l)
          exact hbump1_one (x l) hl.1 hl.2
        simp [hcut, hprod1, Set.indicator_of_notMem hnotc]
      · have hc : x ∈ collar := ⟨hx, hi⟩
        rw [Set.indicator_of_mem hc]
        have hp0 : 0 ≤ ∏ l : Fin N, bump1 (x l) :=
          Finset.prod_nonneg fun l _ => hbump1_nonneg (x l)
        have hp1 : ∏ l : Fin N, bump1 (x l) ≤ 1 := by
          have hgen : ∀ s : Finset (Fin N), ∏ l ∈ s, bump1 (x l) ≤ 1 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have hs0 : 0 ≤ ∏ l ∈ s, bump1 (x l) :=
                Finset.prod_nonneg fun l _ => hbump1_nonneg (x l)
              nlinarith [hbump1_nonneg (x a), hbump1_le_one (x a)]
          exact hgen Finset.univ
        calc |hcut x - h x|
            = |h x| * |(∏ l : Fin N, bump1 (x l)) - 1| := by
              rw [show hcut x - h x = h x * ((∏ l : Fin N, bump1 (x l)) - 1) by simp only [hcut]; ring,
                abs_mul]
          _ = |h x| * (1 - ∏ l : Fin N, bump1 (x l)) := by
              rw [abs_of_nonpos (sub_nonpos.mpr hp1)]; ring
          _ ≤ B * 1 := mul_le_mul (hB x hx) (by linarith [hp0]) (by linarith [hp1]) hB_pos.le
          _ = B := mul_one B
    have hcol_meas : MeasurableSet collar :=
      hbox_meas.diff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have hle1 : eLpNorm (fun x => hcut x - h x) 2 μ ≤
        eLpNorm (collar.indicator (fun _ => B)) 2 μ := by
      refine eLpNorm_mono_ae ?_ ?_
      · exact (hhcut_cont.sub hh_cont).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hbox_meas] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        calc |hcut x - h x| ≤ collar.indicator (fun _ => B) x := hpt x hx
          _ ≤ |collar.indicator (fun _ => B) x| := le_abs_self _
    have hle2 : eLpNorm (collar.indicator (fun _ => B)) 2 μ =
        ENNReal.ofReal B * (μ collar) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_indicator_const hcol_meas.nullMeasurableSet (by norm_num) (by norm_num)]
      simp [Real.eNorm_eq_ofReal hB_pos.le]
    have hμc_fin : μ collar ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
      rw [hμ_val]; exact ENNReal.ofReal_ne_top
    have hvol_bound : (μ collar).toReal ≤ (ε / (4 * B)) ^ 2 := by
      calc (μ collar).toReal
          ≤ 2 * (N : ℝ) * η * (2 * Real.pi) ^ (N - 1) := hstrip_vol η hη_pos hη_lt_pi
        _ ≤ η * (2 * (N : ℝ) * (2 * Real.pi) ^ (N - 1) + 1) := by nlinarith
        _ ≤ ((ε / (4 * B)) ^ 2 / (2 * (N : ℝ) * (2 * Real.pi) ^ (N - 1) + 1)) *
            (2 * (N : ℝ) * (2 * Real.pi) ^ (N - 1) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (ε / (4 * B)) ^ 2 := div_mul_cancel₀ _ (by positivity)
    calc eLpNorm (fun x => hcut x - h x) 2 μ
        ≤ ENNReal.ofReal B * (μ collar) ^ (1 / 2 : ℝ) := hle1.trans_eq hle2
      _ = ENNReal.ofReal (B * Real.sqrt (μ collar).toReal) := by
          rw [ENNReal.ofReal_mul hB_pos.le, Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_toReal hμc_fin]
      _ ≤ ENNReal.ofReal (B * (ε / (4 * B))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
          calc Real.sqrt (μ collar).toReal
              ≤ Real.sqrt ((ε / (4 * B)) ^ 2) := Real.sqrt_le_sqrt hvol_bound
            _ = ε / (4 * B) := Real.sqrt_sq (by positivity)
      _ = ENNReal.ofReal (ε / 4) := by congr 1; field_simp
  -- Step 3: descend hcut (rescaled by 2π) to a continuous map on UnitAddTorus (Fin N)
  set openBox : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N => Set.Ioo (0 : ℝ) 1
  set closedSub : Set (Fin N → ℝ) :=
    Set.pi Set.univ fun _ : Fin N => Set.Icc (η / (4 * Real.pi)) (1 - η / (4 * Real.pi))
  let π : (Fin N → ℝ) → UnitAddTorus (Fin N) := fun t l => (t l : AddCircle (1 : ℝ))
  have hπ_cont : Continuous π := continuous_pi fun l =>
    QuotientAddGroup.continuous_mk.comp (continuous_apply l)
  have hπ_open : IsOpenMap π :=
    IsOpenMap.piMap (fun _ _ hU => QuotientAddGroup.isOpenMap_coe _ hU)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hπ_inj : Set.InjOn π openBox := by
    intro t1 ht1 t2 ht2 hEq
    ext l
    have hl : (t1 l : AddCircle (1 : ℝ)) = (t2 l : AddCircle (1 : ℝ)) := congr_fun hEq l
    have h1 := ht1 l (Set.mem_univ l)
    have h2 := ht2 l (Set.mem_univ l)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1)
      ⟨h1.1.le, by linarith [h1.2]⟩
      ⟨h2.1.le, by linarith [h2.2]⟩).mp hl
  let fScaled : (Fin N → ℝ) → ℂ := fun t => (hcut (fun l => 2 * Real.pi * t l) : ℂ)
  have hfScaled_cont : Continuous fScaled := Complex.continuous_ofReal.comp
    (hhcut_cont.comp (continuous_pi fun l => continuous_const.mul (continuous_apply l)))
  have hfScaled_zero : ∀ t, t ∉ closedSub → fScaled t = 0 := by
    intro t ht
    simp only [closedSub, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, not_forall] at ht
    obtain ⟨l, hl⟩ := ht
    have hbl : bump1 (2 * Real.pi * t l) = 0 := by
      have hscale : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp; ring
      by_cases hlow : t l < η / (4 * Real.pi)
      · exact hbump1_zero _ (Or.inl (by nlinarith [Real.pi_pos]))
      · have hhi : 1 - η / (4 * Real.pi) < t l := by
          by_contra hc
          exact hl ⟨le_of_not_gt hlow, le_of_not_gt hc⟩
        exact hbump1_zero _ (Or.inr (by nlinarith [Real.pi_pos]))
    have hprod0 : (∏ l' : Fin N, bump1 (2 * Real.pi * t l')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) hbl
    simp only [fScaled, hcut, hprod0, mul_zero, Complex.ofReal_zero]
  have hclosed_sub_open : closedSub ⊆ openBox := by
    intro t ht l _
    have hl := ht l (Set.mem_univ l)
    have hq_pos : 0 < η / (4 * Real.pi) := by positivity
    exact ⟨lt_of_lt_of_le hq_pos hl.1, lt_of_le_of_lt hl.2 (by linarith)⟩
  -- Define torus function via π on (0,1)^N and 0 outside
  classical
  let fTorusFun : UnitAddTorus (Fin N) → ℂ := fun z =>
    if hz : ∃ t ∈ openBox, π t = z then fScaled hz.choose else 0
  have hfTorus_apply : ∀ t ∈ openBox, fTorusFun (π t) = fScaled t := by
    intro t ht
    have hex : ∃ t' ∈ openBox, π t' = π t := ⟨t, ht, rfl⟩
    simp only [fTorusFun, dif_pos hex]
    rw [hπ_inj hex.choose_spec.1 ht hex.choose_spec.2]
  have hfTorus_cont : Continuous fTorusFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ∃ t ∈ openBox, π t = z
    · obtain ⟨t, ht, rfl⟩ := hz
      rw [Metric.continuousAt_iff]
      intro e he
      have hopenBox : IsOpen openBox := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hfScaled_cont.continuousAt e he
      set U : Set (Fin N → ℝ) := openBox ∩ Metric.ball t r
      have hU_open : IsOpen U := hopenBox.inter Metric.isOpen_ball
      have hπU_open : IsOpen (π '' U) := hπ_open U hU_open
      have hmemU : π t ∈ π '' U := ⟨t, ⟨ht, Metric.mem_ball_self hr_pos⟩, rfl⟩
      obtain ⟨s, hs_pos, hs⟩ := Metric.isOpen_iff.mp hπU_open (π t) hmemU
      refine ⟨s, hs_pos, fun z' hz' => ?_⟩
      obtain ⟨t', ⟨ht'_open, ht'_ball⟩, ht'_eq⟩ := hs hz'
      rw [← ht'_eq, hfTorus_apply t' ht'_open, hfTorus_apply t ht]
      exact hr ht'_ball
    · have hclosed_comp : IsCompact closedSub := isCompact_univ_pi fun _ => isCompact_Icc
      have hπc_closed : IsClosed (π '' closedSub) := (hclosed_comp.image hπ_cont).isClosed
      have hz_not : z ∉ π '' closedSub := by
        rintro ⟨t, ht, rfl⟩
        exact hz ⟨t, hclosed_sub_open ht, rfl⟩
      have hnhds : (π '' closedSub)ᶜ ∈ nhds z := hπc_closed.isOpen_compl.mem_nhds hz_not
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hnhds] with z' hz'
      by_cases hz'o : ∃ t ∈ openBox, π t = z'
      · obtain ⟨t, _, rfl⟩ := hz'o
        have ht_not : t ∉ closedSub := fun ht => hz' ⟨t, ht, rfl⟩
        rw [hfTorus_apply t (by assumption)]
        exact (hfScaled_zero t ht_not).symm
      · simp [fTorusFun, dif_neg hz'o]
  -- Step 4: approximate fTorusFun uniformly on UnitAddTorus (Fin N) using Stone-Weierstrass
  let fTorus : C(UnitAddTorus (Fin N), ℂ) := ⟨fTorusFun, hfTorus_cont⟩
  set δ : ℝ := ε / (4 * Real.sqrt ((2 * Real.pi) ^ N))
  have hδ_pos : 0 < δ := by positivity
  have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin N)
  have hmem : fTorus ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N))) :
      Set C(UnitAddTorus (Fin N), ℂ)) := by
    change fTorus ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N)))).topologicalClosure
    rw [hdense]; trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨p, hp_mem, hp_dist⟩ := hmem δ hδ_pos
  have hspan_fin : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N))),
      ∃ (S : Finset (Fin N → ℤ)) (a : (Fin N → ℤ) → ℂ),
      (∀ n, n ∉ S → a n = 0) ∧
      ∀ z : UnitAddTorus (Fin N), q z = ∑ n ∈ S, a n * UnitAddTorus.mFourier n z := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨{n}, fun m => if m = n then 1 else 0,
        fun m hm => by simp [Finset.mem_singleton.not.mp hm],
        fun z => by simp⟩
    | zero =>
      exact ⟨∅, fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨S1, a1, ha1, hx⟩ := hx
      obtain ⟨S2, a2, ha2, hy⟩ := hy
      classical
      refine ⟨S1 ∪ S2, fun n => a1 n + a2 n, ?_, ?_⟩
      · intro n hn
        dsimp only
        simp only [Finset.mem_union, not_or] at hn
        rw [ha1 n hn.1, ha2 n hn.2, add_zero]
      · intro z
        change x z + y z = _
        have h1 : ∑ n ∈ S1, a1 n * UnitAddTorus.mFourier n z =
            ∑ n ∈ S1 ∪ S2, a1 n * UnitAddTorus.mFourier n z :=
          Finset.sum_subset Finset.subset_union_left fun n _ hn => by rw [ha1 n hn, zero_mul]
        have h2 : ∑ n ∈ S2, a2 n * UnitAddTorus.mFourier n z =
            ∑ n ∈ S1 ∪ S2, a2 n * UnitAddTorus.mFourier n z :=
          Finset.sum_subset Finset.subset_union_right fun n _ hn => by rw [ha2 n hn, zero_mul]
        rw [hx z, hy z, h1, h2, ← Finset.sum_add_distrib]
        simp_rw [← add_mul]
    | smul r x _ hx =>
      obtain ⟨S, a, ha, hx⟩ := hx
      refine ⟨S, fun n => r * a n, fun n hn => by dsimp only; rw [ha n hn, mul_zero], ?_⟩
      intro z
      change r * x z = _
      rw [hx z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
  obtain ⟨S, a, ha_supp, hp_eq⟩ := hspan_fin p hp_mem
  classical
  let K : ℕ := S.sup (fun n => Finset.univ.sup (fun l : Fin N => (n l).natAbs))
  let boxK : Finset (Fin N → ℤ) :=
    Finset.univ.image fun t : Fin N → Fin (2 * K + 1) => fun l => (t l : ℤ) - (K : ℤ)
  have hboxK_mem : ∀ n : Fin N → ℤ, n ∈ boxK ↔ ∀ l : Fin N, -(K : ℤ) ≤ n l ∧ n l ≤ K := by
    intro n
    simp only [boxK, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩ l; have := (t l).isLt; dsimp; omega
    · intro hn
      refine ⟨fun l => ⟨(n l + K).toNat, by have := hn l; omega⟩, ?_⟩
      ext l; have := hn l; simp; omega
  have hS_sub : S ⊆ boxK := by
    intro n hn
    rw [hboxK_mem]
    intro l
    have h1 : (n l).natAbs ≤ Finset.univ.sup (fun l' : Fin N => (n l').natAbs) :=
      Finset.le_sup (f := fun l' : Fin N => (n l').natAbs) (Finset.mem_univ l)
    have h2 : Finset.univ.sup (fun l' : Fin N => (n l').natAbs) ≤ K :=
      Finset.le_sup (f := fun m => Finset.univ.sup (fun l' : Fin N => (m l').natAbs)) hn
    have := h1.trans h2
    omega
  -- Symmetrize coefficients to ensure c n = star (c (-n))
  let c : (Fin N → ℤ) → ℂ := fun n => (a n + star (a (-n))) / 2
  refine ⟨K, c, ?_, ?_⟩
  · intro n
    simp [c, star_div₀, map_ofNat, add_comm]
  · -- Combine the 3 L2 error bounds via triangle inequality
    let qfun : (Fin N → ℝ) → ℝ := fun x =>
      (∑ n ∈ boxK, c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ))).re
    have hq_eq_p : ∀ x : Fin N → ℝ,
        qfun x = (p (π (fun l => x l / (2 * Real.pi)))).re := by
      intro x
      set z := π (fun l => x l / (2 * Real.pi))
      have hmf : ∀ n : Fin N → ℤ,
          UnitAddTorus.mFourier n z =
          Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
        intro n
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, z, π]
        rw [Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun l _ => ?_
        congr 1
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
        push_cast
        field_simp [hpi]
      have hpz : p z = ∑ n ∈ boxK, a n *
          Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
        rw [hp_eq z]
        simp_rw [hmf]
        exact Finset.sum_subset hS_sub fun n _ hn => by rw [ha_supp n hn, zero_mul]
      have hconj_sum :
          star (p z) = ∑ n ∈ boxK, star (a (-n)) *
            Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
        rw [hpz, star_sum]
        refine Finset.sum_nbij (fun n => -n) ?_ ?_ ?_ ?_
        · intro n hn
          rw [hboxK_mem] at hn ⊢
          intro l; have := hn l; simp only [Pi.neg_apply]; omega
        · intro n1 _ n2 _ h; exact neg_injective h
        · intro n hn
          refine ⟨-n, ?_, neg_neg n⟩
          rw [Finset.mem_coe, hboxK_mem] at hn ⊢
          intro l; have := hn l; simp only [Pi.neg_apply]; omega
        · intro n _
          rw [neg_neg, star_mul', RCLike.star_def, ← Complex.exp_conj]
          congr 2
          simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal, map_intCast,
            Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_mul]
      have hre : qfun x = ((p z + star (p z)) / 2).re := by
        have hstep : ((p z + star (p z)) / 2).re = qfun x := by
          rw [hconj_sum, hpz, ← Finset.sum_add_distrib, Finset.sum_div]
          simp only [qfun, c]
          congr 1; refine Finset.sum_congr rfl fun n _ => by ring
        exact hstep.symm
      rw [hre]
      simp [RCLike.star_def, Complex.add_re, Complex.conj_re]
    have hq_cont : Continuous qfun := by
      have hfun : qfun = fun x => (p (π (fun l => x l / (2 * Real.pi)))).re := funext hq_eq_p
      rw [hfun]
      exact Complex.continuous_re.comp (p.continuous.comp
        (hπ_cont.comp (continuous_pi fun l => (continuous_apply l).div_const _)))
    have hq_dist : eLpNorm (fun x => qfun x - hcut x) 2 μ ≤ ENNReal.ofReal (ε / 4) := by
      have hae_open : ∀ᵐ x ∂μ, ∀ l : Fin N, x l ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        have hdiff : volume (box2pi \ Set.pi Set.univ fun _ : Fin N => Set.Ioo (0 : ℝ) (2 * Real.pi)) = 0 := by
          have : box2pi \ (Set.pi Set.univ fun _ : Fin N => Set.Ioo (0 : ℝ) (2 * Real.pi)) ⊆
              ⋃ i : Fin N, Set.pi Set.univ fun j : Fin N =>
                if j = i then ({0, 2 * Real.pi} : Set ℝ) else Set.Icc (0 : ℝ) (2 * Real.pi) := by
            intro x ⟨hxbox, hxnot⟩
            simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, not_forall] at hxnot
            obtain ⟨i, hi⟩ := hxnot
            refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
            by_cases hji : j = i
            · subst hji
              have hxi := hxbox j (Set.mem_univ j)
              simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
              by_cases h0 : x j = 0
              · left; exact h0
              · right
                have hgt : 0 < x j := lt_of_le_of_ne hxi.1 (Ne.symm h0)
                exact le_antisymm hxi.2 (le_of_not_gt fun h => hi ⟨hgt, h⟩)
            · simp only [if_neg hji]; exact hxbox j (Set.mem_univ j)
          refine measure_mono_null this (measure_iUnion_null fun i => ?_)
          rw [MeasureTheory.volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have : volume ({0, 2 * Real.pi} : Set ℝ) = 0 :=
            (Set.toFinite ({0, 2 * Real.pi} : Set ℝ)).measure_zero volume
          rw [this, zero_mul]
        rw [ae_iff]
        have : {x : Fin N → ℝ | ¬ ∀ l : Fin N, x l ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)} ∩ box2pi =
            box2pi \ Set.pi Set.univ fun _ : Fin N => Set.Ioo (0 : ℝ) (2 * Real.pi) := by
          ext x; simp [Set.mem_pi, and_comm]
        rw [MeasureTheory.Measure.restrict_apply' hbox_meas]
        · rw [this]; exact hdiff
      have hbound : ∀ᵐ x ∂μ, ‖qfun x - hcut x‖ ≤ δ := by
        filter_upwards [hae_open] with x hx
        rw [hq_eq_p x]
        have ht : (fun l => x l / (2 * Real.pi)) ∈ openBox := by
          intro l _
          have hl := hx l
          constructor
          · exact div_pos hl.1 h2pi_pos
          · exact (div_lt_one h2pi_pos).mpr hl.2
        have hfval : (fTorus (π (fun l => x l / (2 * Real.pi)))).re = hcut x := by
          change (fTorusFun (π (fun l => x l / (2 * Real.pi)))).re = hcut x
          rw [hfTorus_apply _ ht]
          simp only [fScaled, Complex.ofReal_re]
          congr 2; ext l; field_simp
        rw [← hfval, Real.norm_eq_abs, ← Complex.sub_re]
        calc |(p (π (fun l => x l / (2 * Real.pi))) - fTorus (π (fun l => x l / (2 * Real.pi)))).re|
            ≤ ‖p (π (fun l => x l / (2 * Real.pi))) - fTorus (π (fun l => x l / (2 * Real.pi)))‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖p - fTorus‖ := ContinuousMap.norm_coe_le_norm (p - fTorus) _
          _ = dist p fTorus := (dist_eq_norm p fTorus).symm
          _ ≤ δ := (dist_comm fTorus p ▸ hp_dist).le
      calc eLpNorm (fun x => qfun x - hcut x) 2 μ
          ≤ μ Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal δ := by
            have := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (hq_cont.sub hhcut_cont).aestronglyMeasurable hbound
            change eLpNorm (qfun - hcut) 2 μ ≤ _
            simpa [ENNReal.toReal_ofNat, one_div, mul_comm] using this
        _ = ENNReal.ofReal (Real.sqrt ((2 * Real.pi) ^ N) * δ) := by
            rw [hμ_val, ENNReal.ofReal_mul hsqrt_pos.le, Real.sqrt_eq_rpow,
              ← ENNReal.ofReal_rpow_of_nonneg hvol_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ = ENNReal.ofReal (ε / 4) := by
            congr 1; simp only [δ]; field_simp
    have htri : (fun x => qfun x - g x) =
        (fun x => qfun x - hcut x) + ((fun x => hcut x - h x) + (fun x => h x - g x)) := by
      funext x; dsimp only [Pi.add_apply]; ring
    change eLpNorm (fun x => qfun x - g x) 2 μ ≤ ENNReal.ofReal ε
    calc eLpNorm (fun x => qfun x - g x) 2 μ
        ≤ eLpNorm (fun x => qfun x - hcut x) 2 μ +
          eLpNorm ((fun x => hcut x - h x) + (fun x => h x - g x)) 2 μ := by
          rw [htri]
          exact eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm (fun x => qfun x - hcut x) 2 μ +
          (eLpNorm (fun x => hcut x - h x) 2 μ + eLpNorm (fun x => h x - g x) 2 μ) := by
          gcongr
          exact eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
          gcongr
      _ = ENNReal.ofReal (3 * ε / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

theorem prove_claim_1 : claim_1 := by
  intro N d hN hd H ⟨hH, huniv⟩ g hg ε hε
  obtain ⟨K, c, hcs, hdist⟩ := trig_poly_density N hN g hg ε hε
  obtain ⟨m', hm'⟩ := huniv K
  let boxK : Finset (Fin N → ℤ) :=
    Finset.univ.image fun t : Fin N → Fin (2 * K + 1) => fun l => (t l : ℤ) - (K : ℤ)
  have hboxK_mem : ∀ n : Fin N → ℤ, n ∈ boxK ↔ ∀ l : Fin N, -(K : ℤ) ≤ n l ∧ n l ≤ K := by
    intro n
    simp only [boxK, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩ l; have := (t l).isLt; dsimp; omega
    · intro hn
      refine ⟨fun l => ⟨(n l + K).toNat, by have := hn l; omega⟩, ?_⟩
      ext l; have := hn l; simp; omega
  have hex_pair : ∀ n : Fin N → ℤ, n ∈ boxK →
      ∃ j k : Fin N → Fin (d ^ m'),
        ∀ l : Fin N, (hH m').eigenvalues (j l) - (hH m').eigenvalues (k l) = (n l : ℝ) := by
    intro n hn
    rw [hboxK_mem] at hn
    have hcoord : ∀ l : Fin N, ∃ a b : Fin (d ^ m'),
        (hH m').eigenvalues a - (hH m').eigenvalues b = (n l : ℝ) := fun l =>
      hm' (n l) (hn l).1 (hn l).2
    choose a b hab using hcoord
    exact ⟨a, b, hab⟩
  set D : ℕ := (d ^ m') ^ N
  have hD_pos : 0 < D := pow_pos (pow_pos hd m') N
  have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  set V : Matrix (Fin (d ^ m')) (Fin (d ^ m')) ℂ :=
    ((hH m').eigenvectorUnitary : Matrix (Fin (d ^ m')) (Fin (d ^ m')) ℂ)
  have hV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (hH m').eigenvectorUnitary.property
  have hV2 : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (hH m').eigenvectorUnitary.property
  let Vt : Matrix (Fin N → Fin (d ^ m')) (Fin N → Fin (d ^ m')) ℂ :=
    Matrix.of fun j k => ∏ l : Fin N, V (j l) (k l)
  have ⟨hVt1, hVt2⟩ := prod_mat_unitary (fun _ : Fin N => V) (fun _ => hV1) (fun _ => hV2)
  let γ0 : (Fin N → Fin (d ^ m')) → ℂ := fun _ => ((Real.sqrt (D : ℝ))⁻¹ : ℝ)
  let Γ : (Fin N → Fin (d ^ m')) → ℂ := Vt.mulVec γ0
  let Mdiag : Matrix (Fin N → Fin (d ^ m')) (Fin N → Fin (d ^ m')) ℂ :=
    ∑ n ∈ boxK,
      if hn : n ∈ boxK then
        let j := (hex_pair n hn).choose
        let k := (hex_pair n hn).choose_spec.choose
        Matrix.of fun a b =>
          ((D : ℂ) / 2) *
            ((if a = j ∧ b = k then c n else 0) +
             (if a = k ∧ b = j then star (c n) else 0))
      else 0
  let M : Matrix (Fin N → Fin (d ^ m')) (Fin N → Fin (d ^ m')) ℂ := Vt * Mdiag * Vtᴴ
  have hM_herm : M.IsHermitian := by
    have hMdiag : Mdiag.IsHermitian := by
      show Mdiagᴴ = Mdiag
      ext a b
      simp only [Mdiag, Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [dif_pos hn, Matrix.of_apply, star_mul', star_div₀, map_ofNat, star_add, star_zero,
        star_star]
      have hDc : star (D : ℂ) = (D : ℂ) := by
        rw [RCLike.star_def, Complex.conj_natCast]
      rw [hDc]
      congr 1
      by_cases h1 : a = (hex_pair n hn).choose ∧ b = (hex_pair n hn).choose_spec.choose
      · by_cases h2 : a = (hex_pair n hn).choose_spec.choose ∧ b = (hex_pair n hn).choose
        · rw [if_pos h1, if_pos h2, if_pos ⟨h2.2, h2.1⟩, if_pos ⟨h1.2, h1.1⟩]
          simp only [star_star, add_comm]
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ⟨h.2, h.1⟩), if_pos ⟨h1.2, h1.1⟩]
          simp only [star_zero, add_zero, zero_add, star_star]
      · by_cases h2 : a = (hex_pair n hn).choose_spec.choose ∧ b = (hex_pair n hn).choose
        · rw [if_neg h1, if_pos h2, if_pos ⟨h2.2, h2.1⟩, if_neg (fun h => h1 ⟨h.2, h.1⟩)]
          simp only [star_zero, add_zero, zero_add, star_star]
        · rw [if_neg h1, if_neg h2, if_neg (fun h => h2 ⟨h.2, h.1⟩), if_neg (fun h => h1 ⟨h.2, h.1⟩)]
          simp only [star_zero]
    show (Vt * Mdiag * Vtᴴ)ᴴ = Vt * Mdiag * Vtᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hMdiag.eq]
  refine ⟨m', Γ, M, ?_, hM_herm, ?_⟩
  · -- Unit norm: ‖Γ‖^2 = ‖γ0‖^2 = D * (1/D) = 1
    have hnorm_eq : ∑ j : Fin N → Fin (d ^ m'), ‖Γ j‖ ^ 2 =
        (dotProduct (star Γ) Γ).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm_eq]
    have hdot_eq : dotProduct (star Γ) Γ = dotProduct (star γ0) γ0 := by
      have hp := dot_hermitian_pull Vt 1 γ0
      rw [Matrix.mul_one, hVt1, Matrix.one_mulVec, Matrix.one_mulVec] at hp
      exact hp
    rw [hdot_eq]
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hcard : (Fintype.card (Fin N → Fin (d ^ m')) : ℝ) = (D : ℝ) := by
      simp [D, Fintype.card_fun, Fintype.card_fin]
    simp only [γ0, dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [hcard, ← mul_inv, Real.mul_self_sqrt hD_pos_r.le]
    exact mul_inv_cancel₀ hD_pos_r.ne'
  · -- Exact reproduction of the truncated Fourier series by qMultiModel
    have hfun_eq : ∀ x : Fin N → ℝ,
        qMultiModel (fun _ => H m') Γ M x =
        (∑ n ∈ boxK, c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ))).re := by
      intro x
      have hexp := qMultiModel_expand (fun _ : Fin N => H m') (fun _ => hH m') Γ M hM_herm x
      have hγ_eq : Vtᴴ.mulVec Γ = γ0 := by
        rw [show Γ = Vt.mulVec γ0 from rfl, Matrix.mulVec_mulVec, hVt1, Matrix.one_mulVec]
      have hM'_eq : Vtᴴ * M * Vt = Mdiag := by
        simp only [M]
        calc Vtᴴ * (Vt * Mdiag * Vtᴴ) * Vt
            = (Vtᴴ * Vt) * Mdiag * (Vtᴴ * Vt) := by simp only [Matrix.mul_assoc]
          _ = Mdiag := by rw [hVt1, Matrix.one_mul, Matrix.mul_one]
      have hcomplex : (qMultiModel (fun _ => H m') Γ M x : ℂ) =
          ∑ n ∈ boxK, c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
        rw [hexp]
        change ∑ a, ∑ b, star ((Vtᴴ.mulVec Γ) a) * (Vtᴴ * M * Vt) a b * (Vtᴴ.mulVec Γ) b * _ = _
        rw [hγ_eq, hM'_eq]
        have hγ_prod : ∀ a b, star (γ0 a) * γ0 b = (D : ℂ)⁻¹ := by
          intro a b
          have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
          simp only [γ0, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [← mul_inv, Real.mul_self_sqrt hD_pos_r.le]
          simp
        have hstep :
            ∑ a, ∑ b, star (γ0 a) * Mdiag a b * γ0 b *
              Complex.exp (Complex.I * ∑ l : Fin N,
                (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ)) =
            ∑ n ∈ boxK,
              (1 / 2 : ℂ) *
                (c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) +
                 star (c n) * Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ))) := by
          have hmul_out : ∀ a b,
              star (γ0 a) * Mdiag a b * γ0 b = (D : ℂ)⁻¹ * Mdiag a b := by
            intro a b
            calc star (γ0 a) * Mdiag a b * γ0 b
                = (star (γ0 a) * γ0 b) * Mdiag a b := by ring
              _ = (D : ℂ)⁻¹ * Mdiag a b := by rw [hγ_prod a b]
          simp_rw [hmul_out]
          simp only [Mdiag, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [dif_pos hn, Matrix.of_apply]
          set j := (hex_pair n hn).choose
          set k := (hex_pair n hn).choose_spec.choose
          have hjk : ∀ l : Fin N,
              (hH m').eigenvalues (j l) - (hH m').eigenvalues (k l) = (n l : ℝ) :=
            (hex_pair n hn).choose_spec.choose_spec
          have hkj : ∀ l : Fin N,
              (hH m').eigenvalues (k l) - (hH m').eigenvalues (j l) = -(n l : ℝ) := fun l => by
            linarith [hjk l]
          have hcancel : (D : ℂ)⁻¹ * ((D : ℂ) / 2) = (1 / 2 : ℂ) := by
            field_simp [hD_ne]
          have hsplit : ∀ a b,
              (D : ℂ)⁻¹ *
                ((D : ℂ) / 2 *
                  ((if a = j ∧ b = k then c n else 0) +
                   (if a = k ∧ b = j then star (c n) else 0))) *
                Complex.exp (Complex.I * ∑ l : Fin N,
                  (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ)) =
              (1 / 2 : ℂ) *
                ((if a = j ∧ b = k then c n *
                    Complex.exp (Complex.I * ∑ l : Fin N,
                      (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                  else 0) +
                 (if a = k ∧ b = j then star (c n) *
                    Complex.exp (Complex.I * ∑ l : Fin N,
                      (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                  else 0)) := by
            intro a b
            rw [← mul_assoc, hcancel]
            split_ifs <;> ring
          have houter :
              ∑ a, ∑ b, (D : ℂ)⁻¹ *
                ((D : ℂ) / 2 *
                  ((if a = j ∧ b = k then c n else 0) +
                   (if a = k ∧ b = j then star (c n) else 0))) *
                Complex.exp (Complex.I * ∑ l : Fin N,
                  (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ)) =
              (1 / 2 : ℂ) *
                ((∑ a, ∑ b, if a = j ∧ b = k then c n *
                    Complex.exp (Complex.I * ∑ l : Fin N,
                      (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                  else 0) +
                 (∑ a, ∑ b, if a = k ∧ b = j then star (c n) *
                    Complex.exp (Complex.I * ∑ l : Fin N,
                      (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                  else 0)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => hsplit a b
          simp_rw [← Finset.mul_sum]
          rw [houter]
          congr 1
          have ht1 :
              ∑ a, ∑ b, (if a = j ∧ b = k then c n *
                Complex.exp (Complex.I * ∑ l : Fin N,
                  (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                else 0) =
              c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single k]
              · simp only [true_and, ↓reduceIte]
                congr 2; congr 1
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [hjk l]; push_cast; rfl
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          have ht2 :
              ∑ a, ∑ b, (if a = k ∧ b = j then star (c n) *
                Complex.exp (Complex.I * ∑ l : Fin N,
                  (x l : ℂ) * (((hH m').eigenvalues (a l) - (hH m').eigenvalues (b l) : ℝ) : ℂ))
                else 0) =
              star (c n) * Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
            rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single j]
              · simp only [true_and, ↓reduceIte]
                congr 2
                have : ∑ l : Fin N, (x l : ℂ) *
                    (((hH m').eigenvalues (k l) - (hH m').eigenvalues (j l) : ℝ) : ℂ) =
                    -(∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [hkj l]; push_cast; ring
                rw [this]; ring
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [ht1, ht2]
        rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hneg_sum :
            ∑ n ∈ boxK, star (c n) *
              Complex.exp (-Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) =
            ∑ n ∈ boxK, c n * Complex.exp (Complex.I * ∑ l : Fin N, (x l : ℂ) * (n l : ℂ)) := by
          refine Finset.sum_nbij (fun n => -n) ?_ ?_ ?_ ?_
          · intro n hn
            rw [hboxK_mem] at hn ⊢
            intro l; have := hn l; simp only [Pi.neg_apply]; omega
          · intro n1 _ n2 _ h; exact neg_injective h
          · intro n hn
            refine ⟨-n, ?_, neg_neg n⟩
            rw [Finset.mem_coe, hboxK_mem] at hn ⊢
            intro l; have := hn l; simp only [Pi.neg_apply]; omega
          · intro n _
            rw [hcs (-n), neg_neg]
            congr 2
            simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_mul]
        rw [hneg_sum]
        ring
      have := congr_arg Complex.re hcomplex
      simpa using this
    simp_rw [hfun_eq]
    exact hdist

end Audit.A8166
