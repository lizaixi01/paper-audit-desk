import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s73

open scoped BigOperators

noncomputable def vecOuter {n : ℕ} (x y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * y j

noncomputable def rankOneSum {n r : ℕ} (u v : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin r, vecOuter (u k) (v k)

noncomputable def projFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin r, vecOuter (u k) (u k)

noncomputable def projT {n : ℕ}
    (PU PV X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  PU * X + X * PV - PU * X * PV

noncomputable def sampleMatrix {n : ℕ}
    (δ : Fin n → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => δ i j * X i j

noncomputable def hOp {n : ℕ}
    (PU PV : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (δ : Fin n → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  projT PU PV X -
    p⁻¹ • projT PU PV (sampleMatrix δ (projT PU PV X))

noncomputable def sMatrix {n r : ℕ}
    (u v : Fin r → Fin n → ℝ) (p : ℝ) (δ : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let PU := projFamily u
  let PV := projFamily v
  let E := rankOneSum u v
  hOp PU PV p δ (hOp PU PV p δ (hOp PU PV p δ E))

noncomputable def matVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

noncomputable def alphaVec {n r : ℕ}
    (u v : Fin r → Fin n → ℝ) (p : ℝ) (δ : Fin n → Fin n → ℝ)
    (j : Fin r) : Fin n → ℝ :=
  matVec (sMatrix u v p δ) (v j)

noncomputable def betaVec {n r : ℕ}
    (u v : Fin r → Fin n → ℝ) (p : ℝ) (δ : Fin n → Fin n → ℝ)
    (j : Fin r) : Fin n → ℝ :=
  fun b => ∑ a : Fin n, u j a * sMatrix u v p δ a b

noncomputable def compProjVec {n r : ℕ}
    (u : Fin r → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  matVec ((1 : Matrix (Fin n) (Fin n) ℝ) - projFamily u) x

noncomputable def rowNormSq {n r : ℕ}
    (x : Fin r → Fin n → ℝ) : ℝ :=
  (List.finRange n).foldr
    (fun i acc => max (∑ j : Fin r, (x j i) ^ 2) acc) 0

noncomputable def rowNorm {n r : ℕ}
    (x : Fin r → Fin n → ℝ) : ℝ :=
  Real.sqrt (rowNormSq x)

noncomputable def OrthonormalColumns {n r : ℕ}
    (x : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, x k i * x l i) = if k = l then 1 else 0

noncomputable def coherence {n r : ℕ}
    (x : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * rowNormSq x

noncomputable def IsIidBernoulli {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (δ : Fin n → Fin n → Ω → ℝ) (p : ℝ) : Prop :=
  (∀ i j : Fin n, Measurable (δ i j)) ∧
  (∀ i j : Fin n, μ {ω | δ i j ω ≠ 0 ∧ δ i j ω ≠ 1} = 0) ∧
  (∀ i j : Fin n, μ {ω | δ i j ω = 1} = ENNReal.ofReal p) ∧
  (∀ (S : Finset (Fin n × Fin n)) (b : Fin n × Fin n → Bool),
    μ {ω | ∀ e ∈ S, if b e then δ e.1 e.2 ω = 1 else δ e.1 e.2 ω = 0}
      = ∏ e ∈ S, if b e then ENNReal.ofReal p else ENNReal.ofReal (1 - p))

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (beta : ℝ), 2 < beta →
      ∃ c_prob : ℝ, 0 < c_prob ∧
        ∀ (mu0 : ℝ), 0 < mu0 →
          ∀ (n r m : ℕ),
            0 < n → 0 < r → r ≤ n → 0 < m → m ≤ n * n →
              ∀ (u v : Fin r → Fin n → ℝ),
                OrthonormalColumns u → OrthonormalColumns v →
                coherence u ≤ mu0 → coherence v ≤ mu0 →
                let p : ℝ := (m : ℝ) / (n : ℝ) ^ 2
                let target : ℝ := C * Real.sqrt (mu0 * (r : ℝ) / (n : ℝ))
                c * Real.rpow mu0 (4 / 3 : ℝ) * (n : ℝ) *
                    Real.rpow (r : ℝ) (5 / 3 : ℝ) *
                    (beta * Real.log (n : ℝ)) ≤ (m : ℝ) →
                ∀ {Ω : Type*} [MeasurableSpace Ω]
                  (μ : MeasureTheory.Measure Ω)
                  (δ : Fin n → Fin n → Ω → ℝ),
                  μ Set.univ = 1 →
                  IsIidBernoulli μ δ p →
                  1 - c_prob * Real.rpow (n : ℝ) (-beta) ≤
                    ENNReal.toReal (μ {ω |
                      rowNorm (fun j : Fin r =>
                          betaVec u v p (fun i j' => δ i j' ω) j) ≤ target ∧
                      rowNorm (fun j : Fin r =>
                          compProjVec u
                            (alphaVec u v p (fun i j' => δ i j' ω) j)) ≤ target
                    })

end Audit.A10219s73
