import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10893

open MeasureTheory
open scoped ENNReal

abbrev FgSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def fgEmp {d N : ℕ} (y : Fin N → FgSpace d) : Measure (FgSpace d) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i)

noncomputable def fgSample {d : ℕ} (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ]
    (N : ℕ) : Measure (Fin N → FgSpace d) :=
  Measure.pi (fun _ : Fin N => μ)

noncomputable def fgCost {d : ℕ} (p : ℝ) (μ ν : Measure (FgSpace d)) : ℝ≥0∞ :=
  ⨅ ξ : Measure (FgSpace d × FgSpace d), ⨅ _ : IsProbabilityMeasure ξ ∧
      ξ.fst = μ ∧ ξ.snd = ν, ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂ξ

noncomputable def fgMoment {d : ℕ} (q : ℝ) (μ : Measure (FgSpace d)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖y‖ ^ q) ∂μ

noncomputable def fgExpMoment {d : ℕ} (a γ : ℝ) (μ : Measure (FgSpace d)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (γ * ‖y‖ ^ a)) ∂μ

-- [REPAIR] SAFE_GENERALIZATION: For p below one use the same cost integral as in the definition of W and in the theorem.
-- The last exclusion is d/(d-p) as printed in Theorem 1, even though Step 4 uses dp/(d-p).
def claim_1 : Prop :=
  ∀ (d : ℕ) (p q : ℝ), 1 ≤ d → 0 < p → p < q →
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
    fgMoment q μ < ⊤ → ∀ N : ℕ, 1 ≤ N →
    let T := ∫⁻ y, fgCost p (fgEmp y) μ ∂(fgSample μ N)
    let A := C * (fgMoment q μ).toReal ^ (p / q)
    let R := (N : ℝ) ^ (-(q-p) / q)
    ((d : ℝ)/2 < p → q ≠ 2*p →
      T ≤ ENNReal.ofReal (A * ((N : ℝ) ^ (-1/2 : ℝ) + R))) ∧
    (p = (d : ℝ)/2 → q ≠ 2*p →
      T ≤ ENNReal.ofReal (A * ((N : ℝ) ^ (-1/2 : ℝ) * Real.log (1 + N) + R))) ∧
    (p < (d : ℝ)/2 → q ≠ (d : ℝ)/(d-p) →
      T ≤ ENNReal.ofReal (A * ((N : ℝ) ^ (-p/d) + R)))

noncomputable def fgRate (d : ℕ) (p x : ℝ) : ℝ :=
  if (d : ℝ)/2 < p then x^2
  else if p = (d : ℝ)/2 then (x / Real.log (2 + 1/x))^2
  else x ^ ((d : ℝ)/p)

def fgBound {d : ℕ} (V : Measure (FgSpace d) → Measure (FgSpace d) → ℝ≥0∞)
    (h : ℝ → ℝ) (u : ℝ) (B : ℝ → ℝ → ℝ → ℝ)
    (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ] (C c : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, 0 < x →
    (fgSample μ N).real {y | ENNReal.ofReal x ≤ V (fgEmp y) μ} ≤
      C * ((if x ≤ u then Real.exp (-c * N * h x) else 0) + B c N x)

-- [REPAIR] SAFE_GENERALIZATION: Theorem 2 prints 1 ≤ p in the last branch of a.
-- Step 3 at L1520 covers all 0 < p < d/2, as does the opening quantifier.
-- [REPAIR] SAFE_GENERALIZATION: Cost uses L110 for all p > 0, consistent with L116.
-- [REPAIR] TYPO_FIX: The superscript N on μ in L291 denotes the empirical measure of L102 and L1428.
def claim_2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 0 < p →
  (∀ a γ : ℝ, p < a → 0 < γ → ∀ m : ℝ≥0∞, m < ⊤ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
      fgExpMoment a γ μ = m →
      fgBound (fgCost p) (fgRate d p) 1
        (fun c n x => if 1 < x then Real.exp (-c * n * x ^ (a/p)) else 0) μ C c) ∧
  (∀ a γ ε : ℝ, 0 < a → a < p → 0 < γ → 0 < ε → ε < a → ∀ m : ℝ≥0∞, m < ⊤ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
      fgExpMoment a γ μ = m →
      fgBound (fgCost p) (fgRate d p) 1
        (fun c n x => if x ≤ 1 then Real.exp (-c * (n*x) ^ ((a-ε)/p))
                      else Real.exp (-c * (n*x) ^ (a/p))) μ C c) ∧
  (∀ q ε : ℝ, 2*p < q → 0 < ε → ε < q → ∀ m : ℝ≥0∞, m < ⊤ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
      fgMoment q μ = m →
      fgBound (fgCost p) (fgRate d p) 1 (fun _ n x => n * (n*x) ^ (-(q-ε)/p)) μ C c)

def fgBox (d n : ℕ) : Set (FgSpace d) :=
  {x | ∀ i, -(2:ℝ)^n < x i ∧ x i ≤ (2:ℝ)^n}

def fgShell (d : ℕ) : ℕ → Set (FgSpace d)
  | 0 => fgBox d 0
  | n+1 => fgBox d (n+1) \ fgBox d n

def fgCell {d : ℕ} (l : ℕ) (j : Fin d → Fin (2^l)) : Set (FgSpace d) :=
  {x | ∀ i, -1 + 2 * ((j i).val : ℝ) / 2^l < x i ∧
             x i ≤ -1 + 2 * (((j i).val : ℝ) + 1) / 2^l}

noncomputable def fgLocal {d : ℕ} (p : ℝ) (μ ν : Measure (FgSpace d)) : ℝ≥0∞ :=
  ENNReal.ofReal (((2:ℝ)^p - 1)/2) * ∑' k : ℕ,
    ENNReal.ofReal ((2:ℝ)^(-p * ((k:ℝ)+1))) *
    ∑ j : Fin d → Fin (2^(k+1)),
      ENNReal.ofReal |μ.real (fgCell (k+1) j) - ν.real (fgCell (k+1) j)|

noncomputable def fgRescale {d : ℕ} (μ : Measure (FgSpace d)) (n : ℕ) : Measure (FgSpace d) :=
  Measure.map (fun x : FgSpace d => ((2:ℝ)^n)⁻¹ • x)
    ((μ (fgShell d n))⁻¹ • μ.restrict (fgShell d n))

-- A zero common mass removes the local term, so no empty shell needs normalizing.
noncomputable def fgDyadic {d : ℕ} (p : ℝ) (μ ν : Measure (FgSpace d)) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(p*n)) *
    (ENNReal.ofReal |μ.real (fgShell d n) - ν.real (fgShell d n)| +
     let w := min (μ (fgShell d n)) (ν (fgShell d n))
     if w = 0 then 0 else w * fgLocal p (fgRescale μ n) (fgRescale ν n))

-- [REPAIR] SAFE_GENERALIZATION: Cost uses L110 for all p > 0, consistent with L116.
-- [REPAIR] IMPLICIT_GUARD: omit the zero-weight local term at empty shells in L475-476.
def claim_3 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 0 < p →
  ∀ (μ ν : Measure (FgSpace d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    fgCost p μ ν ≤
      ENNReal.ofReal ((2:ℝ)^(p*(1+(d:ℝ)/2)) * ((2:ℝ)^p+1) / ((2:ℝ)^p-1)) * fgDyadic p μ ν

def fgPiece {d : ℕ} (n l : ℕ) (j : Fin d → Fin (2^l)) : Set (FgSpace d) :=
  ((fun x : FgSpace d => (2:ℝ)^n • x) '' fgCell l j) ∩ fgShell d n

-- [REPAIR] IMPLICIT_GUARD: as in Lemma 5, zero common shell mass contributes no local term.
def claim_4 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 0 < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure (FgSpace d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    fgDyadic p μ ν ≤ ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(p*n)) *
      ∑' l : ℕ, ENNReal.ofReal ((2:ℝ)^(-p*l)) *
        ∑ j : Fin d → Fin (2^l), ENNReal.ofReal |μ.real (fgPiece n l j) - ν.real (fgPiece n l j)|

noncomputable def fgF (x : ℝ) := (1+x) * Real.log (1+x) - x

noncomputable def fgG (x : ℝ) := if 1 ≤ x then x * Real.log x - x + 1 else 0

-- [REPAIR] IMPLICIT_GUARD: use the conditional law in L1008-1013. At count zero the
-- weighted deviation is zero and cannot reach N*x, so only positive counts occur.
-- [REPAIR] SAFE_GENERALIZATION: allow every real intensity N ≥ 1, including integer N.
def claim_5 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 1 ≤ p →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
    μ (fgBox d 0) = 1 → ∀ N x : ℝ, 1 ≤ N → 0 < x →
    (∑' k : ℕ, (ProbabilityTheory.poissonMeasure N.toNNReal) {k+1} *
      (fgSample μ (k+1)) {y | ENNReal.ofReal (N*x) ≤
        ((k+1 : ℕ) : ℝ≥0∞) * fgLocal p (fgEmp y) μ}) ≤
      ENNReal.ofReal (C * (if (d:ℝ)/2 < p then Real.exp (-N * fgF (c*x))
        else if p = (d:ℝ)/2 then Real.exp (-N * fgF (c*x / Real.log (2 + 1/x)))
        else Real.exp (-N * fgF (c*x)) + Real.exp (-c*N*x^((d:ℝ)/p))))

def claim_6 : Prop :=
  ∀ r : ℝ, 0 < r →
  let P := ProbabilityTheory.poissonMeasure r.toNNReal
  (∀ θ : ℝ, (∫⁻ k, ENNReal.ofReal (Real.exp (θ * k)) ∂P) =
    ENNReal.ofReal (Real.exp (r * (Real.exp θ - 1)))) ∧
  (∀ θ : ℝ, 0 < θ → (∫⁻ k, ENNReal.ofReal (Real.exp (θ * |(k:ℝ)-r|)) ∂P) ≤
    ENNReal.ofReal (2 * Real.exp (r * (Real.exp θ - 1 - θ)))) ∧
  (∀ x : ℝ, 0 < x → P.real {k | r*x < (k:ℝ)} ≤ Real.exp (-r * fgG x)) ∧
  (∀ x : ℝ, 0 < x → P.real {k | r*x < |(k:ℝ)-r|} ≤ 2 * Real.exp (-r * fgF x)) ∧
  (∀ x : ℝ, 0 < x → P.real {k | r*x < (k:ℝ)} ≤ r)

def claim_7 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 0 < p →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
    μ (fgBox d 0) = 1 → ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, 0 < x →
    (fgSample μ N).real {y | ENNReal.ofReal x ≤ fgLocal p (fgEmp y) μ} ≤
      if x ≤ 1 then C * Real.exp (-c * N * fgRate d p x) else 0

def claim_8 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ k : ℕ, k ≤ Nat.sqrt N →
    (ProbabilityTheory.poissonMeasure (N : NNReal)).real {N+k} ≥
      Real.exp (-2) / Real.sqrt 2 * (N : ℝ) ^ (-1/2 : ℝ)

-- The event is non-strict as printed in both parts, including at the endpoints of p.
def claim_9 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ p : unitInterval,
  let P := ProbabilityTheory.binomial N p
  let m := (N:ℝ) * (p:ℝ)
  (∀ z : ℝ, 0 < z → P.real {k | m*z ≤ |(k:ℝ)-m|} ≤
    ((if (p:ℝ)*(1+z) ≤ 1 then 1 else 0) + (if z ≤ 1 then 1 else 0)) *
      Real.exp (-m * fgF z)) ∧
  (∀ z : ℝ, 1 < z → P.real {k | m*z ≤ |(k:ℝ)-m|} ≤ m) ∧
  (∀ θ : ℝ, 0 < θ →
    (∫⁻ k, ENNReal.ofReal (Real.exp (-θ * k)) ∂P) =
      ENNReal.ofReal ((1 - (p:ℝ) + (p:ℝ) * Real.exp (-θ))^N) ∧
    (1 - (p:ℝ) + (p:ℝ) * Real.exp (-θ))^N ≤ Real.exp (-m * (1 - Real.exp (-θ))))

noncomputable def fgZ {d : ℕ} (p : ℝ) (ν μ : Measure (FgSpace d)) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(p*n)) *
    ENNReal.ofReal |ν.real (fgShell d n) - μ.real (fgShell d n)|

-- [REPAIR] IMPLICIT_GUARD: x₀ is positive as stated explicitly in the proof at L1387.
-- The polynomial term keeps denominator p from L1127.
def claim_10 : Prop :=
  ∀ (d : ℕ) (p u : ℝ), 1 ≤ d → 0 < p → 0 < u →
  ∀ (μ : Measure (FgSpace d)) [IsProbabilityMeasure μ],
  (∀ a γ : ℝ, p < a → 0 < γ → fgExpMoment a γ μ < ⊤ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ fgBound (fgZ p) (fun x => x^2) u
      (fun c n x => if u < x then Real.exp (-c * n * x ^ (a/p)) else 0) μ C c) ∧
  (∀ a γ ε : ℝ, 0 < a → a < p → 0 < γ → fgExpMoment a γ μ < ⊤ → 0 < ε → ε < a →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ fgBound (fgZ p) (fun x => x^2) u
      (fun c n x => if x ≤ u then Real.exp (-c * (n*x) ^ ((a-ε)/p))
                    else Real.exp (-c * (n*x) ^ (a/p))) μ C c) ∧
  (∀ q ε : ℝ, 2*p < q → fgMoment q μ < ⊤ → 0 < ε → ε < q →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ fgBound (fgZ p) (fun x => x^2) u
      (fun _ n x => n * (n*x) ^ (-(q-ε)/p)) μ C c)

end Audit.A10893
