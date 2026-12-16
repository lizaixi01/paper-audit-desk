import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s14

def n1Of (p s m N : ℕ) : ℕ :=
  Nat.gcd (((p ^ s) ^ m - 1) / ((p ^ s) - 1)) N

noncomputable def cycloClass {𝕜 : Type*} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜]
    (u : 𝕜ˣ) (N1 i : ℕ) : Finset 𝕜 :=
  @Finset.image 𝕜ˣ 𝕜 _
    (fun h => ((u ^ i * h : 𝕜ˣ) : 𝕜))
    (@Finset.filter 𝕜ˣ (fun h => h ∈ Subgroup.zpowers (u ^ N1))
      (fun _ => Classical.propDecidable _) Finset.univ)

noncomputable def canonChi (p : ℕ) {𝕜 : Type*} [Field 𝕜] [CharP 𝕜 p]
    [Algebra (ZMod p) 𝕜] (x : 𝕜) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((Algebra.trace (ZMod p) 𝕜 x).val : ℕ) : ℂ) / (p : ℂ))

noncomputable def gaussPeriod (p : ℕ) {𝕜 : Type*} [Field 𝕜] [Fintype 𝕜]
    [DecidableEq 𝕜] [CharP 𝕜 p] [Algebra (ZMod p) 𝕜]
    (u : 𝕜ˣ) (N1 i : ℕ) : ℂ :=
  ∑ x ∈ cycloClass u N1 i, canonChi p x

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
  ∀ (s m : ℕ), 0 < s → 0 < m →
  ∀ (𝕜 : Type*) [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 p]
    [Algebra (ZMod p) 𝕜],
    Fintype.card 𝕜 = (p ^ s) ^ m →
  ∀ (N : ℕ), 1 < N → N ∣ ((p ^ s) ^ m - 1) →
    1 < (((p ^ s) ^ m - 1) / N) →
  ∀ (u : 𝕜ˣ), orderOf u = ((p ^ s) ^ m - 1) →
    1 < ((((p ^ s) ^ m - 1)) / (n1Of p s m N)) →
  ∀ (i : ℕ), i ≤ n1Of p s m N - 1 →
    (∃ z : ℤ, gaussPeriod p u (n1Of p s m N) i = (z : ℂ)) ∧
    (∃ z : ℤ, gaussPeriod p u (n1Of p s m N) i = (z : ℂ) ∧
      (((p ^ s : ℕ) : ℤ) ∣ ((n1Of p s m N : ℤ) * z + 1))) ∧
    ‖gaussPeriod p u (n1Of p s m N) i + 1 / ((n1Of p s m N : ℕ) : ℂ)‖ ≤
      ((⌊(((n1Of p s m N : ℝ) - 1) * Real.sqrt ((((p ^ s) ^ m : ℕ) : ℝ)) /
        (n1Of p s m N : ℝ))⌋ : ℤ) : ℝ)

end Audit.A3443s14
