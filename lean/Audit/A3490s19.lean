import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s19

noncomputable def eChar : ZMod 3 → ℂ :=
  fun z => if z = 0 then 1 else if z = 1 then (-1 / 2 + (Real.sqrt 3 / 2) * Complex.I) else (-1 / 2 - (Real.sqrt 3 / 2) * Complex.I)

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fourierHat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, eChar (dot3 a x)

noncomputable def densityOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / ((3 : ℝ) ^ N)

def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

noncomputable def isLargeCapSet {N : ℕ} (ε : ℝ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  isCapSet A ∧ ((3 : ℝ) ^ N) / ((N : ℝ).rpow (1 + ε)) < (A.card : ℝ)

noncomputable def hasNoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Subspace (ZMod 3) (Fin N → ZMod 3), ∀ d : ℕ,
    d = N - Module.finrank (ZMod 3) V →
    (d : ℝ) ≤ (N : ℝ) / 2 →
    ((@Finset.filter _ (fun a => a ∈ V) (fun a => Classical.propDecidable _) A).card : ℝ) / ((3 : ℝ) ^ Module.finrank (ZMod 3) V) ≤
      densityOf A + (20 : ℝ) * (d : ℝ) * densityOf A / (N : ℝ)

noncomputable def spectrumOf {N : ℕ} (c : ℝ) (A : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  @Finset.filter _ (fun x => x ≠ 0 ∧ c * (densityOf A) ^ 2 ≤ ‖fourierHat A x‖) (fun x => Classical.propDecidable _) Finset.univ

def isSymmetric {N : ℕ} (S : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ x ∈ S, -x ∈ S

noncomputable def additiveQuadruples {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℝ :=
  ((Finset.univ.filter (fun q : Fin 4 → (Fin N → ZMod 3) => q 0 + q 1 = q 2 + q 3 ∧ ∀ i, q i ∈ S)).card : ℝ)

noncomputable def additiveOctuples {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℝ :=
  ((Finset.univ.filter (fun q : Fin 8 → (Fin N → ZMod 3) => q 0 + q 1 + q 2 + q 3 = q 4 + q 5 + q 6 + q 7 ∧ ∀ i, q i ∈ S)).card : ℝ)

noncomputable def signedQuadrupleCount {N : ℕ} (S : Finset (Fin N → ZMod 3)) (a : Fin N → ZMod 3) : ℝ :=
  ((Finset.univ.filter (fun q : (Fin 3 → (Fin N → ZMod 3)) × (Fin 4 → Bool) =>
    (∀ i, q.1 i ∈ S) ∧
    ((if q.2 0 then a else -a) + (if q.2 1 then q.1 0 else -q.1 0) =
      (if q.2 2 then q.1 1 else -q.1 1) + (if q.2 3 then q.1 2 else -q.1 2)))).card : ℝ)

noncomputable def isRobustNonSmoothing {N : ℕ} (δ : ℝ) (S : Finset (Fin N → ZMod 3)) : Prop :=
  isSymmetric S ∧
  ∃ C : ℝ, 1 ≤ C ∧
    ((N : ℝ).rpow 3 ≤ C * (S.card : ℝ)) ∧
    ((S.card : ℝ) ≤ C * ((N : ℝ).rpow (3 + δ))) ∧
    (∀ S' : Finset (Fin N → ZMod 3), S' ⊆ S → isSymmetric S' →
      (3 : ℝ) / 5 * (S.card : ℝ) ≤ (S'.card : ℝ) →
      C⁻¹ * ((N : ℝ).rpow (7 - δ)) ≤ additiveQuadruples S') ∧
    (additiveOctuples S ≤ C * ((N : ℝ).rpow (15 + δ))) ∧
    (∀ a ∈ S, signedQuadrupleCount S a ≤ C * ((N : ℝ).rpow (4 + δ)))

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε c : ℝ) (A : Finset (Fin N → ZMod 3)),
    0 < N → 0 < ε → 0 < c →
    isLargeCapSet ε A →
    hasNoStrongIncrements A →
    ∃ Δ' : Finset (Fin N → ZMod 3), Δ' ⊆ spectrumOf c A ∧
      ∃ K : ℝ, 0 ≤ K ∧ isRobustNonSmoothing (K * ε) Δ'

end Audit.A3490s19
