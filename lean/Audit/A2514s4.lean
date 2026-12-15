import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s4

noncomputable def sinBellArgs (m k : Nat) (x : ℝ) : List ℝ :=
  let r := m - k + 1
  (List.range r).map (fun j =>
    let q := j + 1
    if q = r then
      -Real.sin (x + (m - k : ℝ) * Real.pi / 2)
    else if q % 4 = 1 then
      -Real.sin x
    else if q % 4 = 2 then
      -Real.cos x
    else if q % 4 = 3 then
      Real.sin x
    else
      Real.cos x)

noncomputable def cosBellArgs (m k : Nat) (x : ℝ) : List ℝ :=
  let r := m - k + 1
  (List.range r).map (fun j =>
    let q := j + 1
    if q = r then
      -Real.cos (x + (m - k : ℝ) * Real.pi / 2)
    else if q % 4 = 1 then
      Real.cos x
    else if q % 4 = 2 then
      -Real.sin x
    else if q % 4 = 3 then
      -Real.cos x
    else
      Real.sin x)

noncomputable def compositions (total parts maxPart : Nat) : List (List Nat) :=
  if parts = 0 then
    if total = 0 then [[]] else []
  else if total = 0 then
    []
  else
    (List.range (maxPart + 1)).flatMap (fun first =>
      (compositions (total - first) (parts - 1) maxPart).map (fun rest =>
        first :: rest))

noncomputable def partCount (parts : List Nat) (q : Nat) : Nat :=
  (parts.filter (fun p => p = q + 1)).length

noncomputable def bellPoly (m k : Nat) (xs : List ℝ) : ℝ :=
  let r := m - k + 1
  (compositions m k r).foldl (fun total parts =>
    let counts := (List.range r).map (fun q => partCount parts q)
    let denom := counts.foldl (fun d c => d * Nat.factorial c) 1
    let numer := counts.foldl (fun p q =>
      p * (xs.getD q 0 / (Nat.factorial (q + 1) : ℝ)) ^ (partCount parts q)) 1
    total + (Nat.factorial m : ℝ) / denom * numer) 0

noncomputable def sinDerivFormula (k m : Nat) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k) / (2 : ℝ) ^ k *
    ∑ q ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ q) * (k.choose q : ℝ) *
        ((2 : ℝ) * q - k) ^ m *
          Real.cos (((m - k : ℝ)) * Real.pi / 2 + ((2 : ℝ) * q - k) * x)

noncomputable def cosDerivFormula (k m : Nat) (x : ℝ) : ℝ :=
  (1 : ℝ) / (2 : ℝ) ^ k *
    ∑ q ∈ Finset.range (k + 1),
      (k.choose q : ℝ) *
        ((2 : ℝ) * q - k) ^ m *
          Real.cos ((m : ℝ) * Real.pi / 2 + ((2 : ℝ) * q - k) * x)

noncomputable def sinIdentity (k m : Nat) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ q) * (k.choose q : ℝ) *
      ((2 : ℝ) * q - k) ^ m *
        Real.sin (((m - k : ℝ)) * Real.pi / 2 + ((2 : ℝ) * q - k) * x)

noncomputable def cosIdentity (k m : Nat) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    (k.choose q : ℝ) *
      ((2 : ℝ) * q - k) ^ m *
        Real.sin ((m : ℝ) * Real.pi / 2 + ((2 : ℝ) * q - k) * x)

noncomputable def bellSinFormula (m k : Nat) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ) * (Real.cos x) ^ k *
    ∑ ℓ ∈ Finset.range (k + 1),
      (((-1 : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) /
        (Real.cos x) ^ ℓ) *
        ∑ q ∈ Finset.range (ℓ + 1),
          (ℓ.choose q : ℝ) *
            ((2 : ℝ) * q - ℓ) ^ m *
              Real.cos ((m : ℝ) * Real.pi / 2 + ((2 : ℝ) * q - ℓ) * x)

noncomputable def bellCosFormula (m k : Nat) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ) * (Real.sin x) ^ k *
    ∑ ℓ ∈ Finset.range (k + 1),
      ((1 : ℝ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) /
        (Real.sin x) ^ ℓ) *
        ∑ q ∈ Finset.range (ℓ + 1),
          ((-1 : ℝ) ^ q) * (ℓ.choose q : ℝ) *
            ((2 : ℝ) * q - ℓ) ^ m *
              Real.cos (((m - ℓ : ℝ)) * Real.pi / 2 + ((2 : ℝ) * q - ℓ) * x)

noncomputable def tanDerivFormula (n : Nat) (x : ℝ) : ℝ :=
  - ∑ k ∈ Finset.range (n + 2),
      (1 / (k : ℝ)) *
        ∑ ℓ ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) /
            (Real.cos x) ^ ℓ) *
            ∑ q ∈ Finset.range (ℓ + 1),
              (ℓ.choose q : ℝ) *
                ((2 : ℝ) * q - ℓ) ^ (n + 1) *
                  Real.sin ((n : ℝ) * Real.pi / 2 + ((2 : ℝ) * q - ℓ) * x)

noncomputable def cotDerivFormula (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 2),
    (1 / (k : ℝ)) *
      ∑ ℓ ∈ Finset.range (k + 1),
        ((1 : ℝ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) /
          (Real.sin x) ^ ℓ) *
          ∑ q ∈ Finset.range (ℓ + 1),
            ((-1 : ℝ) ^ q) * (ℓ.choose q : ℝ) *
              ((2 : ℝ) * q - ℓ) ^ (n + 1) *
                Real.sin (((n - ℓ : ℝ)) * Real.pi / 2 + ((2 : ℝ) * q - ℓ) * x)

noncomputable def claim_1 : Prop :=
  ∀ k m : Nat, (k, m) ≠ (0, 0) →
    (∀ x : ℝ,
      iteratedDeriv m (fun t => Real.sin t ^ k) x = sinDerivFormula k m x) ∧
    (∀ x : ℝ,
      iteratedDeriv m (fun t => Real.cos t ^ k) x = cosDerivFormula k m x) ∧
    (∀ x : ℝ, sinIdentity k m x = 0) ∧
    (∀ x : ℝ, cosIdentity k m x = 0) ∧
    (m ≥ k ∧ k ≥ 1 →
      ∀ x : ℝ,
        bellPoly m k (sinBellArgs m k x) = bellSinFormula m k x) ∧
    (m ≥ k ∧ k ≥ 1 →
      ∀ x : ℝ,
        bellPoly m k (cosBellArgs m k x) = bellCosFormula m k x) ∧
    (∀ n : Nat, ∀ x : ℝ,
      iteratedDeriv n (fun t => Real.tan t) x = tanDerivFormula n x) ∧
    (∀ n : Nat, ∀ x : ℝ,
      iteratedDeriv n (fun t => Real.cos t / Real.sin t) x = cotDerivFormula n x)

end Audit.A2514s4
