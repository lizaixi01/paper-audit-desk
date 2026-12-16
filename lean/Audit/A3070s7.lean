import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s7

def HasOrder {F : Type*} [Field F] (x : F) (n : Nat) : Prop :=
  x ≠ 0 ∧ x ^ n = 1 ∧ ∀ k : Nat, 0 < k → k < n → x ^ k ≠ 1

def IsGenerator {F : Type*} [Field F] (α : F) : Prop :=
  ∀ x : F, x ≠ 0 → ∃ k : Nat, x = α ^ k

noncomputable def CanonicalCharacter {F : Type*} (p : Nat)
    (traceResidue : F → Int) (x : F) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (traceResidue x)

noncomputable def GaussPeriod {F : Type*} [Field F] [Fintype F]
    (χ : F → ℂ) (α : F) (N : Nat) (i : Nat) : ℂ := by
  classical
  let s : Finset F :=
    Finset.univ.filter fun x : F =>
      x ≠ 0 ∧ ∃ k : Nat, x = α ^ i * (α ^ N) ^ k
  exact ∑ x ∈ s, χ x

noncomputable def HammingWeight {F : Type*} [Field F] [Fintype F]
    {n : Nat} (c : Fin n → F) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin n => c i ≠ 0).card

noncomputable def CodeDistribution {F L : Type*} [Field F] [Fintype F]
    [Field L] [Fintype L] {n : Nat}
    (code : F × F → Fin n → L) (w : ℂ) : Nat := by
  classical
  let words : Finset (Fin n → L) :=
    Finset.univ.image fun ab : F × F => code ab
  exact (words.filter fun c : Fin n → L => (HammingWeight c : ℂ) = w).card

noncomputable def TableTwoCount (q r n₂ N₂ N₀ d₂ : Nat)
    (ηd₂ η₂ ηq : Nat → ℂ) (w : ℂ) : Nat := by
  classical
  let s : Nat := N₂ / d₂
  let rowA : Nat :=
    ∑ j ∈ Finset.range d₂,
      if w = ((q : ℂ) - 1) * (n₂ : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d₂ : ℂ) / ((q : ℂ) * (N₂ : ℂ)) * ηd₂ j then
        (r - 1) / d₂ else 0
  let rowB : Nat :=
    ∑ j ∈ Finset.range N₂, ∑ l ∈ Finset.range s,
      if w = ((q : ℂ) - 1) * (n₂ : ℂ) / (q : ℂ) -
          (1 / (q : ℂ)) * ∑ i ∈ Finset.range s,
            η₂ (N₀ * i + j) * ηq (i + l) then
        d₂ * (q - 1) * (r - 1) / (N₂ ^ 2)
      else 0
  exact (if w = 0 then 1 else 0) +
    (if w = (n₂ : ℂ) then q - 1 else 0) + rowA + rowB

def claim_1 : Prop :=
  ∀ (p s q m n₂ r : Nat) (K L : Type*)
    [Field K] [Fintype K] [Field L] [Fintype L] [Algebra L K]
    (traceResidueK : K → Int) (traceResidueL : L → Int)
    (tr : K → L) (α : K) (αq : L) (g₂ : K)
    (χr : K → ℂ) (χq : L → ℂ),
    p.Prime ∧ s > 0 ∧ m > 0 ∧ n₂ > 0 ∧
    q = p ^ s ∧ r = q ^ m ∧
    Fintype.card K = r ∧ Fintype.card L = q ∧
    n₂ ∣ r - 1 ∧ (q - 1) ∣ r - 1 ∧
    tr 0 = 0 ∧
    (∀ x y : K, tr (x + y) = tr x + tr y) ∧
    (∀ y : L, ∃ x : K, tr x = y) ∧
    IsGenerator α ∧ IsGenerator αq ∧
    algebraMap L K αq = α ^ ((r - 1) / (q - 1)) ∧
    HasOrder g₂ n₂ ∧
    χr = CanonicalCharacter p traceResidueK ∧
    χq = CanonicalCharacter p traceResidueL ∧
    (∀ a₁ a₂ b : K, tr a₁ = tr a₂ →
      (fun i : Fin n₂ => tr (a₁ * 1 + b * g₂ ^ (i : Nat))) =
      (fun i : Fin n₂ => tr (a₂ * 1 + b * g₂ ^ (i : Nat)))) →
    let N₂ : Nat := (r - 1) / n₂
    let N₀ : Nat := (r - 1) / (q - 1)
    let d₂ : Nat := Nat.gcd N₀ N₂
    let ηd₂ : Nat → ℂ := GaussPeriod χr α d₂
    let η₂ : Nat → ℂ := GaussPeriod χr α N₂
    let ηq : Nat → ℂ := GaussPeriod χq αq (N₂ / d₂)
    let code : K × K → Fin n₂ → L :=
      fun ab i => tr (ab.1 * 1 + ab.2 * g₂ ^ (i : Nat))
    ∀ w : ℂ,
      CodeDistribution code w =
        TableTwoCount q r n₂ N₂ N₀ d₂ ηd₂ η₂ ηq w

end Audit.A3070s7
