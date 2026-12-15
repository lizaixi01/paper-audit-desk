import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s3

def flipBits {n : ℕ} (H S : Finset (Fin n)) : Finset (Fin n) := (H \ S) ∪ (S \ H)

def sensOn {n : ℕ} (f : Finset (Fin n) → Bool) (H : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f H ≠ f (flipBits H {i}))).card

def sens {n : ℕ} (f : Finset (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (sensOn f)

def bsOn {n : ℕ} (f : Finset (Fin n) → Bool) (H : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).powerset.filter
    (fun 𝓑 => (∀ B ∈ 𝓑, f H ≠ f (flipBits H B)) ∧
      (∀ B₁ ∈ 𝓑, ∀ B₂ ∈ 𝓑, B₁ ≠ B₂ → Disjoint B₁ B₂))).sup Finset.card

def bs {n : ℕ} (f : Finset (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (bsOn f)

def Δ (n m i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (i - 1) * m + 1 ≤ x.val + 1 ∧ x.val + 1 ≤ i * m)

def pairSet (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.val + 1 = 2 * j - 1 ∨ x.val + 1 = 2 * j)

noncomputable def g (n m i : ℕ) (H : Finset (Fin n)) : Bool :=
  @Decidable.decide _ (Classical.propDecidable
    (∃ j : ℕ, (∃ x ∈ Δ n m i, x.val + 1 = 2 * j) ∧ H ∩ Δ n m i = pairSet n j))

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, Even n → ∀ m : ℕ, n = m ^ 2 →
    ∃ f : Finset (Fin n) → Bool,
      2 * bs f = (sens f) ^ 2 ∧ (sens f) ^ 2 = n ∧
      ∀ H : Finset (Fin n),
        f H = @Decidable.decide _ (Classical.propDecidable
          (∀ i ∈ Finset.Icc 1 m, g n m i H = true))

end Audit.A3913s3
