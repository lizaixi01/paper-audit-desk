import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s1

abbrev IsEquivRel {α : Type*} [Fintype α] (R : α → α → Bool) : Prop :=
  ∀ a b c : α, R a a = true ∧ (R a b = true → R b a = true) ∧
    (R a b = true → R b c = true → R a c = true)

def classesOf {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Bool) :
    Finset (Finset α) :=
  Finset.image (fun a => Finset.filter (fun b => R a b = true) Finset.univ)
    Finset.univ

def omegaEq {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (R : α → α → Bool) : Finset (α → Fin N) :=
  Finset.filter (fun ω => ∀ a b : α, ω a = ω b ↔ R a b = true) Finset.univ

def omegaLe {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (R : α → α → Bool) : Finset (α → Fin N) :=
  Finset.filter (fun ω => ∀ a b : α, R a b = true → ω a = ω b) Finset.univ

def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirling2 n k + (k + 1) * stirling2 n (k + 1)

def FnTau (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (Nat.factorial (k - 1) : ℝ) * (stirling2 n k : ℝ) *
      (-1 : ℝ) ^ (n - k) * τ ^ k

def claim_1 : Prop :=
  ∀ (n N : ℕ) (τ : ℝ), 0 ≤ τ → τ < 1 / 2 →
    ∀ f : (Fin (2 * n) → Fin N) → ℂ,
      (∑ R ∈ Finset.filter IsEquivRel (Finset.univ : Finset (Fin (2 * n) → Fin (2 * n) → Bool)),
        (τ : ℂ) ^ (classesOf R).card *
          ∑ ω ∈ omegaEq N R, f ω) =
      (∑ R ∈ Finset.filter IsEquivRel (Finset.univ : Finset (Fin (2 * n) → Fin (2 * n) → Bool)),
        (∑ ω ∈ omegaLe N R, f ω) *
          ∏ C ∈ classesOf R, (FnTau C.card τ : ℂ))

end Audit.A3832s1
