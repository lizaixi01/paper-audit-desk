import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s9

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m)
    (n₁ n₂ N₁ N₂ N₀ : ℕ)
    (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂)
    (hcoprime : Nat.Coprime n₁ n₂)
    (r : ℕ)
    (hr : r = 2 ^ m)
    (hr₁ : n₁ * N₁ = r - 1)
    (hr₂ : n₂ * N₂ = r - 1)
    (hN₀ : N₀ = (r - 1) / (2 - 1))
    (hdiv₁ : N₁ ∣ N₀)
    (hdiv₂ : N₂ ∣ N₀)
    (η : ℕ → ℕ → ℝ)
    (A : ℕ → ℕ),
    ∀ w : ℕ,
      A w =
        (if w = 0 then 1 else 0) +
        (if w = n₁ * n₂ then 1 else 0) +
        (Finset.filter
          (fun k =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 - (n₁ : ℝ) / 2 * η k N₂)
          (Finset.range N₂)).card * ((r - 1) / N₂) +
        (Finset.filter
          (fun k =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 + (n₁ : ℝ) / 2 * η k N₂)
          (Finset.range N₂)).card * ((r - 1) / N₂) +
        (Finset.filter
          (fun j =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 - (n₂ : ℝ) / 2 * η j N₁)
          (Finset.range N₁)).card * ((r - 1) / N₁) +
        (Finset.filter
          (fun j =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 + (n₂ : ℝ) / 2 * η j N₁)
          (Finset.range N₁)).card * ((r - 1) / N₁) +
        (Finset.filter
          (fun p =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 -
                (1 : ℝ) / 2 * η p.1 N₁ * η p.2 N₂)
          (Finset.product (Finset.range N₁) (Finset.range N₂))).card *
            ((r - 1) / N₂) +
        (Finset.filter
          (fun p =>
            (w : ℝ) =
              (n₁ * n₂ : ℝ) / 2 +
                (1 : ℝ) / 2 * η p.1 N₁ * η p.2 N₂)
          (Finset.product (Finset.range N₁) (Finset.range N₂))).card *
            ((r - 1) / N₂)

end Audit.A3070s9
