import Mathlib

set_option autoImplicit false

namespace Audit.A2515s2

noncomputable def FE_number (u : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

noncomputable def FE_number_order (N : ℕ) (u : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N) 0

noncomputable def F_fun (u t : ℂ) : ℂ :=
  1 / (Complex.exp t - u)

def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 0 < N → ∀ t : ℂ, ∀ k : ℕ,
    (F_fun u t) ^ N =
      1 / (1 - u) ^ N * ((1 - u) / (Complex.exp t - u)) ^ N ∧
    (F_fun u t) ^ N =
      1 / (1 - u) ^ N *
        (∑' l : ℕ, FE_number_order N u l * t ^ l / (Nat.factorial l : ℂ)) ∧
    F_fun u t = ((1 - u) / (Complex.exp t - u)) * (1 / (1 - u)) ∧
    F_fun u t =
      1 / (1 - u) *
        (∑' l : ℕ, FE_number u l * t ^ l / (Nat.factorial l : ℂ)) ∧
    iteratedDeriv k (F_fun u) t =
      ∑' l : ℕ, FE_number u (l + k) * t ^ l / (Nat.factorial l : ℂ)

end Audit.A2515s2
