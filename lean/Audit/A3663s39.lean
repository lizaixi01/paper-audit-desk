import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s39

def claim_1 : Prop :=
  ∀ {α : Type*} [Field α] [DecidableEq α] {k n r d : ℕ}
    (C I C' C'' : Finset (Fin k → α))
    (h_r_pos : 0 < r)
    (h_k_pos : 0 < k)
    (h_r_lt_k : r < k)
    (h_r_dvd_k : r ∣ k)
    (h_d_lt : d < r + 3)
    (h_d_ge : 2 ≤ d)
    (h_n : n = k + k / r + d - 2)
    (h_C_card : C.card = n)
    (h_partition : C = I ∪ C' ∪ C'')
    (h_disjoint_IC' : Disjoint I C')
    (h_disjoint_IC'' : Disjoint I C'')
    (h_disjoint_C'C'' : Disjoint C' C'')
    (h_I_card : I.card = k)
    (h_C'_card : C'.card = k / r)
    (h_C''_card : C''.card = d - 2)
    (h_C'_supp_disjoint : ∀ a ∈ C', ∀ b ∈ C', a ≠ b → ∀ i : Fin k, a i ≠ 0 → b i ≠ 0 → False)
    (h_C'_wt : ∀ c ∈ C', (Finset.univ.filter (fun i : Fin k => c i ≠ 0)).card = r)
    (h_C''_wt : ∀ c ∈ C'', (Finset.univ.filter (fun i : Fin k => c i ≠ 0)).card = k)
    (c'' : Fin k → α)
    (h_c'' : c'' ∈ C'')
    (ℓ : ℕ)
    (h_ℓ : (∃ (R : Finset (Fin k → α)) (g : (Fin k → α) → α), R ⊆ C ∧ R.card = ℓ ∧ c'' = ∑ j ∈ R, g j • j) ∧ ∀ m : ℕ, m < ℓ → ¬ ∃ (R : Finset (Fin k → α)) (g : (Fin k → α) → α), R ⊆ C ∧ R.card = m ∧ c'' = ∑ j ∈ R, g j • j),
    ∃ (L : Finset (Fin k → α)), L ⊆ C ∧ L.card = ℓ ∧ c'' = ∑ i ∈ L, i

end Audit.A3663s39
