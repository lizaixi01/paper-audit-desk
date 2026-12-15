import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s11

def degVal {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def lapAction (k n : ℕ) (E : Finset (Finset (Fin n))) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (degVal E i : ℝ) * (x i) ^ (k - 1)
    - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ j ∈ e.erase i, x j

def isHEigenvalue (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, (∃ i, x i ≠ 0) ∧ ∀ i, lam * (x i) ^ (k - 1) = lapAction k n E x i

def isHypercycle (k r n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (hr : 0 < r) (hk : 1 < k) (φ : Fin r × Fin (k - 1) → Fin n),
    Function.Bijective φ ∧
    E = Finset.univ.image
      (fun s => (Finset.univ.image (fun t => φ (s, t)))
        ∪ {φ (⟨(s.val + 1) % r, Nat.mod_lt _ hr⟩, ⟨0, Nat.sub_pos_of_lt hk⟩)})

def claim_1 : Prop :=
  ∀ (k r n : ℕ) (E : Finset (Finset (Fin n))),
    3 ≤ k →
    Odd k →
    2 ≤ r →
    k ≤ n →
    E.Nonempty →
    (∀ e ∈ E, e.card = k) →
    isHypercycle k r n E →
    isHEigenvalue k n E 2 ∧ ∀ lam : ℝ, isHEigenvalue k n E lam → lam ≤ 2

end Audit.A2916s11
