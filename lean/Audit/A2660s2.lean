import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2660s2

def KGraph (n k : ℕ) : Type :=
  { E : Finset (Finset (Fin n)) // ∀ e ∈ E, e.card = k }

def deltaDeg (d n k : ℕ) (H : KGraph n k) : ℕ :=
  (((Finset.powersetCard d Finset.univ).image
    (fun S => (H.1.filter (fun e => S ⊆ e)).card)).min).getD 0

noncomputable def nuStar {n k : ℕ} (H : KGraph n k) : ℝ :=
  sSup {x : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ e, 0 ≤ w e) ∧ (∀ e, w e ≤ 1) ∧
    (∀ v : Fin n, ∑ e ∈ H.1.filter (fun e => v ∈ e), w e ≤ 1) ∧
    x = ∑ e ∈ H.1, w e}

noncomputable def fThresh (d k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ H : KGraph n k,
    m ≤ deltaDeg d n k H → (n : ℝ) / (k : ℝ) ≤ nuStar H}

def claim_1 : Prop :=
  ∀ k d : ℕ, 3 ≤ k → (k : ℤ) - 4 ≤ (d : ℤ) → (d : ℤ) ≤ (k : ℤ) - 1 →
    Asymptotics.IsEquivalent Filter.atTop
      (fun t : ℕ => (fThresh d k (k * t) : ℝ))
      (fun t : ℕ => (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ (k - d)) *
        (Nat.choose (k * t - d) (k - d) : ℝ))

end Audit.A2660s2
