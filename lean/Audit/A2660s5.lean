import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2660s5

open Filter Topology

noncomputable def Phi (r n : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter
    (fun S => S.card = r ∧ 1 ≤ ∑ i ∈ S, x i)).card

noncomputable def storageF (T r n : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (T : ℝ) ∧ N = Phi r n x}

noncomputable def fracMatchingNum (n : ℕ) (E : Finset (Finset (Fin n))) : ℝ :=
  sSup {t : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ e ∈ E, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ v : Fin n, ∑ e ∈ E.filter (fun e => v ∈ e), w e ≤ 1) ∧
    t = ∑ e ∈ E, w e}

noncomputable def matchingNum (n : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  (E.powerset.filter
    (fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)).sup Finset.card

noncomputable def mZero (s k n : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, e.card = k) ∧ matchingNum n E ≤ s - 1 ∧ N = E.card} + 1

noncomputable def fZero (s : ℝ) (k n : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, e.card = k) ∧ fracMatchingNum n E < s ∧ N = E.card} + 1

noncomputable def erdosGallaiMax (T n : ℕ) : ℕ :=
  max (Nat.choose (2 * T) 2) (Nat.choose n 2 - Nat.choose (n - T) 2)

def claim_1 : Prop :=
  (∀ T : ℕ, 0 < T →
    Tendsto (fun n : ℕ => (storageF T 2 n : ℝ) / (fZero (T : ℝ) 2 n : ℝ)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => (fZero (T : ℝ) 2 n : ℝ) / (mZero T 2 n : ℝ)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => (mZero T 2 n : ℝ) / (erdosGallaiMax T n : ℝ)) atTop (nhds 1)) ∧
  (∀ n T : ℕ, (2 : ℝ) / 5 * (n : ℝ) ≤ (T : ℝ) → (T : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ) →
    erdosGallaiMax T n = Nat.choose (2 * T) 2)

end Audit.A2660s5
