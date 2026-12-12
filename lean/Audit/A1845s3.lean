import Mathlib

set_option autoImplicit false

namespace Audit.A1845s3

def reachStep (adj : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = b
  | (t + 1), a, b => ∃ c, adj a c ∧ reachStep adj t c b

noncomputable def gdist (adj : ℕ → ℕ → Prop) (n a b : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, t ≤ n ∧ reachStep adj t a b then Nat.find h else 0

noncomputable def eccVert (adj : ℕ → ℕ → Prop) (n v : ℕ) : ℕ :=
  (Finset.range n).sup (fun u => gdist adj n v u)

noncomputable def avgEcc (adj : ℕ → ℕ → Prop) (n : ℕ) : ℚ :=
  ((Finset.range n).sum (fun v => (eccVert adj n v : ℚ))) / (n : ℚ)

noncomputable def omegaNat (adj : ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj a b)).sup (fun s => s.card)

def pathAdj (m i j : ℕ) : Prop :=
  i < m ∧ j < m ∧ (i + 1 = j ∨ j + 1 = i)

def lollipopAdj (n k i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ i ≠ j ∧ ((i < k ∧ j < k) ∨ ((i + 1 = j ∨ j + 1 = i) ∧ k - 1 ≤ i ∧ k - 1 ≤ j))

noncomputable def eccLollipop (n k : ℕ) : ℚ :=
  avgEcc (lollipopAdj n k) n

noncomputable def omegaLollipop (n k : ℕ) : ℚ :=
  (omegaNat (lollipopAdj n k) n : ℚ)

noncomputable def eccPathInt (m : ℤ) : ℚ :=
  if 0 ≤ m then avgEcc (pathAdj m.toNat) m.toNat else 0

def claim_1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 1 ≤ k → k ≤ n →
    eccLollipop n k * omegaLollipop n k =
      (1 / (n : ℚ)) *
        (((n : ℚ) - (k : ℚ) - 2) * eccPathInt ((n : ℤ) - (k : ℤ) - 2) +
          ((n : ℚ) - (k : ℚ) + 1) * ((k : ℚ) - 2)) *
        (k : ℚ)

end Audit.A1845s3
