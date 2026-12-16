import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s15

open Finset
open scoped Classical

variable {m n k : ℕ}

abbrev Profits (n k : ℕ) := Fin n → Fin k → ℝ
abbrev Columns (m n k : ℕ) := Fin m → Fin n → Fin k → ℝ
abbrev Prices (m : ℕ) := Fin m → ℝ

noncomputable def net (f : Profits n k) (g : Columns m n k) (p : Prices m)
    (t : Fin n) (j : Fin k) :=
  f t j - ∑ i, p i * g i t j

def bestAction (z : Fin k → ℝ) : Option (Fin k) → Prop
  | none => ∀ j, z j ≤ 0
  | some j => 0 < z j ∧ ∀ q, z q ≤ z j

abbrev Allocation (n k : ℕ) := Fin n → Fin k → ℝ
abbrev OrderOfArrival (n : ℕ) := Equiv.Perm (Fin n)

def sample (σ : OrderOfArrival n) (l : ℕ) :=
  (univ.filter fun t : Fin n => t.val < l).image σ

noncomputable def total (f : Profits n k) (x : Allocation n k) (s : Finset (Fin n)) : ℝ :=
  ∑ t ∈ s, ∑ j, f t j * x t j

def feasible (g : Columns m n k) (b : Prices m) (x : Allocation n k) :=
  (∀ t, (∀ j, 0 ≤ x t j) ∧ ∑ j, x t j ≤ 1) ∧ ∀ i, total (g i) x univ ≤ b i

def dual (f : Profits n k) (g : Columns m n k) (s : Finset (Fin n))
    (p : Prices m) (y : Fin n → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∀ t ∈ s, 0 ≤ y t ∧ ∀ j, net f g p t j ≤ y t

noncomputable def cost (b : Prices m) (ε : ℝ) (l : ℕ) (s : Finset (Fin n))
    (p : Prices m) (y : Fin n → ℝ) : ℝ :=
  let h := ε * Real.sqrt ((n : ℝ) / l)
  (∑ i, ((1 - h) * ((l : ℝ) / n) * b i) * p i) + ∑ t ∈ s, y t

def best (f : Profits n k) (g : Columns m n k) (b : Prices m)
    (ε : ℝ) (l : ℕ) (s : Finset (Fin n)) (p : Prices m) :=
  ∃ y, dual f g s p y ∧ ∀ q z, dual f g s q z → cost b ε l s p y ≤ cost b ε l s q z

def seen (f : Profits n k) (g : Columns m n k) (σ τ : OrderOfArrival n) (l : ℕ) :=
  ∀ t : Fin n, t.val < l → f (σ t) = f (τ t) ∧ ∀ i, g i (σ t) = g i (τ t)

noncomputable def action : Option (Fin k) → Fin k → ℝ
  | none => fun _ => 0
  | some j => fun i => if i = j then 1 else 0

noncomputable def guardAction (g : Columns m n k) (b : Prices m) (σ : OrderOfArrival n)
    (x : Allocation n k) (t : Fin n) (u : Fin k → ℝ) :=
  if ∀ i, (∑ j, g i (σ t) j * u j) ≤ b i - total (g i) x (sample σ t.val) then u else 0

def runDLA (f : Profits n k) (g : Columns m n k) (b : Prices m) (ε : ℝ) (s : ℕ)
    (x : OrderOfArrival n → Allocation n k) : Prop :=
  ∃ (p : OrderOfArrival n → ℕ → Prices m) (q : OrderOfArrival n → Fin n → Option (Fin k)),
    (∀ σ τ l, seen f g σ τ l → p σ l = p τ l) ∧
    (∀ σ τ (t : Fin n), seen f g σ τ (t.val + 1) → q σ t = q τ t) ∧
    ∀ σ (t : Fin n),
      (t.val < s → x σ (σ t) = 0) ∧
      (∀ r : ℕ, let l := 2^r * s
                l ≤ t.val → t.val < 2*l →
                best f g b ε l (sample σ l) (p σ l) ∧
                bestAction (net f g (p σ l) (σ t)) (q σ t) ∧
                x σ (σ t) = guardAction g b σ (x σ) t (action (q σ t)))

def competitive (f : Profits n k) (g : Columns m n k) (b : Prices m) (ε C : ℝ) (s : ℕ) :=
  ∀ (x : OrderOfArrival n → Allocation n k) (y : Allocation n k),
    runDLA f g b ε s x → feasible g b y →
    (1 - C * ε) * total f y univ ≤
      (∑ σ, total f (x σ) univ) / Fintype.card (OrderOfArrival n)

def claim_1 : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
  ∀ m n k : ℕ, 0 < m → 0 < n → 0 < k →
  ∀ (f : Profits n k) (g : Columns m n k) (b : Prices m),
    (∀ t j, 0 ≤ f t j) → (∀ i t j, 0 ≤ g i t j) →
    ¬((∀ i t j, g i t j ≤ 1) ∧ ∃ i t j, g i t j = 1) →
  ∀ (ε : ℝ) (s : ℕ), 0 < ε → (s : ℝ) = ε * n →
    (∀ i t j, g i t j * (D * m * Real.log ((n : ℝ) * k / ε) / ε^2) ≤ b i) →
    competitive f g b ε C s

end Audit.A4427s15
