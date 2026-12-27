import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9492s4

def neighborSet (n : ℕ) (recv : Fin n → ℕ → Fin n → Prop)
    (i : Fin n) (k : ℕ) : Set (Fin n) :=
  {j | j ≠ i ∧ recv i k j}

noncomputable def mcheck (n : ℕ) (tau_low tau_high : ℝ) : ℕ :=
  (Int.toNat (Int.floor (tau_high / tau_low)) + 1) * (n - 1) + 1

noncomputable def mmm (n : ℕ) (tau_low tau_high : ℝ) (K : ℕ) : ℕ :=
  mcheck n tau_low tau_high * n * (K * (n - 1) + 1)

noncomputable def mmu (n : ℕ) (tau_low tau_high : ℝ) (K : ℕ) : ℕ :=
  (K + 1) * mmm n tau_low tau_high K

def globalTimeSet (n : ℕ) (t : Fin n → ℕ → ℝ)
    (recv : Fin n → ℕ → Fin n → Prop)
    (tau : Fin n → ℕ → Fin n → ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ i : Fin n, ∃ k : ℕ,
    r = t i k ∨ ∃ j : Fin n, j ∈ neighborSet n recv i k ∧ r = t i k - tau i k j}

def updateAssumptions (n : ℕ) (t : Fin n → ℕ → ℝ)
    (tau_low tau_high : ℝ) : Prop :=
  0 < tau_low ∧
  (∀ i : Fin n, ∀ k : ℕ,
    tau_low ≤ t i (k + 1) - t i k ∧
    t i (k + 1) - t i k ≤ tau_high) ∧
  (∀ i : Fin n, t i 0 = 0)

def delayAssumptions (n : ℕ) (t : Fin n → ℕ → ℝ)
    (recv : Fin n → ℕ → Fin n → Prop)
    (tau : Fin n → ℕ → Fin n → ℝ)
    (tau_low : ℝ) (K : ℕ) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ, ∀ j : Fin n,
    j ∈ neighborSet n recv i k →
    0 ≤ tau i k j ∧ tau i k j ≤ (K : ℝ) * tau_low

def asynchronous (n : ℕ) (t : Fin n → ℕ → ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ k : ℕ, t i k ≠ t j k

def topologyAssumptions (n : ℕ)
    (A : ℝ → Fin n → Fin n → ℝ)
    (recv : Fin n → ℕ → Fin n → Prop)
    (t : Fin n → ℕ → ℝ) : Prop :=
  (∀ i : Fin n, ∀ k : ℕ, ¬ recv i k i) ∧
  (∀ r : ℝ, 0 ≤ r → ∀ i j : Fin n, 0 ≤ A r i j) ∧
  (∀ i : Fin n, ∀ k : ℕ, ∀ j : Fin n,
    recv i k j → 0 < A (t i k) i j)

def weightBoundAssumptions (n : ℕ)
    (A : ℝ → Fin n → Fin n → ℝ) (a_low a_high : ℝ) : Prop :=
  0 < a_low ∧ a_low ≤ a_high ∧
  (∀ r : ℝ, 0 ≤ r → ∀ i j : Fin n,
    A r i j ≠ 0 → a_low ≤ A r i j ∧ A r i j ≤ a_high)

def globalSequenceAssumptions (n : ℕ) (t : Fin n → ℕ → ℝ)
    (recv : Fin n → ℕ → Fin n → Prop)
    (tau : Fin n → ℕ → Fin n → ℝ) (s : ℕ → ℝ) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ Set.range s = globalTimeSet n t recv tau

def intervalTimes (s : ℕ → ℝ) (a b : ℝ) : Set ℝ :=
  {r | r ∈ Set.range s ∧ a ≤ r ∧ r < b}

def lemmaConclusion (n : ℕ) (t : Fin n → ℕ → ℝ)
    (s : ℕ → ℝ) (tau_low tau_high : ℝ) (K : ℕ) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ,
    Set.Finite (intervalTimes s (t i k) (t i (k + 1))) ∧
    Set.ncard (intervalTimes s (t i k) (t i (k + 1))) ≤
      mmm n tau_low tau_high K

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (tau_low tau_high : ℝ) (K : ℕ)
    (t : Fin n → ℕ → ℝ)
    (recv : Fin n → ℕ → Fin n → Prop)
    (tau : Fin n → ℕ → Fin n → ℝ)
    (A : ℝ → Fin n → Fin n → ℝ)
    (s : ℕ → ℝ),
    updateAssumptions n t tau_low tau_high →
    delayAssumptions n t recv tau tau_low K →
    asynchronous n t →
    topologyAssumptions n A recv t →
    (∃ a_low a_high : ℝ, weightBoundAssumptions n A a_low a_high) →
    globalSequenceAssumptions n t recv tau s →
    lemmaConclusion n t s tau_low tau_high K

end Audit.A9492s4
