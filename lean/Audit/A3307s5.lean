import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s5

def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ =>
      ((((fun x : ℕ => x + m) '' (Φ N : Set ℕ) \ (Φ N : Set ℕ)) ∪ ((Φ N : Set ℕ) \ (fun x : ℕ => x + m) '' (Φ N : Set ℕ))).ncard : ℝ) /
        ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

def HasDensAlong (Φ : ℕ → Finset ℕ) (S : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ =>
      (((Φ N : Set ℕ) ∩ S).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds d)

def ShiftSet (A : Set ℕ) (m : ℕ) : Set ℕ :=
  {n : ℕ | n + m ∈ A}

def ShiftByUltrafilter (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n : ℕ | ShiftSet A n ∈ p}

def IsPrincipalUltrafilter (p : Ultrafilter ℕ) : Prop :=
  ∃ n : ℕ, ∀ S : Set ℕ, S ∈ p ↔ n ∈ S

def claim_1 : Prop :=
  ∀ A : Set ℕ,
    (∃ Φ : ℕ → Finset ℕ,
      IsFolnerSeq Φ ∧
      ∃ p : Ultrafilter ℕ,
        ¬ IsPrincipalUltrafilter p ∧
        ∃ d : ℕ → ℝ,
          (∀ n : ℕ, HasDensAlong Φ (ShiftSet A n ∩ ShiftByUltrafilter A p) (d n)) ∧
          ∃ L : ℝ, 0 < L ∧ Filter.Tendsto d (p : Filter ℕ) (nhds L)) →
    ∃ B : Set ℕ,
      ∃ C : Set ℕ,
        B.Infinite ∧ C.Infinite ∧ ∀ b : ℕ, b ∈ B → ∀ c : ℕ, c ∈ C → b + c ∈ A

end Audit.A3307s5
