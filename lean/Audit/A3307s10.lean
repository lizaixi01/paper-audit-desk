import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s10

def IsFolner (Φ : ℕ+ → Finset ℕ+) : Prop :=
  (∀ N : ℕ+, (Φ N).Nonempty) ∧
  (∀ m : ℕ+, Filter.Tendsto
    (fun N : ℕ+ =>
      (((Finset.image (fun n => n + m) (Φ N) \ Φ N) ∪
        (Φ N \ Finset.image (fun n => n + m) (Φ N))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds (0 : ℝ)))

def IsSubsequence (Ψ Φ : ℕ+ → Finset ℕ+) : Prop :=
  ∃ σ : ℕ+ → ℕ+, StrictMono σ ∧ ∀ N : ℕ+, Ψ N = Φ (σ N)

def IsNonPrincipal (p : Ultrafilter ℕ+) : Prop :=
  ¬ ∃ n : ℕ+, ∀ A : Set ℕ+, A ∈ p ↔ n ∈ A

def IsNonNeg (f : ℕ+ → ℂ) : Prop :=
  ∀ n : ℕ+, (f n).im = 0 ∧ 0 ≤ (f n).re

def IsBounded (f : ℕ+ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ+, ‖f n‖ ≤ M

open Classical in
noncomputable def ulim (p : Ultrafilter ℕ+) (g : ℕ+ → ℂ) : ℂ :=
  if h : ∃ x : ℂ, ∀ U : Set ℂ, U ∈ nhds x → {n : ℕ+ | g n ∈ U} ∈ p
  then Classical.choose h else 0

def rshift (m : ℕ+) (f : ℕ+ → ℂ) : ℕ+ → ℂ :=
  fun n => f (n + m)

noncomputable def pushift (p : Ultrafilter ℕ+) (f : ℕ+ → ℂ) : ℕ+ → ℂ :=
  fun n => ulim p (fun m => f (n + m))

noncomputable def besAvg (f h : ℕ+ → ℂ) (Φ : ℕ+ → Finset ℕ+) (N : ℕ+) : ℂ :=
  (Finset.sum (Φ N) (fun n => f n * star (h n))) / ((Φ N).card : ℂ)

def HasBilin (f h : ℕ+ → ℂ) (Φ : ℕ+ → Finset ℕ+) : Prop :=
  ∃ l : ℂ, Filter.Tendsto (besAvg f h Φ) Filter.atTop (nhds l)

open Classical in
noncomputable def bilin (f h : ℕ+ → ℂ) (Φ : ℕ+ → Finset ℕ+) : ℂ :=
  if hl : HasBilin f h Φ then Classical.choose hl else 0

def claim_1 : Prop :=
  ∀ (f : ℕ+ → ℂ), IsNonNeg f → IsBounded f →
  ∀ (Φ : ℕ+ → Finset ℕ+), IsFolner Φ →
  HasBilin (fun _ : ℕ+ => (1 : ℂ)) f Φ →
  ∀ (ε : ℝ), ε > 0 →
  ∃ (Ψ : ℕ+ → Finset ℕ+) (p : Ultrafilter ℕ+),
    IsSubsequence Ψ Φ ∧
    IsNonPrincipal p ∧
    (∀ m : ℕ+, HasBilin (rshift m f) (pushift p f) Ψ) ∧
    ∃ (lhs rhs : ℝ),
      ulim p (fun m => bilin (rshift m f) (pushift p f) Ψ) = (lhs : ℂ) ∧
      bilin (fun _ : ℕ+ => (1 : ℂ)) f Ψ = (rhs : ℂ) ∧
      lhs ≥ rhs ^ 2 - ε

end Audit.A3307s10
