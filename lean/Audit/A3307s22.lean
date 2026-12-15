import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s22

structure FolnerSequence where
  members : ℕ → Finset ℕ
  nonempty : ∀ N, (members N).Nonempty
  folner : ∀ m : ℕ,
    Filter.Tendsto
      (fun N =>
        ((((members N).image (fun x => x + m) \ (members N)) ∪
          ((members N) \ ((members N).image (fun x => x + m)))).card : ℝ) /
          ((members N).card : ℝ))
      Filter.atTop
      (nhds 0)

def IsSubsequence (Φ Ψ : FolnerSequence) : Prop :=
  ∃ indices : ℕ → ℕ,
    StrictMono indices ∧ ∀ N, Ψ.members N = Φ.members (indices N)

def BoundedFunction (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C

noncomputable def AverageSquared (Φ : FolnerSequence) (f : ℕ → ℂ) : ℕ → ℝ :=
  fun N =>
    ((Φ.members N).sum (fun n => ‖f n‖ ^ 2) : ℝ) /
      ((Φ.members N).card : ℝ)

def Lp2 (Φ : FolnerSequence) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N, AverageSquared Φ f N ≤ C

noncomputable def Average (Φ : FolnerSequence) (g : ℕ → ℂ) : ℕ → ℂ :=
  fun N =>
    ((Φ.members N).sum g : ℂ) / ((Φ.members N).card : ℂ)

def InnerProductExists
    (Ψ : FolnerSequence) (f h : ℕ → ℂ) : Prop :=
  ∃ z : ℂ,
    Filter.Tendsto
      (Average Ψ (fun n => f n * star (h n)))
      Filter.atTop
      (nhds z)

noncomputable def InnerProduct
    (Ψ : FolnerSequence) (f h : ℕ → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (Average Ψ (fun n => f n * star (h n)))

def Shift (f : ℕ → ℂ) (n : ℕ) : ℕ → ℂ :=
  fun m => f (m + n)

noncomputable def UpperDensity
    (Ψ : FolnerSequence) (S : Set ℕ) : ℝ :=
  Filter.limsup (fun N =>
    ((Ψ.members N).sum (fun n => Set.indicator S (fun _ => (1 : ℝ)) n) : ℝ) /
      ((Ψ.members N).card : ℝ)) Filter.atTop

def WeakMixingAlong
    (Φ : FolnerSequence) (f : ℕ → ℂ) : Prop :=
  ∀ (Ψ : FolnerSequence), IsSubsequence Φ Ψ →
    ∀ h : ℕ → ℂ, BoundedFunction h →
      (∀ n : ℕ, InnerProductExists Ψ (Shift f n) h) →
      ∀ ε : ℝ, 0 < ε →
        UpperDensity Ψ
          {n : ℕ | ε < ‖InnerProduct Ψ (Shift f n) h‖} = 0

noncomputable def claim_1 : Prop :=
  ∀ (Φ : FolnerSequence) (f : ℕ → ℂ),
    Lp2 Φ f →
    WeakMixingAlong Φ f →
    ∀ (Ψ : FolnerSequence), IsSubsequence Φ Ψ →
      ∀ h : ℕ → ℂ, Lp2 Ψ h →
        (∀ n : ℕ, InnerProductExists Ψ (Shift f n) h) →
        Filter.Tendsto
          (fun N =>
            ((Ψ.members N).sum
              (fun n => ‖InnerProduct Ψ (Shift f n) h‖) : ℝ) /
              ((Ψ.members N).card : ℝ))
          Filter.atTop
          (nhds 0)

end Audit.A3307s22
