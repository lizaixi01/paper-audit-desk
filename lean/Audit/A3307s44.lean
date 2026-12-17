import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s44

open Set Filter
open scoped Topology

noncomputable def relativeSymmetricDifference {G : Type} [DecidableEq G]
    (X Y : Finset G) : ℝ :=
  (((X \ Y) ∪ (Y \ X)).card : ℝ) / (Y.card : ℝ)

def twoSidedFolner {G : Type} [Group G] (F : ℕ → Finset G) : Prop := by
  classical
  exact (∀ n, (F n).Nonempty) ∧ ∀ g : G,
    Tendsto (fun n => relativeSymmetricDifference ((F n).image (fun h => h*g)) (F n)) atTop (𝓝 0) ∧
    Tendsto (fun n => relativeSymmetricDifference ((F n).image (fun h => g*h)) (F n)) atTop (𝓝 0)

noncomputable def densitySample {G : Type} (F : ℕ → Finset G) (A : Set G) (n : ℕ) : ℝ := by
  classical
  exact (((F n).filter fun x => x ∈ A).card : ℝ) / ((F n).card : ℝ)

def rightShiftOfSet {G : Type} [Group G] (A : Set G) (g : G) : Set G :=
  {h | h * g ∈ A}

def ultrafilterShiftOfSet {G : Type} [Group G] (A : Set G) (p : Ultrafilter G) : Set G :=
  {h | {g | h * g ∈ A} ∈ (p : Filter G)}

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (A : Set G),
    (∃ (F : ℕ → Finset G) (p : Ultrafilter G) (d : G → ℝ) (r : ℝ),
      twoSidedFolner F ∧ (∀ g : G, (p : Filter G) ≠ pure g) ∧ 0 < r ∧
      (∀ g : G, Tendsto (densitySample F (rightShiftOfSet A g ∩ ultrafilterShiftOfSet A p))
        atTop (𝓝 (d g))) ∧
      Tendsto d (p : Filter G) (𝓝 r)) →
    ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, b*c ∈ A

end Audit.A3307s44
