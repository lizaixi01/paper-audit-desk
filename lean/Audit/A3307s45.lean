import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s45

open Classical in
def IsTwoSidedFolner {G : Type*} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  (∀ g : G,
    Filter.Tendsto
      (fun N => ((symmDiff ((Φ N).image (fun x => x * g)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)) ∧
  (∀ g : G,
    Filter.Tendsto
      (fun N => ((symmDiff (Φ N) ((Φ N).image (fun x => g * x))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0))

def IsAmenable (G : Type*) [Group G] [Countable G] : Prop :=
  ∃ Φ : ℕ → Finset G, IsTwoSidedFolner Φ

open Classical in
def HasDensity {G : Type*} (Φ : ℕ → Finset G) (A : Set G) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun N => (((Φ N).filter (fun g => g ∈ A)).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds d)

def HasInnerProd {G : Type*} (Φ : ℕ → Finset G) (f h : G → ℂ) (z : ℂ) : Prop :=
  Filter.Tendsto
    (fun N => (Finset.sum (Φ N) (fun g => f g * starRingEnd ℂ (h g))) / ((Φ N).card : ℂ))
    Filter.atTop (nhds z)

open Classical in
noncomputable def ind {G : Type*} (A : Set G) (g : G) : ℂ :=
  if g ∈ A then 1 else 0

def rshift {G : Type*} [Mul G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun h => f (h * g)

open Classical in
noncomputable def ultraLim {α : Type*} (p : Ultrafilter α) (f : α → ℂ) : ℂ :=
  if h : ∃ z : ℂ, Filter.Tendsto f (p : Filter α) (nhds z) then Classical.choose h else 0

noncomputable def rshiftUltra {G : Type*} [Mul G] (p : Ultrafilter G) (f : G → ℂ) : G → ℂ :=
  fun h => ultraLim p (fun g => f (h * g))

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
    IsAmenable G →
    ∀ (A : Set G) (Φ : ℕ → Finset G),
      IsTwoSidedFolner Φ →
      (∃ d₀ : ℝ, HasDensity Φ A d₀) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (σ : ℕ → ℕ) (p : Ultrafilter G),
          StrictMono σ ∧
          (∀ g : G, p ≠ pure g) ∧
          ∃ (z : G → ℂ) (L d : ℝ),
            (∀ g : G, HasInnerProd (fun N => Φ (σ N)) (rshift g (ind A)) (rshiftUltra p (ind A)) (z g)) ∧
            Filter.Tendsto z (p : Filter G) (nhds (L : ℂ)) ∧
            HasInnerProd (fun N => Φ (σ N)) (fun _ => 1) (ind A) (d : ℂ) ∧
            L ≥ d ^ 2 - ε

end Audit.A3307s45
