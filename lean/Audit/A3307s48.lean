import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s48

open Classical in
def IsTwoSidedFolner {G : Type} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Φ N).image (fun x => x * g) \ Φ N) ∪
          (Φ N \ (Φ N).image (fun x => x * g))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Φ N \ (Φ N).image (fun x => g * x)) ∪
          ((Φ N).image (fun x => g * x) \ Φ N)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds (0 : ℝ))

noncomputable def besSq {G : Type} (Φ : ℕ → Finset G) (f : G → ℂ) : ENNReal :=
  Filter.limsup
    (fun N : ℕ =>
      ENNReal.ofReal (((Φ N).sum (fun g => ‖f g‖ ^ 2)) / ((Φ N).card : ℝ)))
    Filter.atTop

def InL2 {G : Type} (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  besSq Φ f < ⊤

def besNormLt {G : Type} (Φ : ℕ → Finset G) (f : G → ℂ) (ε : ℝ) : Prop :=
  besSq Φ f < ⊤ ∧ Real.sqrt (besSq Φ f).toReal < ε

def rshift {G : Type} [Group G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun h => f (h * g)

def IsCompactAlong {G : Type} [Group G] (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  InL2 Φ f ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g : G, ∃ h ∈ F, besNormLt Φ (rshift g f - rshift h f) ε

structure Bohr0Data (G : Type) [Group G] (S : Set G) : Type 1 where
  K : Type
  [grp : Group K]
  [top : TopologicalSpace K]
  [cmp : CompactSpace K]
  [t2 : T2Space K]
  [tgrp : IsTopologicalGroup K]
  [ms : MeasurableSpace K]
  [bs : BorelSpace K]
  μ : MeasureTheory.Measure K
  [hm : MeasureTheory.Measure.IsHaarMeasure μ]
  a : G →* K
  U : Set K
  nonempty : U.Nonempty
  isOpen : IsOpen U
  one_mem : (1 : K) ∈ U
  frontier_zero : μ (frontier U) = 0
  eq_preimage : S = a ⁻¹' U

def IsBohr0Set {G : Type} [Group G] (S : Set G) : Prop :=
  Nonempty (Bohr0Data G S)

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Φ : ℕ → Finset G),
    IsTwoSidedFolner Φ →
    ∀ (f : G → ℂ), InL2 Φ f → IsCompactAlong Φ f →
    ∀ (ε : ℝ), 0 < ε →
      ∃ B : Set G, IsBohr0Set B ∧ B ⊆ {g : G | besNormLt Φ (rshift g f - f) ε}

end Audit.A3307s48
