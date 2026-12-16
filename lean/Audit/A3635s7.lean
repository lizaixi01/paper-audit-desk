import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s7

def MuchLess (a b : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, MonotoneOn f (Set.Ioc 0 1) ∧ a ∈ Set.Ioc 0 1 ∧ b ∈ Set.Ioc 0 1 ∧ a ≤ f b

structure MHG where
  V : Finset ℕ
  E : Multiset (Finset ℕ)

def MHG.linear (H : MHG) : Prop :=
  ∀ e ∈ H.E, ∀ f ∈ H.E, e ≠ f → (e ∩ f).card ≤ 1

def MHG.uniform (H : MHG) (r : ℕ) : Prop :=
  ∀ e ∈ H.E, e.card = r

def MHG.degree (H : MHG) (v : ℕ) : ℕ :=
  (H.E.filter (fun e => v ∈ e)).card

def MHG.maxDegree (H : MHG) : ℕ :=
  H.V.sup (fun v => H.degree v)

def MHG.numVertices (H : MHG) : ℕ :=
  H.V.card

def MHG.restrict (H : MHG) (S : Finset ℕ) : MHG where
  V := S
  E := (H.E.map (fun e => e ∩ S)).filter (fun e => e ≠ ∅)

def MHG.subset (H H' : MHG) : Prop :=
  ∀ e, H.E.count e ≤ H'.E.count e

def claim_1 : Prop :=
  ∀ (r N₀ D₀ C₀ N C D : ℕ),
    3 ≤ r →
    0 < N₀ → 0 < D₀ → 0 < C₀ →
    MuchLess (1 / (N₀ : ℝ)) (1 / (r : ℝ)) →
    MuchLess (1 / (D₀ : ℝ)) (1 / (r : ℝ)) →
    MuchLess (1 / (C₀ : ℝ)) (1 / (r : ℝ)) →
    N₀ ≤ N → C₀ ≤ C → D₀ ≤ D →
    ∀ (H : MHG),
      H.numVertices = N →
      H.linear →
      H.maxDegree ≤ D →
      (∀ e ∈ H.E, e.card ≤ r) →
      ∃ (Hunif : MHG),
        Hunif.uniform r ∧
        Hunif.linear ∧
        H.subset (Hunif.restrict H.V) ∧
        (∀ e ∈ (Hunif.restrict H.V).E, H.E.count e = 0 → e.card = 1) ∧
        (∀ v ∈ Hunif.V, (D : ℤ) - (C : ℤ) ≤ (Hunif.degree v : ℤ) ∧ (Hunif.degree v : ℤ) ≤ (D : ℤ)) ∧
        (∀ v ∈ H.V, (D : ℤ) - (C : ℤ) ≤ (H.degree v : ℤ) → Hunif.degree v = H.degree v) ∧
        Hunif.numVertices ≤ r * (r - 1)^2 * D^3 * N

end Audit.A3635s7
