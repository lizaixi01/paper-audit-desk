import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3592s7

open Finset
open scoped Classical

abbrev Vertices := Finset ℕ
abbrev MultiEdge := Vertices × ℕ
abbrev MultiEdges := Finset MultiEdge

noncomputable def reciprocal (n : ℕ) : ℝ := 1/(n:ℝ)

def hierarchyFunction (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → x ≤ 1 → 0 < f x ∧ f x ≤ 1) ∧
  ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → f x ≤ f y

def hierarchy (f : ℝ → ℝ) (N D C r : ℕ) : Prop :=
  let tiers := [[reciprocal N,reciprocal D,reciprocal C],[reciprocal r]]
  (∀ A ∈ tiers, ∀ x ∈ A, 0 < x ∧ x ≤ 1) ∧
  tiers.IsChain (fun A B => ∀ a ∈ A, ∀ b ∈ B, a ≤ f b)

def linearMulti (V : Vertices) (H : MultiEdges) : Prop :=
  (∀ e ∈ H, e.1 ⊆ V) ∧
  ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e.1 ∩ g.1).card ≤ 1

def linear (V : Vertices) (H : MultiEdges) : Prop :=
  linearMulti V H ∧ Set.InjOn Prod.fst (H : Set MultiEdge)
def uniform (H : MultiEdges) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.1.card = r
def degree (H : MultiEdges) (v : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e.1)).card
def multiplicity (H : MultiEdges) (s : Vertices) : ℕ :=
  (H.filter fun e => e.1 = s).card
def traceMultiplicity (H : MultiEdges) (V s : Vertices) : ℕ :=
  (H.filter fun e => e.1 ∩ V = s ∧ s.Nonempty).card

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ f, hierarchyFunction f ∧
    ∀ (N₀ D₀ C₀ r N D C : ℕ),
      hierarchy f N₀ D₀ C₀ r → 3 ≤ r → N₀ ≤ N → D₀ ≤ D → C₀ ≤ C →
      ∀ (V : Vertices) (H : MultiEdges), V.card = N → linearMulti V H →
        (∀ v ∈ V, (degree H v : ℝ) ≤ D) → (∀ e ∈ H, e.1.card ≤ r) →
        ∃ (W : Vertices) (J : MultiEdges), V ⊆ W ∧ linear W J ∧ uniform J r ∧
          W.card ≤ r*(r-1)^2*D^3*N ∧
          (∀ s : Vertices, multiplicity H s ≤ traceMultiplicity J V s ∧
            (multiplicity H s < traceMultiplicity J V s → s.card = 1)) ∧
          (∀ v ∈ W, D ≤ degree J v+C ∧ degree J v ≤ D) ∧
          (∀ v ∈ V, D ≤ degree H v+C → degree J v = degree H v)

end Audit.A3592s7
