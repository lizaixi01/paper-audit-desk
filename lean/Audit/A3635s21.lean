import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s21

open Finset
open scoped Classical

def posUnit (x : ℝ) : Prop := 0<x ∧ x≤1
def hierarchy (F : ℝ → ℝ) : Prop := (∀ x,posUnit x → posUnit (F x)) ∧ ∀ a b,posUnit a → posUnit b → a≤b → F a≤F b
def small (F : ℝ → ℝ) (a b : ℝ) : Prop := posUnit a ∧ posUnit b ∧ a≤F b
def graph (V : Finset ℕ) (G : Finset (Finset ℕ)) : Prop := (∀ e∈G,e⊆V) ∧ ∀ e∈G,e.card=2
def degree (G : Finset (Finset ℕ)) (v : ℕ) : ℕ := (G.filter (v ∈ ·)).card
def neighborhoodEdges (G : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (G.filter fun e => ∀ u∈e,u≠v ∧ ({v,u}:Finset ℕ)∈G).card
def chromBound (V : Finset ℕ) (G : Finset (Finset ℕ)) (x : ℝ) : Prop :=
  ∃ (k : ℕ) (c : ℕ → ℕ), (k:ℝ)≤x ∧ (∀ v∈V,c v<k) ∧ ∀ u∈V, ∀ v∈V, ({u,v}:Finset ℕ)∈G → c u≠c v
def claim_1 : Prop := ∃ F, hierarchy F ∧ ∀ (z K : ℝ),small F z 1 → z<1 → 0<K → small F (1/K) 1 →
  ∀ D : ℕ, 1≤D → ∀ V G, graph V G → (∀ v∈V,degree G v≤D) →
    (∀ v∈V,(neighborhoodEdges G v:ℝ)≤z*(D:ℝ)^2) → chromBound V G (K*(D:ℝ)/Real.log (1/z))

end Audit.A3635s21
