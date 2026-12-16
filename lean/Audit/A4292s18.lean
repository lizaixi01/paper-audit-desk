import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s18

open Finset Filter
open scoped Classical Topology

structure Roads (V E : Type) where
  src : E → V
  dst : E → V
  len : E → ℕ
  positive : ∀ a, 0 < len a

variable {V E : Type}

def runs (G : Roads V E) : V → V → List E → Prop
  | u,v,[] => u = v
  | u,v,a::p => u = G.src a ∧ runs G (G.dst a) v p

def walkSize (G : Roads V E) (p : List E) := (p.map G.len).sum

noncomputable def walkCount (G : Roads V E) (u v : V) (k : ℕ) : ENNReal :=
  ∑' _ : {p : List E // runs G u v p ∧ walkSize G p = k}, (1 : ENNReal)

def strong (G : Roads V E) : Prop :=
  ∀ u v, ∃ p, runs G u v p

noncomputable def perron (G : Roads V E) : ENNReal :=
  ⨆ u : V, limsup (fun k : ℕ => walkCount G u u k ^ (1 / (k:ℝ))) atTop

def claim_1 : Prop :=
  ∀ (X A : Type) (G : Roads X A), strong G → ∀ v : X,
    ∀ k₁ k₂ : ℕ, walkCount G v v k₁ * walkCount G v v k₂ ≥ walkCount G v v (k₁+k₂)

end Audit.A4292s18
