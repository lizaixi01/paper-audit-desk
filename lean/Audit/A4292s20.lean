import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s20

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

def retained (G : Roads V E) (K : Set E) : Roads V K where
  src a := G.src a.val
  dst a := G.dst a.val
  len a := G.len a.val
  positive a := G.positive a.val

def claim_1 : Prop :=
  ∀ (X A : Type) [Finite X] [Finite A] (G : ℕ → Roads X A) (K : Set A),
    (∀ i a, (G i).src a = (G 0).src a ∧ (G i).dst a = (G 0).dst a) →
    (∀ a ∈ K, ∀ i, (G i).len a = (G 0).len a) →
    (∀ a ∉ K, Tendsto (fun i => (G i).len a) atTop atTop) →
    Tendsto (fun i => perron (G i)) atTop (𝓝 (perron (retained (G 0) K)))

end Audit.A4292s20
