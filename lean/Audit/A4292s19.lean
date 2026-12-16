import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s19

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

abbrev ReturnE (G : Roads V E) (W : Set V) :=
  {a : W × W × List E // runs G a.1.val a.2.1.val a.2.2 ∧
    0 < walkSize G a.2.2 ∧ ∀ e ∈ a.2.2.tail, G.src e ∉ W}

def inducedRoad (G : Roads V E) (W : Set V) : Roads W (ReturnE G W) where
  src a := a.val.1
  dst a := a.val.2.1
  len a := walkSize G a.val.2.2
  positive a := a.property.2.1

noncomputable def radiusM (G : Roads V E) (i j : V) : ENNReal :=
  ⨆ z : ℝ, ⨆ (_ : 0 < z), ⨆ (_ : (∑' k : ℕ, walkCount G i j k * ENNReal.ofReal z ^ k) < ⊤),
    ENNReal.ofReal z

noncomputable def entry (G : Roads V E) (i j : V) (z : ℝ) : ENNReal :=
  ∑' a : {e : E // G.src e = i ∧ G.dst e = j}, (ENNReal.ofReal z)^(G.len a.val)

def convergesZ (G : Roads V E) (z : ℝ) : Prop := ∀ i j, entry G i j z < ⊤

noncomputable def matZ (G : Roads V E) (z : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (entry G i j z).toReal

def rationalZ (G : Roads V E) : Prop :=
  ∀ i j, ∃ p q : Polynomial ℝ, q.eval 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝[>] (0:ℝ), entry G i j z < ⊤ ∧
      q.eval z * (entry G i j z).toReal = p.eval z

noncomputable def threshold (P : ℝ → Prop) : ENNReal :=
  ⨆ z : ℝ, ⨆ (_ : 0 < z), ⨆ (_ : P z), ENNReal.ofReal z

def finiteCriteria [Fintype V] [DecidableEq V] (G : Roads V E) : Prop :=
  let R := (perron G)⁻¹
  let detVal := fun z : ℝ => (1 - matZ G z).det
  R = threshold (fun z => convergesZ G z ∧
      ∀ eigVal : ℝ, (∃ v : V → ℝ, v ≠ 0 ∧ (matZ G z).mulVec v = eigVal • v) → eigVal < 1) ∧
  R = threshold (fun z => convergesZ G z ∧ ∀ y : ℝ, 0 < y → y < z →
      convergesZ G y ∧ 0 < detVal y) ∧
  (rationalZ G → ∃ z : ℝ, R = ENNReal.ofReal z ∧
    IsLeast {x : ℝ | 0 < x ∧ convergesZ G x ∧ detVal x = 0} z)

def claim_1 : Prop :=
  ∀ (X A : Type) [Countable X] [Countable A] (G : Roads X A), strong G →
    (∀ i j, (perron G)⁻¹ = radiusM G i j) ∧
    (∀ [Fintype X] [DecidableEq X], finiteCriteria G) ∧
    (Finite X → Finite A → rationalZ G) ∧
    (Finite X → Finite A → ∀ W : Set X, W.Nonempty → rationalZ (inducedRoad G W))

end Audit.A4292s19
