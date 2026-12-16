import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s17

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

abbrev Beads (G : Roads V E) := Σ a, Fin (G.len a - 1)
abbrev Pieces (G : Roads V E) := Σ a, Fin (G.len a)

def subRoad (G : Roads V E) : Roads (V ⊕ Beads G) (Pieces G) where
  src a := if h : a.2.val = 0 then Sum.inl (G.src a.1)
    else Sum.inr ⟨a.1,a.2.val-1,by have := a.2.isLt; omega⟩
  dst a := if h : a.2.val < G.len a.1 - 1 then Sum.inr ⟨a.1,a.2.val,h⟩
    else Sum.inl (G.dst a.1)
  len _ := 1
  positive _ := Nat.zero_lt_one

def preserves {W F : Type} (G : Roads V E) (H : Roads W F) (ι : W → V) :=
  (∀ u v k, walkCount H u v k = walkCount G (ι u) (ι v) k) ∧ perron H = perron G

def canSuppress (G : Roads V E) (U : Set V) : Prop :=
  (∀ x ∈ U, (∃! a, G.src a = x) ∧ (∃! a, G.dst a = x) ∧
    ¬ ∃ a, G.src a = x ∧ G.dst a = x) ∧
  ¬ ∃ x ∈ U, ∃ p, p ≠ [] ∧ runs G x x p ∧ ∀ a ∈ p, G.src a ∈ U

def claim_1 : Prop :=
  ∀ (X A : Type) (G : Roads X A),
    preserves (subRoad G) G Sum.inl ∧
    (strong G →
      (∀ W : Set X, W.Nonempty → preserves G (inducedRoad G W) Subtype.val) ∧
      (∀ U : Set X, canSuppress G U → Uᶜ.Nonempty →
        preserves G (inducedRoad G Uᶜ) Subtype.val))

end Audit.A4292s17
