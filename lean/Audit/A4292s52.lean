import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s52

open Finset Filter
open scoped Classical Topology

structure Net (V D : Type) where
  tail : D → V
  rev : D → D
  back : Function.Involutive rev

variable {X Y D E : Type}

def head (G : Net X D) (a : D) := G.tail (G.rev a)

def nextArc (G : Net X D) (a b : D) := head G a = G.tail b ∧ G.rev a ≠ b

def linked (G : Net X D) (keep : D → Prop) (v w : X) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ a, keep a ∧ G.tail a = i ∧ head G a = j) v w

def connectedN (G : Net X D) := Nonempty X ∧ ∀ i j, linked G (fun _ => True) i j

noncomputable def degreeN (G : Net X D) (x : X) := Nat.card {a : D // G.tail a = x}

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

def turns (G : Net X D) : Roads D {p : D × D // nextArc G p.1 p.2} where
  src p := p.val.1
  dst p := p.val.2
  len _ := 1
  positive _ := Nat.zero_lt_one

noncomputable def irr (G : Net X D) := perron (turns G)

def embeds (d : ℕ) (G : Net X D) : Prop :=
  ∃ (n : ℕ) (g : Fin (d/2) → Equiv.Perm (Fin n))
    (ι : X ↪ Fin n) (ρ : D ↪ Fin n × Fin (d/2) × Bool),
    ∀ a, let x := ρ a
         x.1 = ι (G.tail a) ∧
         ρ (G.rev a) = (ι (head G a),x.2.1,!x.2.2) ∧
         (if x.2.2 then g x.2.1 x.1 else (g x.2.1).symm x.1) = ι (head G a)

noncomputable def orderG (G : Net X D) : ℤ :=
  (Nat.card (Set.range (fun a : D => ({a,G.rev a} : Set D))) : ℤ) - Nat.card X

def criticalOrders (d : ℕ) : Set ℤ :=
  {z | ∃ (v e : ℕ) (G : Net (Fin v) (Fin e)), connectedN G ∧ embeds d G ∧
    ENNReal.ofReal (Real.sqrt ((d:ℝ)-1)) ≤ irr G ∧ orderG G = z}

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d →
    IsLeast (criticalOrders d) (⌈(Real.sqrt ((d:ℝ)-1) + 1) / 2⌉ - 1)

end Audit.A4292s52
