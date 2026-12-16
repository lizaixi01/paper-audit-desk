import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s23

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

def unitNet (G : Net X D) : Roads X D where
  src := G.tail
  dst := head G
  len _ := 1
  positive _ := Nat.zero_lt_one

def boundedDeg (G : Net X D) :=
  ∃ r, ∀ x : X, Finite {a : D // G.tail a = x} ∧ degreeN G x ≤ r

noncomputable def adj (G : Net X D) (f : X → ℝ) (v : X) :=
  ∑' a : {e : D // G.tail e = v}, f (head G a.val)

noncomputable def ltwo (f : X → ℝ) : ℝ := Real.sqrt (∑' v, (f v)^2)

noncomputable def opSup (G : Net X D) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧ ltwo (adj G f) = r}

def claim_1 : Prop :=
  ∀ (U A : Type) (G : Net U A), boundedDeg G → connectedN G → ∀ v : U,
    let c := fun k => (walkCount (unitNet G) v v k).toReal
    (∀ k : ℕ, 0 < k → c k ≤ opSup G ^ k) ∧
    Tendsto (fun r : ℕ => c (2*r) ^ (1 / (2*(r:ℝ)))) atTop (𝓝 (opSup G))

end Audit.A4292s23
