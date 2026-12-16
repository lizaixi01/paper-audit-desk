import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s25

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

def turns {U : Type} (r : U → U → Prop) (w : U → ℕ) : Roads U {q : U × U // r q.1 q.2 ∧ 0 < w q.1} where
  src q := q.val.1
  dst q := q.val.2
  len q := w q.val.1
  positive q := q.property.2

noncomputable def irValue (G : Net X D) (w : D → ℕ) := perron (turns (nextArc G) w)

def boundedDeg (G : Net X D) :=
  ∃ r, ∀ x : X, Finite {a : D // G.tail a = x} ∧ degreeN G x ≤ r

noncomputable def adj (G : Net X D) (f : X → ℝ) (v : X) :=
  ∑' a : {e : D // G.tail e = v}, f (head G a.val)

noncomputable def ltwo (f : X → ℝ) : ℝ := Real.sqrt (∑' v, (f v)^2)

noncomputable def opSup (G : Net X D) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧ ltwo (adj G f) = r}

abbrev Grove (G : Net X D) (d : ℕ) :=
  X ⊕ (Σ v : X, Fin (d - degreeN G v) × List (Fin (d-1)))

def upOne {d : ℕ} {v : X} (G : Net X D) (k : Fin (d - degreeN G v)) :
    List (Fin (d-1)) → Grove G d
  | [] => Sum.inl v
  | _::t => Sum.inr ⟨v,k,t⟩

noncomputable def treeOp (G : Net X D) (d : ℕ) (f : Grove G d → ℝ) : Grove G d → ℝ
  | Sum.inl v => adj G (fun x => f (Sum.inl x)) v +
      ∑ j : Fin (d - degreeN G v), f (Sum.inr ⟨v,j,[]⟩)
  | Sum.inr ⟨v,k,t⟩ => f (upOne G k t) +
      ∑ j : Fin (d-1), f (Sum.inr ⟨v,k,j::t⟩)

noncomputable def treeNorm (G : Net X D) (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : Grove G d → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧
      ltwo (treeOp G d f) = r}

noncomputable def transfer (G : Net X D) (d : ℝ) (n : ℕ) (v w : X) : ℝ :=
  if n = 1 then Nat.card {a : D // G.tail a = v ∧ head G a = w}
  else if v = w ∧ Even n ∧ 0 < n then
    (d-degreeN G v) * (d-1)^(n/2-1) * catalan (n/2-1)
  else 0

noncomputable def kernelWalk [Fintype X] (G : Net X D) (d : ℝ) (n : ℕ) : X → X → ℝ :=
  Nat.strongRecOn (motive := fun _ => X → X → ℝ) n fun k prev v w =>
    (if k = 0 ∧ v = w then 1 else 0) +
      ∑ j : Fin k, ∑ u : X, transfer G d (k-j.val) v u * prev j.val j.isLt u w

noncomputable def continued [Fintype X] (G : Net X D) (d : ℝ) :=
  ⨆ v : X, limsup (fun n : ℕ => kernelWalk G d n v v ^ (1/(n:ℝ))) atTop

def dichotomy (x t d : ℝ) : Prop :=
  (x = 2*Real.sqrt (d-1) ↔ t ≤ Real.sqrt (d-1)) ∧
  (x > 2*Real.sqrt (d-1) ↔ t > Real.sqrt (d-1))

def claim_1 : Prop :=
  ∀ (U A : Type) [Fintype U] [Finite A] (G : Net U A), connectedN G →
    let t := (irValue G (fun _ => 1)).toReal
    (∀ d : ℕ, 3 ≤ d → (∀ x, degreeN G x ≤ d) → dichotomy (treeNorm G d) t d) ∧
    (∀ d : ℝ, 2 < d → (∀ x, (degreeN G x : ℝ) ≤ d) → dichotomy (continued G d) t d)

end Audit.A4292s25
