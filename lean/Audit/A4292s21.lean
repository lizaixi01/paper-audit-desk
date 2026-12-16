import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s21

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

noncomputable def pieces (w : D → ℕ) (S : Set D) (a : D) : ℕ := if a ∈ S then w a else 1

abbrev Segments (w : D → ℕ) (S : Set D) := Σ a : D, Fin (pieces w S a)

def pieceNext (G : Net X D) (w : D → ℕ) (S : Set D) (a b : Segments w S) : Prop :=
  (a.1 = b.1 ∧ b.2.val = a.2.val + 1) ∨
  (a.2.val + 1 = pieces w S a.1 ∧ b.2.val = 0 ∧ nextArc G a.1 b.1)

noncomputable def afterSplit (G : Net X D) (w : D → ℕ) (S : Set D) :=
  perron (turns (pieceNext G w S) (fun a => if a.1 ∈ S then 1 else w a.1))

def suppressedFrom (H : Net Y E) (G : Net X D) (w : D → ℕ) : Prop :=
  connectedN H ∧ ∃ f : E ≃ Segments w Set.univ,
    ∀ a b, (head H a = H.tail b ↔
      ((f a).1 = (f b).1 ∧ (f b).2.val = (f a).2.val + 1) ∨
      ((f a).2.val + 1 = w (f a).1 ∧ (f b).2.val = 0 ∧ head G (f a).1 = G.tail (f b).1) ∨
      (f b = f (H.rev a))) ∧
      (f (H.rev a)).1 = G.rev (f a).1 ∧
      (f (H.rev a)).2.val + (f a).2.val + 1 = w (f a).1

def claim_1 : Prop :=
  ∀ (U F : Type) (G : Net U F) (w : F → ℕ),
    (∀ a, 0 < w a ∧ w (G.rev a) = w a) →
    (∀ S : Set F, (∀ a ∈ S, G.rev a ∈ S ∧ G.rev a ≠ a) →
      afterSplit G w S = irValue G w) ∧
    ((∀ a, G.rev a = a → w a = 1) →
      afterSplit G w Set.univ = irValue G w ∧
      ∀ (W A : Type) (H : Net W A), suppressedFrom H G w →
        irValue H (fun _ => 1) = irValue G w)

end Audit.A4292s21
