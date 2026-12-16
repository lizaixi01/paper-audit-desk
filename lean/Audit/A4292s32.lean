import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s32

open Finset Filter
open scoped Classical Topology

structure Colored (d : ℕ) (V D : Type) where
  start : D → V
  stop : D → V
  color : D → Fin (d/2)

variable {d : ℕ} {V W D E : Type}

def joins (G : Colored d V D) :=
  Nonempty V ∧ ∀ v w, Relation.ReflTransGen
    (fun x y => ∃ a, G.start a = x ∧ G.stop a = y ∨ G.start a = y ∧ G.stop a = x) v w

def tame (G : Colored d V D) := joins G ∧
  (∀ a b, G.start a = G.start b → G.color a = G.color b → a = b) ∧
  ∃ n : ℕ, ∃ (σ : Fin (d/2) → Equiv.Perm (Fin n)) (u : V ↪ Fin n),
    ∀ a, σ (G.color a) (u (G.start a)) = u (G.stop a)

def preserves (T : Colored d V D) (H : Colored d W E) (p : V ↪ W) (q : D ↪ E) :=
  ∀ a, H.start (q a) = p (T.start a) ∧ H.stop (q a) = p (T.stop a) ∧ H.color (q a) = T.color a

def claim_1 : Prop :=
  ∀ d, 0 < d → Even d → ∀ (X A Y B : Type) [Finite X] [Finite A] [Finite Y] [Finite B],
    ∀ (T : Colored d X A) (H : Colored d Y B), tame T → joins H →
    ∀ (p r : X ↪ Y) (q s : A ↪ B), preserves T H p q → preserves T H r s →
    (∀ v, v ∈ Set.range p ∪ Set.range r) → (∀ a, a ∈ Set.range q ∪ Set.range s) →
    (¬ Function.Surjective p ∨ ¬ Function.Surjective q) →
    (Nat.card A : ℤ) - Nat.card X < (Nat.card B : ℤ) - Nat.card Y

end Audit.A4292s32
