import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s28

open Finset Filter
open scoped Classical Topology

abbrev PermSample (n d : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)
abbrev Pattern (v d : ℕ) := Fin (d/2) → Fin v → Fin v → Prop

variable {v d n : ℕ}

def fits (T : Pattern v d) (g : PermSample n d) (f : Fin v ↪ Fin n) :=
  ∀ i a b, T i a b → g i (f a) = f b

def tangle (T : Pattern v d) :=
  0 < v ∧ (∀ a b, Relation.ReflTransGen (fun x y => ∃ i, T i x y ∨ T i y x) a b) ∧
  ∃ (m : ℕ) (g : PermSample m d) (f : Fin v ↪ Fin m), fits T g f

noncomputable def arcNum (T : Pattern v d) : ℕ :=
  ∑ i, ∑ a, ∑ b, if T i a b then 1 else 0

noncomputable def liveDeg (T : Pattern v d) (U : Set (Fin v)) (a : Fin v) : ℕ :=
  ∑ i, ∑ b, if b ∈ U then (if T i a b then 1 else 0) +
    (if T i b a then 1 else 0) else 0

def peel (T : Pattern v d) (U W : Set (Fin v)) : Prop :=
  ∃ a ∈ U, liveDeg T U a = 1 ∧ W = U \ {a}

def terminal (T : Pattern v d) (U : Set (Fin v)) : Prop :=
  Relation.ReflTransGen (peel T) Set.univ U ∧ ∀ a ∈ U, liveDeg T U a ≠ 1

noncomputable def autoCount (T : Pattern v d) (U : Set (Fin v)) :=
  Nat.card {p : Equiv.Perm U // ∀ i (a b : U), T i a b ↔ T i (p a) (p b)}

noncomputable def copies (T : Pattern v d) (g : PermSample n d) :=
  Nat.card {f : Fin v ↪ Fin n // fits T g f}

noncomputable def meanCount (T : Pattern v d) (m : ℕ) : ℝ :=
  (∑ g : PermSample m d, (copies T g : ℝ)) / Fintype.card (PermSample m d)

noncomputable def hitProb (T : Pattern v d) (m : ℕ) : ℝ :=
  (Nat.card {g : PermSample m d // 0 < copies T g} : ℝ) / Fintype.card (PermSample m d)

def claim_1 : Prop :=
  ∀ D : ℕ, 3 ≤ D → Even D → ∀ V : ℕ, ∀ T : Pattern V D, tangle T → V ≤ arcNum T →
    ∀ U, terminal T U →
    let r := arcNum T - V
    let c := (autoCount T U : ℝ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      |meanCount T m - 1/(m:ℝ)^r| ≤ C/(m:ℝ)^(r+1) ∧
      1/((m:ℝ)^r*c) - 1/(2*c^2*(m:ℝ)^(2*r)) - C/(m:ℝ)^(r+1) ≤ hitProb T m

end Audit.A4292s28
