import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s33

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

abbrev Laws (d : ℕ) := ∀ n : ℕ, PMF (PermSample n d)

def relabel (τ : Equiv.Perm (Fin n)) (g : PermSample n d) : PermSample n d :=
  fun i => τ * g i * τ⁻¹

noncomputable def meanAt (μ : Laws d) (T : Pattern v d) (m : ℕ) : ℝ :=
  ∑ g : PermSample m d, ((μ m) g).toReal * copies T g

noncomputable def hitAt (μ : Laws d) (T : Pattern v d) (m : ℕ) : ℝ :=
  ∑ g : PermSample m d, if 0 < copies T g then ((μ m) g).toReal else 0

def accurate (S : Set ℕ) (μ : Laws d) (T : Pattern v d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop ⊓ 𝓟 S,
    |meanAt μ T m - (m:ℝ)^v / (m:ℝ)^(arcNum T)| ≤
      C * (m:ℝ)^v / (m:ℝ)^(arcNum T + 1)

def claim_1 : Prop :=
  ∀ D : ℕ, 0 < D → Even D → ∀ (S : Set ℕ) (μ : Laws D),
    (∀ m ∈ S, ∀ (τ : Equiv.Perm (Fin m)) (g : PermSample m D),
      μ m (relabel τ g) = μ m g) →
    (∀ V : ℕ, ∀ T : Pattern V D, tangle T → accurate S μ T) →
    ∀ V : ℕ, ∀ T : Pattern V D, tangle T → V ≤ arcNum T → ∀ U, terminal T U →
    accurate S μ T ∧
    let r := arcNum T - V
    let c := (autoCount T U : ℝ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop ⊓ 𝓟 S,
      1/((m:ℝ)^r*c) - 1/(2*c^2*(m:ℝ)^(2*r)) - C/(m:ℝ)^(r+1) ≤ hitAt μ T m

end Audit.A4292s33
