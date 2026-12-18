import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s6

open MeasureTheory Set
open scoped Classical BigOperators
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Internal {V : Type} (v0 v1 vz : V) := {v : V // v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz}

noncomputable def unitAxis (d : ℕ) : Pos d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1:ℝ) else 0)
noncomputable def embedComplex (d : ℕ) (z : ℂ) : Pos d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then z.re else if i.val = 1 then z.im else 0)

noncomputable def position {V : Type} [DecidableEq V] (d : ℕ) (v0 v1 vz : V)
    (z : ℂ) (x : Internal v0 v1 vz → Pos d) (v : V) : Pos d :=
  if h0 : v = v0 then 0 else if h1 : v = v1 then unitAxis d
  else if hz : v = vz then embedComplex d z else x ⟨v,h0,h1,hz⟩

noncomputable def propagator {V : Type} [DecidableEq V] (d : ℕ) (v0 v1 vz : V)
    (z : ℂ) (x : Internal v0 v1 vz → Pos d) (edge : V × V) : ℝ :=
  (‖position d v0 v1 vz z x edge.1 - position d v0 v1 vz z x edge.2‖ ^ ((d:ℝ)-2))⁻¹

noncomputable def integrand {V : Type} [DecidableEq V] (d m : ℕ) (v0 v1 vz : V)
    (edge : Fin m → V × V) (z : ℂ) (x : Internal v0 v1 vz → Pos d) : ℝ :=
  ∏ k : Fin m, propagator d v0 v1 vz z x (edge k)

def subgraph {V : Type} {m : ℕ} (edge : Fin m → V × V)
    (vertices : Finset V) (edges : Finset (Fin m)) : Prop :=
  ∀ k ∈ edges, (edge k).1 ∈ vertices ∧ (edge k).2 ∈ vertices

def internalVertices {V : Type} [DecidableEq V] {m : ℕ} (v0 v1 vz : V)
    (edge : Fin m → V × V) (vertices : Finset V) (edges : Finset (Fin m)) : Finset V :=
  vertices.filter (fun v => v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz ∧
    ∀ k : Fin m, (edge k).1 = v ∨ (edge k).2 = v → k ∈ edges)

def infraredFinite {V : Type} [DecidableEq V] (d m : ℕ) (v0 v1 vz : V)
    (edge : Fin m → V × V) : Prop :=
  ∀ (vertices : Finset V) (edges : Finset (Fin m)), subgraph edge vertices edges →
    0 < edges.card →
    (d:ℝ)*((internalVertices v0 v1 vz edge vertices edges).card:ℝ) < ((d:ℝ)-2)*(edges.card:ℝ)

def ultravioletFinite {V : Type} [DecidableEq V] (d m : ℕ) (v0 v1 vz : V)
    (edge : Fin m → V × V) : Prop :=
  ∀ (vertices : Finset V) (edges : Finset (Fin m)), subgraph edge vertices edges →
    0 < edges.card → (vertices.filter (fun v => v = v0 ∨ v = v1 ∨ v = vz)).card ≤ 1 →
    ((d:ℝ)-2)*(edges.card:ℝ) < (d:ℝ)*((vertices.card:ℝ)-1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (v0 v1 vz : V),
    v0 ≠ v1 → v0 ≠ vz → v1 ≠ vz →
    ∀ (d : ℕ), 3 ≤ d → ∀ (m : ℕ) (edge : Fin m → V × V),
      (∀ k, (edge k).1 ≠ (edge k).2) →
      ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
        (Integrable (integrand d m v0 v1 vz edge z) ↔
          infraredFinite d m v0 v1 vz edge ∧ ultravioletFinite d m v0 v1 vz edge)

end Audit.A3410s6
