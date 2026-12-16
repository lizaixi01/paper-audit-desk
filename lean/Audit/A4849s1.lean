import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s1

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (u : V) : ℝ := G.degree u

noncomputable def blend (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  a • Matrix.diagonal (deg G) + (1-a) • G.adjMatrix ℝ

def vectorFor (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def largest (M : Matrix V V ℝ) : ℝ := sSup {t | ∃ x, vectorFor M t x}

noncomputable def smallest (M : Matrix V V ℝ) : ℝ := sInf {t | ∃ x, vectorFor M t x}

def unitLen (x : V → ℝ) : Prop := ∑ i, (x i)^2 = 1

noncomputable def quadratic (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, M.mulVec x i * x i

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (a : ℝ), 0 ≤ a → a ≤ 1 →
    let M := blend G a
    let vals := {s : ℝ | ∃ x, unitLen x ∧ quadratic M x = s}
    IsGreatest vals (largest M) ∧ IsLeast vals (smallest M) ∧
    ∀ x, unitLen x →
      (largest M = quadratic M x ↔ vectorFor M (largest M) x) ∧
      (smallest M = quadratic M x ↔ vectorFor M (smallest M) x)

end Audit.A4849s1
