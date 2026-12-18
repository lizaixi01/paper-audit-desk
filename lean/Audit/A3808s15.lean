import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s15

def incidenceMatrix {V E : Type} [DecidableEq V] (head tail : E → V) : Matrix E V ℝ :=
  fun e v => (if v = head e then (1 : ℝ) else 0) -
    (if v = tail e then (1 : ℝ) else 0)

def weightedAdj {V E : Type} (head tail : E → V) (u v : V) : Prop :=
  ∃ e, (head e = u ∧ tail e = v) ∨ (head e = v ∧ tail e = u)

def graphConnected {V E : Type} (head tail : E → V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (weightedAdj head tail) u v

def graphLaplacian {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (head tail : E → V) (w : E → ℝ) : Matrix V V ℝ :=
  let B : Matrix E V ℝ := incidenceMatrix head tail
  let W : Matrix E E ℝ := fun e f => if e = f then w e else 0
  Matrix.transpose B * W * B

def quadraticForm {V : Type} [Fintype V]
    (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ v, x v * (Matrix.mulVec M x v)

def weightedIncidenceNormSq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V]
    (head tail : E → V) (w : E → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e, w e * (Matrix.mulVec (incidenceMatrix head tail) x e) ^ 2

def edgeEnergy {V E : Type} [Fintype E]
    (head tail : E → V) (w : E → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e, w e * (x (head e) - x (tail e)) ^ 2

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (head tail : E → V) (w : E → ℝ),
      (∀ e, 0 < w e) →
      graphConnected head tail →
      ∀ x : V → ℝ,
        let L := graphLaplacian head tail w
        let Q := quadraticForm L x
        let N := weightedIncidenceNormSq head tail w x
        let S := edgeEnergy head tail w x
        Q = N ∧ 0 ≤ N ∧
        (Q = 0 ↔ N = 0) ∧
        (N = 0 ↔ S = 0) ∧
        (S = 0 ↔ ∀ e, x (head e) - x (tail e) = 0) ∧
        ((∀ e, x (head e) - x (tail e) = 0) ↔
          ∃ c : ℝ, ∀ v : V, x v = c)

end Audit.A3808s15
