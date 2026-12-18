import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s13

open Matrix
open scoped BigOperators

abbrev WMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Edge (n : ℕ) := Fin n × Fin n

def connected {n : ℕ} (w : WMatrix n) : Prop :=
  0 < n ∧ ∀ u v, Relation.ReflTransGen (fun a b => 0 < w a b) u v

noncomputable def laplacian {n : ℕ} (w : WMatrix n) : WMatrix n :=
  fun i j => if i = j then ∑ v, w i v else -w i j

def pseudoInverse {n : ℕ} (A P : WMatrix n) : Prop :=
  A*P*A=A ∧ P*A*P=P ∧ (A*P).transpose=A*P ∧ (P*A).transpose=P*A

noncomputable def edgeVector {n : ℕ} (u v : Fin n) (i : Fin n) : ℝ :=
  (if i=u then 1 else 0)-(if i=v then 1 else 0)

noncomputable def resistance {n : ℕ} (P : WMatrix n) (e : Edge n) : ℝ :=
  ∑ i, ∑ j, edgeVector e.1 e.2 i * P i j * edgeVector e.1 e.2 j

noncomputable def edges {n : ℕ} (w : WMatrix n) : Finset (Edge n) :=
  open Classical in Finset.univ.filter (fun e => e.1 < e.2 ∧ 0 < w e.1 e.2)

noncomputable def degree {n : ℕ} (w : WMatrix n) (v : Fin n) : ℕ :=
  open Classical in (Finset.univ.filter (fun u => 0 < w v u)).card

noncomputable def denominator {n : ℕ} (w : WMatrix n) (z : Edge n → ℝ) : ℝ :=
  ∑ e ∈ edges w, w e.1 e.2 * z e

noncomputable def density {n : ℕ} (w : WMatrix n) (z : Edge n → ℝ) (e : Edge n) : ℝ :=
  w e.1 e.2 * z e / denominator w z

noncomputable def uniformBound {n : ℕ} (w : WMatrix n) (e : Edge n) : ℝ :=
  (n : ℝ) * min (degree w e.1 : ℝ) (degree w e.2 : ℝ)

noncomputable def mixture {n : ℕ} (w : WMatrix n) (z : Edge n → ℝ) (e : Edge n) : ℝ :=
  (density w z e + 1 / uniformBound w e)/2

def approximation {n : ℕ} (w : WMatrix n) (P : WMatrix n) (z : Edge n → ℝ) : Prop :=
  (∀ e ∈ edges w, resistance P e / 2 ≤ z e) ∧
    denominator w z ≤ 2 * denominator w (resistance P)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (w P : WMatrix n) (z : Edge n → ℝ),
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) → (∀ i j, 0 ≤ w i j) →
    connected w → pseudoInverse (laplacian w) P → approximation w P z →
    (∑ e ∈ edges w, mixture w z e) = 1 ∧
    (∀ e ∈ edges w, 0 < mixture w z e) ∧
    (∀ e ∈ edges w, (1/2 : ℝ) / uniformBound w e ≤ mixture w z e) ∧
    ∃ t : Edge n → ℝ, approximation w P t ∧
      ∀ e ∈ edges w, mixture w z e = density w t e

end Audit.A3800s13
