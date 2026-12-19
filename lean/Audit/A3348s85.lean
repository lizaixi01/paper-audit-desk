import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s85

open Polynomial Finset

def extendWord {F : Type} [Field F] [DecidableEq F] (D : Finset F) (u : D → F) : F → F :=
  fun x => if hx : x∈D then u ⟨x,hx⟩ else 0

noncomputable def interpolateWord {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (u : D → F) : F[X] :=
  Lagrange.interpolate D id (extendWord D u)

def evaluated {F : Type} [Field F] (D : Finset F) (f : F[X]) : D → F :=
  fun x => f.eval x.val

def hamming {F : Type} [Field F] [DecidableEq F] (D : Finset F) (u v : D → F) : ℕ :=
  (D.filter (fun x => extendWord D u x ≠ extendWord D v x)).card

noncomputable def distanceToCode {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (u : D → F) : ℕ :=
  sInf {j : ℕ | ∃ g : F[X], g.degree < (k : WithBot ℕ) ∧ hamming D u (evaluated D g)=j}

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (u : D → F),
      5<Fintype.card F ∧ Fintype.card F-1≤D.card ∧ D.card≤Fintype.card F ∧
        2<k ∧ k<Fintype.card F-3 →
      (interpolateWord D u).degree = ((k+1:ℕ):WithBot ℕ) →
      distanceToCode D k u ≠ D.card-k

end Audit.A3348s85
