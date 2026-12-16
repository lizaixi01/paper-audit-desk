import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s48

open Finset Filter
open scoped Classical Topology

structure Typ where
  nv : ℕ
  ne : ℕ
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv

def neighbors (T : Typ) (x y : Fin T.nv) : Prop :=
  ∃ e, (T.src e = x ∧ T.dst e = y) ∨ (T.src e = y ∧ T.dst e = x)

noncomputable def degree (T : Typ) (v : Fin T.nv) : ℕ :=
  (univ.filter fun e => T.src e = v).card + (univ.filter fun e => T.dst e = v).card

def isType (T : Typ) : Prop :=
  0 < T.nv ∧ (∀ x y, Relation.ReflTransGen (neighbors T) x y) ∧
    ∀ v : Fin T.nv, v.val ≠ 0 → 3 ≤ degree T v

abbrev Ltr (d : ℕ) := Fin (d/2) × Bool

structure DataB (T : Typ) (d : ℕ) where
  first : Fin T.ne → Ltr d
  last : Fin T.ne → Ltr d
  fixed : Fin T.ne → Option (List (Ltr d))

def newType (T : Typ) (d B : ℕ) (U : DataB T d) : Prop :=
  ∀ e w, U.fixed e = some w → 0 < w.length ∧ w.length < B ∧
    w.head? = some (U.first e) ∧ w.getLast? = some (U.last e)

def claim_1 : Prop :=
  (∀ r : ℕ, 0 < r → {T : Typ | isType T ∧ (T.ne : ℤ) - T.nv ≤ r}.Finite) ∧
    ∀ T : Typ, isType T → ∀ d B : ℕ, 4 ≤ d → Even d → 0 < B →
      {U : DataB T d | newType T d B U}.Finite

end Audit.A4292s48
