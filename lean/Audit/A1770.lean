import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1770

noncomputable def routeWeight {V : Type} (w : V → V → ℝ)
    (first last : V) : List V → ℝ
  | [] => w first last
  | next :: tail => w first next + routeWeight w next last tail

def goodVertex {V : Type} (w : V → V → ℝ) (v : V) : Prop :=
  ∀ a b c, (a = v ∨ b = v ∨ c = v) → w a c ≤ w a b + w b c

def rootedTour {V : Type} (on : V → Prop) (o : V) (L : List V) : Prop :=
  (o :: L).Nodup ∧ ∀ v, (v ∈ o :: L ↔ on v)

def optimalTour {V : Type} (w : V → V → ℝ) (on : V → Prop) (o : V) (L : List V) : Prop :=
  rootedTour on o L ∧
    ∀ other, rootedTour on o other → routeWeight w o o L ≤ routeWeight w o o other

def claim_1 : Prop :=
  ∀ (n : Nat) (w : Fin n → Fin n → ℝ) (o : Fin n) (T Tb Tg : List (Fin n)), 
    (∀ a b, 0 ≤ w a b ∧ w a b = w b a) → (∀ a, w a a = 0) →
    goodVertex w o →
    (∃ G B : Finset (Fin n), (∀ x, x ∈ G ↔ goodVertex w x) ∧
      (∀ x, x ∈ B ↔ ¬ goodVertex w x) ∧ 3 ≤ G.card ∧ 3 ≤ B.card) →
    optimalTour w (fun _ => True) o T →
    optimalTour w (fun x => ¬ goodVertex w x ∨ x = o) o Tb →
    optimalTour w (goodVertex w) o Tg →
    routeWeight w o o Tb ≤ routeWeight w o o T ∧
    routeWeight w o o Tg ≤ routeWeight w o o T

end Audit.A1770
