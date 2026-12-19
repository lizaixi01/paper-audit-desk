import Mathlib
import Audit.A1770

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8086

open Audit.A1770
open scoped Classical
variable {V : Type} {w : V → V → ℝ} {o a b : V}

theorem skip (h : goodVertex w a ∨ goodVertex w b) (tail : List V) :
    routeWeight w a o tail ≤ w a b + routeWeight w b o tail := by
  have triangle (x) : w a x ≤ w a b + w b x := by
    rcases h with ha|hb
    · exact ha a b x (Or.inl rfl)
    · exact hb a b x (Or.inr (Or.inl rfl))
  cases tail with
  | nil => exact triangle _
  | cons x xs =>
    rw [routeWeight,routeWeight]
    linarith [triangle x]

theorem shortcut (keep : V → Prop)
    (ok : ∀ a, keep a → ∀ b, ¬keep b → goodVertex w a ∨ goodVertex w b)
    (ha : keep a) (tail : List V) :
    routeWeight w a o (tail.filter fun v => decide (keep v)) ≤ routeWeight w a o tail := by
  induction tail generalizing a with
  | nil => exact le_rfl
  | cons b L ih =>
    by_cases hb : keep b
    · simp only [List.filter_cons,decide_eq_true hb,ite_true,routeWeight]
      exact add_le_add le_rfl (ih hb)
    · simp only [List.filter_cons,decide_eq_false hb,Bool.false_eq_true,ite_false,routeWeight]
      exact (ih ha).trans (skip (ok a ha b hb) L)

theorem restrict {T U : List V} (all : rootedTour (fun _ => True) o T)
    (keep : V → Prop) (root : keep o)
    (ok : ∀ a, keep a → ∀ b, ¬keep b → goodVertex w a ∨ goodVertex w b)
    (best : optimalTour w keep o U) :
    routeWeight w o o U ≤ routeWeight w o o T := by
  apply le_trans _ (shortcut keep ok root T)
  apply best.2
  have eq : (o::T).filter (fun v => decide (keep v)) =
      o::T.filter (fun v => decide (keep v)) := by simp [root]
  rw [rootedTour,←eq]
  refine ⟨all.1.filter _,?_⟩
  intro v
  simp [List.mem_filter,(all.2 v).mpr trivial]

theorem prove_claim_1 : Audit.A1770.claim_1 := by
  intro n w o T Tb Tg _ _ good _ whole optB optG
  constructor
  · refine restrict whole.1 _ (Or.inr rfl) ?_ optB
    intro a _ b off
    exact Or.inr (by by_contra h;exact off (Or.inl h))
  · exact restrict whole.1 _ good (fun _ h _ _ => Or.inl h) optG

end Sub.S8086
