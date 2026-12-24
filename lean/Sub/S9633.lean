import Mathlib
import Audit.A9264

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9633

open Audit.A9264

def changesFrom {α : Type*} [DecidableEq α] (prev : α) : List α → ℕ
  | [] => 0
  | a :: xs => (if prev = a then 0 else 1) + changesFrom a xs

lemma edge_triangle {α : Type*} [DecidableEq α] (p a b : α) :
    (if p = b then 0 else 1) ≤ (if p = a then 0 else 1) + (if a = b then 0 else 1) := by
  by_cases hpb : p = b
  · subst b
    by_cases hpa : p = a <;> simp [hpa]
  · by_cases hpa : p = a
    · subst a
      simp [hpb]
    · by_cases hab : a = b
      · subst b
        simp [hpb, hpa]
      · simp [hpb, hpa, hab]

lemma changesFrom_cons_mono {α : Type*} [DecidableEq α] (p a : α) (xs : List α) :
    changesFrom p xs ≤ changesFrom p (a :: xs) := by
  cases xs with
  | nil => simp [changesFrom]
  | cons b bs =>
      have ht := edge_triangle p a b
      simp only [changesFrom]
      omega

lemma changesFrom_sublist {α : Type*} [DecidableEq α] (p : α) {x y : List α}
    (h : x.Sublist y) : changesFrom p x ≤ changesFrom p y := by
  induction h generalizing p with
  | slnil => simp [changesFrom]
  | cons a h ih =>
      exact le_trans (ih p) (changesFrom_cons_mono p a _) 
  | cons_cons a h ih =>
      simp only [changesFrom]
      exact Nat.add_le_add_left (ih a) _

theorem runs_cons_eq {α : Type*} [DecidableEq α] (a : α) : ∀ xs : List α,
    runs (a :: xs) = 1 + changesFrom a xs
  | [] => by simp [runs, changesFrom]
  | b :: bs => by
      simp only [runs, changesFrom, runs_cons_eq b bs]
      omega

theorem solution : Audit.A9264.claim_1 := by
  intro q n x y hin
  rcases hin with ⟨hxy, _hlen⟩
  cases x with
  | nil => simp [runs]
  | cons a xs =>
      cases y with
      | nil => cases hxy
      | cons b ys =>
          have hcost := changesFrom_sublist b hxy
          have hcost' : (if b = a then 0 else 1) + changesFrom a xs ≤ changesFrom b ys := by
            simpa [changesFrom] using hcost
          have htrans : changesFrom a xs ≤ changesFrom b ys := by omega
          have hx : runs (a :: xs) = 1 + changesFrom a xs := runs_cons_eq a xs
          have hy : runs (b :: ys) = 1 + changesFrom b ys := runs_cons_eq b ys
          rw [hx, hy]
          omega

end Sub.S9633
