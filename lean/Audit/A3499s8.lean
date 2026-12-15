import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s8

noncomputable def lexLT (α : Type) [LinearOrder α] [DecidableEq α] : List α → List α → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLT α as bs

noncomputable def saList (α : Type) [LinearOrder α] [DecidableEq α] (T : List α) : List ℕ :=
  (List.range T.length).mergeSort (fun i j => lexLT α (T.drop i) (T.drop j))

noncomputable def bwtList (α : Type) [LinearOrder α] [DecidableEq α] [Inhabited α]
    (T : List α) : List α :=
  (saList α T).map (fun i => T.getD ((i + T.length - 1) % T.length) default)

noncomputable def rankCount (α : Type) [DecidableEq α] (B : List α) (c : α) (j : ℕ) : ℕ :=
  ((B.take j).filter (fun x => decide (x = c))).length

noncomputable def cArray (α : Type) [LinearOrder α] [DecidableEq α] (T : List α) (c : α) : ℕ :=
  (T.filter (fun x => decide (x < c))).length

noncomputable def patSeg (α : Type) (P : List α) (i j : ℕ) : List α :=
  (P.drop i).take (j + 1 - i)

noncomputable def saEntry (α : Type) [LinearOrder α] [DecidableEq α] [Inhabited α]
    (T : List α) (p : ℕ) : ℕ :=
  (saList α T).getD (p - 1) default

noncomputable def intervalBeg (α : Type) [LinearOrder α] [DecidableEq α] [Inhabited α]
    (T P : List α) (i j : ℕ) : ℕ :=
  ((List.range T.length).filter
    (fun k => decide (patSeg α P i j < (T.drop (saEntry α T (k + 1)))))).length + 1

noncomputable def intervalEnd (α : Type) [LinearOrder α] [DecidableEq α] [Inhabited α]
    (T P : List α) (i j : ℕ) : ℕ :=
  ((List.range T.length).filter
    (fun k => decide ((T.drop (saEntry α T (k + 1))).take (j + 1 - i) ≤ patSeg α P i j))).length

noncomputable def claim_1 : Prop :=
  ∀ (α : Type) (_ : LinearOrder α) (_ : DecidableEq α) (_ : Inhabited α)
    (T P : List α) (i : ℕ),
    1 ≤ i → i + 1 < P.length →
    letI : LinearOrder α := ‹LinearOrder α›
    letI : DecidableEq α := ‹DecidableEq α›
    letI : Inhabited α := ‹Inhabited α›
    intervalBeg α T P (i - 1) (P.length - 1)
      = rankCount α (bwtList α T) (P.getD (i - 1) default)
          (intervalBeg α T P i (P.length - 1) - 1)
        + cArray α T (P.getD (i + 1) default) + 1
    ∧ intervalEnd α T P (i - 1) (P.length - 1)
      = rankCount α (bwtList α T) (P.getD (i - 1) default)
          (intervalEnd α T P i (P.length - 1))
        + cArray α T (P.getD (i + 1) default)

end Audit.A3499s8
