import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s31

def supportVector {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (v : Fin k → α) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def neighborhood {k h : ℕ} (Gamma : Fin h → Finset (Fin k))
    (J : Finset (Fin h)) (I : Finset (Fin k)) : Finset (Fin h) :=
  J.filter (fun j => ∃ i ∈ I, i ∈ Gamma j)

def generalPosition {k h : ℕ} {α : Type*} [Field α] [DecidableEq α]
    (Gamma : Fin h → Finset (Fin k))
    (c : Fin h → Fin k → α) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
    (∃ e : I ≃ J, ∀ x : I, (e x).val ∈ Gamma x.val) →
      LinearIndependent α
        (fun j : I => fun r : J => c j.val r.val)

def standardBasis {k : ℕ} {α : Type*} [Zero α] [One α] (i : Fin k) : Fin k → α :=
  fun j => if j = i then (1 : α) else 0

def systematicParity {k h : ℕ} {α : Type*} [Zero α] [One α] [DecidableEq α]
    (c : Fin h → Fin k → α) : Prop :=
  ∀ i : Fin k, ∀ j : Fin h, c j ≠ standardBasis i

def claim_1 : Prop :=
  ∀ (n k h : ℕ), n = k + h →
    ∀ (α : Type*) [Fintype α] [Field α] [DecidableEq α],
      Fintype.card α ≥ n →
      ∀ (Gamma : Fin h → Finset (Fin k))
        (c : Fin h → Fin k → α),
        systematicParity c →
        (∀ j : Fin h, supportVector (c j) = Gamma j) →
        generalPosition Gamma c →
          {S : Finset (Fin k) |
            ∃ v : Fin k → α,
              v ∈ Submodule.span α (Set.range c) ∧
              supportVector v = S} =
          {S : Finset (Fin k) |
            ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
              (∀ I' : Finset (Fin k), I' ⊆ I →
                I'.card < (neighborhood Gamma J I').card) ∧
              S = (J.biUnion Gamma) \ I}

end Audit.A3755s31
