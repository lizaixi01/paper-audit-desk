import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8970

def auditTailV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).1 else (ends e.1).2

def auditHeadV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).2 else (ends e.1).1

def auditRoute {V E : Type} (ends : E → V × V) (x y : V)
    (p : List (E × Bool)) : Prop :=
  (x :: p.map (auditHeadV ends)) = p.map (auditTailV ends) ++ [y]

def auditNonBacktracking {V E : Type} (ends : E → V × V)
    (x y : V) (p : List (E × Bool)) : Prop :=
  auditRoute ends x y p ∧
    ∀ (a b : List (E × Bool)) (e f : E × Bool),
      p = a ++ e :: f :: b → auditTailV ends e ≠ auditHeadV ends f

def auditExcessAtMost {V E : Type} (ends : E → V × V) (w : ℕ) : Prop :=
  ∃ cut : Finset E, cut.card ≤ w ∧ ∀ e ∉ cut,
    ¬ ∃ p, auditRoute ends (ends e).1 (ends e).2 p ∧
      ∀ f ∈ p, f.1 ≠ e ∧ f.1 ∉ cut

def auditAtMost {A : Type} (p : A → Prop) (k : ℕ) : Prop :=
  Nonempty ({u // p u} ↪ Fin k)

def claim_1 : Prop :=
  ∀ (V E : Type) (ends : E → V × V) (w : ℕ), auditExcessAtMost ends w →
    ∀ i j : V,
      (∀ L k : ℕ, 1 ≤ k →
        (∃ p, auditRoute ends i j p ∧ p.length = L) →
        (∀ p, auditRoute ends i j p → L ≤ p.length) →
        auditAtMost (fun p => auditNonBacktracking ends i j p ∧
          p.length = L + k - 1) (2 ^ (w * k))) ∧
      ∀ (U : Set V) (H : Set E) (l k : ℕ), 0 < l → 1 ≤ k →
        i ∈ U → j ∈ U →
        (∀ e ∈ H, (ends e).1 ∈ U ∧ (ends e).2 ∈ U) →
        (∀ p, auditRoute ends i j p → p.length ≤ l →
          ∀ e ∈ p, e.1 ∈ H) →
        auditAtMost (fun p => auditNonBacktracking ends i j p ∧
          p.length = l + k ∧ ∃ e ∈ p, e.1 ∉ H)
          (2 ^ (w * (k + 1) + 1))

end Audit.A8970
