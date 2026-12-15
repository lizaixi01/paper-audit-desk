import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s24

open Classical in
noncomputable def suppV {F : Type} [Field F] {k : ℕ} (c : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => c i ≠ 0)

def perfectMatching {F : Type} [Field F] {k h : ℕ} (cs : Fin h → Fin k → F)
    (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ f : I → J, Function.Bijective f ∧
    ∀ j : I, (f j : Fin k) ∈ suppV (cs (j : Fin h))

def inGeneralPosition {F : Type} [Field F] {k h : ℕ} (cs : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)), perfectMatching cs I J →
    Function.Bijective
      (fun v : I → F => fun i : J => ∑ j : I, cs (j : Fin h) (i : Fin k) * v j)

open Classical in
noncomputable def hallCondition {F : Type} [Field F] {k h : ℕ} (cs : Fin h → Fin k → F)
    (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ S' ⊆ S,
    S'.card ≤
      (Finset.univ.filter (fun j : Fin h => j ∉ T ∧ ∃ i ∈ S', i ∈ suppV (cs j))).card

def correctablePattern {F : Type} [Field F] {k h : ℕ} (cs : Fin h → Fin k → F)
    (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ x : Fin k → F, (∀ i : Fin k, i ∉ S → x i = 0) →
    (∀ j : Fin h, j ∉ T → ∑ i : Fin k, cs j i * x i = 0) → ∀ i : Fin k, x i = 0

def isGeneralizedPyramidCode {F : Type} [Field F] {k h : ℕ} (cs : Fin h → Fin k → F) : Prop :=
  ∀ (S : Finset (Fin k)) (T : Finset (Fin h)),
    hallCondition cs S T → correctablePattern cs S T

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k h : ℕ) (cs : Fin h → Fin k → F),
    isGeneralizedPyramidCode cs ↔ inGeneralPosition cs

end Audit.A3858s24
