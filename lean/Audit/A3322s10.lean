import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s10

def wheelDist (v w : Fin 7) : Nat :=
  if v.val = 6 then
    if w.val = 6 then 0 else 1
  else if w.val = 6 then
    1
  else
    let diff := if v.val ≤ w.val then w.val - v.val else v.val - w.val
    min (min diff (6 - diff)) 2

def wheelAdj (v w : Fin 7) : Prop :=
  (v.val = 6 ∧ w.val ≠ 6) ∨ (w.val = 6 ∧ v.val ≠ 6) ∨
    (v.val ≠ 6 ∧ w.val ≠ 6 ∧
      ((v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val))

def metricGeneratorW (S : Finset (Fin 7)) : Prop :=
  ∀ x y : Fin 7, x ≠ y →
    ∃ s ∈ S, wheelDist s x ≠ wheelDist s y

def edgeDistW (v a b : Fin 7) : Nat :=
  min (wheelDist v a) (wheelDist v b)

def edgeMetricGeneratorW (S : Finset (Fin 7)) : Prop :=
  ∀ a b c d : Fin 7, wheelAdj a b → wheelAdj c d →
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    ∃ s ∈ S, edgeDistW s a b ≠ edgeDistW s c d

noncomputable def wheelDim : Nat :=
  sInf {n : Nat | ∃ S : Finset (Fin 7), S.card = n ∧ metricGeneratorW S}

noncomputable def wheelEdim : Nat :=
  sInf {n : Nat | ∃ S : Finset (Fin 7), S.card = n ∧ edgeMetricGeneratorW S}

def claim_1 : Prop :=
  wheelEdim = 5 ∧ wheelDim = 2 ∧ wheelEdim > 2 * wheelDim

end Audit.A3322s10
