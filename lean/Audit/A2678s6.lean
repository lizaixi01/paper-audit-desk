import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s6

abbrev CVec (d : ℕ) : Type := Fin d → ℂ

abbrev CMat (d : ℕ) : Type := Fin d → Fin d → ℂ

noncomputable def vecNormSq {d : ℕ} (v : CVec d) : ℝ :=
  ∑ j : Fin d, ‖v j‖ ^ 2

noncomputable def vecNorm {d : ℕ} (v : CVec d) : ℝ :=
  Real.sqrt (vecNormSq v)

noncomputable def matVecMul {d : ℕ} (A : CMat d) (x : CVec d) : CVec d :=
  fun r => ∑ c : Fin d, A r c * x c

noncomputable def opNorm {d : ℕ} (A : CMat d) : ℝ :=
  sSup { r : ℝ | ∃ x : CVec d, vecNorm x ≤ 1 ∧ r = vecNorm (matVecMul A x) }

noncomputable def outer {d : ℕ} (v : CVec d) : CMat d :=
  fun r c => v r * star (v c)

noncomputable def idMat (d : ℕ) : CMat d :=
  fun r c => if r = c then (1 : ℂ) else 0

noncomputable def IsFiniteProb (k : ℕ) (p : Fin k → ℝ) : Prop :=
  (∀ a : Fin k, 0 ≤ p a) ∧ (∑ a : Fin k, p a) = 1

noncomputable def expectedOuter {d k : ℕ}
    (p : Fin k → ℝ) (v : Fin k → CVec d) : CMat d :=
  fun r c => ∑ a : Fin k, (p a : ℂ) * (v a r * star (v a c))

noncomputable def expectedNormSq {d k : ℕ}
    (p : Fin k → ℝ) (v : Fin k → CVec d) : ℝ :=
  ∑ a : Fin k, p a * vecNormSq (v a)

noncomputable def jointWeight {m : ℕ} (n : Fin m → ℕ)
    (p : (i : Fin m) → Fin (n i) → ℝ)
    (ω : (i : Fin m) → Fin (n i)) : ℝ :=
  ∏ i : Fin m, p i (ω i)

noncomputable def sampleSumOuter {m d : ℕ} (n : Fin m → ℕ)
    (w : (i : Fin m) → Fin (n i) → CVec d)
    (ω : (i : Fin m) → Fin (n i)) : CMat d :=
  fun r c => ∑ i : Fin m, (w i (ω i) r) * star (w i (ω i) c)

noncomputable def eventProbability {m d : ℕ} (n : Fin m → ℕ)
    (p : (i : Fin m) → Fin (n i) → ℝ)
    (w : (i : Fin m) → Fin (n i) → CVec d)
    (t : ℝ) : ℝ :=
  ∑ ω : (i : Fin m) → Fin (n i),
    if opNorm (sampleSumOuter n w ω) ≤ t then jointWeight n p ω else 0

def claim_1 : Prop :=
  ∀ (m d : ℕ) (ε : ℝ),
    0 < ε →
    ∀ (n : Fin m → ℕ)
      (p : (i : Fin m) → Fin (n i) → ℝ)
      (w : (i : Fin m) → Fin (n i) → CVec d),
      (∀ i : Fin m, IsFiniteProb (n i) (p i)) →
      (∑ i : Fin m, expectedOuter (p i) (w i) = idMat d) →
      (∀ i : Fin m, expectedNormSq (p i) (w i) ≤ ε) →
      eventProbability n p w ((1 + Real.sqrt ε) ^ 2) > 0

end Audit.A2678s6
