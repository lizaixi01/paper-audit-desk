import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s32

open Classical
open scoped Classical

noncomputable def alphaOf (m n : Nat) : ℝ :=
  (m : ℝ) / (n : ℝ)

noncomputable def epsilonOf {m n : Nat}
    (E : Finset (Fin m × Fin n)) : ℝ :=
  (E.card : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))

noncomputable def rowDegree {m n : Nat}
    (E : Finset (Fin m × Fin n)) (i : Fin m) : Nat :=
  (E.filter (fun p => p.1 = i)).card

noncomputable def colDegree {m n : Nat}
    (E : Finset (Fin m × Fin n)) (j : Fin n) : Nat :=
  (E.filter (fun p => p.2 = j)).card

noncomputable def observedMatrix {m n : Nat}
    (M : Fin m → Fin n → ℝ)
    (E : Finset (Fin m × Fin n)) : Fin m → Fin n → ℝ :=
  fun i j => if (i, j) ∈ E then M i j else 0

noncomputable def maskedMatrix {m n : Nat}
    (M : Fin m → Fin n → ℝ)
    (E : Finset (Fin m × Fin n))
    (Al : Finset (Fin m)) (Ar : Finset (Fin n)) :
    Fin m → Fin n → ℝ :=
  fun i j =>
    if i ∈ Al ∧ j ∈ Ar then observedMatrix M E i j else 0

noncomputable def trimmedMatrix {m n : Nat}
    (M : Fin m → Fin n → ℝ)
    (E : Finset (Fin m × Fin n)) : Fin m → Fin n → ℝ :=
  fun i j =>
    if (rowDegree E i : ℝ) ≤ 2 * (E.card : ℝ) / (m : ℝ) ∧
       (colDegree E j : ℝ) ≤ 2 * (E.card : ℝ) / (n : ℝ)
    then observedMatrix M E i j
    else 0

noncomputable def cA_left (m n : Nat)
    (E : Finset (Fin m × Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i =>
    (rowDegree E i : ℝ) ≤
      2 * epsilonOf E / Real.sqrt (alphaOf m n))

noncomputable def cA_right (m n : Nat)
    (E : Finset (Fin m × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j =>
    (colDegree E j : ℝ) ≤
      2 * epsilonOf E * Real.sqrt (alphaOf m n))

def claim_1 : Prop :=
  ∀ (m n : Nat) (hn : 1 ≤ n) (hmn : n ≤ m)
    (M : Fin m → Fin n → ℝ)
    (E : Finset (Fin m × Fin n)),
    trimmedMatrix M E =
      maskedMatrix M E (cA_left m n E) (cA_right m n E)

end Audit.A10903s32
