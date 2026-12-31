import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s59

noncomputable def prodAll {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).prod a

noncomputable def prodExcept {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  (Finset.univ : Finset (Fin m)).prod
    (fun k => if k = i then (1 : ℝ) else a k)

noncomputable def prodExceptTwo {m : ℕ} (a : Fin m → ℝ) (i j : Fin m) : ℝ :=
  (Finset.univ : Finset (Fin m)).prod
    (fun k => if k = i ∨ k = j then (1 : ℝ) else a k)

noncomputable def hGeneral {m : ℕ} (tau : ℝ) (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  (1 / tau) * (prodExcept a i) ^ 2

noncomputable def gGeneral {m : ℕ} (tau s : ℝ) (a : Fin m → ℝ) (i j : Fin m) : ℝ :=
  (1 / tau) * prodExcept a j * prodExcept a i
    - (1 / tau) * (s - prodAll a) * prodExceptTwo a i j

noncomputable def hSym (n : ℕ) (tau a : ℝ) : ℝ :=
  (1 / tau) * a ^ (2 * (n : ℤ) - 4)

noncomputable def gSym (n : ℕ) (s tau a : ℝ) : ℝ :=
  (2 / tau) * a ^ (2 * (n : ℤ) - 4)
    - (1 / tau) * s * a ^ ((n : ℤ) - 3)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (lam s a : ℝ), 0 < lam → 0 ≤ s →
    let tau : ℝ := 1 / lam
    let m : ℕ := n - 1
    let aVec : Fin m → ℝ := fun _ => a
    Matrix.of
      (fun i j : Fin m =>
        if i = j then hGeneral tau aVec i else gGeneral tau s aVec i j)
      =
    Matrix.of
      (fun i j : Fin m =>
        if i = j then hSym n tau a else gSym n s tau a)

end Audit.A10265s59
