import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s25

noncomputable def modeEnergy (m : ℕ) (tau s : ℝ) (a : Fin m → ℝ) : ℝ :=
  (1 / (2 * tau)) * (s - ∏ i : Fin m, a i) ^ 2

def claim_1 : Prop :=
  ∀ (N_l : ℕ) (tau s : ℝ),
    2 ≤ N_l →
    0 < tau →
    let m := N_l - 1
    (∀ (a : Fin m → ℝ) (i j : Fin m) (lam : ℝ),
      i ≠ j → lam ≠ 0 →
      modeEnergy m tau s (fun k => if k = i then lam * a k else if k = j then a k / lam else a k) =
        modeEnergy m tau s a) ∧
    (∀ (a : ℝ → Fin m → ℝ),
      (∀ t : ℝ, ∀ i : Fin m,
        HasDerivAt (fun t' => a t' i) (-fderiv ℝ (modeEnergy m tau s) (a t) (Pi.single i 1)) t) →
      (∀ i j : Fin m, ∀ t : ℝ,
        HasDerivAt (fun t' => (a t' i) ^ 2 - (a t' j) ^ 2) 0 t) ∧
      ((∃ a0 : ℝ, ∀ i : Fin m, a 0 i = a0) →
        let u := fun t : ℝ => ∏ i : Fin m, a t i
        ∀ t : ℝ,
          HasDerivAt (fun t' => tau * u t')
            (((N_l : ℝ) - 1) * (u t) ^ (2 - 2 / ((N_l : ℝ) - 1)) * (s - u t)) t))

end Audit.A10265s25
