import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11238s1

open Matrix Filter
open scoped Topology

abbrev Sq172 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def iso172 (n : ℕ) (x : ℝ) : Sq172 n := (x : ℂ) • (1 : Sq172 n)

noncomputable def obs172 (n : ℕ) (l t r v p : ℝ) : Sq172 n :=
  ((p * (1+t) : ℝ) : ℂ) • iso172 n l + ((p*r : ℝ) : ℂ) • iso172 n l + iso172 n v

noncomputable def err172 (n : ℕ) (l t r v p : ℝ) : Sq172 n :=
  iso172 n l - (p : ℂ) • (iso172 n l * (obs172 n l t r v p)⁻¹ * iso172 n l)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ l t r v : ℝ, 0 < l → 0 ≤ t → 0 ≤ r → 0 ≤ v →
    (∀ p : ℝ, 0 ≤ p → 0 < p*l*(1+t+r)+v →
      err172 n l t r v p = iso172 n (l * (1 - p*l / (p*l*(1+t+r)+v)))) ∧
    Tendsto (err172 n l t r v) atTop (𝓝 (iso172 n (l * (1 - 1/(1+t+r)))))

end Audit.A11238s1
