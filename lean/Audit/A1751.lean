import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1751

def isUndirected {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ u v, adj u v = adj v u

def isSimple {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ isUndirected adj

def isTwinFree {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ u v, u ≠ v → ∃ w, w ≠ u ∧ w ≠ v ∧ adj u w ≠ adj v w

def realizes {t n : Nat} (small : Fin t → Fin t → Bool) (large : Fin n → Fin n → Bool)
    (pick : Fin t → Fin n) : Prop :=
  ∀ u v, u ≠ v → small u v = large (pick u) (pick v)

noncomputable def ordinaryProportion {t n : Nat} (small : Fin t → Fin t → Bool)
    (large : Fin n → Fin n → Bool) : ℝ := by
  classical
  let injections := Finset.univ.filter (fun f : Fin t → Fin n => Function.Injective f)
  exact ((injections.filter (realizes small large)).card : ℝ) / (injections.card : ℝ)

noncomputable def repeatedProportion {t n : Nat} (small : Fin t → Fin t → Bool)
    (large : Fin n → Fin n → Bool) : ℝ := by
  classical
  let samples : Finset (Fin t → Fin n) := Finset.univ
  exact ((samples.filter (realizes small large)).card : ℝ) / (samples.card : ℝ)

def maximalProportion {t : Nat} (small : Fin t → Fin t → Bool) (n : Nat) (p : ℝ) : Prop :=
  (∃ graph : Fin n → Fin n → Bool, isSimple graph ∧ ordinaryProportion small graph = p) ∧
  (∀ graph : Fin n → Fin n → Bool, isSimple graph → ordinaryProportion small graph ≤ p)

def inducibility {t : Nat} (small : Fin t → Fin t → Bool) (p : ℝ) : Prop :=
  ∃ maxima : Nat → ℝ, (∀ n, t ≤ n → maximalProportion small n (maxima n)) ∧
    Filter.Tendsto maxima Filter.atTop (nhds p)

def claim_1 : Prop :=
  ∀ (t n : Nat) (small : Fin t → Fin t → Bool) (large : Fin n → Fin n → Bool)
    (value : ℝ), 1 ≤ t → 1 ≤ n → isSimple small → isTwinFree small →
    isUndirected large → inducibility small value →
      repeatedProportion small large < value

end Audit.A1751
