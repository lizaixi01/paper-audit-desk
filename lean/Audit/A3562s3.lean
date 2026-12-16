import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s3

open Classical

noncomputable def cubeSet (n p : ℕ) [Fact p.Prime] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => ∀ i, x i = 1 ∨ x i = -1)

noncomputable def cubeYSet (n p : ℕ) [Fact p.Prime] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => ∀ i, x i = 1 ∨ x i = 0 ∨ x i = -1)

noncomputable def inCubeCard (n p : ℕ) [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℕ :=
  ((cubeSet n p).filter (fun x => x ∈ V)).card

noncomputable def isNontrivial (n p : ℕ) [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Submodule.span (ZMod p) (↑((cubeSet n p).filter (fun x => x ∈ V)) : Set (Fin n → ZMod p)) = V

def isHyperplane (n p : ℕ) [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) V = n - 1

noncomputable def grSet (n p : ℕ) [Fact p.Prime] (dpm : ℝ) : Finset (Submodule (ZMod p) (Fin n → ZMod p)) :=
  Finset.univ.filter (fun V =>
    isNontrivial n p V ∧ isHyperplane n p V ∧
    ((2 : ℝ) ^ (dpm - 1 / (n : ℝ)) < (inCubeCard n p V : ℝ) ∧
      (inCubeCard n p V : ℝ) ≤ (2 : ℝ) ^ dpm))

noncomputable def xProb (n p : ℕ) [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  (inCubeCard n p V : ℝ) / (2 : ℝ) ^ n

noncomputable def muVal (ep0 : ℝ) : ℝ :=
  1 / 4 - ep0 / 100

noncomputable def yProb (n p : ℕ) [Fact p.Prime] (ep0 : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ x ∈ (cubeYSet n p).filter (fun x => x ∈ V),
    ∏ i, (if x i = 0 then (1 - muVal ep0) else (muVal ep0 / 2))

noncomputable def isUnexceptional (n p : ℕ) [Fact p.Prime] (ep0 ep1 : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  xProb n p V < ep1 * yProb n p ep0 V

noncomputable def probA (n p : ℕ) [Fact p.Prime] (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  (((Finset.univ.filter (fun X : Fin n → (Fin n → ZMod p) =>
    (∀ i, X i ∈ cubeSet n p) ∧ Submodule.span (ZMod p) (Set.range X) = V)).card : ℝ)) /
    (((2 : ℝ) ^ n) ^ n)

noncomputable def claim_1 : Prop :=
  ∀ ep0 ep1 : ℝ, 0 < ep0 → ep0 < 1 → 0 < ep1 → ep1 < ep0 →
    ∃ e : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop e (fun n : ℕ => (n : ℝ)) ∧
      ∀ (n p : ℕ) [Fact p.Prime] (dpm : ℝ), 1 ≤ n →
        ((n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ)) →
        (∃ m : ℕ, dpm = (m : ℝ) / (n : ℝ) ∧ 1 ≤ dpm ∧ dpm ≤ (n : ℝ)) →
        ((3 / 4 + 2 * ep0) : ℝ) ^ n < (2 : ℝ) ^ (dpm - (n : ℝ)) →
        (2 : ℝ) ^ (dpm - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
        (∑ V ∈ (grSet n p dpm).filter (fun V => isUnexceptional n p ep0 ep1 V), probA n p V) ≤
          (2 : ℝ) ^ (e n) * (2 : ℝ) ^ n * ep1 ^ (ep0 * (n : ℝ) / 100)

end Audit.A3562s3
