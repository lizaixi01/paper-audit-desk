import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s6

def frameCond {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset (Fin m), T.card ≤ S →
    ∀ c : T → ℝ,
      (1 - δ) * (∑ j : T, c j ^ 2) ≤
        (∑ i : Fin p, (∑ j : T, c j * F i ↑j) ^ 2) ∧
      (∑ i : Fin p, (∑ j : T, c j * F i ↑j) ^ 2) ≤
        (1 + δ) * (∑ j : T, c j ^ 2)

def orthoCond {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) (θ : ℝ) : Prop :=
  ∀ T T' : Finset (Fin m),
    T.card ≤ S → T'.card ≤ S' → Disjoint T T' →
    ∀ c : T → ℝ, ∀ c' : T' → ℝ,
      |∑ i : Fin p, (∑ j : T, c j * F i ↑j) * (∑ j : T', c' j * F i ↑j)| ≤
        θ * Real.sqrt (∑ j : T, c j ^ 2) * Real.sqrt (∑ j : T', c' j ^ 2)

noncomputable def deltaS {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | frameCond F S δ}

noncomputable def thetaSSprime {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | orthoCond F S S' θ}

def hspan {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ (Set.range (fun j : Fin m => fun i => F i j))

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ),
    1 ≤ S →
    3 * S ≤ m →
    deltaS F S + thetaSSprime F S (2 * S) < 1 →
    ∀ (T : Finset (Fin m)) (c : Fin m → ℝ),
      (∀ j : Fin m, j ∉ T → c j = 0) →
      T.card ≤ S →
      ∃ w ∈ hspan F,
        (∀ j : Fin m, j ∈ T →
          ∑ i : Fin p, w i * F i j = c j) ∧
        (∀ j : Fin m, j ∉ T →
          |∑ i : Fin p, w i * F i j| ≤
            thetaSSprime F S S * Real.sqrt (∑ k : Fin m, c k ^ 2) /
              ((1 - deltaS F S - thetaSSprime F S (2 * S)) * Real.sqrt (S : ℝ)))

end Audit.A3696s6
