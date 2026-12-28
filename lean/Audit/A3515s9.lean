import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s9

def k4Edges : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun e => e.1 < e.2)

def k4Adjacent (S : Finset (Fin 4 × Fin 4)) (u v : Fin 4) : Bool :=
  decide ((u, v) ∈ S ∨ (v, u) ∈ S)

def k4Connected (S : Finset (Fin 4 × Fin 4)) : Bool :=
  decide
    (∀ u v : Fin 4,
      u = v ∨ k4Adjacent S u v = true ∨
        (∃ w : Fin 4, k4Adjacent S u w = true ∧ k4Adjacent S w v = true) ∨
        (∃ w1 w2 : Fin 4,
          k4Adjacent S u w1 = true ∧
            k4Adjacent S w1 w2 = true ∧
            k4Adjacent S w2 v = true))

def k4StateCount (i : ℕ) : ℕ :=
  (k4Edges.powerset.filter
    (fun S => S.card = i ∧ k4Connected S = true)).card

def k4Reliability (q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k4Edges.card + 1),
    (k4StateCount i : ℝ) * (1 - q) ^ i * q ^ (k4Edges.card - i)

def claim_1 : Prop :=
  ∀ q : ℝ,
    k4Reliability q =
        16 * q ^ 3 * (1 - q) ^ 3 +
          15 * q ^ 2 * (1 - q) ^ 4 +
          6 * q * (1 - q) ^ 5 +
          1 * (1 - q) ^ 6 ∧
      k4Reliability q =
        (1 - q) ^ 3 * (6 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1)

end Audit.A3515s9
