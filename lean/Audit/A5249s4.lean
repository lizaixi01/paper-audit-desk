import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5249s4

open Filter Topology Finset

abbrev Arm (n : ℕ) := Fin (n+2)
abbrev Loss (n : ℕ) := Arm n → ℕ → ℝ
abbrev Limit (n : ℕ) := Arm n → ℝ

variable {n : ℕ}

def OrderedEnds (v : Limit n) : Prop :=
  Monotone v ∧ ∀ i, i ≠ 0 → v 0 < v i

def Arrives (L : Loss n) (v : Limit n) : Prop :=
  ∀ i, Tendsto (L i) atTop (𝓝 (v i))

noncomputable def envelope (L : Loss n) (v : Limit n) (t : ℕ) : ℝ :=
  ⨆ i : Arm n, ⨆ j : Set.Ici t, |L i j.val - v i|

def winner (B : ℕ) (L : Loss n) (i : Arm n) : Prop :=
  ∀ j, L i (B/(n+2)) ≤ L j (B/(n+2))

def rounds (n : ℕ) : ℕ := Nat.clog 2 (n+2)

noncomputable def liveAt (B : ℕ) (L : Loss n) : ℕ → Finset (Arm n) × ℕ
  | 0 => (univ,0)
  | k+1 =>
    let r := liveAt B L k
    let t := r.2 + B / (r.1.card * rounds n)
    let keep := r.1.filter fun i =>
      (r.1.filter fun j => L j t < L i t).card < max 1 (r.1.card / 2)
    (keep,t)

noncomputable def finalArms (B : ℕ) (L : Loss n) := (liveAt B L (rounds n)).1

def claim_1 : Prop :=
  ∀ (n : ℕ) (L : Loss n) (v : Limit n), OrderedEnds v → Arrives L v → ∀ B : ℕ,
    (∀ i, finalArms B L = {i} →
      v i - v 0 ≤ (rounds n : ℝ) * 2 * envelope L v (B / ((n+2) * rounds n))) ∧
    (n+2 ∣ B → ∀ i, winner B L i →
      let t := B / (n+2)
      v i - v 0 ≤ L i t - L 0 t + 2 * envelope L v t ∧
      L i t - L 0 t + 2 * envelope L v t ≤ 2 * envelope L v t)

end Audit.A5249s4
