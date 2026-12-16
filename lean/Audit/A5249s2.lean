import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5249s2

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

noncomputable def firstSmall (L : Loss n) (v : Limit n) (i : Arm n) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ envelope L v t ≤ (v i - v 0)/2}

def otherArms (n : ℕ) : Finset (Arm n) := univ.erase 0

def winner (B : ℕ) (L : Loss n) (i : Arm n) : Prop :=
  ∀ j, L i (B/(n+2)) ≤ L j (B/(n+2))

noncomputable def uniformZ (L : Loss n) (v : Limit n) : ℕ :=
  (otherArms n).sup fun i => (n+2) * firstSmall L v i

def claim_1 : Prop :=
  ∀ (n : ℕ) (L : Loss n) (v : Limit n), OrderedEnds v → Arrives L v →
    ∀ B : ℕ, n+2 ∣ B → uniformZ L v < B → ∀ i, winner B L i → i = 0

end Audit.A5249s2
