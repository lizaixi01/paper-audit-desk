import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2670s3

open scoped BigOperators

abbrev Volume (a b c : ℕ) := Fin a → Fin b → Fin c → ℝ
abbrev Field3 (a b c : ℕ) := Fin 3 → Volume a b c

def previous {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.one_pos⟩
  else ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

def gradient {a b c : ℕ} (u v w : ℝ) (Z : Volume a b c) : Field3 a b c
  | ⟨0, _⟩ => fun i j k => u * (Z i j k - Z i j (previous k))
  | ⟨1, _⟩ => fun i j k => v * (Z i j k - Z i (previous j) k)
  | ⟨2, _⟩ => fun i j k => w * (Z i j k - Z (previous i) j k)

noncomputable def printedShrink (Δ x : ℝ) : ℝ :=
  if x > Δ then x - Δ else if x < Δ then x + Δ else 0

def fieldInner {a b c : ℕ} (X Y : Field3 a b c) : ℝ :=
  ∑ d : Fin 3, ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, X d i j k * Y d i j k

def fieldL1 {a b c : ℕ} (X : Field3 a b c) : ℝ :=
  ∑ d : Fin 3, ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, |X d i j k|

noncomputable def objective {a b c : ℕ} (τ μ : ℝ) (D Γ X : Field3 a b c) : ℝ :=
  τ * fieldL1 X + fieldInner Γ (D - X) +
    (μ / 2) * (Real.sqrt (fieldInner (D - X) (D - X))) ^ 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (a b c : ℕ) (τ μ u v w : ℝ),
    0 < a → 0 < b → 0 < c → 0 < τ → 0 < μ → 0 ≤ u → 0 ≤ v → 0 ≤ w →
    ∀ (Z : Volume a b c) (Γ : Field3 a b c) (X : Field3 a b c),
      objective τ μ (gradient u v w Z) Γ
        (fun d i j k => printedShrink (τ / μ) ((gradient u v w Z + (1 / μ) • Γ) d i j k)) ≤
      objective τ μ (gradient u v w Z) Γ X

end Audit.A2670s3
