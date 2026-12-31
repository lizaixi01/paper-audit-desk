import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Multiset.Bind

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s33

open scoped Classical

def parameters (α : ℝ) (ω d : ℕ) (δ κ : ℝ) : Prop :=
  4 < α ∧ 8 ≤ ω ∧ 0 < δ ∧ δ < 1 / (ω : ℝ) ∧
  0 < κ ∧ κ < δ / (2 * (ω : ℝ) + 2) ∧
  ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1)

noncomputable def ellBase (N d : ℕ) (α : ℝ) : ℕ :=
  ⌈α * (Real.log (Real.log N) / Real.log ((d : ℝ) - 1))⌉₊

noncomputable def largeRadius (N d : ℕ) (κ : ℝ) : ℕ :=
  ⌊κ * (Real.log N / Real.log ((d : ℝ) - 1))⌋₊

def semicircle (z m : ℂ) : Prop :=
  0 < z.im ∧ 0 < m.im ∧ ‖m‖ < 1 ∧ m * (z + m) = -1

noncomputable def degree {N : ℕ} (A : Fin N → Fin N → Prop) (u : Fin N) : ℕ :=
  (Finset.univ.filter (fun v => A u v)).card

def regular {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) : Prop :=
  (∀ u : Fin N, ¬ A u u) ∧ (∀ u v : Fin N, A u v ↔ A v u) ∧
  ∀ u : Fin N, degree A u = d

def within {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x y : Fin N) : Prop :=
  ∃ n : ℕ, n ≤ k ∧ ∃ p : ℕ → Fin N, p 0 = x ∧ p n = y ∧
    ∀ t : ℕ, t < n → A (p t) (p (t + 1))

def layer {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N) (j : ℕ) (x : Fin N) : Prop :=
  within A j o x ∧ ∀ h : ℕ, h < j → ¬ within A h o x

noncomputable def ball {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter (fun y => within A k x y)

noncomputable def ballExcess {N : ℕ} (A : Fin N → Fin N → Prop) (R : ℕ) (x : Fin N) : ℕ :=
  let B := ball A R x
  let edges := Finset.univ.filter (fun e : Fin N × Fin N =>
    e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B ∧ A e.1 e.2)
  edges.card + 1 - B.card

def barOmega {N : ℕ} (A : Fin N → Fin N → Prop) (d ω R : ℕ) (δ : ℝ) : Prop :=
  regular A d ∧ (∀ x : Fin N, ballExcess A R x ≤ ω) ∧
  ((Finset.univ.filter (fun x : Fin N => 0 < ballExcess A R x)).card : ℝ) ≤ (N : ℝ) ^ δ

def kthLargest (S : Multiset ℝ) (k : ℕ) (a : ℝ) : Prop :=
  (S.filter (fun u => a < u)).card < k ∧ k ≤ (S.filter (fun u => a ≤ u)).card

noncomputable def comparisonMultiset (d ω ℓ ℓ₁ : ℕ) (q : ℝ) : Multiset ℝ :=
  (Finset.range (ℓ₁ + 1)).val.bind (fun ℓ₃ =>
    Multiset.replicate (2 * (ω + 1) * (d - 1) ^ (ℓ - ℓ₃)) (q ^ (ℓ + ℓ₁ - 2 * ℓ₃)))

-- A denotes G in the printed definition of the ball in Lemma 13.4.
def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ), parameters α ω d δ κ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
    let ℓ₀ := ellBase N d α
    let R := largeRadius N d κ
    ∀ (ℓ : ℕ) (A : Fin N → Fin N → Prop) (o : Fin N) (z m : ℂ),
    ℓ₀ ≤ ℓ → ℓ ≤ 2 * ℓ₀ → barOmega A d ω R δ → o.val = 0 → semicircle z m →
    let r := 2 * ℓ + 1
    ballExcess A (3 * r) o ≤ ω →
    let B := ball A (3 * r) o
    let G₀ := fun u v : Fin N => u ∈ B ∧ v ∈ B ∧ A u v
    let Tℓ := Finset.univ.filter (fun i : Fin N => layer A o ℓ i)
    let q := ‖m‖ / Real.sqrt ((d : ℝ) - 1)
    ∀ (ℓ₁ : ℕ) (x : Fin N), ℓ₁ ≤ ℓ → layer A o ℓ₁ x →
      let Kx := Tℓ.val.map (fun i => q ^ (sInf {n : ℕ | within G₀ n x i}))
      let Lx := comparisonMultiset d ω ℓ ℓ₁ q
      ∀ k : ℕ, 1 ≤ k → k ≤ Kx.card →
        ∃ a b : ℝ, kthLargest Kx k a ∧ kthLargest Lx k b ∧ a ≤ b

end Audit.A11319s33
