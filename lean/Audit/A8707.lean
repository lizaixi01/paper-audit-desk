import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8707

open scoped BigOperators

noncomputable def skiOpt (B x : ℕ) : ℝ :=
  min (B : ℝ) (x : ℝ)

def detSkiCost (B x : ℕ) : Option ℕ → ℝ
  | none => (x : ℝ)
  | some t => if x < t then (x : ℝ) else (B : ℝ) + (t : ℝ) - 1

abbrev DetSkiAlg := ℕ → ℕ → Option ℕ

def ValidDetSkiAlg (alg : DetSkiAlg) : Prop :=
  ∀ B y, 1 ≤ B → 1 ≤ y → ∀ t, alg B y = some t → 1 ≤ t

def DetSkiConsistent (alg : DetSkiAlg) (β : ℝ) : Prop :=
  ∀ B y, 1 ≤ B → 1 ≤ y → detSkiCost B y (alg B y) ≤ β * skiOpt B y

def DetSkiRobust (alg : DetSkiAlg) (γ : ℝ) : Prop :=
  ∀ B x y, 1 ≤ B → 1 ≤ x → 1 ≤ y → detSkiCost B x (alg B y) ≤ γ * skiOpt B x

noncomputable def detSkiRentalAlg (lam : ℝ) : DetSkiAlg :=
  fun B y =>
    if B ≤ y then some (Nat.ceil (lam * (B : ℝ)))
    else some (Nat.ceil ((B : ℝ) / lam))

def IsBuyDist (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ HasSum (fun i : ℕ => p (i + 1)) 1

def randSkiCost (B x : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 x, ((B : ℝ) + (i : ℝ) - 1) * p i) +
    (x : ℝ) * (1 - ∑ i ∈ Finset.Icc 1 x, p i)

abbrev RandSkiAlg := ℕ → ℕ → (ℕ → ℝ)

def ValidRandSkiAlg (alg : RandSkiAlg) : Prop :=
  ∀ B y, 1 ≤ B → 1 ≤ y → IsBuyDist (alg B y)

def RandSkiConsistent (alg : RandSkiAlg) (β : ℝ) : Prop :=
  ∀ B y, 1 ≤ B → 1 ≤ y → randSkiCost B y (alg B y) ≤ β * skiOpt B y

def RandSkiRobust (alg : RandSkiAlg) (γ : ℝ) : Prop :=
  ∀ B x y, 1 ≤ B → 1 ≤ x → 1 ≤ y → randSkiCost B x (alg B y) ≤ γ * skiOpt B x

noncomputable def randSkiRentalAlg (lam : ℝ) : RandSkiAlg :=
  fun B y =>
    let k : ℕ := if B ≤ y then Nat.ceil (lam * (B : ℝ)) else Nat.ceil ((B : ℝ) / lam)
    let w : ℕ → ℝ := fun i => if 1 ≤ i ∧ i ≤ k then (1 - 1 / (B : ℝ)) ^ (k - i) else 0
    let Z : ℝ := ∑ i ∈ Finset.Icc 1 k, w i
    fun i => w i / Z

def LPCons (B y : ℕ) (β : ℝ) (p : ℕ → ℝ) : Prop :=
  randSkiCost B y p ≤ β * skiOpt B y

def LPRobust (B : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : Prop :=
  randSkiCost B x p ≤ γ * skiOpt B x

def LPRobustTight (B : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : Prop :=
  randSkiCost B x p = γ * skiOpt B x

def LPFeasible (B y : ℕ) (β γ : ℝ) (p : ℕ → ℝ) : Prop :=
  IsBuyDist p ∧ LPCons B y β p ∧ ∀ x, 1 ≤ x → LPRobust B γ p x

structure NCSchedAlg (n : ℕ) where
  work : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Fin n → ℝ
  comp : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ
  work_zero : ∀ y x i, (∀ j, 0 < y j) → (∀ j, 0 < x j) → work y x 0 i = 0
  work_cont : ∀ y x i, (∀ j, 0 < y j) → (∀ j, 0 < x j) → Continuous (fun t => work y x t i)
  work_mono : ∀ y x i t₁ t₂, (∀ j, 0 < y j) → (∀ j, 0 < x j) → 0 ≤ t₁ → t₁ ≤ t₂ →
    work y x t₁ i ≤ work y x t₂ i
  rate_le_one : ∀ y x t₁ t₂, (∀ j, 0 < y j) → (∀ j, 0 < x j) → 0 ≤ t₁ → t₁ ≤ t₂ →
    ∑ i : Fin n, (work y x t₂ i - work y x t₁ i) ≤ t₂ - t₁
  comp_nonneg : ∀ y x i, (∀ j, 0 < y j) → (∀ j, 0 < x j) → 0 ≤ comp y x i
  comp_eq : ∀ y x i, (∀ j, 0 < y j) → (∀ j, 0 < x j) → work y x (comp y x i) i = x i
  comp_minimal : ∀ y x i t, (∀ j, 0 < y j) → (∀ j, 0 < x j) → 0 ≤ t → t < comp y x i →
    work y x t i < x i
  nonclairvoyant : ∀ y x x' T,
    (∀ j, 0 < y j) → (∀ j, 0 < x j) → (∀ j, 0 < x' j) → 0 ≤ T →
    (∀ j, (work y x T j ≥ x j → x' j = x j) ∧ (work y x T j < x j → work y x T j < x' j)) →
    ∀ t, 0 ≤ t → t ≤ T → ∀ i, work y x' t i = work y x t i

def ncAlgCost {n : ℕ} (alg : NCSchedAlg n) (y x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, alg.comp y x i

noncomputable def ncOpt {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) => ∑ k : Fin n, ((n - k.val : ℕ) : ℝ) * x (σ k))

def NCConsistent {n : ℕ} (alg : NCSchedAlg n) (β : ℝ) : Prop :=
  ∀ y, (∀ i, 0 < y i) → ncAlgCost alg y y ≤ β * ncOpt y

def NCRobust {n : ℕ} (alg : NCSchedAlg n) (γ : ℝ) : Prop :=
  ∀ y x, (∀ i, 0 < y i) → (∀ i, 0 < x i) → ncAlgCost alg y x ≤ γ * ncOpt x

noncomputable def rrWork2 (x₀ x₁ t : ℝ) : ℝ × ℝ :=
  let m := min x₀ x₁
  if t ≤ 2 * m then
    (t / 2, t / 2)
  else if x₀ ≤ x₁ then
    (x₀, min x₁ (t - x₀))
  else
    (min x₀ (t - x₁), x₁)

noncomputable def twoStageOrderedWork (lam y₀ y₁ x₀ x₁ t : ℝ) : ℝ × ℝ :=
  let ty := 2 * y₀ + y₁
  let w₁ := lam * ty
  if y₀ ≤ w₁ ∨ x₀ ≤ w₁ ∨ x₁ ≤ w₁ then
    rrWork2 x₀ x₁ t
  else if t ≤ 2 * w₁ then
    (t / 2, t / 2)
  else if x₀ ≤ y₀ then
    if t ≤ x₀ + w₁ then
      (t - w₁, w₁)
    else
      (x₀, min x₁ (t - x₀))
  else
    let t₂ := y₀ + w₁
    if t ≤ t₂ then
      (t - w₁, w₁)
    else
      let r := rrWork2 (x₀ - y₀) (x₁ - w₁) (t - t₂)
      (y₀ + r.1, w₁ + r.2)

noncomputable def twoStageOrderedComp (lam y₀ y₁ x₀ x₁ : ℝ) : ℝ × ℝ :=
  let ty := 2 * y₀ + y₁
  let w₁ := lam * ty
  if y₀ ≤ w₁ ∨ x₀ ≤ w₁ ∨ x₁ ≤ w₁ then
    if x₀ ≤ x₁ then (2 * x₀, x₀ + x₁) else (x₀ + x₁, 2 * x₁)
  else if x₀ ≤ y₀ then
    (x₀ + w₁, x₀ + x₁)
  else
    let r₀ := x₀ - y₀
    let r₁ := x₁ - w₁
    if r₀ ≤ r₁ then
      (y₀ + w₁ + 2 * r₀, x₀ + x₁)
    else
      (x₀ + x₁, y₀ + w₁ + 2 * r₁)

noncomputable def twoStageWork (lam : ℝ) (y x : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  if y 0 ≤ y 1 then
    let p := twoStageOrderedWork lam (y 0) (y 1) (x 0) (x 1) t
    if i = 0 then p.1 else p.2
  else
    let p := twoStageOrderedWork lam (y 1) (y 0) (x 1) (x 0) t
    if i = 0 then p.2 else p.1

noncomputable def twoStageComp (lam : ℝ) (y x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if y 0 ≤ y 1 then
    let p := twoStageOrderedComp lam (y 0) (y 1) (x 0) (x 1)
    if i = 0 then p.1 else p.2
  else
    let p := twoStageOrderedComp lam (y 1) (y 0) (x 1) (x 0)
    if i = 0 then p.2 else p.1

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ (alg : DetSkiAlg), ValidDetSkiAlg alg → DetSkiConsistent alg (1 + lam) →
      ∀ γ : ℝ, DetSkiRobust alg γ → 1 + 1 / lam ≤ γ

def claim_2 : Prop :=
  (∀ (alg : RandSkiAlg), ValidRandSkiAlg alg →
    ∀ γ β : ℝ, RandSkiRobust alg γ → RandSkiConsistent alg β →
      β ≥ γ * Real.log (1 + 1 / (γ - 1))) ∧
  (∀ lam : ℝ, 0 < lam →
    ∀ (alg : RandSkiAlg), ValidRandSkiAlg alg →
      ∀ γ β : ℝ, RandSkiRobust alg γ → γ ≤ 1 / (1 - Real.exp (-lam)) →
        RandSkiConsistent alg β → β ≥ lam / (1 - Real.exp (-lam)))

def claim_3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (lam : ℝ), 0 ≤ lam →
      ∀ (alg : NCSchedAlg n), NCConsistent alg (1 + lam) →
        ∀ γ : ℝ, NCRobust alg γ →
          γ ≥ ((n : ℝ) + (n : ℝ) * ((n : ℝ) + 1) * lam) /
            (1 + lam * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)

def claim_4 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 / 3 →
    (∃ alg : NCSchedAlg 2,
      NCConsistent alg (1 + lam) ∧ NCRobust alg (1 + 1 / (1 + 6 * lam))) ∧
    (∀ (alg : NCSchedAlg 2), NCConsistent alg (1 + lam) →
      ∀ γ : ℝ, NCRobust alg γ → 1 + 1 / (1 + 6 * lam) ≤ γ)

def claim_5 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ValidDetSkiAlg (detSkiRentalAlg lam) ∧
    DetSkiRobust (detSkiRentalAlg lam) (1 + 1 / lam) ∧
    DetSkiConsistent (detSkiRentalAlg lam) (1 + lam)

def claim_6 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ValidRandSkiAlg (randSkiRentalAlg lam) ∧
    (∀ B x y, 1 ≤ B → 1 ≤ x → 1 ≤ y →
      randSkiCost B x (randSkiRentalAlg lam B y) ≤
        (1 / (1 - Real.exp (-(lam - 1 / (B : ℝ))))) * skiOpt B x) ∧
    RandSkiConsistent (randSkiRentalAlg lam) (lam / (1 - Real.exp (-lam)))

def claim_7 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 / 3 →
    ∀ (alg : NCSchedAlg 2), NCConsistent alg (1 + lam) →
      ∀ γ : ℝ, NCRobust alg γ → 1 + 1 / (1 + 6 * lam) ≤ γ

def claim_8 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 / 3 →
    ∃ alg : NCSchedAlg 2,
      alg.work = twoStageWork lam ∧
      alg.comp = twoStageComp lam ∧
      NCConsistent alg (1 + lam) ∧
      NCRobust alg (1 + 1 / (1 + 6 * lam))

def claim_9 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → B ≤ y → β ≤ γ →
    ∀ p : ℕ → ℝ, IsBuyDist p → LPCons B y β p →
      ∀ x : ℕ, B ≤ x → x ≤ y → LPRobust B γ p x

def claim_10 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2 * B - 1 ≤ y → β ≤ γ →
    (∃ p : ℕ → ℝ, LPFeasible B y β γ p) →
    ∃ p : ℕ → ℝ, LPFeasible B y β γ p ∧ ∀ i : ℕ, y + 1 ≤ i → p i = 0

def claim_11 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2 * B - 1 ≤ y → β ≤ γ →
    ((∃ p : ℕ → ℝ, LPFeasible B y β γ p) ↔
      (∃ p : ℕ → ℝ, IsBuyDist p ∧ LPCons B y β p ∧
        ∀ x : ℕ, 1 ≤ x → x ≤ B - 1 → LPRobust B γ p x))

def claim_12 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2 * B - 1 ≤ y → β ≤ γ →
    (∃ p : ℕ → ℝ, LPFeasible B y β γ p) →
    ∃ p : ℕ → ℝ, LPFeasible B y β γ p ∧
      ∀ k : ℕ, 1 < k → k < y → 0 < p k →
        ∀ k' : ℕ, 1 ≤ k' → k' < k → LPRobustTight B γ p k'

def claim_13 : Prop :=
  ∀ B x : ℝ, 1 < B → 0 ≤ x → x ≤ 1 →
    (1 / B) * x - (1 + 1 / (B - 1))⁻¹ * ((1 + 1 / (B - 1)) ^ x - 1) ≥ 0

end Audit.A8707
