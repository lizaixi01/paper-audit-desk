import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s78

def IsDeterminedByFinite (M : Set ℝ) (f0 f0p : ℝ) (n : ℕ) (a b c : ℕ → ℝ) : Prop :=
  1 ≤ n ∧
  a 1 = f0p ∧
  (∀ i, 1 ≤ i → i ≤ n → 0 ≤ a i ∧ a i < b i ∧ b i ≤ c i ∧ c i ≤ 1) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ n → a i < a (i + 1) ∧ b i < b (i + 1) ∧ c i < c (i + 1) ∧ b i < a (i + 1) ∧ c i ≤ a (i + 1)) ∧
  (2 ≤ n → b n < 1) ∧
  M = {f0} ∪ (⋃ i ∈ Set.Icc (1 : ℕ) n, Set.Ioo (a i) (b i) ∪ {c i})

def IsDeterminedByInfinite (M : Set ℝ) (f0 f0p : ℝ) (a b c : ℕ → ℝ) : Prop :=
  a 1 = f0p ∧
  (∀ i, 1 ≤ i → 0 ≤ a i ∧ a i < b i ∧ b i ≤ c i ∧ c i ≤ 1) ∧
  (∀ i, 1 ≤ i → a i < a (i + 1) ∧ b i < b (i + 1) ∧ c i < c (i + 1) ∧ b i < a (i + 1) ∧ c i ≤ a (i + 1)) ∧
  Filter.Tendsto c Filter.atTop (nhds 1) ∧
  M = {f0} ∪ (⋃ i ≥ (1 : ℕ), Set.Ioo (a i) (b i) ∪ {c i}) ∪ {1}

def IsAssociatedPair (M : Set ℝ) (K : Set ℕ) (b d c : ℕ → ℝ) : Prop :=
  K.Nonempty ∧
  K.Countable ∧
  (∀ k ∈ K, 0 ≤ b k ∧ b k < d k ∧ d k ≤ 1) ∧
  (∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 → Disjoint (Set.Icc (b k1) (d k1)) (Set.Icc (b k2) (d k2))) ∧
  (∀ k ∈ K, Set.Icc (b k) (d k) ∩ (c '' K) = {c k}) ∧
  M = (c '' K) ∪ (Set.Icc (0 : ℝ) 1 \ (⋃ k ∈ K, Set.Icc (b k) (d k)))

noncomputable def claim_1_aux (I : Set ℕ) (a : ℕ → ℝ) (f0p : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i = 0 then f0p else if i + 1 ∈ I then a (i + 1) else 1

def claim_1 : Prop :=
  ∀ (M : Set ℝ) (f0 f0p : ℝ) (I : Set ℕ) (a b c : ℕ → ℝ),
    0 ≤ f0 → f0 < f0p → f0p < 1 →
    ((∃ n, I = Set.Icc 1 n ∧ IsDeterminedByFinite M f0 f0p n a b c) ∨
     (I = Set.Ici 1 ∧ IsDeterminedByInfinite M f0 f0p a b c)) →
    let b' : ℕ → ℝ := fun i => if i = 0 then 0 else b i
    let c' : ℕ → ℝ := fun i => if i = 0 then f0 else c i
    let d' : ℕ → ℝ := claim_1_aux I a f0p
    IsAssociatedPair M (I ∪ {0}) b' d' c'

end Audit.A5546s78
