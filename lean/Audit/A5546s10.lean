import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s10

def IsTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, S x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, S x y = S y x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    S (S x y) z = S x (S y z)) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    y ≤ z → S x y ≤ S x z) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, S x 0 = x)

def IsContinuousTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  IsTConorm S ∧
  ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def iterateTConorm (S : ℝ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => S (iterateTConorm S x n) x

def IsArchimedean (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
    ∃ n : ℕ, y < iterateTConorm S x n

def IsSummandOf (Tstar T1 : ℝ → ℝ → ℝ) (m n : ℝ) : Prop :=
  0 ≤ m ∧ n ≤ 1 ∧ m < n ∧
  IsContinuousTConorm T1 ∧ IsArchimedean T1 ∧
  (∀ x ∈ Set.Ioo m n, ∀ y ∈ Set.Ioo m n,
    Tstar x y = m + (n - m) * T1 ((x - m) / (n - m)) ((y - m) / (n - m)))

noncomputable def RightLimitZero (f : ℝ → ℝ) : ℝ := sInf (f '' Set.Ioo (0 : ℝ) 1)

def AccPlus (A : Set ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ u : ℕ → ℝ, StrictAnti u ∧ (∀ n, u n ∈ A) ∧ Filter.Tendsto u Filter.atTop (nhds x)}

noncomputable def otimes (M : Set ℝ) (Tstar : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := by
  classical
  exact if h : ∃ z ∈ M, z ∈ Set.Icc (sSup (Set.Icc 0 (Tstar x y) ∩ M)) (sInf (Set.Icc (Tstar x y) 1 ∩ M))
    then Classical.choose h else Tstar x y

def IsSemigroupOn (A : Set ℝ) (op : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, op x y ∈ A) ∧
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, op (op x y) z = op x (op y z))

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

def claim_1 : Prop :=
  ∀ (Tstar T1 : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (m1 n1 : ℝ) (I : Set ℕ) (a b c : ℕ → ℝ),
    IsContinuousTConorm Tstar →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) →
    StrictMonoOn f (Set.Icc (0 : ℝ) 1) →
    let M := f '' Set.Icc (0 : ℝ) 1
    let f0p := RightLimitZero f
    f0p ∉ AccPlus (Set.Icc (0 : ℝ) 1 \ M) →
    Tstar f0p f0p = f0p →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ Set.Ioo m1 n1) →
    IsSummandOf Tstar T1 m1 n1 →
    ((∃ n, I = Set.Icc 1 n ∧ IsDeterminedByFinite M (f 0) f0p n a b c) ∨
     (I = Set.Ici 1 ∧ IsDeterminedByInfinite M (f 0) f0p a b c)) →
    (IsSemigroupOn M (otimes M Tstar) ↔
      (Disjoint (⋃ i ∈ I, ⋃ j ∈ I, Set.Ioo (min (Tstar (a i) (b j)) (Tstar (a j) (b i))) (Tstar (c i) (c j)))
                (⋃ i ∈ I, Set.Ioo (a i) (b i))) ∧
      (Disjoint (⋃ i ∈ I, ⋃ j ∈ I, Set.Ioo (Tstar (a i) (a j)) (Tstar (b i) (b j)))
                (a '' I)) ∧
      IsSemigroupOn (if 0 < f0p then {f 0} ∪ (c '' I) else c '' I) (otimes M Tstar))

end Audit.A5546s10
