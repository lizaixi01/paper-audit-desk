import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s9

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

def IsBorderContinuousTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  IsTConorm S ∧
  ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
    ContinuousWithinAt (fun q : ℝ × ℝ => S q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) p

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

noncomputable def pseudoInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {x ∈ Set.Icc (0 : ℝ) 1 | (f x - y) * (f 1 - f 0) < 0}

noncomputable def generatedT (f : ℝ → ℝ) (Tstar : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  pseudoInv f (Tstar (f x) (f y))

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

def CondD6D7D8 (M : Set ℝ) (Tstar : ℝ → ℝ → ℝ) (f0 f0p : ℝ) (includeZero : Bool) : Prop :=
  (∃ n a b c, IsDeterminedByFinite M f0 f0p n a b c ∧
    (∀ i ∈ Set.Icc (1 : ℕ) n, ∀ j ∈ Set.Icc (1 : ℕ) n, ∀ k ∈ Set.Icc (1 : ℕ) n,
      (a k ≤ Tstar (a i) (a j) ∧ b k ≤ min (Tstar (a i) (b j)) (Tstar (a j) (b i))) ∨
      Tstar (c i) (c j) ≤ a k) ∧
    IsSemigroupOn (if includeZero then {f0} ∪ (c '' Set.Icc (1 : ℕ) n) else c '' Set.Icc (1 : ℕ) n)
      (otimes M Tstar) ∧
    (∀ n' a' b' c', IsDeterminedByFinite M f0 f0p n' a' b' c' →
      n' = n ∧ ∀ i ∈ Set.Icc (1 : ℕ) n, a' i = a i ∧ b' i = b i ∧ c' i = c i)) ∨
  (∃ a b c, IsDeterminedByInfinite M f0 f0p a b c ∧
    (∀ i ≥ (1 : ℕ), ∀ j ≥ (1 : ℕ), ∀ k ≥ (1 : ℕ),
      (a k ≤ Tstar (a i) (a j) ∧ b k ≤ min (Tstar (a i) (b j)) (Tstar (a j) (b i))) ∨
      Tstar (c i) (c j) ≤ a k) ∧
    IsSemigroupOn (if includeZero then {f0} ∪ (c '' Set.Ici (1 : ℕ)) else c '' Set.Ici (1 : ℕ))
      (otimes M Tstar) ∧
    (∀ a' b' c', IsDeterminedByInfinite M f0 f0p a' b' c' →
      ∀ i ≥ (1 : ℕ), a' i = a i ∧ b' i = b i ∧ c' i = c i))

def claim_1 : Prop :=
  ∀ (Tstar T1 : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (m1 n1 : ℝ),
    IsContinuousTConorm Tstar →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) →
    StrictMonoOn f (Set.Icc (0 : ℝ) 1) →
    let M := f '' Set.Icc (0 : ℝ) 1
    let f0p := RightLimitZero f
    f0p ∉ AccPlus (Set.Icc (0 : ℝ) 1 \ M) →
    Tstar f0p f0p = f0p →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ Set.Ioo m1 n1) →
    IsSummandOf Tstar T1 m1 n1 →
    (IsBorderContinuousTConorm (generatedT f Tstar) ↔
      CondD6D7D8 M Tstar (f 0) f0p (decide (0 < f0p)))

end Audit.A5546s9
