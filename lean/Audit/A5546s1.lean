import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s1

def UnitIcc := Set.Icc (0 : ℝ) 1

def IsTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, S x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, S x y = S y x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    S (S x y) z = S x (S y z)) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    y ≤ z → S x y ≤ S x z) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, S x 0 = x)

def IsContinuousOnUnitSq (S : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def IsContinuousTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  IsTConorm S ∧ IsContinuousOnUnitSq S

def iterateTConorm (S : ℝ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => S (iterateTConorm S x n) x

def IsArchimedean (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
    ∃ n : ℕ, y < iterateTConorm S x n

def IsContinuousArchimedeanTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  IsContinuousTConorm S ∧ IsArchimedean S

structure OrdinalSummand where
  a : ℝ
  e : ℝ
  ha : 0 ≤ a
  he : e ≤ 1
  hlt : a < e
  S : ℝ → ℝ → ℝ
  hS : IsContinuousArchimedeanTConorm S

def IsOrdinalSumOf (S : ℝ → ℝ → ℝ) (idx : Type) (fam : idx → OrdinalSummand) : Prop :=
  Countable idx ∧
  (∀ i j : idx, i ≠ j → Disjoint (Set.Ioo (fam i).a (fam i).e) (Set.Ioo (fam j).a (fam j).e)) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    (∀ i : idx, x ∈ Set.Ioo (fam i).a (fam i).e ∧ y ∈ Set.Ioo (fam i).a (fam i).e →
      S x y = (fam i).a + ((fam i).e - (fam i).a) *
        (fam i).S ((x - (fam i).a) / ((fam i).e - (fam i).a))
                  ((y - (fam i).a) / ((fam i).e - (fam i).a))) ∧
    ((∀ i : idx, ¬(x ∈ Set.Ioo (fam i).a (fam i).e ∧ y ∈ Set.Ioo (fam i).a (fam i).e)) →
      S x y = max x y))

def UniqueOrdinalSumRep (S : ℝ → ℝ → ℝ) : Prop :=
  ∃ (idx : Type) (fam : idx → OrdinalSummand),
    IsOrdinalSumOf S idx fam ∧
    ∀ (idx' : Type) (fam' : idx' → OrdinalSummand),
      IsOrdinalSumOf S idx' fam' →
      ∃ σ : idx ≃ idx', ∀ i : idx,
        (fam' (σ i)).a = (fam i).a ∧
        (fam' (σ i)).e = (fam i).e ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          (fam' (σ i)).S u v = (fam i).S u v)

def claim_1 : Prop :=
  ∀ S : ℝ → ℝ → ℝ, IsContinuousTConorm S ↔ UniqueOrdinalSumRep S

end Audit.A5546s1
