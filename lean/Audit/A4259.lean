import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259

open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
abbrev GowersHypergraphReadback.Face (A : Finset (Fin r)) := ∀ i : A, X i

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
def GowersHypergraphReadback.restrict {A C : Finset (Fin r)} (h : C ⊆ A) (z : Face X A) : Face X C :=
  fun i => z ⟨i.val, h i.property⟩

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
def GowersHypergraphReadback.faceOf (x : ∀ i, X i) (A : Finset (Fin r)) : Face X A :=
  fun i => x i


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.StrongEquivalent (P : ∀ A, Face X A → ℕ)
    {A : Finset (Fin r)} (z z' : Face X A) : Prop :=
  ∀ C (h : C ⊆ A), P C (restrict X h z) = P C (restrict X h z')

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.component (P : ∀ A, Face X A → ℕ)
    (A : Finset (Fin r)) (x : ∀ i, X i) : Set (Face X A) :=
  {z | StrongEquivalent P z (faceOf X x A)}

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.generatedChain (P : ∀ A, Face X A → ℕ) (k : ℕ)
    (x : ∀ i, X i) : Set (Σ A : Finset (Fin r), Face X A) :=
  {a | a.1.card ≤ k ∧ a.2 ∈ component P a.1 x}

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.IsPartiteKChain (k : ℕ) (H : Set (Σ A : Finset (Fin r), Face X A)) : Prop :=
  ∀ A (z : Face X A), ⟨A, z⟩ ∈ H → A.card ≤ k ∧
    ∀ C (h : C ⊆ A), ⟨C, restrict X h z⟩ ∈ H


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
theorem GowersHypergraphReadback.lemma71 (P : ∀ A, Face X A → ℕ) (k : ℕ) (x : ∀ i, X i) :
    IsPartiteKChain k (generatedChain P k x) := by
  intro A z hz
  change A.card ≤ k ∧ StrongEquivalent P z (faceOf X x A) at hz
  rcases hz with ⟨hcard, hcell⟩
  refine ⟨hcard, ?_⟩
  intro C hCA
  change C.card ≤ k ∧ StrongEquivalent P (restrict X hCA z) (faceOf X x C)
  refine ⟨(Finset.card_le_card hCA).trans hcard, ?_⟩
  intro D hDC
  exact hcell D (hDC.trans hCA)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
theorem GowersHypergraphReadback.generatedChain_has_size_k_face (P : ∀ A, Face X A → ℕ) (k : ℕ)
    (x : ∀ i, X i) (hk : k ≤ r) :
    ∃ a ∈ generatedChain P k x, a.1.card = k := by
  let A := (Finset.univ : Finset (Fin k)).image (Fin.castLE hk)
  have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  have hA : A.card = k := by
    unfold A
    rw [Finset.card_image_of_injective _ hinj]
    simp
  exact ⟨⟨A, faceOf X x A⟩, ⟨hA.le, fun _ _ => rfl⟩, hA⟩


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
theorem GowersHypergraphReadback.lemma72 (P : ∀ A, Face X A → ℕ) (k : ℕ) (x y : ∀ i, X i)
    (A : Finset (Fin r)) (_hA : A.card ≤ k) :
    component P A x = component P A y ∨ Disjoint (component P A x) (component P A y) := by
  classical
  by_cases h : ∃ z, z ∈ component P A x ∧ z ∈ component P A y
  · obtain ⟨z, hx, hy⟩ := h
    have hxy (C) (hCA : C ⊆ A) :
        P C (restrict X hCA (faceOf X x A)) = P C (restrict X hCA (faceOf X y A)) :=
      (hx C hCA).symm.trans (hy C hCA)
    left
    ext b
    change StrongEquivalent P b (faceOf X x A) ↔ StrongEquivalent P b (faceOf X y A)
    exact ⟨fun h C hCA => (h C hCA).trans (hxy C hCA),
      fun h C hCA => (h C hCA).trans (hxy C hCA).symm⟩
  · right
    exact Set.disjoint_left.mpr (fun {z} h₁ h₂ => h ⟨z, h₁, h₂⟩)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.edgesOf (H : Set (Σ A : Finset (Fin r), Face X A))
    (A : Finset (Fin r)) : Set (Face X A) :=
  {z | ⟨A, z⟩ ∈ H}

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.Compatible (k : ℕ) (H K : Set (Σ A : Finset (Fin r), Face X A)) : Prop :=
  ∀ A : Finset (Fin r), A.card ≤ k →
    edgesOf H A = edgesOf K A ∨ Disjoint (edgesOf H A) (edgesOf K A)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
def GowersHypergraphReadback.IsChainDecomposition (k : ℕ)
    (S : Set (Set (Σ A : Finset (Fin r), Face X A))) : Prop :=
  (∀ H ∈ S, IsPartiteKChain k H) ∧
  (∀ H ∈ S, ∀ K ∈ S, Compatible k H K) ∧
  (∀ x : ∀ i, X i, ∃! H : Set (Σ A : Finset (Fin r), Face X A),
    H ∈ S ∧ ∀ A : Finset (Fin r), A.card ≤ k → ⟨A, faceOf X x A⟩ ∈ H)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
theorem GowersHypergraphReadback.edgesOf_generatedChain (P : ∀ A, Face X A → ℕ) (k : ℕ)
    (x : ∀ i, X i) (A : Finset (Fin r)) (hA : A.card ≤ k) :
    edgesOf (generatedChain P k x) A = component P A x := by
  ext z
  change (A.card ≤ k ∧ z ∈ component P A x) ↔ z ∈ component P A x
  exact and_iff_right hA


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} (X : Fin r → Type) in
variable {X} in
theorem GowersHypergraphReadback.chainDecomposition (P : ∀ A, Face X A → ℕ) (k : ℕ) :
    IsChainDecomposition k (Set.range (generatedChain P k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact lemma71 P k x
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ A hA
    simpa only [edgesOf_generatedChain P k x A hA, edgesOf_generatedChain P k y A hA]
      using lemma72 P k x y A hA
  · intro x
    have hself (A : Finset (Fin r)) (hA : A.card ≤ k) :
        ⟨A, faceOf X x A⟩ ∈ generatedChain P k x :=
      ⟨hA, fun _ _ => rfl⟩
    refine ⟨generatedChain P k x, ⟨⟨x, rfl⟩, hself⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, hall⟩
    ext p
    rcases p with ⟨A, z⟩
    change (A.card ≤ k ∧ z ∈ component P A y) ↔ (A.card ≤ k ∧ z ∈ component P A x)
    apply and_congr_right
    intro hA
    rcases lemma72 P k y x A hA with heq | hdisj
    · rw [heq]
    · exact False.elim (Set.disjoint_left.mp hdisj (hall A hA).2 (hself A hA).2)




open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
def GowersHypergraphReadback.cell (p : α → β) (b : β) : Finset α :=
  Finset.univ.filter (fun x => p x = b)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
noncomputable def GowersHypergraphReadback.meanOn (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / s.card

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
noncomputable def GowersHypergraphReadback.mean (f : α → ℝ) : ℝ :=
  meanOn Finset.univ f

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
noncomputable def GowersHypergraphReadback.weight (p : α → β) (b : β) : ℝ :=
  (cell p b).card / (Fintype.card α : ℝ)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
noncomputable def GowersHypergraphReadback.partitionEnergy (p : α → β) (f : α → ℝ) : ℝ :=
  ∑ b, weight p b * (meanOn (cell p b) f)^2

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.partitionEnergy_nonneg (p : α → β) (f : α → ℝ) : 0 ≤ partitionEnergy p f :=
  Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
omit [Fintype β] in
theorem GowersHypergraphReadback.weight_mul_meanOn (p : α → β) (b : β) (f : α → ℝ) :
    weight p b * meanOn (cell p b) f =
      (∑ x ∈ cell p b, f x) / (Fintype.card α : ℝ) := by
  unfold weight meanOn
  by_cases h : (cell p b).card = 0
  · have hempty := Finset.card_eq_zero.mp h
    simp [hempty]
  · have hreal : ((cell p b).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [div_mul_div_comm]
    have heq :
        ((cell p b).card : ℝ) * (∑ x ∈ cell p b, f x) =
          (∑ x ∈ cell p b, f x) * (cell p b).card := mul_comm _ _
    rw [heq, mul_div_mul_right _ _ hreal]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.mean_eq_weighted_meanOn (p : α → β) (f : α → ℝ) :
    mean f = ∑ b, weight p b * meanOn (cell p b) f := by
  simp_rw [weight_mul_meanOn, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  unfold mean meanOn cell
  rw [div_eq_mul_inv, Finset.card_univ, Finset.sum_fiberwise_eq_sum_filter]
  simp

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
omit [Fintype β] in
theorem GowersHypergraphReadback.meanOn_mul_level (p : α → β) (b : β) (q : β → ℝ) (f : α → ℝ) :
    weight p b * meanOn (cell p b) (fun x => f x * q (p x)) =
      weight p b * meanOn (cell p b) f * q b := by
  simp only [weight_mul_meanOn]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.mean_mul_level (p : α → β) (q : β → ℝ) (f : α → ℝ) :
    mean (fun x => f x * q (p x)) =
      ∑ b, weight p b * meanOn (cell p b) f * q b := by
  rw [mean_eq_weighted_meanOn p]
  simp only [meanOn_mul_level]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.mean_sq_level (p : α → β) (q : β → ℝ) :
    mean (fun x => (q (p x))^2) = ∑ b, weight p b * (q b)^2 := by
  rw [mean_eq_weighted_meanOn p]
  apply Finset.sum_congr rfl
  intro b _
  have h := meanOn_mul_level p b (fun j => (q j)^2) (fun _ => 1)
  simp only [one_mul] at h
  rw [h, weight_mul_meanOn]
  simp [weight]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.partition_cauchy_schwarz (p : α → β) (f : α → ℝ) (level : β → ℝ) :
    (mean (fun x => f x * level (p x)))^2 ≤
      partitionEnergy p f * mean (fun x => (level (p x))^2) := by
  have wpos (b : β) : 0 ≤ weight p b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [mean_mul_level p, mean_sq_level p]
  let a : β → ℝ := fun b => Real.sqrt (weight p b) * meanOn (cell p b) f
  let c : β → ℝ := fun b => Real.sqrt (weight p b) * level b
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
  have hleft (b : β) : a b * c b = weight p b * meanOn (cell p b) f * level b := by
    dsimp [a, c]
    linear_combination ((meanOn (cell p b) f) * level b) * Real.sq_sqrt (wpos b)
  have ha (b : β) : (a b)^2 = weight p b * (meanOn (cell p b) f)^2 := by
    rw [show (a b)^2 = (Real.sqrt (weight p b))^2 * (meanOn (cell p b) f)^2 by
      dsimp [a]
      ring, Real.sq_sqrt (wpos b)]
  have hc (b : β) : (c b)^2 = weight p b * (level b)^2 := by
    rw [show (c b)^2 = (Real.sqrt (weight p b))^2 * (level b)^2 by
      dsimp [c]
      ring, Real.sq_sqrt (wpos b)]
  simpa only [hleft, ha, hc, partitionEnergy] using h


open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.lemma61 (p : α → β) (f : α → ℝ) (level : β → ℝ)
    (_hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (_hg : ∀ x, level (p x) ∈ Set.Icc (-1 : ℝ) 1) :
    (mean (fun x => f x * level (p x)))^2 / mean (fun x => (level (p x))^2) ≤
      partitionEnergy p f := by
  have hnonneg : 0 ≤ mean (fun x => (level (p x))^2) := by
    unfold mean meanOn
    positivity
  rcases hnonneg.eq_or_lt with hz | hpos
  · rw [← hz, div_zero]
    exact partitionEnergy_nonneg p f
  · exact (div_le_iff₀ hpos).2 (partition_cauchy_schwarz p f level)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.partitionEnergy_mono_refinement {γ : Type} [Fintype γ] [DecidableEq γ]
    (p : α → β) (q : α → γ) (coarse : γ → β) (href : ∀ x, p x = coarse (q x))
    (f : α → ℝ) : partitionEnergy p f ≤ partitionEnergy q f := by
  let coarseLevel : β → ℝ := fun b => meanOn (cell p b) f
  have hpair : mean (fun x => f x * coarseLevel (p x)) = partitionEnergy p f := by
    rw [mean_mul_level]
    simp [partitionEnergy, coarseLevel, pow_two, mul_assoc]
  have hsq : mean (fun x => (coarseLevel (p x))^2) = partitionEnergy p f := by
    rw [mean_sq_level]
    rfl
  have hcorr : (fun x => f x * (coarseLevel ∘ coarse) (q x)) =
      (fun x => f x * coarseLevel (p x)) := by
    funext x
    exact congrArg (fun b => f x * coarseLevel b) (href x).symm
  have hnorm : (fun x => ((coarseLevel ∘ coarse) (q x))^2) =
      (fun x => (coarseLevel (p x))^2) := by
    funext x
    exact congrArg (fun b => (coarseLevel b)^2) (href x).symm
  let m := mean (fun x => f x * (coarseLevel ∘ coarse) (q x))
  let s := mean (fun x => ((coarseLevel ∘ coarse) (q x))^2)
  have hm : m = partitionEnergy p f :=
    (congrArg (mean : (α → ℝ) → ℝ) hcorr).trans hpair
  have hs : s = partitionEnergy p f :=
    (congrArg (mean : (α → ℝ) → ℝ) hnorm).trans hsq
  have hcomparison : m^2 ≤ partitionEnergy q f * s :=
    partition_cauchy_schwarz q f (coarseLevel ∘ coarse)
  rw [hm, hs] at hcomparison
  have he : 0 ≤ partitionEnergy p f := partitionEnergy_nonneg p f
  rcases he.eq_or_lt with hz | hp
  · rw [← hz]
    exact partitionEnergy_nonneg q f
  · apply (le_of_mul_le_mul_right ?_ hp)
    simpa only [pow_two] using hcomparison

open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
noncomputable def GowersHypergraphReadback.partitionsEnergy {γ : Type} [Fintype γ] [DecidableEq γ]
    (p : α → β) (q : α → γ) : ℝ :=
  ∑ b, partitionEnergy q (fun x => if p x = b then 1 else 0)


open GowersHypergraphReadback in
open scoped BigOperators in
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] in
theorem GowersHypergraphReadback.lemma81 {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (p : α → β) (q : α → γ) (q' : α → δ) (coarse : δ → γ)
    (href : ∀ x, q x = coarse (q' x)) :
    partitionsEnergy p q ≤ partitionsEnergy p q' := by
  unfold partitionsEnergy
  exact Finset.sum_le_sum (fun b _ => partitionEnergy_mono_refinement q q' coarse href _)




open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean meanOn
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    mean f = mean (fun a => mean (fun b => f (a, b))) := by
  unfold mean meanOn
  simp_rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card B : ℝ)]

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_const {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A => c) = c := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by positivity
  unfold mean meanOn
  simp [hcard]

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_eval {I A : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
    (i : I) (g : A → ℝ) :
    mean (fun s : I → A => g (s i)) = mean g := by
  trans mean (fun s : A × ({j : I // j ≠ i} → A) => g s.1)
  · exact mean_equiv (Equiv.funSplitAt i A) (fun s => g s.1)
  · rw [mean_prod]
    simp_rw [mean_const]

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_eval_pair {I A : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
    (i j : I) (hij : j ≠ i) (g : A → A → ℝ) :
    mean (fun s : I → A => g (s i) (s j)) =
      mean (fun a => mean (fun b => g a b)) := by
  trans mean (fun s : A × ({u : I // u ≠ i} → A) => g s.1 (s.2 ⟨j, hij⟩))
  · exact mean_equiv (Equiv.funSplitAt i A) (fun s => g s.1 (s.2 ⟨j, hij⟩))
  · rw [mean_prod]
    simp_rw [mean_eval]

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
theorem GowersHypergraphReadback.mean_le_const {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {c : ℝ}
    (h : ∀ a, f a ≤ c) : mean f ≤ c := by
  rw [← mean_const (A := A) c]
  unfold mean meanOn
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)


open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
noncomputable def GowersHypergraphReadback.meanVector {A : Type} [Fintype A] (v : A → E) : E :=
  (Fintype.card A : ℝ)⁻¹ • ∑ a, v a

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem GowersHypergraphReadback.sq_norm_meanVector {A : Type} [Fintype A] (v : A → E) :
    ‖meanVector v‖^2 = mean (fun a => mean (fun b => ⟪v a, v b⟫_ℝ)) := by
  rw [← real_inner_self_eq_norm_sq]
  unfold meanVector mean meanOn
  simp_rw [Finset.card_univ, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum,
    ← Finset.sum_div, div_eq_mul_inv]
  ring

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem GowersHypergraphReadback.mean_sum {A I : Type} [Fintype A] [Fintype I] (g : A → I → ℝ) :
    mean (fun a => ∑ i, g a i) = ∑ i, mean (fun a => g a i) := by
  unfold mean meanOn
  rw [← Finset.sum_div, Finset.sum_comm]

open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem GowersHypergraphReadback.mean_div {A : Type} [Fintype A] (f : A → ℝ) (d : ℝ) :
    mean (fun a => f a / d) = mean f / d := by
  unfold mean meanOn
  rw [← Finset.sum_div, div_div, div_div, mul_comm d]


open GowersHypergraphReadback in
open scoped BigOperators in
open scoped InnerProductSpace in
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem GowersHypergraphReadback.lemma62 {n r : ℕ} (hn : 0 < n) (δ : ℝ)
    (hδ : 0 < δ) (_hδlt : δ < 1) (hr : δ⁻¹ ≤ (r : ℝ)) (v : Fin n → E)
    (hv : ∀ i, ‖v i‖^2 ≤ 1) (hmean : ‖meanVector v‖^2 ≤ δ) :
    mean (fun s : Fin r → Fin n => ‖meanVector (fun i => v (s i))‖^2) ≤ 2 * δ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrc : 0 < (r : ℝ) := (inv_pos.mpr hδ).trans_le hr
  classical
  
  have hpair (i j : Fin r) :
      mean (fun s : Fin r → Fin n => ⟪v (s i), v (s j)⟫_ℝ) ≤ if i = j then 1 else δ := by
    split_ifs with h
    · subst j
      apply mean_le_const
      intro s
      rw [real_inner_self_eq_norm_sq]
      exact hv _
    · rw [mean_eval_pair i j (Ne.symm h) (fun a b => ⟪v a, v b⟫_ℝ), ← sq_norm_meanVector]
      exact hmean
  have hrearr :
      mean (fun s : Fin r → Fin n =>
        mean (fun i : Fin r => mean (fun j : Fin r => ⟪v (s i), v (s j)⟫_ℝ))) =
      ((∑ i : Fin r, ∑ j : Fin r,
        mean (fun s : Fin r → Fin n => ⟪v (s i), v (s j)⟫_ℝ)) / (r : ℝ)) / (r : ℝ) := by
    calc
      _ = mean (fun s : Fin r → Fin n =>
        (∑ i : Fin r, ∑ j : Fin r, ⟪v (s i), v (s j)⟫_ℝ) / (r : ℝ) / (r : ℝ)) := by
        apply congrArg mean
        funext s
        unfold mean meanOn
        simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_div]
      _ = _ := by simp only [mean_div, mean_sum]
  have hbound (i : Fin r) :
      (∑ j : Fin r, mean (fun s : Fin r → Fin n => ⟪v (s i), v (s j)⟫_ℝ)) ≤
        1 + (r : ℝ) * δ := by
    calc
      _ ≤ (∑ j : Fin r, if i = j then 1 else δ) :=
        Finset.sum_le_sum (fun j _ => hpair i j)
      _ ≤ ∑ j : Fin r, ((if i = j then 1 else 0) + δ) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> linarith
      _ = _ := by simp [Finset.sum_add_distrib]
  have htotal : (∑ i : Fin r, ∑ j : Fin r,
      mean (fun s : Fin r → Fin n => ⟪v (s i), v (s j)⟫_ℝ)) ≤
        (r : ℝ) * (1 + (r : ℝ) * δ) := by
    calc
      _ ≤ ∑ _ : Fin r, (1 + (r : ℝ) * δ) := Finset.sum_le_sum (fun i _ => hbound i)
      _ = _ := by simp; ring
  simp only [sq_norm_meanVector]
  rw [hrearr]
  have hδr : 1 ≤ δ * (r : ℝ) := by
    have h := (div_le_iff₀ hδ).1 (show 1 / δ ≤ (r : ℝ) by simpa only [one_div] using hr)
    simpa only [mul_comm] using h
  apply (div_le_iff₀ hrc).2
  apply (div_le_iff₀ hrc).2
  calc
    _ ≤ _ := htotal
    _ ≤ (2 * δ * r) * r := by nlinarith [mul_nonneg hrc.le (sub_nonneg.mpr hδr)]




open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
def GowersHypergraphReadback.IsLabelledPartiteChain {V : Type} {r : ℕ} [DecidableEq V]
    (part : V → Fin r) (J : Finset (Finset V)) : Prop :=
  ∀ A ∈ J, (A.image part).card = A.card ∧ ∀ C ⊆ A, C ∈ J

open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
abbrev GowersHypergraphReadback.CopyVertex {t : ℕ} (U : Fin t → Finset ℕ) := Σ i : Fin t, (U i : Type)

open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
def GowersHypergraphReadback.initialIndices {k t : ℕ} (h : k ≤ t) : Finset (Fin t) :=
  Finset.univ.image (Fin.castLE h)

open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
noncomputable def GowersHypergraphReadback.copiedPrimary {r t k : ℕ} {hk : k ≤ r} {hrt : r ≤ t}
    {X : Fin r → Type} {part : Fin t → Fin r} (hpart : ∀ i : Fin r, part (Fin.castLE hrt i) = i)
    {U : Fin t → Finset ℕ} (hzero : ∀ i : Fin r, 0 ∈ U (Fin.castLE hrt i))
    (hone : ∀ i : Fin k, 1 ∈ U (Fin.castLE (hk.trans hrt) i))
    (ω : (v : CopyVertex U) → X (part v.1)) (ε : Fin k → Bool) :
    (i : Fin r) → X i :=
  fun i =>
    cast (congrArg X (hpart i))
      (if h : i.val < k then
        if ε ⟨i.val, h⟩ then
          ω ⟨Fin.castLE hrt i, ⟨1, by
            have hi : Fin.castLE (hk.trans hrt) (⟨i.val, h⟩ : Fin k) = Fin.castLE hrt i :=
              Fin.ext rfl
            rw [← hi]
            exact hone ⟨i.val, h⟩⟩⟩
        else ω ⟨Fin.castLE hrt i, ⟨0, hzero i⟩⟩
      else ω ⟨Fin.castLE hrt i, ⟨0, hzero i⟩⟩)


open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
noncomputable def GowersHypergraphReadback.lemma41Printed : Prop := by
  classical
  exact
    ∀ (r t k : ℕ) (hk : k ≤ r) (hrt : r ≤ t)
      (X : Fin r → Type) [∀ j, Fintype (X j)]
      (part : Fin t → Fin r) (hpart : ∀ i : Fin r, part (Fin.castLE hrt i) = i)
      (J : Finset (Finset (Fin t))) (H : Finset (Finset (Σ j, X j))),
      IsLabelledPartiteChain part J →
      IsLabelledPartiteChain Sigma.fst H →
      initialIndices (hk.trans hrt) ∉ J →
      (∀ A, A ⊂ initialIndices (hk.trans hrt) → A ∈ J) →
      ∃ (U : Fin t → Finset ℕ) (hzero : ∀ i : Fin r, 0 ∈ U (Fin.castLE hrt i))
        (hone : ∀ i : Fin k, 1 ∈ U (Fin.castLE (hk.trans hrt) i))
        (K : Finset (Finset (CopyVertex U))),
        IsLabelledPartiteChain (part ∘ Sigma.fst) K ∧
        (∀ B ∈ K, B.card < k) ∧
        (∀ B ∈ K, B.image Sigma.fst ∈ J) ∧
        (∀ A ∈ J, A.card < k → (K.filter (fun B => B.image Sigma.fst = A)).card = 2^k) ∧
        (∀ (f : ((j : Fin r) → X j) → ℝ)
          (g : Finset (Fin t) → ((i : Fin t) → X (part i)) → ℝ),
          (∀ A ∈ J, ∀ τ, g A τ ∈ Set.Icc (-1 : ℝ) 1) →
          (∀ A ∈ J, ∀ τ τ', (∀ i : A, τ i = τ' i) → g A τ = g A τ') →
          (∀ A ∈ J, ∀ τ, A.image (fun i => ⟨part i, τ i⟩) ∉ H → g A τ = 0) →
          (mean (fun τ => f (fun j => cast (congrArg X (hpart j)) (τ (Fin.castLE hrt j))) *
            ∏ A ∈ J, g A τ))^(2^k) ≤
          mean (fun ω =>
            (∏ ε : Fin k → Bool, f (copiedPrimary (hk := hk) (hrt := hrt) hpart hzero hone ω ε)) *
            ∏ B ∈ K, if B.image (fun v => ⟨part v.1, ω v⟩) ∈ H then 1 else 0))

open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
theorem GowersHypergraphReadback.image_empty_fiber_card_le_one {A B : Type} [DecidableEq A] [DecidableEq B]
    (γ : A → B) (K : Finset (Finset A)) :
    (K.filter (fun C => C.image γ = ∅)).card ≤ 1 := by
  calc
    _ ≤ ({∅} : Finset (Finset A)).card := by
      apply Finset.card_le_card
      intro C hC
      exact Finset.mem_singleton.mpr (Finset.image_eq_empty.mp (Finset.mem_filter.mp hC).2)
    _ = 1 := Finset.card_singleton _


open GowersHypergraphReadback in
open scoped BigOperators in
open Classical in
theorem GowersHypergraphReadback.lemma41_refuted : ¬ lemma41Printed := by
  classical
  intro h
  unfold lemma41Printed at h
  let J : Finset (Finset (Fin 2)) := (Finset.univ : Finset (Fin 2)).powerset.filter
    (fun A => A.card < 2)
  let X : Fin 2 → Type := fun _ => Unit
  let H : Finset (Finset (Σ j : Fin 2, X j)) := Finset.univ
  have hdown : IsLabelledPartiteChain (id : Fin 2 → Fin 2) J := by
    intro A hA
    refine ⟨by simp, ?_⟩
    intro C hC
    simp only [J, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hA ⊢
    exact (Finset.card_le_card hC).trans_lt hA
  have hhost : IsLabelledPartiteChain Sigma.fst H := by
    intro A _
    refine ⟨Finset.card_image_of_injective _ ?_, fun C _ => Finset.mem_univ C⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change i = j at h
    subst j
    rfl
  have hp : initialIndices (show 2 ≤ 2 from le_rfl) = (Finset.univ : Finset (Fin 2)) := by
    ext i
    simp [initialIndices]
  have habsent : initialIndices (show 2 ≤ 2 from le_rfl) ∉ J := by simp [J, hp]
  have hproper : ∀ A, A ⊂ initialIndices (show 2 ≤ 2 from le_rfl) → A ∈ J := by
    intro A hA
    simp only [J, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rw [hp] at hA
    simpa using Finset.card_lt_card hA
  obtain ⟨U, _, _, K, _, _, _, hcount, _⟩ :=
    h 2 2 2 le_rfl le_rfl X id (fun _ => rfl) J H hdown hhost habsent hproper
  have hempty : (∅ : Finset (Fin 2)) ∈ J := by simp [J]
  have hcountEmpty := hcount ∅ hempty (by decide)
  have hbound := image_empty_fiber_card_le_one (Sigma.fst : CopyVertex U → Fin 2) K
  rw [hcountEmpty] at hbound
  norm_num at hbound



open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.conditionalCellDensity {V W F : Type} [Fintype V]
    [DecidableEq W] [DecidableEq F] (weak : V → W) (fine : V → F) (v : V) : ℝ :=
  ((cell weak (weak v)).filter (fun x => fine x = fine v)).card /
    ((cell weak (weak v)).card : ℝ)

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.mean_of_indicator {V : Type} [Fintype V]
    (p : V → Prop) [DecidablePred p] :
    mean (fun v => if p v then 1 else 0) =
      ((Finset.univ : Finset V).filter p).card / (Fintype.card V : ℝ) := by
  unfold mean meanOn
  rw [Finset.card_univ, ← Finset.sum_filter]
  simp

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.small_conditional_cells {V W : Type} [Fintype V] [Nonempty V]
    [Fintype W] [DecidableEq W] (weak : V → W) {n : ℕ} (fine : V → Fin n)
    (ε : ℝ) (hε : 0 < ε) :
    (by
      classical
      exact mean (fun v => if conditionalCellDensity weak fine v < ε / n then 1 else 0)) ≤ ε := by
  classical
  let bad : V → Prop := fun v => conditionalCellDensity weak fine v < ε / n
  have hn' : 0 < n := (Nat.zero_le _).trans_lt (fine (Classical.choice ‹Nonempty V›)).isLt
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hwhole (w : W) : ((cell weak w).filter bad).card ≤ ε * ((cell weak w).card : ℝ) := by
    let s := cell weak w
    have hsum := Finset.sum_card_fiberwise_eq_card_filter (s.filter bad) Finset.univ fine
    simp only [Finset.mem_univ, Finset.filter_true] at hsum
    have hbound (j : Fin n) :
        (((s.filter bad).filter (fun x => fine x = j)).card : ℝ) ≤ (ε / n) * s.card := by
      by_cases hnon : ((s.filter bad).filter (fun x => fine x = j)).Nonempty
      · obtain ⟨v, hv⟩ := hnon
        obtain ⟨hv', hj⟩ := Finset.mem_filter.mp hv
        obtain ⟨hw', hb⟩ := Finset.mem_filter.mp hv'
        have hw : weak v = w := (Finset.mem_filter.mp hw').2
        have hd : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨v, hw'⟩
        change conditionalCellDensity weak fine v < ε / n at hb
        rw [conditionalCellDensity, hw, hj] at hb
        have hcard : ((s.filter bad).filter (fun x => fine x = j)).card ≤
            (s.filter (fun x => fine x = j)).card := by
          apply Finset.card_le_card
          intro x hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            (Finset.mem_filter.mp hx).2⟩
        exact (Nat.cast_le.mpr hcard).trans (le_of_lt ((div_lt_iff₀ hd).1 hb))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hnon, Finset.card_empty, Nat.cast_zero]
        positivity
    change (((s.filter bad).card : ℝ)) ≤ _
    rw [← hsum, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin n, (ε / n) * s.card := Finset.sum_le_sum (fun j _ => hbound j)
      _ = _ := by simp [s, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ ε hn]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter bad) Finset.univ weak
  simp only [Finset.mem_univ, Finset.filter_filter, and_true] at hsum
  have hcard :
      ((Finset.univ.filter bad).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    rw [← hsum, Nat.cast_sum]
    calc
      _ ≤ ∑ w, ε * ((cell weak w).card : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        simpa [cell, Finset.filter_filter, and_comm] using hwhole w
      _ = _ := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
          (Finset.univ : Finset W) weak
        simp only [Finset.mem_univ, Finset.filter_true] at h
        simp [cell, h]
  change mean (fun v => if bad v then 1 else 0) ≤ ε
  rw [mean_of_indicator]
  exact (div_le_iff₀ (by positivity)).2 hcard


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.weakLabels {k : ℕ} {n : Finset (Fin r) → ℕ}
    (P : ∀ A, A.card ≤ k → Face X A → Fin (n A))
    (A : Finset (Fin r)) (hA : A.card ≤ k) (v : Face X A) :
    (C : ↥(A.powerset.erase A)) → Fin (n C) :=
  fun C =>
    let hCA := Finset.mem_powerset.mp (Finset.mem_erase.mp C.property).2
    P C ((Finset.card_le_card hCA).trans hA) (restrict X hCA v)


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
theorem GowersHypergraphReadback.lemma82 [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (n : Finset (Fin r) → ℕ)
    (P : ∀ A, A.card ≤ k → Face X A → Fin (n A))
    (A : Finset (Fin r)) (hA : A.card ≤ k) :
    (by
      classical
      exact mean (fun x : ∀ i, X i =>
        if conditionalCellDensity (weakLabels P A hA) (P A hA) (faceOf X x A) < ε / n A
          then 1 else 0)) ≤ ε := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) X
  let g : Face X A → ℝ := fun v =>
    if conditionalCellDensity (weakLabels P A hA) (P A hA) v < ε / n A then 1 else 0
  change mean (fun x : ∀ i, X i => g (e x).1) ≤ ε
  rw [mean_equiv e (fun s => g s.1), mean_prod]
  simp_rw [mean_const]
  exact small_conditional_cells (weakLabels P A hA) (P A hA) ε hε




open GowersHypergraphReadback in
open scoped BigOperators in
variable {V A B : Type} [Fintype V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
noncomputable def GowersHypergraphReadback.densityInCell (p : V → A) (q : V → B) (a : A) (b : B) : ℝ :=
  meanOn (cell q b) (fun x => if p x = a then 1 else 0)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {V A B : Type} [Fintype V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
omit [Fintype A] [Fintype B] in
theorem GowersHypergraphReadback.densityInCell_eq_card [DecidableEq V] (p : V → A) (q : V → B) (a : A) (b : B) :
    densityInCell p q a b = (cell p a ∩ cell q b).card / ((cell q b).card : ℝ) := by
  classical
  unfold densityInCell meanOn
  rw [← Finset.sum_filter]
  have hfilter : ((cell q b).filter (fun x => p x = a)) = cell p a ∩ cell q b := by
    ext x
    simp [cell, and_comm]
  rw [hfilter]
  simp


open GowersHypergraphReadback in
open scoped BigOperators in
variable {V A B : Type} [Fintype V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem GowersHypergraphReadback.partitionsEnergy_value_and_bound [Nonempty V] (p : V → A) (q : V → B) :
    partitionsEnergy p q = mean (fun x => densityInCell p q (p x) (q x)) ∧
      partitionsEnergy p q ≤ 1 := by
  have hsum (x : V) : (∑ a, (if p x = a then (1 : ℝ) else 0) * densityInCell p q a (q x)) =
      densityInCell p q (p x) (q x) := by
    simp_rw [ite_mul, zero_mul, one_mul]
    simp
  have henergy :
      mean (fun x => densityInCell p q (p x) (q x)) = partitionsEnergy p q := by
    simp_rw [← hsum, mean_sum]
    unfold partitionsEnergy partitionEnergy
    apply Finset.sum_congr rfl
    intro a _
    rw [mean_mul_level q (densityInCell p q a) (fun x => if p x = a then 1 else 0)]
    simp [densityInCell, pow_two, mul_assoc]
  refine ⟨henergy.symm, ?_⟩
  rw [← henergy]
  apply mean_le_const
  intro x
  classical
  rw [densityInCell_eq_card]
  have hx : x ∈ cell q (q x) := by simp [cell]
  have hpos : (0 : ℝ) < (cell q (q x)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  rw [div_le_iff₀ hpos, one_mul]
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := cell p (p x))
    (s₂ := cell q (q x)))




open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.octahedron_multiplicity {I : Type} [DecidableEq I] [Fintype I]
    (C : Finset I) : Fintype.card (C → Bool) = 2^C.card := by
  simp


open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.octahedral_density_product {I : Type} [DecidableEq I] [Fintype I]
    (η : ℝ) (δ : Finset I → ℝ) :
    η * (∏ C ∈ (Finset.univ : Finset I).powerset, ∏ _ : C → Bool, δ C) =
      η * ∏ C ∈ (Finset.univ : Finset I).powerset, (δ C)^(2^C.card) := by
  simp only [Finset.prod_const, Finset.card_univ, octahedron_multiplicity]

open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.cubeWithout (I : Type) [DecidableEq I] [Fintype I] (i : Fin 3) :=
  (Finset.univ : Finset (I → Fin 3)).filter (fun face => ∀ j, face j ≠ i)

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.cubeWithout_card {I : Type} [DecidableEq I] [Fintype I] (a : Fin 3) :
    (cubeWithout I a).card = 2^(Fintype.card I) := by
  classical
  let e : {f : I → Fin 3 // ∀ i, f i ≠ a} ≃ (I → {j : Fin 3 // j ≠ a}) :=
    { toFun := fun f i => ⟨f.val i, f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Unique {j : Fin 3 // j = a} := ⟨⟨a, rfl⟩, fun j => Subtype.ext j.property⟩
  have hsub : Fintype.card {j : Fin 3 // j ≠ a} = 2 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 3 => j = a)]
    simp
  rw [cubeWithout, ← Fintype.card_subtype (fun f : I → Fin 3 => ∀ i, f i ≠ a),
    Fintype.card_congr e, Fintype.card_fun, hsub]


open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.double_octahedron_multiplicity {I : Type} [DecidableEq I] [Fintype I]
    (k : ℕ) (A : Finset I) (_hA : A.card ≤ k - 1) :
    (cubeWithout A 1 ∪ cubeWithout A 2).card = 2^(A.card + 1) - 1 := by
  classical
  have hz : ∀ i : Fin 3, i ≠ 1 → i ≠ 2 → i = 0 := by decide
  have hintersection : cubeWithout A 1 ∩ cubeWithout A 2 = {fun _ : A => 0} := by
    ext f
    simp only [cubeWithout, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun h => funext (fun i => hz _ (h.1 i) (h.2 i)), ?_⟩
    intro h
    simp [h]
  have hcount := Finset.card_union_add_card_inter (cubeWithout A 1) (cubeWithout A 2)
  rw [hintersection, Finset.card_singleton, cubeWithout_card, cubeWithout_card,
    Fintype.card_coe] at hcount
  rw [pow_succ]
  omega








open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
def GowersHypergraphReadback.printRegular (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (s t : Finset V) : Prop :=
  ∀ s' ⊆ s, ∀ t' ⊆ t, ε * (s.card : ℝ) ≤ s'.card → ε * (t.card : ℝ) ≤ t'.card →
    |(G.edgeDensity s' t' : ℝ) - (G.edgeDensity s t : ℝ)| ≤ ε

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
omit [DecidableEq V] in
theorem GowersHypergraphReadback.printRegular_of_uniform (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ ε : ℝ} (hδε : δ ≤ ε) {s t : Finset V} (h : G.IsUniform δ s t) :
    printRegular G ε s t := by
  have hu := h.mono hδε
  intro s' hs' t' ht' hs ht
  exact (hu hs' ht' (by simpa only [mul_comm] using hs) (by simpa only [mul_comm] using ht)).le

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
noncomputable def GowersHypergraphReadback.allNonregular (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (parts : Finset (Finset V)) : Finset (Finset V × Finset V) := by
  classical
  exact (parts ×ˢ parts).filter (fun p => ¬ printRegular G ε p.1 p.2)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
theorem GowersHypergraphReadback.allNonregular_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ ε : ℝ} (hδε : δ ≤ ε) {s : Finset V} (P : Finpartition s) :
    (allNonregular G ε P.parts).card ≤ (P.nonUniforms G δ).card + P.parts.card := by
  classical
  let diagonal := P.parts.image (fun A => (A, A))
  have hsub : allNonregular G ε P.parts ⊆ P.nonUniforms G δ ∪ diagonal := by
    rintro ⟨A, B⟩ hv
    obtain ⟨hpart, hbad⟩ := Finset.mem_filter.mp hv
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hpart
    apply Finset.mem_union.mpr
    by_cases hAB : A = B
    · right
      exact Finset.mem_image.mpr ⟨A, hA, by simp [hAB]⟩
    · left
      simp only [Finpartition.nonUniforms, Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hA, hB, hAB⟩, fun hu => hbad (printRegular_of_uniform G hδε hu)⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))


open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
theorem GowersHypergraphReadback.theorem11 (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts.card ≤ K₀ ∧ P.IsEquipartition ∧
          ((allNonregular G ε P.parts).card : ℝ) ≤ ε * (P.parts.card : ℝ)^2 := by
  classical
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let L := ⌈1 / δ⌉₊
  let K₀ := max L (SzemerediRegularity.bound δ L)
  refine ⟨K₀, (SzemerediRegularity.bound_pos (ε := δ) (l := L)).trans_le (le_max_right _ _), ?_⟩
  intro V _ _ G _
  by_cases hL : L ≤ Fintype.card V
  · obtain ⟨P, hequi, hLp, hbound, hunif⟩ := szemeredi_regularity G hδ hL
    refine ⟨P, hbound.trans (le_max_right _ _), hequi, ?_⟩
    have hδle : δ ≤ ε := by dsimp [δ]; linarith
    have hcast : ((allNonregular G ε P.parts).card : ℝ) ≤
        ((P.nonUniforms G δ).card : ℝ) + P.parts.card := by
      exact_mod_cast allNonregular_card_le G hδle P
    have hδP : 1 ≤ δ * (P.parts.card : ℝ) := by
      have hceil : 1 / δ ≤ (L : ℝ) := Nat.le_ceil _
      have hLp' : (L : ℝ) ≤ (P.parts.card : ℝ) := by exact_mod_cast hLp
      have := (div_le_iff₀ hδ).1 (hceil.trans hLp')
      rwa [mul_comm] at this
    have hdiag : (P.parts.card : ℝ) ≤ δ * (P.parts.card : ℝ)^2 := by
      calc
        (P.parts.card : ℝ) = 1 * (P.parts.card : ℝ) := (one_mul _).symm
        _ ≤ (δ * (P.parts.card : ℝ)) * (P.parts.card : ℝ) :=
          mul_le_mul_of_nonneg_right hδP (Nat.cast_nonneg _)
        _ = _ := by ring
    have hoff : ((P.nonUniforms G δ).card : ℝ) ≤ δ * (P.parts.card : ℝ)^2 := by
      unfold Finpartition.IsUniform at hunif
      have hN : P.parts.card * (P.parts.card - 1) ≤ P.parts.card^2 := by
        simpa only [pow_two] using Nat.mul_le_mul_left P.parts.card (Nat.sub_le _ _)
      have hR : (↑(P.parts.card * (P.parts.card - 1)) : ℝ) ≤ (P.parts.card : ℝ)^2 := by
        exact_mod_cast hN
      exact hunif.trans ((mul_le_mul_of_nonneg_right hR hδ.le).trans_eq (mul_comm _ _))
    calc
      _ ≤ _ := hcast
      _ ≤ δ * (P.parts.card : ℝ)^2 + δ * (P.parts.card : ℝ)^2 := add_le_add hoff hdiag
      _ = _ := by dsimp [δ]; ring
  · let P : Finpartition (Finset.univ : Finset V) := ⊥
    have hsmall : P.parts.card ≤ K₀ := by
      simp only [P, Finpartition.card_bot, Finset.card_univ]
      exact (Nat.le_of_lt (Nat.lt_of_not_ge hL)).trans (le_max_left _ _)
    refine ⟨P, hsmall, Finpartition.bot_isEquipartition _, ?_⟩
    have hzero : allNonregular G ε P.parts = ∅ := by
      ext p
      rcases p with ⟨A, B⟩
      simp only [allNonregular, Finset.mem_filter, Finset.mem_product, Finset.notMem_empty,
        iff_false]
      intro H
      obtain ⟨⟨hA, hB⟩, hbad⟩ := H
      simp only [P, Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ, true_and] at hA hB
      obtain ⟨a, rfl⟩ := hA
      obtain ⟨b, rfl⟩ := hB
      exact hbad (printRegular_of_uniform G le_rfl ((SimpleGraph.isUniform_singleton).2 hε))
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
def GowersHypergraphReadback.orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
noncomputable def GowersHypergraphReadback.inducedSamplingProbability {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k)) : ℝ := by
  classical
  let S := (Finset.univ : Finset ((i : Fin k) → W i))
  exact ((S.filter (fun f => ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j))).card : ℝ) / S.card

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
noncomputable def GowersHypergraphReadback.independentPairPrediction {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k)) : ℝ := by
  classical
  exact ∏ p ∈ orderedPairs k,
    if H.Adj p.1 p.2 then (G.edgeDensity (W p.1) (W p.2) : ℝ)
    else 1 - (G.edgeDensity (W p.1) (W p.2) : ℝ)


open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
noncomputable def GowersHypergraphReadback.theorem12Printed : Prop :=
  ∀ α : ℝ, 0 < α → ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W : Fin k → Finset V) (H : SimpleGraph (Fin k)),
      (∀ i, (W i).Nonempty) →
      (∀ i j, printRegular G ε (W i) (W j)) →
      |inducedSamplingProbability G W H - independentPairPrediction G W H| ≤ α


open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
variable {V : Type} [DecidableEq V] in
theorem GowersHypergraphReadback.theorem13 (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ((G.cliqueFinset 3).card : ℝ) ≤ c * (Fintype.card V : ℝ)^3 →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          ((G.edgeFinset.card : ℝ) - G'.edgeFinset.card) ≤ a * (Fintype.card V : ℝ)^2 ∧
          G'.CliqueFree 3 := by
  let c := SimpleGraph.triangleRemovalBound a / 2
  have hbound : 0 < SimpleGraph.triangleRemovalBound a := SimpleGraph.triangleRemovalBound_pos ha
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro V _ _ G _ hG
  by_cases hV : (Fintype.card V : ℝ) = 0
  · refine ⟨G, le_rfl, inferInstance, ?_, ?_⟩
    · rw [sub_self]
      positivity
    · apply G.cliqueFree_of_card_lt
      have hn : Fintype.card V = 0 := by exact_mod_cast hV
      simp [hn]
  · have hn : 0 < (Fintype.card V : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hV)
    have hstrict : ((G.cliqueFinset 3).card : ℝ) <
        SimpleGraph.triangleRemovalBound a * (Fintype.card V : ℝ)^3 := by
      apply hG.trans_lt
      apply mul_lt_mul_of_pos_right _ (pow_pos hn _)
      dsimp [c]
      linarith
    obtain ⟨G', hle, hd, hsmall, hfree⟩ := G.triangle_removal (ε := a) hstrict
    refine ⟨G', hle, hd, ?_, hfree⟩
    simpa only [Nat.cast_pow] using hsmall.le



open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.positiveCorner (A : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.corollary14Printed : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ A : Finset (ℕ × ℕ), A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N →
      δ * (N : ℝ)^2 ≤ A.card → positiveCorner A

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.reflectPoint (z x : ℕ × ℕ) : ℕ × ℕ := (z.1 - x.1, z.2 - x.2)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
theorem GowersHypergraphReadback.denseSymmetricSubset {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (ℕ × ℕ)) (hA : A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (hdensity : δ * (N : ℝ)^2 ≤ A.card) :
    ∃ (B : Finset (ℕ × ℕ)) (z : ℕ × ℕ), B ⊆ A ∧
      (∀ x ∈ B, x.1 ≤ z.1 ∧ x.2 ≤ z.2 ∧ reflectPoint z x ∈ B) ∧
      δ^2 / 9 * (N : ℝ)^2 ≤ B.card := by
  let S := Finset.range (2 * N + 1) ×ˢ Finset.range (2 * N + 1)
  let pairs := A ×ˢ A
  let sumPair := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1 + p.2
  let fiber := fun z => pairs.filter (fun p => sumPair p = z)
  have hmaps (p) (hp : p ∈ pairs) : sumPair p ∈ S := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hA ha)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (hA hb)
    simp only [S, sumPair, Finset.mem_product, Finset.mem_range, Prod.fst_add, Prod.snd_add]
    exact ⟨by have := (Finset.mem_Icc.mp hx).2; have := (Finset.mem_Icc.mp hu).2; omega,
      by have := (Finset.mem_Icc.mp hy).2; have := (Finset.mem_Icc.mp hv).2; omega⟩
  have hS : S.Nonempty := ⟨(0,0), by simp [S]⟩
  obtain ⟨z, _hz, hmax⟩ := Finset.exists_max_image S (fun a => (fiber a).card) hS
  let B := (fiber z).image Prod.fst
  have hcard : B.card = (fiber z).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq h₁
    have hc := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    change p₁ = q₁ at h₁
    subst q₁
    change p₁ + p₂ = p₁ + q₂ at hc
    rw [add_left_cancel hc]
  have hB : B ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hreflect : ∀ x ∈ B, x.1 ≤ z.1 ∧ x.2 ≤ z.2 ∧ reflectPoint z x ∈ B := by
    intro x hx
    obtain ⟨⟨p,q⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpq, hsum⟩ := Finset.mem_filter.mp hp
    change p + q = z at hsum
    have hz₁ := congrArg Prod.fst hsum
    have hz₂ := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add] at hz₁ hz₂
    change p.1 ≤ z.1 ∧ p.2 ≤ z.2 ∧ reflectPoint z p ∈ B
    refine ⟨by omega, by omega, ?_⟩
    have heq : reflectPoint z p = q := Prod.ext (by dsimp [reflectPoint]; omega)
      (by dsimp [reflectPoint]; omega)
    rw [heq]
    apply Finset.mem_image.mpr
    have hv := Finset.mem_product.mp hpq
    exact ⟨(q,p), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv.2,hv.1⟩, (add_comm q p).trans hsum⟩, rfl⟩
  have hsum : (∑ y ∈ S, (fiber y).card) = pairs.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    exact Finset.filter_eq_self.mpr hmaps
  have hmult : A.card^2 ≤ S.card * B.card := by
    have hle : (∑ y ∈ S, (fiber y).card) ≤ ∑ _ ∈ S, (fiber z).card :=
      Finset.sum_le_sum (fun y hy => hmax y hy)
    simpa [hsum, pairs, hcard, pow_two, nsmul_eq_mul] using hle
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (S.card : ℝ) ≤ 9 * (N : ℝ)^2 := by
    simp [S, Finset.card_product]
    have hse : 0 ≤ (3 * (N:ℝ) - (2 * (N:ℝ) + 1)) * (3 * N + (2 * N + 1)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hsquare : (δ * (N : ℝ)^2)^2 ≤ (A.card : ℝ)^2 := by
    gcongr
  have hmulreal : (A.card : ℝ)^2 ≤ (S.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hmult
  have hBig := hsquare.trans (hmulreal.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)))
  refine ⟨B, z, hB, hreflect, ?_⟩
  apply le_of_mul_le_mul_right ?_ (show 0 < 9 * (N : ℝ)^2 by positivity)
  calc
    _ = (δ * (N : ℝ)^2)^2 := by ring
    _ ≤ _ := hBig.trans_eq (mul_comm _ _)


open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
theorem GowersHypergraphReadback.corollary14 : corollary14Printed := by
  intro δ hδ
  let θ : ℝ := δ^2 / 36
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let N := max 1 (cornersTheoremBound (θ / 9))
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨N, hN, ?_⟩
  intro A hA hdensity
  obtain ⟨B, z, hBA, hreflect, hBδ⟩ := denseSymmetricSubset hN hδ A hA hdensity
  have hsubset : B ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hA (hBA hp))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hy).2)⟩
  have hθB : θ * (↑(N + 1) : ℝ)^2 ≤ B.card := by
    apply le_trans _ hBδ
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : ((N : ℝ) + 1)^2 ≤ (2 * (N : ℝ))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hN') (show 0 ≤ 3 * (N : ℝ) + 1 by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ θ * (2 * (N : ℝ))^2 := mul_le_mul_of_nonneg_left hsq hθ.le
      _ = _ := by dsimp [θ]; ring
  have hn : cornersTheoremBound (θ / 9) ≤ N + 1 := (le_max_right 1 _).trans (Nat.le_succ N)
  have h := corners_theorem_nat hθ hn B hsubset hθB
  unfold IsCornerFree at h
  push Not at h
  obtain ⟨x, y, u, v, hc, hne⟩ := h
  have hx : (x,y) ∈ B := hc.fst_fst_mem
  have hu : (u,y) ∈ B := hc.snd_fst_mem
  have hy : (x,v) ∈ B := hc.fst_snd_mem
  have heq := hc.add_eq_add
  by_cases hxu : x < u
  · refine ⟨x,y,u-x,by omega,hBA hx,?_,?_⟩
    · rw [show x + (u-x) = u by omega]
      exact hBA hu
    · rw [show y + (u-x) = v by omega]
      exact hBA hy
  · have hxr := hreflect _ hx
    have hur := hreflect _ hu
    have hyr := hreflect _ hy
    refine ⟨z.1-x,z.2-y,x-u,by omega,hBA hxr.2.2,?_,?_⟩
    · rw [show z.1-x+(x-u) = z.1-u by omega]
      exact hBA hur.2.2
    · rw [show z.2-y+(x-u) = z.2-v by omega]
      exact hBA hyr.2.2

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.positiveProgression (A : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A


open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
theorem GowersHypergraphReadback.corollary15 (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ A.card → positiveProgression A := by
  let ρ := δ / 2
  let N := max 1 (cornersTheoremBound (ρ / 3))
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨N, hN, ?_⟩
  intro A hA hcount
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsub : A ⊆ Finset.range (N + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA ha)).2)
  have hcount' : ρ * (↑(N + 1) : ℝ) ≤ A.card := by
    simp only [Nat.cast_add, Nat.cast_one]
    dsimp [ρ]
    nlinarith
  have hn : cornersTheoremBound (ρ / 3) ≤ N + 1 :=
    (le_max_right 1 _).trans (Nat.le_succ N)
  have h := roth_3ap_theorem_nat ρ (by dsimp [ρ]; positivity) hn A hsub hcount'
  unfold ThreeAPFree at h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hmid, hne⟩ := h
  by_cases hac : a ≤ c
  · refine ⟨a, b - a, ?_, ha, ?_, ?_⟩
    · omega
    · rw [show a + (b - a) = b by omega]
      exact hb
    · rw [show a + 2 * (b - a) = c by omega]
      exact hc
  · refine ⟨c, b - c, ?_, hc, ?_, ?_⟩
    · omega
    · rw [show c + (b - c) = b by omega]
      exact hb
    · rw [show c + 2 * (b - c) = a by omega]
      exact ha








open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
abbrev GowersHypergraphReadback.HostFaces (X : Fin r → Type) := ∀ A : Finset (Fin r), Set (Face X A)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.DownwardClosed (H : HostFaces X) : Prop :=
  ∀ A (v : Face X A), v ∈ H A →
    ∀ B (h : B ⊆ A), restrict X h v ∈ H B

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.lowerFaces (H : HostFaces X) (A : Finset (Fin r)) : Set (Face X A) :=
  {v | ∀ B (h : B ⊂ A), restrict X h.le v ∈ H B}

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.finiteSetCard {V : Type} [Fintype V] (S : Set V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => x ∈ S)).card

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.relativeDensity [∀ i, Fintype (X i)] (H : HostFaces X)
    (A : Finset (Fin r)) : ℝ :=
  finiteSetCard (H A) / (finiteSetCard (lowerFaces H A) : ℝ)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.centeredFace [∀ i, Fintype (X i)] (H : HostFaces X)
    (A : Finset (Fin r)) (v : Face X A) : ℝ := by
  classical
  exact if v ∈ lowerFaces H A then (if v ∈ H A then 1 else 0) - relativeDensity H A else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.octahedralMean [∀ i, Fintype (X i)]
    (A : Finset (Fin r)) (f : Face X A → ℝ) : ℝ :=
  mean (fun ω : (i : A) → Bool → X i => ∏ ε : A → Bool, f (fun i => ω i (ε i)))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.faceIsQuasirandom [∀ i, Fintype (X i)] (H : HostFaces X)
    (A : Finset (Fin r)) (η : ℝ) : Prop :=
  octahedralMean A (centeredFace H A) ≤
    η * ∏ B ∈ A.powerset, relativeDensity H B ^ (2^B.card)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.highDensityProduct {V : Type} (J : Finset (Finset V))
    (d : Finset V → ℝ) (s : ℕ) :=
  ∏ A ∈ J.filter (fun A => s ≤ A.card), d A

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.nestedError {V : Type} (J : Finset (Finset V))
    (d : Finset V → ℝ) (k : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | j + 1 =>
    ((2 : ℝ)^((j + 1) * k + 1))⁻¹ * (J.card : ℝ)⁻¹ *
      (nestedError J d k ε j * highDensityProduct J d (k - j))^(2^((j + 1) * k))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.nestedTolerance {V : Type} (J : Finset (Finset V))
    (d : Finset V → ℝ) (k : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (nestedError J d k ε j * highDensityProduct J d (k - j))^(2^(k * (j + 1)))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.chainIsQuasirandom {V : Type} [∀ i, Fintype (X i)]
    (part : V → Fin r) (J : Finset (Finset V)) (k : ℕ) (ε : ℝ) (H : HostFaces X) : Prop :=
  ∀ A ∈ J, A.card ≤ k →
    faceIsQuasirandom H (A.image part)
      (nestedTolerance J (fun B => relativeDensity H (B.image part)) k ε (k - A.card))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
theorem GowersHypergraphReadback.finiteSetCard_univ {A : Type} [Fintype A] :
    finiteSetCard (Set.univ : Set A) = Fintype.card A := by
  classical
  simp [finiteSetCard]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
theorem GowersHypergraphReadback.nestedTolerance_nonneg {V : Type} (J : Finset (Finset V)) (d : Finset V → ℝ)
    (hd : ∀ A ∈ J, 0 ≤ d A) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) :
    0 ≤ nestedTolerance J d k ε j := by
  have hh (s : ℕ) : 0 ≤ highDensityProduct J d s :=
    Finset.prod_nonneg (fun A hA => hd A (Finset.mem_filter.mp hA).1)
  have he (i : ℕ) : 0 ≤ nestedError J d k ε i := by
    induction i with
    | zero => exact hε
    | succ j hj =>
      rw [nestedError]
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (pow_nonneg (mul_nonneg hj (hh _)) _)
  unfold nestedTolerance
  exact mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (he j) (hh _)) _)




open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.faceOfAssignment (part : Fin t → Fin r) (A : Finset (Fin t))
    (x : (v : Fin t) → X (part v)) : Face X (A.image part) :=
  fun j =>
    let h := Finset.mem_image.mp j.property
    cast (congrArg X (Classical.choose_spec h).2) (x (Classical.choose h))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.mapsIntoHost (part : Fin t → Fin r) (J : Finset (Finset (Fin t)))
    (H : HostFaces X) (x : (v : Fin t) → X (part v)) : Prop :=
  ∀ A ∈ J, faceOfAssignment part A x ∈ H (A.image part)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.hostEdgeIndicator (part : Fin t → Fin r) (A : Finset (Fin t))
    (H : HostFaces X) (x : (v : Fin t) → X (part v)) : ℝ := by
  classical
  exact if faceOfAssignment part A x ∈ H (A.image part) then 1 else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.IsSupportedAFunction (part : Fin t → Fin r) (A : Finset (Fin t))
    (H : HostFaces X) (g : ((v : Fin t) → X (part v)) → ℝ) : Prop :=
  (∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) ∧
  (∀ x y, (∀ v : A, x v = y v) → g x = g y) ∧
  (∀ x, faceOfAssignment part A x ∉ H (A.image part) → g x = 0)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.IsLabelledHom (part : Fin t → Fin r)
    (K J : Finset (Finset (Fin t))) (φ : Fin t → Fin t) : Prop :=
  (∀ v, part (φ v) = part v) ∧ ∀ B ∈ K, B.image φ ∈ J


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.lemma51Printed : Prop :=
  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J K : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] (H : HostFaces X) (ε : ℝ),
      IsLabelledPartiteChain part J → IsLabelledPartiteChain part K → DownwardClosed H →
      chainIsQuasirandom part J k ε H →
      (∃ φ : Fin t → Fin t, IsLabelledHom part K J φ ∧
        ∀ A ∈ J, (K.filter (fun B => B.image φ = A)).card ≤ 2^k) →
      chainIsQuasirandom part K (k - 1)
        (nestedError J (fun A => relativeDensity H (A.image part)) k ε 1) H


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.theorem52Printed : Prop :=
  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J J₁ : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (ε : ℝ)
    (g : Finset (Fin t) → ((v : Fin t) → X (part v)) → ℝ),
      IsLabelledPartiteChain part J → IsLabelledPartiteChain part J₁ → J₁ ⊆ J →
      DownwardClosed H →
      (∀ A ∈ J₁, IsSupportedAFunction part A H (g A)) →
      (∃ A ∈ J \ J₁, A.card = k) → (∀ A ∈ J \ J₁, A.card ≤ k) →
      chainIsQuasirandom part J k ε H →
      |mean (fun x => (∏ A ∈ J₁, g A x) * ∏ A ∈ J \ J₁, hostEdgeIndicator part A H x) -
        mean (fun x => (∏ A ∈ J₁, g A x) * ∏ A ∈ J \ J₁, relativeDensity H (A.image part))|
        ≤ ε * ((J \ J₁).card : ℝ) * ∏ A ∈ J, relativeDensity H (A.image part)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.homProbability [∀ i, Fintype (X i)] (part : Fin t → Fin r)
    (J : Finset (Finset (Fin t))) (H : HostFaces X) : ℝ := by
  classical
  exact mean (fun x => if mapsIntoHost part J H x then 1 else 0)


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r t : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.corollary53Printed : Prop :=
  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (ε : ℝ),
      IsLabelledPartiteChain part J → DownwardClosed H →
      (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
      chainIsQuasirandom part J k (ε / J.card) H →
      |homProbability part J H - ∏ A ∈ J, relativeDensity H (A.image part)| ≤
        ε * ∏ A ∈ J, relativeDensity H (A.image part)




open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
abbrev GowersHypergraphReadback.PartitionLabels (X : Fin r → Type) (k : ℕ) (n : Finset (Fin r) → ℕ) :=
  ∀ A : Finset (Fin r), A.card ≤ k → Face X A → Fin (n A)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.UsesEveryLabel {k : ℕ} {n : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) : Prop :=
  ∀ A (hA : A.card ≤ k), Function.Surjective (P A hA)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.Refines {k : ℕ} {n m : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (Q : PartitionLabels X k m) : Prop :=
  ∀ A (hA : A.card ≤ k) (x y : Face X A), Q A hA x = Q A hA y → P A hA x = P A hA y

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.SameCellsAt {k : ℕ} {n m : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (Q : PartitionLabels X k m)
    (A : Finset (Fin r)) (hA : A.card ≤ k) : Prop :=
  ∀ x y : Face X A, Q A hA x = Q A hA y ↔ P A hA x = P A hA y

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.natLabels {k : ℕ} {n : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (A : Finset (Fin r)) (u : Face X A) : ℕ :=
  if h : A.card ≤ k then P A h u else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.partitionChain {k : ℕ} {n : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (x : ∀ i, X i) : HostFaces X :=
  fun A => edgesOf (generatedChain (natLabels P) k x) A

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
theorem GowersHypergraphReadback.partitionChain_downwardClosed {k : ℕ} {n : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (x : ∀ i, X i) :
    DownwardClosed (partitionChain P x) := by
  intro A v h B hB
  exact (lemma71 (natLabels P) k x A v h).2 B hB

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.uniformQualityProbability {t k : ℕ} [∀ i, Fintype (X i)]
    {n : Finset (Fin r) → ℕ} (part : Fin t → Fin r) (J : Finset (Finset (Fin t)))
    (ε : ℝ) (P : PartitionLabels X k n) : ℝ := by
  classical
  exact mean (fun x : ∀ i, X i => if chainIsQuasirandom part J k ε (partitionChain P x)
    then 1 else 0)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.partitionSystemEnergy {k : ℕ} [∀ i, Fintype (X i)]
    {n : Finset (Fin r) → ℕ} (P : PartitionLabels X k n)
    (C : Finset (Fin r)) (hC : C.card ≤ k) : ℝ := by
  classical
  exact partitionsEnergy (P C hC) (weakLabels P C hC)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.partitionQualityConclusion {r t k : ℕ} (part : Fin t → Fin r)
    (J : Finset (Finset (Fin t))) (ε : ℝ) (X : Fin r → Type)
    [∀ i, Fintype (X i)] {n m : Finset (Fin r) → ℕ}
    (P : PartitionLabels X k n) (Q : PartitionLabels X k m) : Prop :=
  UsesEveryLabel Q ∧ Refines P Q ∧
  IsChainDecomposition k (Set.range (generatedChain (natLabels Q) k)) ∧
  (∀ A (hA : A.card ≤ k), A.card = k → SameCellsAt P Q A hA) ∧
  1 - ε ≤ uniformQualityProbability part J ε Q


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.theorem73PrintedExact : Prop :=
  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t))),
    IsLabelledPartiteChain part J →
    (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
    ∀ ε : ℝ, 0 < ε → ε ≤ (J.card : ℝ)⁻¹ →
    ∀ n : Finset (Fin r) → ℕ,
    ∃ m : Finset (Fin r) → ℕ,
      ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
        (P : PartitionLabels X k n), UsesEveryLabel P →
        ∃ Q : PartitionLabels X k m, partitionQualityConclusion part J ε X P Q


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.theorem73BoundReading : Prop :=
  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t))),
    IsLabelledPartiteChain part J →
    (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
    ∀ ε : ℝ, 0 < ε → ε ≤ (J.card : ℝ)⁻¹ →
    ∀ n : Finset (Fin r) → ℕ,
    ∃ bound : Finset (Fin r) → ℕ,
      ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
        (P : PartitionLabels X k n), UsesEveryLabel P →
        ∃ (m : Finset (Fin r) → ℕ) (Q : PartitionLabels X k m),
          (∀ A, A.card ≤ k → m A ≤ bound A) ∧ partitionQualityConclusion part J ε X P Q

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.upperSizes {r : ℕ} (n : Finset (Fin r) → ℕ) (s : ℕ) (B : Finset (Fin r)) : ℕ :=
  if s ≤ B.card then n B else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
def GowersHypergraphReadback.subfaceSizes {r : ℕ} (n : Finset (Fin r) → ℕ) (C B : Finset (Fin r)) : ℕ :=
  if B ⊆ C then n B else 0


open GowersHypergraphReadback in
open scoped BigOperators in
variable {r : ℕ} {X : Fin r → Type} in
noncomputable def GowersHypergraphReadback.lemma91Printed : Prop :=
  ∀ (r k : ℕ) (ε : ℝ), 0 < ε →
  ∃ sizeRule : (Finset (Fin r) → ℕ) → ℕ,
    ∀ (t : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t))),
      IsLabelledPartiteChain part J →
      (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
      ε ≤ (J.card : ℝ)⁻¹ →
      ∃ benefit : ℕ → (Finset (Fin r) → ℕ) → ℝ,
        (∀ s ≤ k, ∀ n : Finset (Fin r) → ℕ, 0 < benefit s (upperSizes n s)) ∧
        ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
          (n : Finset (Fin r) → ℕ) (P : PartitionLabels X k n), UsesEveryLabel P →
          ε ≤ 1 - uniformQualityProbability part J ε P →
          ∃ (A : Finset (Fin r)) (hA : A.card ≤ k)
            (m : Finset (Fin r) → ℕ) (Q : PartitionLabels X k m),
            UsesEveryLabel Q ∧ Refines P Q ∧
            (∀ C (hC : C.card ≤ k), ¬(C ⊂ A ∧ C.card = A.card - 1) →
              SameCellsAt P Q C hC ∧ partitionSystemEnergy P C hC ≤ partitionSystemEnergy Q C hC) ∧
            partitionSystemEnergy P A hA + benefit A.card (upperSizes n A.card) ≤
              partitionSystemEnergy Q A hA ∧
            (∀ C, C ⊂ A → C.card = A.card - 1 → m C = sizeRule (subfaceSizes n C))




open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.doubleOctSkeleton (k : ℕ) : Finset (Finset (Fin k × Fin 3)) :=
  (Finset.univ : Finset (Fin k × Fin 3)).powerset.filter
    (fun A => A.card < k ∧ (A.image Prod.fst).card = A.card ∧
      ((∀ x ∈ A, x.2 ≠ 1) ∨ ∀ x ∈ A, x.2 ≠ 2))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.doubleOctDensity [∀ i, Fintype (X i)] (H : HostFaces X) : ℝ :=
  ∏ A ∈ doubleOctSkeleton k, relativeDensity H (A.image Prod.fst)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.properOctDensity [∀ i, Fintype (X i)] (H : HostFaces X)
    (A : Finset (Fin k)) : ℝ :=
  ∏ B ∈ A.powerset.erase A, relativeDensity H B ^ (2^B.card)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.lowerHost [∀ i, Fintype (X i)] (H : HostFaces X) : Prop :=
  DownwardClosed H ∧ (∀ A, (H A).Nonempty → A.card < k) ∧
    ∃ A, A.card = k - 1 ∧ (H A).Nonempty

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.linkedTopDensity [∀ i, Fintype (X i)] (H : HostFaces X)
    (T : Set (Face X Finset.univ)) : ℝ :=
  finiteSetCard T / (finiteSetCard (lowerFaces H Finset.univ) : ℝ)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.balanceTop [∀ i, Fintype (X i)] (H : HostFaces X)
    (T : Set (Face X Finset.univ)) (v : Face X Finset.univ) : ℝ := by
  classical
  exact if v ∈ lowerFaces H Finset.univ then
    (if v ∈ T then 1 else 0) - linkedTopDensity H T else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.penultimateIndex (i : Fin k) : Finset (Fin k) :=
  Finset.univ.erase i

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
abbrev GowersHypergraphReadback.TopSupport (H : HostFaces X) := lowerFaces H Finset.univ

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
abbrev GowersHypergraphReadback.LowerEdges (H : HostFaces X) (i : Fin k) := H (penultimateIndex i)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.topToLower (H : HostFaces X) (i : Fin k) (v : TopSupport H) :
    LowerEdges H i :=
  ⟨restrict X (Finset.erase_subset _ _) v.val,
    v.property _ (Finset.erase_ssubset (Finset.mem_univ _))⟩

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.canIncreaseTopEnergy [∀ i, Fintype (X i)] (H : HostFaces X)
    (r : ℕ) (f : TopSupport H → ℝ) (threshold : ℝ) : Prop := by
  classical
  exact ∃ (n : Fin k → ℕ) (P : (i : Fin k) → LowerEdges H i → Fin (n i)),
    (∀ i, n i ≤ 3^r ∧ Function.Surjective (P i)) ∧
    threshold ≤ partitionEnergy (fun v : TopSupport H => fun i => P i (topToLower H i v)) f

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.indicatorTop {H : HostFaces X}
    (T : Set (Face X Finset.univ)) (v : TopSupport H) : ℝ := by
  classical
  exact if v.val ∈ T then 1 else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.supportExtension (H : HostFaces X) (f : TopSupport H → ℝ)
    (v : Face X Finset.univ) : ℝ := by
  classical
  exact if h : v ∈ TopSupport H then f ⟨v,h⟩ else 0


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.lemma63Printed : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H →
    ∀ (r : ℕ) (ε η : ℝ), 0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
      ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
      chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
      ∀ f : TopSupport H → ℝ, (∀ v, f v ∈ Set.Icc (-1 : ℝ) 1) →
        η * properOctDensity H Finset.univ < octahedralMean Finset.univ (supportExtension H f) →
        canIncreaseTopEnergy H r f (η^2 / 32)


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.corollary68Printed : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H →
    ∀ (r : ℕ) (ε η : ℝ), 0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
      ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
      chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
      ∀ T : Set (Face X Finset.univ), T ⊆ TopSupport H →
        η * (properOctDensity H Finset.univ * (linkedTopDensity H T)^(2^k)) <
          octahedralMean Finset.univ (balanceTop H T) →
        canIncreaseTopEnergy H r (indicatorTop T) ((linkedTopDensity H T)^2 + η^2 / 32)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.partitionIndicator_le_mean {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (p : V → L) (T : V → Prop) [DecidablePred T] :
    partitionEnergy p (fun v => if T v then 1 else 0) ≤ mean (fun v => if T v then 1 else 0) := by
  unfold partitionEnergy
  rw [mean_eq_weighted_meanOn p]
  apply Finset.sum_le_sum
  intro l _
  let g : V → ℝ := fun v => if T v then 1 else 0
  let a := meanOn (cell p l) g
  change weight p l * a^2 ≤ weight p l * a
  have h0 : 0 ≤ a := by
    unfold a meanOn
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro v _
    change 0 ≤ if T v then 1 else (0 : ℝ)
    split_ifs <;> norm_num
  have h1 : a ≤ 1 := by
    by_cases h : (cell p l).card = 0
    · simp [a, meanOn, h]
    · have hpos : 0 < ((cell p l).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      unfold a meanOn
      apply (div_le_iff₀ hpos).2
      rw [one_mul]
      calc
        _ ≤ ∑ _ ∈ cell p l, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          change (if T v then 1 else (0 : ℝ)) ≤ 1
          split_ifs <;> norm_num
        _ = _ := by simp
  have hw : 0 ≤ weight p l := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hw
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]



open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.topFaceIndex {k : ℕ} (i : Fin (k + 1)) : Finset (Fin (k + 1)) :=
  Finset.univ.erase i

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.partiteSimplices {k : ℕ} {X : Fin (k + 1) → Type}
    (H : (i : Fin (k + 1)) → Set (Face X (topFaceIndex i))) : Set ((i : Fin (k + 1)) → X i) :=
  {x | ∀ i, faceOf X x (topFaceIndex i) ∈ H i}

open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.omittedPartGridSize {k : ℕ} (X : Fin (k + 1) → Type)
    [∀ i, Fintype (X i)] (i : Fin (k + 1)) : ℕ :=
  ∏ j ∈ topFaceIndex i, Fintype.card (X j)


open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.theorem101Printed : Prop :=
  ∀ k : ℕ, 0 < k → ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (X : Fin (k + 1) → Type) [∀ i, Fintype (X i)]
      (H : (i : Fin (k + 1)) → Set (Face X (topFaceIndex i))),
      (finiteSetCard (partiteSimplices H) : ℝ) ≤ c * ∏ i, (Fintype.card (X i) : ℝ) →
      ∃ H' : (i : Fin (k + 1)) → Set (Face X (topFaceIndex i)),
        (∀ i, H' i ⊆ H i ∧
          (finiteSetCard (H i \ H' i) : ℝ) ≤ a * (omittedPartGridSize X i : ℝ)) ∧
        partiteSimplices H' = ∅

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.simplexFaces {V : Type} [DecidableEq V]
    (S : Finset V) (k : ℕ) : Finset (Finset V) :=
  S.powerset.filter (fun T => T.card = k)

open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.simplicesOn {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powerset.filter (fun S => S.card = k + 1 ∧ simplexFaces S k ⊆ H))


open GowersHypergraphReadback in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.theorem16Printed : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ A ∈ H, A.card = 3) →
      ((simplicesOn H 3).card : ℝ) ≤ c * (Fintype.card V : ℝ)^4 →
      ∃ H' ⊆ H, ((H \ H').card : ℝ) ≤ a * (Fintype.card V : ℝ)^3 ∧
        simplicesOn H' 3 = ∅

open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.GridPoint (k : ℕ) := Fin k → ℤ

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.InGrid {k : ℕ} (N : ℕ) (α : GridPoint k) : Prop :=
  ∀ i, 1 ≤ α i ∧ α i ≤ N

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.axisShift {k : ℕ} (α : GridPoint k) (d : ℤ) (i : Fin k) : GridPoint k :=
  fun j => α j + if j = i then d else 0


open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.theorem17Printed : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ A : Finset (GridPoint 3), (∀ x ∈ A, InGrid N x) →
      δ * (N : ℝ)^3 ≤ A.card →
      ∃ (α : GridPoint 3) (d : ℤ), 0 < d ∧ α ∈ A ∧
        ∀ i, axisShift α d i ∈ A


open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.theorem102Printed : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ∀ A : Finset (GridPoint k), (∀ x ∈ A, InGrid N x) →
        δ * (N : ℝ)^k ≤ A.card →
        ∃ (α : GridPoint k) (d : ℤ), d ≠ 0 ∧ α ∈ A ∧
          ∀ i, axisShift α d i ∈ A

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.scaledTranslate {r : ℕ} (a : GridPoint r) (d : ℕ) (x : GridPoint r) : GridPoint r :=
  fun i => a i + d * x i


open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.theorem103Printed : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ r : ℕ, 0 < r → ∀ X : Finset (GridPoint r),
    ∃ N : ℕ, 0 < N ∧
      ∀ A : Finset (GridPoint r), (∀ x ∈ A, InGrid N x) →
        δ * (N : ℝ)^r ≤ A.card →
        ∃ (a : GridPoint r) (d : ℕ), 0 < d ∧ ∀ x ∈ X, scaledTranslate a d x ∈ A







open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
abbrev GowersHypergraphReadback.FullAssignment (X : Fin k → Type) := (i : Fin k) → X i

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
abbrev GowersHypergraphReadback.MissingCoordinate (X : Fin k → Type) (i : Fin k) := (j : {j // j ≠ i}) → X j

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.withoutCoord (i : Fin k) (u : FullAssignment X) : MissingCoordinate X i :=
  fun j => u j

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.mixedCoords (e : Fin k → Bool) (φ ψ : FullAssignment X) : FullAssignment X :=
  fun i => if e i then ψ i else φ i

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.nonzeroPatterns (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.erase (fun _ => false)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.octFaceProduct (f : FullAssignment X → ℝ)
    (φ ψ : FullAssignment X) : ℝ :=
  ∏ e ∈ nonzeroPatterns k, f (mixedCoords e φ ψ)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.nonzeroPattern_hasTrue (e : nonzeroPatterns k) :
    ∃ i, e.val i = true := by
  by_contra! hn
  have he : e.val = fun _ => false := by
    funext i
    cases h : e.val i with
    | false => rfl
    | true => exact False.elim (hn i h)
  exact (Finset.mem_erase.mp e.property).1 he

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.productInUnit {V : Type} (S : Finset V) (f : V → ℝ)
    (hf : ∀ v ∈ S, f v ∈ Set.Icc (-1 : ℝ) 1) :
    (∏ v ∈ S, f v) ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀
  · intro x _
    exact abs_nonneg _
  · intro x hx
    exact abs_le.mpr (hf x hx)


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.lemma64 [∀ i, Nonempty (X i)]
    (f : FullAssignment X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : FullAssignment X) :
    ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
      (∀ i x, G i x ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ φ, octFaceProduct f φ ψ = ∏ i, G i (withoutCoord i φ) := by
  classical
  let omitAt : nonzeroPatterns k → Fin k := fun e => Classical.choose (nonzeroPattern_hasTrue e)
  have hchosen (e : nonzeroPatterns k) : e.val (omitAt e) = true :=
    Classical.choose_spec (nonzeroPattern_hasTrue e)
  let fill : (i : Fin k) → MissingCoordinate X i → FullAssignment X :=
    fun i x j => if h : j = i then Classical.choice (inferInstance : Nonempty (X j)) else x ⟨j,h⟩
  let factor (i : Fin k) (x : MissingCoordinate X i) : ℝ :=
    ∏ e ∈ Finset.univ.filter (fun (e : nonzeroPatterns k) => omitAt e = i),
      f (mixedCoords e.val (fill i x) ψ)
  refine ⟨factor, fun i x => productInUnit _ _ (fun e _ => hf _), ?_⟩
  intro φ
  have hfactor (i : Fin k) (e : nonzeroPatterns k)
      (he : e ∈ Finset.univ.filter (fun (e : nonzeroPatterns k) => omitAt e = i)) :
      mixedCoords e.val (fill i (withoutCoord i φ)) ψ = mixedCoords e.val φ ψ := by
    have hi : omitAt e = i := (Finset.mem_filter.mp he).2
    funext j
    by_cases hj : j = i
    · subst j
      have hji : e.val i = true := hi ▸ hchosen e
      simp [mixedCoords, hji]
    · simp [mixedCoords, fill, withoutCoord, hj]
  unfold octFaceProduct
  rw [← Finset.prod_coe_sort]
  calc
    _ = ∏ i : Fin k, ∏ e ∈ Finset.univ.filter (fun e => omitAt e = i),
        f (mixedCoords e.val φ ψ) := by
      symm
      rw [Finset.prod_fiberwise_eq_prod_filter]
      simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      unfold factor
      apply Finset.prod_congr rfl
      intro e he
      rw [hfactor i e he]



open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.ternary (x : ℝ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.round_affine_coordinates {I : Type} [DecidableEq I]
    (obj : (I → ℝ) → ℝ)
    (haffine : ∀ i x, ∃ a b : ℝ, ∀ y, obj (Function.update x i y) = a * y + b)
    (S : Finset I) :
    ∀ t : I → ℝ, (∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) →
      ∃ u : I → ℝ, obj t ≤ obj u ∧
        (∀ i ∈ S, ternary (u i) ∧ (t i = 0 → u i = 0)) ∧
        (∀ i ∉ S, u i = t i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t _
    exact ⟨t, le_rfl, by simp, fun _ _ => rfl⟩
  | insert i S hi ih =>
    intro t ht
    obtain ⟨a,b,hab⟩ := haffine i t
    have hbase : obj t = a * t i + b := by simpa using hab (t i)
    obtain ⟨v, hv, hvzero, hbound, hval⟩ :
        ∃ v : ℝ, ternary v ∧ (t i = 0 → v = 0) ∧
          v ∈ Set.Icc (-1 : ℝ) 1 ∧ obj t ≤ obj (Function.update t i v) := by
      by_cases hz : t i = 0
      · exact ⟨0, Or.inr (Or.inl rfl), fun _ => rfl, by norm_num, by rw [hbase, hab, hz]⟩
      by_cases ha : 0 ≤ a
      · refine ⟨1, Or.inr (Or.inr rfl), fun h => (hz h).elim, by norm_num, ?_⟩
        rw [hbase, hab]
        linarith [mul_le_mul_of_nonneg_left (ht i).2 ha]
      · refine ⟨-1, Or.inl rfl, fun h => (hz h).elim, by norm_num, ?_⟩
        rw [hbase, hab]
        linarith [mul_le_mul_of_nonpos_left (ht i).1 (le_of_not_ge ha)]
    let u₀ := Function.update t i v
    have hu₀ (j : I) : u₀ j ∈ Set.Icc (-1 : ℝ) 1 := by
      by_cases hj : j = i
      · subst j
        simpa [u₀] using hbound
      · simpa [u₀, Function.update_of_ne hj] using ht j
    obtain ⟨u, hu, huS, hug⟩ := ih u₀ hu₀
    refine ⟨u, hval.trans hu, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hug _ hi]
        simpa [u₀] using And.intro hv hvzero
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        exact ⟨(huS j hj).1, fun hz => (huS j hj).2 (by simpa [u₀, Function.update_of_ne hji] using hz)⟩
    · intro j hj
      have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hjS : j ∉ S := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
      rw [hug j hjS]
      simp [u₀, Function.update_of_ne hji]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.mean_add_functions {V : Type} [Fintype V] (f g : V → ℝ) :
    mean (fun v => f v + g v) = mean f + mean g := by
  unfold mean meanOn
  rw [Finset.sum_add_distrib, add_div]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.mean_mul_scalar {V : Type} [Fintype V] (f : V → ℝ) (y : ℝ) :
    mean (fun v => f v * y) = mean f * y := by
  unfold mean meanOn
  rw [← Finset.sum_mul, div_mul_eq_mul_div]


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
abbrev GowersHypergraphReadback.RoundingSlot (X : Fin k → Type) :=
  Σ ψ : FullAssignment X, Σ i : Fin k, MissingCoordinate X i

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.roundingSlot (φ ψ : FullAssignment X) (i : Fin k) : RoundingSlot X :=
  ⟨ψ, i, withoutCoord i φ⟩

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.roundingObjective [∀ i, Fintype (X i)] (F : FullAssignment X → ℝ)
    (t : RoundingSlot X → ℝ) : ℝ :=
  mean (fun φ => mean (fun ψ => F φ * (∏ i, t (roundingSlot φ ψ i))))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.roundingObjective_affine [∀ i, Fintype (X i)] (F : FullAssignment X → ℝ)
    [DecidableEq (RoundingSlot X)] (slot : RoundingSlot X) (t : RoundingSlot X → ℝ) :
    ∃ a b : ℝ, ∀ y, roundingObjective F (Function.update t slot y) = a * y + b := by
  classical
  let j : Fin k := slot.2.1
  let c : FullAssignment X → FullAssignment X → ℝ := fun φ ψ =>
    if roundingSlot φ ψ j = slot then
      F φ * (∏ i ∈ Finset.univ.erase j, t (roundingSlot φ ψ i))
    else 0
  let b : FullAssignment X → FullAssignment X → ℝ := fun φ ψ =>
    if roundingSlot φ ψ j = slot then 0 else
      F φ * (∏ i, t (roundingSlot φ ψ i))
  refine ⟨mean (fun φ => mean (c φ)), mean (fun φ => mean (b φ)), ?_⟩
  intro y
  have hlocal (φ ψ : FullAssignment X) :
      F φ * (∏ i, Function.update t slot y (roundingSlot φ ψ i)) = c φ ψ * y + b φ ψ := by
    have hdiff {i : Fin k} (hi : i ≠ j) : roundingSlot φ ψ i ≠ slot := by
      intro he
      exact hi (congrArg (fun s : RoundingSlot X => s.2.1) he)
    by_cases hs : roundingSlot φ ψ j = slot
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have hprod : (∏ i ∈ Finset.univ.erase j, Function.update t slot y (roundingSlot φ ψ i)) =
          ∏ i ∈ Finset.univ.erase j, t (roundingSlot φ ψ i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (hdiff (Finset.mem_erase.mp hi).1)]
      rw [hprod, hs, Function.update_self]
      simp [c, b, hs, mul_assoc]
    · have hprod : (∏ i, Function.update t slot y (roundingSlot φ ψ i)) =
          ∏ i, t (roundingSlot φ ψ i) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i
          rw [Function.update_of_ne hs]
        · rw [Function.update_of_ne (hdiff hi)]
      rw [hprod]
      simp [c, b, hs]
  unfold roundingObjective
  simp_rw [hlocal, mean_add_functions, mean_mul_scalar]


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.lemma65 [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (F : FullAssignment X → ℝ) (hf : ∀ x, F x ∈ Set.Icc (-1 : ℝ) 1)
    (hom : FullAssignment X → FullAssignment X → Prop)
    (hs : ∀ φ ψ, octFaceProduct F φ ψ ≠ 0 → hom φ ψ)
    (η β : ℝ)
    (hstrict : η * β < mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ))) :
    ∃ E : FullAssignment X → FullAssignment X → ℝ,
      (∀ ψ φ, ternary (E ψ φ)) ∧ (∀ ψ φ, E ψ φ ≠ 0 → hom φ ψ) ∧
      (∀ ψ, ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
        (∀ i x, ternary (G i x)) ∧
        ∀ φ, E ψ φ = ∏ i, G i (withoutCoord i φ)) ∧
      η * β < mean (fun φ => mean (fun ψ => F φ * E ψ φ)) := by
  classical
  choose G hbound hfact using fun ψ => lemma64 F hf ψ
  let t : RoundingSlot X → ℝ := fun s => G s.1 s.2.1 s.2.2
  obtain ⟨u, hobj, hu, _⟩ := round_affine_coordinates (roundingObjective F)
    (roundingObjective_affine F) Finset.univ t (fun s => hbound s.1 s.2.1 s.2.2)
  let E : FullAssignment X → FullAssignment X → ℝ :=
    fun ψ φ => ∏ i, u (roundingSlot φ ψ i)
  have ternaryMul {a b : ℝ} (ha : ternary a) (hb : ternary b) : ternary (a * b) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;>
      norm_num [ternary]
  have hE (ψ φ) : ternary (E ψ φ) := by
    unfold E
    have hp : ∀ S : Finset (Fin k), ternary (∏ i ∈ S, u (roundingSlot φ ψ i)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [ternary]
      | insert i S hi ih =>
        rw [Finset.prod_insert hi]
        exact ternaryMul (hu _ (Finset.mem_univ _)).1 ih
    exact hp Finset.univ
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · intro ψ φ he
    apply hs φ ψ
    rw [hfact ψ φ]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hz
    have hval : t (roundingSlot φ ψ i) = 0 := hz
    have hu0 := (hu _ (Finset.mem_univ _)).2 hval
    exact he (Finset.prod_eq_zero (Finset.mem_univ i) hu0)
  · intro ψ
    exact ⟨fun i x => u ⟨ψ, i, x⟩, fun i x => (hu _ (Finset.mem_univ _)).1, fun _ => rfl⟩
  · apply lt_of_lt_of_le hstrict
    have hleft : roundingObjective F t =
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) := by
      unfold roundingObjective
      simp_rw [hfact, t, roundingSlot]
    rw [← hleft]
    exact hobj




open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.octSkeletonHom (H : HostFaces X) (φ ψ : FullAssignment X) : Prop :=
  ∀ A : Finset (Fin k), A.card < k → ∀ e : A → Bool,
    (fun j : A => if e j then ψ j else φ j) ∈ H A

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.octFaceProduct_support (H : HostFaces X) (F : FullAssignment X → ℝ)
    (hF : ∀ x, F x ≠ 0 → ∀ A : Finset (Fin k), A.card < k → (fun i : A => x i) ∈ H A)
    (φ ψ : FullAssignment X) (hG : octFaceProduct F φ ψ ≠ 0) :
    octSkeletonHom H φ ψ := by
  classical
  intro A hA e
  have hnotall : A ≠ Finset.univ := fun h => by simpa [h] using hA
  have hmissing : ∃ i : Fin k, i ∉ A := by
    by_contra! h
    exact hnotall (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hmissing
  let e' : Fin k → Bool := fun j => if h : j ∈ A then e ⟨j,h⟩ else true
  have he' : e' ∈ nonzeroPatterns k := by
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ?_, Finset.mem_univ _⟩
    have atMissing := congrFun h i
    simp [e', hi] at atMissing
  have hnz : F (mixedCoords e' φ ψ) ≠ 0 := Finset.prod_ne_zero_iff.mp hG e' he'
  have h := hF _ hnz A hA
  exact (show (fun j : A => if e j then ψ j else φ j) = (fun j : A => mixedCoords e' φ ψ j) by
    funext j
    simp [mixedCoords, e', j.property]) ▸ h


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
theorem GowersHypergraphReadback.lemma65_source [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (F : FullAssignment X → ℝ) (hf : ∀ x, F x ∈ Set.Icc (-1 : ℝ) 1)
    (hF : ∀ x, F x ≠ 0 → ∀ A : Finset (Fin k), A.card < k → (fun i : A => x i) ∈ H A)
    (η : ℝ)
    (hstrict : η * properOctDensity H Finset.univ <
      mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ))) :
    ∃ E : FullAssignment X → FullAssignment X → ℝ,
      (∀ ψ φ, ternary (E ψ φ)) ∧ (∀ ψ φ, E ψ φ ≠ 0 → octSkeletonHom H φ ψ) ∧
      (∀ ψ, ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
        (∀ i x, ternary (G i x)) ∧
        ∀ φ, E ψ φ = ∏ i, G i (withoutCoord i φ)) ∧
      η * properOctDensity H Finset.univ < mean (fun φ => mean (fun ψ => F φ * E ψ φ)) :=
  lemma65 F hf (octSkeletonHom H) (octFaceProduct_support H F hF) η _ hstrict

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.ternaryFactorFamily (E : FullAssignment X → ℝ) : Prop :=
  (∀ φ, ternary (E φ)) ∧
  ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
    (∀ i x, ternary (G i x)) ∧ ∀ φ, E φ = ∏ i, G i (withoutCoord i φ)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
def GowersHypergraphReadback.supportAtTop (H : HostFaces X) (φ : FullAssignment X) : Prop :=
  ∀ A : Finset (Fin k), A.card < k → (fun i : A => φ i) ∈ H A


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.lemma66Printed : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H → ∀ (ε η : ℝ),
    ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
    chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
    ∀ (F : FullAssignment X → ℝ) (E : FullAssignment X → FullAssignment X → ℝ),
      (∀ φ, F φ ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ φ, F φ ≠ 0 → supportAtTop H φ) →
      η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      (∀ ψ, ternaryFactorFamily (E ψ)) →
      (∀ ψ φ, E ψ φ ≠ 0 → octSkeletonHom H φ ψ) →
      η * properOctDensity H Finset.univ < mean (fun φ => mean (fun ψ => F φ * E ψ φ)) →
      mean (fun φ => (mean (fun ψ => E ψ φ))^2) ≤ 2 * doubleOctDensity H


open GowersHypergraphReadback in
open scoped BigOperators in
variable {k : ℕ} {X : Fin k → Type} in
noncomputable def GowersHypergraphReadback.lemma67Printed : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H → ∀ (r : ℕ) (ε η : ℝ),
    0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
    ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
    chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
    ∀ F : FullAssignment X → ℝ,
      (∀ φ, F φ ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ φ, F φ ≠ 0 → supportAtTop H φ) →
      η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      ∃ E : Fin r → FullAssignment X → ℝ,
        (∀ i, ternaryFactorFamily (E i)) ∧
        (∀ i φ, E i φ ≠ 0 → supportAtTop H φ) ∧
        η / 2 * properOctDensity H Finset.univ ≤ mean (fun i => mean (fun φ => F φ * E i φ)) ∧
        mean (fun φ => (mean (fun i => E i φ))^2) ≤
          (8 * doubleOctDensity H / (η * properOctDensity H Finset.univ)) *
            mean (fun i => mean (fun φ => F φ * E i φ))







open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.WitnessParts : Fin 2 → Type := fun _ => Fin 32
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.TwoParts := (Finset.univ : Finset (Fin 2))
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.TopVertex := Face WitnessParts TwoParts
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.topCoord : ↥TwoParts := ⟨1, Finset.mem_univ _⟩

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.lowerComplete : HostFaces WitnessParts :=
  fun A => if A.card < 2 then Set.univ else ∅

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.sparseTop : Set TopVertex := {v | v topCoord = 0}

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_support {A : Finset (Fin 2)} (hA : A.card ≤ 2) :
    lowerFaces lowerComplete A = Set.univ := by
  ext v
  simp only [lowerFaces, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro B hB
  have hsmall : B.card < 2 := (Finset.card_lt_card hB).trans_le hA
  simp [lowerComplete, hsmall]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_density {A : Finset (Fin 2)} (hA : A.card < 2) :
    relativeDensity lowerComplete A = 1 := by
  rw [relativeDensity, lowerComplete_support hA.le]
  simp only [lowerComplete, hA, ite_true, finiteSetCard_univ]
  have hp : 0 < Fintype.card (Face WitnessParts A) := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  exact div_self (by exact_mod_cast hp.ne')

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_host : lowerHost lowerComplete := by
  refine ⟨?_, ?_, ?_⟩
  · intro A v hv B hB
    have hA : A.card < 2 := by
      by_contra h
      simp [lowerComplete, h] at hv
    simp [lowerComplete, (Finset.card_le_card hB).trans_lt hA]
  · intro A h
    by_contra hA
    simp [lowerComplete, hA] at h
  · refine ⟨{0}, by simp, ⟨fun _ => 0, ?_⟩⟩
    simp [lowerComplete]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.doubleProjection_small {A : Finset (Fin 2 × Fin 3)}
    (hA : A ∈ doubleOctSkeleton 2) : (A.image Prod.fst).card < 2 :=
  Finset.card_image_le.trans_lt (Finset.mem_filter.mp hA).2.1

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_delta : doubleOctDensity lowerComplete = 1 := by
  unfold doubleOctDensity
  exact Finset.prod_eq_one (fun A hA => lowerComplete_density (doubleProjection_small hA))

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_properProduct : properOctDensity lowerComplete TwoParts = 1 := by
  unfold properOctDensity
  apply Finset.prod_eq_one
  intro A hA
  have hproper : A ⊂ TwoParts := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2, (Finset.mem_erase.mp hA).1⟩
  have hsmall : A.card < 2 := by simpa using Finset.card_lt_card hproper
  rw [lowerComplete_density hsmall, one_pow]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lowerComplete_qr (ε : ℝ) (hε : 0 ≤ ε) :
    chainIsQuasirandom Prod.fst (doubleOctSkeleton 2) 1 ε lowerComplete := by
  intro A hA _
  have hsmall := doubleProjection_small hA
  have hcenter : centeredFace lowerComplete (A.image Prod.fst) = fun _ => 0 := by
    funext v
    rw [centeredFace, lowerComplete_support hsmall.le, lowerComplete_density hsmall]
    simp [lowerComplete, hsmall]
  unfold faceIsQuasirandom
  rw [hcenter]
  have ho : octahedralMean (A.image Prod.fst) (fun _ : Face WitnessParts (A.image Prod.fst) => 0) = 0 := by
    unfold octahedralMean mean meanOn
    simp
  rw [ho]
  apply mul_nonneg
  · apply nestedTolerance_nonneg _ _ _ _ _ hε
    intro B hB
    rw [lowerComplete_density (doubleProjection_small hB)]
    positivity
  · apply Finset.prod_nonneg
    intro B hB
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hB)
    rw [lowerComplete_density (hc.trans_lt hsmall)]
    positivity

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.topSupport_univ : lowerFaces lowerComplete TwoParts = Set.univ :=
  lowerComplete_support (by simp)

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sparseTop_mean :
    mean (fun x : TopVertex => if x topCoord = 0 then 1 else 0) = 1 / 32 := by
  change mean (fun x : ↥TwoParts → Fin 32 => if x topCoord = 0 then 1 else 0) = _
  rw [mean_eval topCoord (fun b : Fin 32 => if b = 0 then 1 else 0),
    mean_of_indicator (fun b : Fin 32 => b = 0)]
  have hf : (Finset.univ : Finset (Fin 32)).filter (fun b => b = 0) = {0} := by
    ext b
    simp
  rw [hf, Finset.card_singleton, Fintype.card_fin]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sparseTop_delta : linkedTopDensity lowerComplete sparseTop = 1 / 32 := by
  classical
  unfold linkedTopDensity
  rw [topSupport_univ, finiteSetCard_univ]
  have hc : finiteSetCard sparseTop =
      ((Finset.univ : Finset TopVertex).filter (fun x => x topCoord = 0)).card := by
    unfold finiteSetCard
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [hc]
  rw [← mean_of_indicator]
  exact sparseTop_mean

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sparseTop_supportMean :
    (by classical exact mean (indicatorTop (H := lowerComplete) sparseTop)) = (1 / 32 : ℝ) := by
  classical
  let e : TopSupport lowerComplete ≃ TopVertex :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by change v ∈ lowerFaces lowerComplete TwoParts; rw [topSupport_univ]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfun : indicatorTop (H := lowerComplete) sparseTop =
      fun v => if (e v) topCoord = 0 then 1 else 0 := by
    funext v
    unfold indicatorTop
    have hmem : v.val ∈ sparseTop ↔ (e v) topCoord = 0 := Iff.rfl
    by_cases h : (e v) topCoord = 0
    · rw [if_pos (hmem.mpr h), if_pos h]
    · rw [if_neg (h ∘ hmem.mp), if_neg h]
  rw [hfun]
  rw [mean_equiv e (fun x => if x topCoord = 0 then 1 else 0)]
  exact sparseTop_mean

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.twoPart_pattern_prod (g : Bool → ℝ) :
    (∏ e : ↥TwoParts → Bool, g (e topCoord)) = (g false)^2 * (g true)^2 := by
  classical
  let e := Equiv.funSplitAt topCoord Bool
  let : Unique {j : ↥TwoParts // j = topCoord} :=
    ⟨⟨topCoord, rfl⟩, fun j => Subtype.ext j.property⟩
  have hc : Fintype.card {j : ↥TwoParts // j ≠ topCoord} = 1 := by
    rw [Fintype.card_subtype_compl (fun j : ↥TwoParts => j = topCoord)]
    simp
  calc
    _ = ∏ u : Bool × ({j : ↥TwoParts // j ≠ topCoord} → Bool), g u.1 := by
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, hc, Fintype.card_bool,
        pow_one]
      rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
      simp

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.mean_two_product {V : Type} [Fintype V] (f : V → ℝ) :
    mean (fun b : Bool → V => f (b false) * f (b true)) = (mean f)^2 := by
  let e := Equiv.boolArrowEquivProd V
  change mean (fun b : Bool → V => f (e b).1 * f (e b).2) = _
  rw [mean_equiv e (fun p => f p.1 * f p.2), mean_prod]
  have hscale (c : ℝ) : mean (fun b => c * f b) = c * mean f := by
    unfold mean meanOn
    rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [hscale]
  rw [show (fun a => f a * mean f) = (fun a => mean f * f a) by funext a; exact mul_comm _ _,
    hscale, pow_two]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sparseTop_octahedral :
    (1 / 32 : ℝ)^4 < octahedralMean TwoParts (balanceTop lowerComplete sparseTop) := by
  classical
  let g : Fin 32 → ℝ := fun u => (if u = 0 then 1 else 0) - 1 / 32
  have hbal : balanceTop lowerComplete sparseTop = fun v => g (v topCoord) := by
    funext v
    rw [balanceTop, topSupport_univ, sparseTop_delta]
    simp [sparseTop, g]
    split_ifs with h <;> simp [h]
  rw [hbal]
  change (1 / 32 : ℝ)^4 < mean (fun ω : ↥TwoParts → Bool → Fin 32 =>
    ∏ e : ↥TwoParts → Bool, g (ω topCoord (e topCoord)))
  have hprod (ω : ↥TwoParts → Bool → Fin 32) :=
    twoPart_pattern_prod (fun b => g (ω topCoord b))
  simp only [hprod]
  rw [mean_eval topCoord (fun b : Bool → Fin 32 => (g (b false))^2 * (g (b true))^2)]
  rw [mean_two_product (fun u => (g u)^2)]
  have hlarge : (1 / 32 : ℝ)^2 < mean (fun u => (g u)^2) := by
    have hsum : (g 0)^2 ≤ ∑ u : Fin 32, (g u)^2 := by
      exact Finset.single_le_sum (fun u _ => sq_nonneg (g u)) (Finset.mem_univ (0 : Fin 32))
    have hconst : (1 / 32 : ℝ)^2 < (g 0)^2 / (Fintype.card (Fin 32) : ℝ) := by norm_num [g]
    exact hconst.trans_le (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _))
  have hz : 0 ≤ (1 / 32 : ℝ)^2 := sq_nonneg _
  have hh := pow_lt_pow_left₀ hlarge hz (by decide : 2 ≠ 0)
  simpa only [← pow_mul] using hh

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.induced_top_indicator_bound {k : ℕ} {X : Fin k → Type}
    [∀ i, Fintype (X i)] (H : HostFaces X) (r : ℕ)
    (T : Set (Face X Finset.univ)) (bound : ℝ)
    (h : canIncreaseTopEnergy H r (indicatorTop T) bound) :
    bound ≤ (by classical exact mean (indicatorTop (H := H) T)) := by
  classical
  unfold canIncreaseTopEnergy at h
  obtain ⟨n, P, _, henergy⟩ := h
  have hmax := partitionIndicator_le_mean
    (fun v : TopSupport H => fun i => P i (topToLower H i v)) (fun v => v.val ∈ T)
  change partitionEnergy _ (indicatorTop T) ≤ mean (indicatorTop T) at hmax
  exact henergy.trans hmax

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.corollary68_refutation_from_witness {k : ℕ} (hk : 0 < k)
    (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (hH : lowerHost H) (r : ℕ) (ε η : ℝ) (hr : 0 < r)
    (hsize : (doubleOctDensity H)⁻¹ ≤ (r : ℝ))
    (hε : ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹)
    (hQ : chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H)
    (T : Set (Face X Finset.univ)) (hT : T ⊆ TopSupport H)
    (hoct : η * (properOctDensity H Finset.univ * (linkedTopDensity H T)^(2^k)) <
        octahedralMean Finset.univ (balanceTop H T))
    (henergy : (by classical exact mean (indicatorTop (H := H) T)) <
        (linkedTopDensity H T)^2 + η^2/32) :
    ¬ corollary68Printed := by
  classical
  intro h
  exact (not_le_of_gt henergy) (induced_top_indicator_bound H r T _
    (h k hk X H hH r ε η hr hsize hε hQ T hT hoct))


open GowersHypergraphReadback in
open scoped BigOperators in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
theorem GowersHypergraphReadback.corollary68_refuted : ¬ corollary68Printed := by
  classical
  let ε := ((doubleOctSkeleton 2).card : ℝ)⁻¹
  apply corollary68_refutation_from_witness (k := 2) (by decide)
    WitnessParts lowerComplete lowerComplete_host 1 ε 1 (by decide)
    (by rw [lowerComplete_delta, inv_one, Nat.cast_one]) le_rfl
    (lowerComplete_qr ε (inv_nonneg.mpr (Nat.cast_nonneg _))) sparseTop
  case hT =>
    change sparseTop ⊆ lowerFaces lowerComplete TwoParts
    rw [topSupport_univ]
    exact Set.subset_univ _
  case hoct =>
    rw [lowerComplete_properProduct, sparseTop_delta, one_mul, one_mul, show (2 : ℕ)^2 = 4 by decide]
    with_reducible exact sparseTop_octahedral
  case henergy =>
    rw [sparseTop_supportMean, sparseTop_delta]
    norm_num







open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.I := Fin 2
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.topIdx : Finset I := Finset.univ
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.rightCoord : ↥topIdx := ⟨1, Finset.mem_univ _⟩
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.sourceJ : Finset (Finset I) := topIdx.powerset

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.sourceSizes (A : Finset I) : ℕ :=
  if A = topIdx then 2 else 1

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sourceJ_chain : IsLabelledPartiteChain (id : I → I) sourceJ := by
  intro A _
  exact ⟨by simp, fun C _ => Finset.mem_powerset.mpr (Finset.subset_univ C)⟩

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.card_topIdx : topIdx.card = 2 := by simp

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sourceJ_top : ∃ A ∈ sourceJ, A.card = 2 :=
  ⟨topIdx, Finset.mem_powerset.mpr (Finset.Subset.refl _), card_topIdx⟩

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sourceJ_sizes (A : Finset I) (_ : A ∈ sourceJ) : A.card ≤ 2 := by
  simpa using Finset.card_le_card (Finset.subset_univ A)

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.sourcePartition {X : I → Type} [∀ i, Nonempty (X i)]
    (b : I) (encode : X b → Fin 2) : PartitionLabels X 2 sourceSizes :=
  fun A _ v =>
    if h : A = topIdx then
      Fin.cast (by simp [sourceSizes,h]) (encode (v ⟨b, h ▸ Finset.mem_univ b⟩))
    else ⟨0, by simp [sourceSizes,h]⟩

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.sourcePartition_onto {X : I → Type} [∀ i, Nonempty (X i)] (b : I)
    (encode : X b → Fin 2) (hencode : Function.Surjective encode) :
    UsesEveryLabel (sourcePartition b encode) := by
  classical
  intro A hA tag
  by_cases heq : A = topIdx
  · subst A
    obtain ⟨x,hx⟩ := hencode (Fin.cast (by simp [sourceSizes]) tag)
    let v : Face X topIdx :=
      fun j => if h : j.val = b then cast (congrArg X h.symm) x else Classical.choice (inferInstance : Nonempty (X j))
    refine ⟨v, ?_⟩
    have hv : v ⟨b, Finset.mem_univ b⟩ = x := by simp [v]
    simp [sourcePartition, hv, hx]
  · refine ⟨fun j => Classical.choice (inferInstance : Nonempty (X j)), Fin.ext ?_⟩
    have ht : (tag : ℕ) < 1 := by simpa [sourceSizes, heq] using tag.isLt
    have he : tag.val = 0 := Nat.lt_one_iff.mp ht
    simp [sourcePartition, heq, he]

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.probeParts (a : I) (i : I) : Type :=
  Fin (if i = a then 1 else 2)

open GowersHypergraphReadback in
open scoped BigOperators in
instance (a i : I) : Fintype (probeParts a i) := inferInstanceAs (Fintype (Fin _))
open GowersHypergraphReadback in
open scoped BigOperators in
instance (a i : I) : Nonempty (probeParts a i) :=
  ⟨⟨0, by split_ifs <;> decide⟩⟩

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.forcedProbeSize (m : Finset I → ℕ) (ε : ℝ)
    (hq : ∀ (X : I → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (P : PartitionLabels X 2 sourceSizes), UsesEveryLabel P →
      ∃ Q : PartitionLabels X 2 m, partitionQualityConclusion id sourceJ ε X P Q)
    (a b : I) (hba : b ≠ a) :
    m {a} = 1 ∧ m ∅ = 1 := by
  let encode : probeParts a b → Fin 2 := Fin.cast (by simp [probeParts, hba])
  have honto : Function.Surjective encode := fun v =>
    ⟨Fin.cast (by simp [probeParts, hba]) v, by exact Fin.ext rfl⟩
  let P := sourcePartition b encode
  obtain ⟨Q, hQ, _⟩ := hq (probeParts a) P (sourcePartition_onto b encode honto)
  have hc {A : Finset I} (hA : A.card ≤ 2) (hone : Fintype.card (Face (probeParts a) A) = 1) :
      m A = 1 := by
    have hu := Fintype.card_le_of_surjective (Q A hA) (hQ A hA)
    have hpos : 0 < m A := (Q A hA (fun j => Classical.choice (inferInstance : Nonempty (probeParts a j)))).isLt |> (Nat.zero_le _).trans_lt
    simpa [hone] using Nat.le_antisymm (show m A ≤ 1 by simpa [hone] using hu) hpos
  refine ⟨hc (by simp) ?_, hc (by simp) ?_⟩
  · unfold Face
    rw [Fintype.card_pi]
    apply Finset.prod_eq_one
    intro i _
    have hi : i.val = a := Finset.mem_singleton.mp i.property
    change Fintype.card (Fin (if i.val = a then 1 else 2)) = 1
    simp [hi]
  · unfold Face
    rw [Fintype.card_pi]
    exact Finset.prod_eq_one (fun i _ => False.elim (Finset.notMem_empty i.val i.property))

open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.TestParts : I → Type := fun _ => Fin 2
open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.testPartition : PartitionLabels TestParts 2 sourceSizes :=
  sourcePartition 1 id

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.nontop_label_unique (m : Finset I → ℕ)
    (m0 : m {0} = 1) (m1 : m {1} = 1) (me : m ∅ = 1)
    (A : Finset I) (hA : A ≠ topIdx) : m A = 1 := by
  have hall : ∀ A : Finset I, A ≠ topIdx → A = ∅ ∨ A = {0} ∨ A = {1} := by decide
  rcases hall A hA with rfl | rfl | rfl
  · exact me
  · exact m0
  · exact m1

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.noTopFacesChanged (m : Finset I → ℕ)
    (Q : PartitionLabels TestParts 2 m)
    (hsmall : ∀ A ≠ topIdx, m A = 1)
    {x : FullAssignment TestParts} {A : Finset I} (hA : A ≠ topIdx) :
    partitionChain Q x A = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  change A.card ≤ 2 ∧ StrongEquivalent (natLabels Q) v (faceOf TestParts x A)
  refine ⟨sourceJ_sizes A (Finset.mem_powerset.mpr (Finset.subset_univ _)), ?_⟩
  intro C hCA
  have hnC : C ≠ topIdx := fun hc => hA (Finset.Subset.antisymm (Finset.subset_univ _)
    (hc ▸ hCA))
  have hC := sourceJ_sizes C (Finset.mem_powerset.mpr (Finset.subset_univ _))
  have h := hsmall C hnC
  have hlabel (u w : Face TestParts C) : Q C hC u = Q C hC w := by
    apply Fin.ext
    have hu := (Q C hC u).isLt
    have hw := (Q C hC w).isLt
    omega
  simp only [natLabels, dite_eq_left hC]
  exact congrArg Fin.val (hlabel _ _)

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.test_top_membership (m : Finset I → ℕ) (Q : PartitionLabels TestParts 2 m)
    (hsmall : ∀ A ≠ topIdx, m A = 1)
    (hsame : SameCellsAt testPartition Q topIdx card_topIdx.le)
    (x : FullAssignment TestParts) (v : Face TestParts topIdx) :
    v ∈ partitionChain Q x topIdx ↔ v rightCoord = x 1 := by
  change topIdx.card ≤ 2 ∧ StrongEquivalent (natLabels Q) v (faceOf TestParts x topIdx) ↔ _
  rw [and_iff_right card_topIdx.le]
  have htop :
      Q topIdx card_topIdx.le v = Q topIdx card_topIdx.le (faceOf TestParts x topIdx) ↔
      v rightCoord = x 1 := by
    rw [hsame]
    simp [testPartition, sourcePartition, rightCoord, faceOf]
  have hrest (u : Face TestParts topIdx) (hle : topIdx ⊆ topIdx) :
      restrict TestParts hle u = u := by
    funext i
    exact congrArg u (Subtype.ext rfl)
  constructor
  · intro hv
    have hh := hv topIdx (le_refl topIdx)
    simp only [natLabels, dite_eq_left card_topIdx.le, hrest] at hh
    exact htop.mp (Fin.ext hh)
  · intro hv C hC
    by_cases h : C = topIdx
    · subst C
      have := htop.mpr hv
      simpa only [natLabels, dite_eq_left card_topIdx.le, hrest] using congrArg Fin.val this
    · have hcard := sourceJ_sizes C (Finset.mem_powerset.mpr (Finset.subset_univ _))
      have h := hsmall C h
      simp only [natLabels, dite_eq_left hcard]
      have h₁ := (Q C hcard (restrict TestParts hC v)).isLt
      have h₂ := (Q C hcard (restrict TestParts hC (faceOf TestParts x topIdx))).isLt
      omega

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.bad_test_host (m : Finset I → ℕ) (Q : PartitionLabels TestParts 2 m)
    (hsmall : ∀ A ≠ topIdx, m A = 1)
    (hsame : SameCellsAt testPartition Q topIdx card_topIdx.le)
    (x : FullAssignment TestParts) :
    ¬ chainIsQuasirandom id sourceJ 2 (1/4) (partitionChain Q x) := by
  classical
  let H := partitionChain Q x
  have hproper (A : Finset I) (ha : A ≠ topIdx) : H A = Set.univ :=
    noTopFacesChanged m Q hsmall ha
  have hlower (A : Finset I) : lowerFaces H A = Set.univ := by
    ext v
    simp only [lowerFaces, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro B hB
    have hb : B ≠ topIdx := by
      intro hh
      have hc := Finset.card_lt_card hB
      rw [hh, card_topIdx] at hc
      exact (not_lt_of_ge (sourceJ_sizes A (by simp [sourceJ]))) hc
    rw [hproper B hb]
    trivial
  have hdens (A : Finset I) (ha : A ≠ topIdx) : relativeDensity H A = 1 := by
    rw [relativeDensity, hproper A ha, hlower, finiteSetCard_univ]
    exact div_self (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Fin 2)⟩).ne')
  have htop : relativeDensity H topIdx = 1/2 := by
    rw [relativeDensity, hlower, finiteSetCard_univ]
    have hcard : finiteSetCard (H topIdx) =
      ((Finset.univ : Finset (Face TestParts topIdx)).filter (fun v => v rightCoord = x 1)).card := by
        unfold finiteSetCard
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact test_top_membership m Q hsmall hsame x v
    rw [hcard, ← mean_of_indicator]
    have hm := mean_eval rightCoord (fun u : Fin 2 => if u = x 1 then (1 : ℝ) else 0)
    change mean (fun v : ↥topIdx → Fin 2 => if v rightCoord = x 1 then 1 else 0) = _
    rw [hm, mean_of_indicator]
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun u => u = x 1) = {x 1} := by
      ext u
      simp
    rw [hf, Finset.card_singleton, Fintype.card_fin]
    norm_num
  let g : Fin 2 → ℝ := fun u => (if u = x 1 then 1 else 0) - 1/2
  have hcenter : centeredFace H topIdx = fun v => g (v rightCoord) := by
    funext v
    rw [centeredFace, hlower, htop]
    simp only [Set.mem_univ, ite_true, g]
    rw [show (v ∈ H topIdx) = (v rightCoord = x 1) from
      propext (test_top_membership m Q hsmall hsame x v)]
    split_ifs <;> rfl
  have hoct : octahedralMean topIdx (centeredFace H topIdx) = 1/16 := by
    rw [hcenter]
    change mean (fun ω : ↥topIdx → Bool → Fin 2 =>
      ∏ e : ↥topIdx → Bool, g (ω rightCoord (e rightCoord))) = _
    have hprod (ω : ↥topIdx → Bool → Fin 2) :
        (∏ e : ↥topIdx → Bool, g (ω rightCoord (e rightCoord))) =
          (g (ω rightCoord false))^2 * (g (ω rightCoord true))^2 :=
      twoPart_pattern_prod (fun b => g (ω rightCoord b))
    simp only [hprod]
    have hsq (u : Fin 2) : (g u)^2 = 1/4 := by unfold g; split_ifs <;> norm_num
    simp only [hsq, mean_const]
    norm_num
  have hprod : (∏ B ∈ sourceJ, relativeDensity H (B.image (id : I → I)) ^ (2^B.card)) = (1/2 : ℝ)^4 := by
    rw [Finset.prod_eq_single topIdx]
    · simp [htop]
    · intro B _ hb
      simp [hdens B hb]
    · intro h
      exact (h (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
  have hproduct : (∏ B ∈ topIdx.powerset, relativeDensity H B ^ (2^B.card)) = (1/2 : ℝ)^4 := by
    simpa [sourceJ] using hprod
  have hhigh : highDensityProduct sourceJ (fun B => relativeDensity H (B.image (id : I → I))) 2 = 1/2 := by
    unfold highDensityProduct
    have hs : sourceJ.filter (fun A => 2 ≤ A.card) = {topIdx} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (card_topIdx ▸ h.2)
      · rintro rfl
        simp [sourceJ]
    rw [hs]
    simp [htop]
  intro hqr
  have h := hqr topIdx (Finset.mem_powerset.mpr (Finset.Subset.refl _)) card_topIdx.le
  have himage : topIdx.image (id : I → I) = topIdx := by simp
  rw [himage] at h
  simp only [Finset.image_id, card_topIdx, Nat.sub_self, faceIsQuasirandom, nestedTolerance,
    nestedError, Nat.zero_add, Nat.mul_one] at h
  have hhigh' : highDensityProduct sourceJ (fun B => relativeDensity H B) 2 = 1/2 := by
    simpa using hhigh
  simp only [Nat.sub_zero] at h
  rw [hoct, hproduct, hhigh'] at h
  norm_num at h


open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.theorem73_exact_refuted : ¬ theorem73PrintedExact := by
  classical
  intro h
  unfold theorem73PrintedExact at h
  have hbound : (1/4 : ℝ) ≤ (sourceJ.card : ℝ)⁻¹ := by norm_num [sourceJ]
  obtain ⟨m, hq⟩ := h 2 2 2 id sourceJ sourceJ_chain sourceJ_top sourceJ_sizes
    (1/4) (by norm_num) hbound sourceSizes
  have hl := forcedProbeSize m (1/4) hq 0 1 (by decide)
  have hr := forcedProbeSize m (1/4) hq 1 0 (by decide)
  have hsmall := nontop_label_unique m hl.1 hr.1 hl.2
  have htest : UsesEveryLabel testPartition :=
    sourcePartition_onto (X := TestParts) 1 (id : Fin 2 → Fin 2) Function.surjective_id
  obtain ⟨Q, _, _, _, hsame, hquality⟩ := hq TestParts testPartition htest
  have hzero : uniformQualityProbability id sourceJ (1/4) Q = 0 := by
    unfold uniformQualityProbability
    have hbad (x : FullAssignment TestParts) :=
      bad_test_host m Q hsmall (hsame topIdx card_topIdx.le card_topIdx) x
    simp only [hbad, ite_false, mean_const]
  rw [hzero] at hquality
  norm_num at hquality







open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.LV := Fin 4
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.LP := Fin 3
open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.LParts : LP → Type := fun _ => Fin 2

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.lpart (i : LV) : LP := if i.val % 2 = 0 then 0 else 1

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.lfold (i : LV) : LV := if i.val % 2 = 0 then 0 else 1

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.pairFirst : Finset LV := {0,1}
open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.pairSecond : Finset LV := {2,3}
open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.pairIndex : Finset LP := {0,1}
open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.countJ : Finset (Finset LV) := pairFirst.powerset
open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.countK : Finset (Finset LV) := pairFirst.powerset ∪ pairSecond.powerset

open GowersHypergraphReadback in
open scoped BigOperators in
def GowersHypergraphReadback.lhost : HostFaces LParts :=
  fun A => if h : pairIndex ⊆ A then {v | v ⟨1, h (by decide)⟩ = 0} else Set.univ

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lhost_down : DownwardClosed lhost := by
  intro A v hv B hBA
  by_cases hB : pairIndex ⊆ B
  · have hA : pairIndex ⊆ A := hB.trans hBA
    change restrict LParts hBA v ∈ lhost B
    rw [lhost, dite_eq_left hA] at hv
    rw [lhost, dite_eq_left hB]
    exact hv
  · rw [lhost, dite_eq_right hB]
    trivial

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lproper (A : Finset LP) (ha : A ⊆ pairIndex) (hne : A ≠ pairIndex) :
    lhost A = Set.univ := by
  have h : ¬ pairIndex ⊆ A := fun h => hne (Finset.Subset.antisymm ha h)
  simp [lhost, h]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.llower (A : Finset LP) (ha : A ⊆ pairIndex) :
    lowerFaces lhost A = Set.univ := by
  ext v
  simp only [lowerFaces, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro B hB
  have hBsub := hB.le.trans ha
  have hne : B ≠ pairIndex := by
    intro hb
    have hdim := Finset.card_lt_card hB
    have hdim' := Finset.card_le_card ha
    rw [hb] at hdim
    exact (not_lt_of_ge hdim') hdim
  rw [lproper B hBsub hne]
  trivial

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lproper_density (A : Finset LP) (ha : A ⊆ pairIndex) (hne : A ≠ pairIndex) :
    relativeDensity lhost A = 1 := by
  rw [relativeDensity, lproper A ha hne, llower A ha, finiteSetCard_univ]
  exact div_self (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Fin 2)⟩).ne')

open GowersHypergraphReadback in
open scoped BigOperators in
abbrev GowersHypergraphReadback.pairCoord : ↥pairIndex := ⟨1, by decide⟩

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.ltop_density : relativeDensity lhost pairIndex = 1/2 := by
  classical
  rw [relativeDensity, llower pairIndex (le_refl _), finiteSetCard_univ]
  have hcard : finiteSetCard (lhost pairIndex) =
      ((Finset.univ : Finset (Face LParts pairIndex)).filter (fun v => v pairCoord = 0)).card := by
    unfold finiteSetCard
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lhost, dite_eq_left (le_refl pairIndex)]
    exact Iff.rfl
  rw [hcard, ← mean_of_indicator]
  change mean (fun v : ↥pairIndex → Fin 2 => if v pairCoord = 0 then 1 else 0) = _
  rw [mean_eval pairCoord (fun x : Fin 2 => if x = 0 then 1 else 0), mean_of_indicator]
  have hf : (Finset.univ : Finset (Fin 2)).filter (fun v => v = 0) = {0} := by
    ext v
    simp
  rw [hf, Finset.card_singleton, Fintype.card_fin]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.pair_pattern_prod (g : Bool → ℝ) :
    (∏ e : ↥pairIndex → Bool, g (e pairCoord)) = (g false)^2 * (g true)^2 := by
  classical
  let e := Equiv.funSplitAt pairCoord Bool
  let : Unique {j : ↥pairIndex // j = pairCoord} :=
    ⟨⟨pairCoord, rfl⟩, fun j => Subtype.ext j.property⟩
  have hc : Fintype.card {j : ↥pairIndex // j ≠ pairCoord} = 1 := by
    rw [Fintype.card_subtype_compl (fun j : ↥pairIndex => j = pairCoord)]
    have hpair : Fintype.card ↥pairIndex = 2 := by rw [Fintype.card_coe]; decide
    simp [hpair]
  calc
    _ = ∏ u : Bool × ({j : ↥pairIndex // j ≠ pairCoord} → Bool), g u.1 :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, hc, Fintype.card_bool, pow_one]
      rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
      simp

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.ltop_oct : octahedralMean pairIndex (centeredFace lhost pairIndex) = 1/16 := by
  classical
  let g : Fin 2 → ℝ := fun u => (if u = 0 then 1 else 0) - 1/2
  have hc : centeredFace lhost pairIndex = fun v => g (v pairCoord) := by
    funext v
    rw [centeredFace, llower pairIndex (le_refl _), ltop_density, lhost, dite_eq_left (le_refl pairIndex)]
    simp only [g, Set.mem_univ, ite_true]
    rw [show (v ∈ {y : Face LParts pairIndex | y ⟨1, by decide⟩ = 0}) = (v pairCoord = 0) from rfl]
    split_ifs <;> simp_all
  rw [hc]
  change mean (fun ω : ↥pairIndex → Bool → Fin 2 =>
    ∏ e : ↥pairIndex → Bool, g (ω pairCoord (e pairCoord))) = _
  have hf (ω : ↥pairIndex → Bool → Fin 2) :=
    pair_pattern_prod (fun b => g (ω pairCoord b))
  have hsq (u : Fin 2) : (g u)^2 = 1/4 := by unfold g; split_ifs <;> norm_num
  simp only [hf, hsq, mean_const]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.ltop_product :
    (∏ B ∈ pairIndex.powerset, relativeDensity lhost B ^ (2^B.card)) = (1/2 : ℝ)^4 := by
  rw [Finset.prod_eq_single pairIndex]
  · rw [ltop_density]
    norm_num [pairIndex]
  · intro B hb hn
    rw [lproper_density B (Finset.mem_powerset.mp hb) hn, one_pow]
  · intro hn
    exact (hn (Finset.mem_powerset.mpr (le_refl _))).elim

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lJhigh3 :
    highDensityProduct countJ (fun A => relativeDensity lhost (A.image lpart)) 3 = 1 := by
  unfold highDensityProduct
  rw [show countJ.filter (fun A => 3 ≤ A.card) = ∅ by decide]
  simp

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lJhigh2 :
    highDensityProduct countJ (fun A => relativeDensity lhost (A.image lpart)) 2 = 1/2 := by
  unfold highDensityProduct
  rw [show countJ.filter (fun A => 2 ≤ A.card) = {pairFirst} by decide, Finset.prod_singleton,
    show pairFirst.image lpart = pairIndex by decide, ltop_density]

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lKhigh2 :
    highDensityProduct countK (fun A => relativeDensity lhost (A.image lpart)) 2 = 1/4 := by
  unfold highDensityProduct
  rw [show countK.filter (fun A => 2 ≤ A.card) = {pairFirst,pairSecond} by decide,
    Finset.prod_insert (by decide : pairFirst ∉ ({pairSecond} : Finset (Finset LV))),
    Finset.prod_singleton, show pairFirst.image lpart = pairIndex by decide,
    show pairSecond.image lpart = pairIndex by decide, ltop_density]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lbase :
    nestedError countJ (fun A => relativeDensity lhost (A.image lpart)) 3 2 1 = 4 := by
  rw [nestedError, nestedError, show 3-0=3 by decide, lJhigh3, show countJ.card = 4 by decide]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.ltop_toleranceJ :
    nestedTolerance countJ (fun A => relativeDensity lhost (A.image lpart)) 3 2 1 = (1/2 : ℝ) * 2^64 := by
  unfold nestedTolerance
  rw [lbase, show 3-1=2 by decide, lJhigh2]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.ltop_toleranceK :
    nestedTolerance countK (fun A => relativeDensity lhost (A.image lpart)) 2 4 0 = 1/2 := by
  unfold nestedTolerance
  rw [nestedError, show 2-0=2 by decide, lKhigh2]
  norm_num

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lJ_qr : chainIsQuasirandom lpart countJ 3 2 lhost := by
  classical
  intro A hA hsize
  have hAs : A ⊆ pairFirst := Finset.mem_powerset.mp hA
  have hsub : A.image lpart ⊆ pairIndex := by
    rw [← (show pairFirst.image lpart = pairIndex by decide)]
    exact Finset.image_subset_image hAs
  by_cases hA₂ : A = pairFirst
  · subst A
    rw [show pairFirst.card = 2 by decide, show 3-2=1 by decide, ltop_toleranceJ]
    rw [show pairFirst.image lpart = pairIndex by decide, faceIsQuasirandom, ltop_oct, ltop_product]
    norm_num
  · have ha : A.card < 2 := by
      have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAs,hA₂⟩)
      simpa [pairFirst] using hc
    have hne : A.image lpart ≠ pairIndex := by
      intro h
      have hc := Finset.card_image_le (s := A) (f := lpart)
      rw [h, show pairIndex.card = 2 by decide] at hc
      omega
    have hf : centeredFace lhost (A.image lpart) = fun _ => 0 := by
      funext v
      rw [centeredFace, llower _ hsub, lproper _ hsub hne, lproper_density _ hsub hne]
      simp
    unfold faceIsQuasirandom
    rw [hf]
    have ho : octahedralMean (A.image lpart) (fun _ : Face LParts (A.image lpart) => 0) = 0 := by
      unfold octahedralMean mean meanOn
      simp
    rw [ho]
    apply mul_nonneg
    · apply nestedTolerance_nonneg _ _ _ _ _ (by norm_num)
      intro B hB
      unfold relativeDensity
      positivity
    · apply Finset.prod_nonneg
      intro B _
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lK_not_qr : ¬ chainIsQuasirandom lpart countK 2 4 lhost := by
  intro hqr
  have h := hqr pairFirst (by decide) (by decide)
  rw [show pairFirst.card = 2 by decide, Nat.sub_self, ltop_toleranceK,
    show pairFirst.image lpart = pairIndex by decide, faceIsQuasirandom, ltop_oct, ltop_product] at h
  norm_num at h


open GowersHypergraphReadback in
open scoped BigOperators in
theorem GowersHypergraphReadback.lemma51_large_tolerance_refuted : ¬ lemma51Printed := by
  intro h
  unfold lemma51Printed at h
  have hJ : IsLabelledPartiteChain lpart countJ := by
    intro A hA
    refine ⟨?_, fun B hB => Finset.mem_powerset.mpr (hB.trans (Finset.mem_powerset.mp hA))⟩
    exact (show ∀ A ∈ countJ, (A.image lpart).card = A.card by decide) A hA
  have hK : IsLabelledPartiteChain lpart countK := by
    intro A hA
    refine ⟨(show ∀ A ∈ countK, (A.image lpart).card = A.card by decide) A hA, ?_⟩
    intro B hB
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hA with hA | hA
    · exact Or.inl (Finset.mem_powerset.mpr (hB.trans (Finset.mem_powerset.mp hA)))
    · exact Or.inr (Finset.mem_powerset.mpr (hB.trans (Finset.mem_powerset.mp hA)))
  have hfoldPart : ∀ v, lpart (lfold v) = lpart v := by decide
  have hfold : IsLabelledHom lpart countK countJ lfold :=
    ⟨hfoldPart, by decide⟩
  have hfiber : ∀ A ∈ countJ, (countK.filter (fun B => B.image lfold = A)).card ≤ 2^3 := by decide
  have hq := h 3 4 3 lpart countJ countK LParts lhost 2 hJ hK lhost_down lJ_qr ⟨lfold,hfold,hfiber⟩
  rw [lbase, show 3-1=2 by decide] at hq
  exact lK_not_qr hq






open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_monotone_finite {A : Type} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  unfold mean meanOn
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_nonnegative {A : Type} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f := by
  unfold mean meanOn
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (by positivity)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_mul_constant_right {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) :
    mean (fun a => f a * c) = mean f * c := by
  unfold mean meanOn
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_mul_constant_left {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  simpa only [mul_comm] using mean_mul_constant_right f c

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_pair_square {A : Type} [Fintype A] (f : A → ℝ) :
    (mean f)^2 = mean (fun p : A × A => f p.1 * f p.2) := by
  rw [mean_prod]
  simp_rw [mean_mul_constant_left, mean_mul_constant_right, pow_two]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_exchange {A B : Type} [Fintype A] [Fintype B] (h : A → B → ℝ) :
    mean (fun a => mean (h a)) = mean (fun b => mean (fun a => h a b)) := by
  calc
    _ = mean (fun p : A × B => h p.1 p.2) := (mean_prod _).symm
    _ = mean (fun p : B × A => h p.2 p.1) := (mean_equiv (Equiv.prodComm B A) _).symm
    _ = _ := mean_prod _

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_mul_cs {A : Type} [Fintype A] (f g : A → ℝ) :
    (mean (fun a => f a * g a))^2 ≤
      mean (fun a => f a^2) * mean (fun a => g a^2) := by
  unfold mean meanOn
  rw [div_pow, div_mul_div_comm]
  rw [pow_two (↑(Finset.univ : Finset A).card : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    (by positivity)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.support_mean_cs {A : Type} [Fintype A] (I f : A → ℝ)
    (hI : ∀ a, I a = 0 ∨ I a = 1) (hf : ∀ a, f a = I a * f a) :
    (mean f)^2 ≤ mean I * mean (fun a => f a^2) := by
  have hEq : (fun a => I a * f a) = f := funext fun a => (hf a).symm
  have hs : (fun a => I a^2) = I := funext fun a => by
    rcases hI a with ha | ha <;> simp [ha]
  simpa only [hEq, hs] using mean_mul_cs I f

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.fourth_mean_le {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (mean f)^4 ≤ mean (fun a => f a^4) := by
  have hg : ∀ g : A → ℝ, (mean g)^2 ≤ mean (fun a => g a^2) := by
    intro g
    simpa [mean_const] using mean_mul_cs g (fun _ => (1 : ℝ))
  have h₁ := pow_le_pow_left₀ (sq_nonneg (mean f)) (hg f) 2
  have h₂ := hg (fun a => f a^2)
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using h₁.trans h₂

open GowersHypergraphReadback in
open Finset in
structure GowersHypergraphReadback.QuadripartiteGraph (X Y Z T : Type) where
  xy : X → Y → Bool
  xz : X → Z → Bool
  xt : X → T → Bool
  yz : Y → Z → Bool
  yt : Y → T → Bool
  zt : Z → T → Bool

open GowersHypergraphReadback in
open Finset in
def GowersHypergraphReadback.edgeVal (edge : Bool) : ℝ := if edge then 1 else 0

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.edgeVal_binary (edge : Bool) :
    edgeVal edge = 0 ∨ edgeVal edge = 1 := by cases edge <;> simp [edgeVal]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.binary_mul {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a*b = 0 ∨ a*b = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.binary_sq {a : ℝ} (ha : a = 0 ∨ a = 1) : a^2 = a := by
  rcases ha with ha | ha <;> simp [ha]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.binary_nonnegative {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with ha | ha <;> simp [ha]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.supported_edges {f a b c : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : f = f * (a*b*c)) : f = 0 ∨ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rcases ha with h₁ | h₁ <;> rcases hb with h₂ | h₂ <;> rcases hc with h₃ | h₃
  all_goals simp_all

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.square_mean_exchange {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun b : B => (mean (fun a : A => f a b))^2) =
      mean (fun p : A × A => mean (fun b : B => f p.1 b * f p.2 b)) := by
  simp_rw [mean_pair_square]
  exact mean_exchange _

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.sq_mul_le_of_abs_le_one {a b : ℝ} (h : |b| ≤ 1) : (a*b)^2 ≤ a^2 := by
  have h₂ : b^2 ≤ 1 := by
    rw [← sq_abs b]
    simpa using pow_le_pow_left₀ (abs_nonneg b) h 2
  rw [mul_pow]
  simpa using mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)



open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.triangleYZT (g : QuadripartiteGraph X Y Z T) (a : Y × Z × T) : ℝ :=
  edgeVal (g.yz a.1 a.2.1) * edgeVal (g.yt a.1 a.2.2) * edgeVal (g.zt a.2.1 a.2.2)

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.supportZT (g : QuadripartiteGraph X Y Z T) (x : X × X) (a : Z × T) : ℝ :=
  (edgeVal (g.xz x.1 a.1) * edgeVal (g.xz x.2 a.1)) *
  (edgeVal (g.xt x.1 a.2) * edgeVal (g.xt x.2 a.2)) * edgeVal (g.zt a.1 a.2)

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.supportXY (g : QuadripartiteGraph X Y Z T) (x : X × X) (y : Y × Y) : ℝ :=
  (edgeVal (g.xy x.1 y.1) * edgeVal (g.xy x.2 y.1)) *
  (edgeVal (g.xy x.1 y.2) * edgeVal (g.xy x.2 y.2))

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.supportT (g : QuadripartiteGraph X Y Z T) (x : X × X) (y : Y × Y) (t : T) : ℝ :=
  (edgeVal (g.xt x.1 t) * edgeVal (g.xt x.2 t)) *
  (edgeVal (g.yt y.1 t) * edgeVal (g.yt y.2 t))

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.fourValues {A : Type} (f : X → Y → A → ℝ) (x : X × X) (y : Y × Y) (a : A) : ℝ :=
  (f x.1 y.1 a * f x.2 y.1 a) * (f x.1 y.2 a * f x.2 y.2 a)

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
noncomputable def GowersHypergraphReadback.firstWorkedBound
    (g : QuadripartiteGraph X Y Z T) (f : X → Y → Z → ℝ) : ℝ :=
  (mean (triangleYZT g))^4 *
    mean (fun x : X × X =>
      (mean (supportZT g x))^2 * mean (supportXY g x) *
        mean (fun y : Y × Y =>
          mean (supportT g x y) *
            mean (fun t : T => mean (fun z : Z × Z =>
              fourValues f x y z.1 * fourValues f x y z.2 *
                supportT g x y t * (edgeVal (g.zt z.1 t) * edgeVal (g.zt z.2 t))))))

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
def GowersHypergraphReadback.printedFirstWorkedInequality : Prop :=
  ∀ (X Y Z T : Type) [Fintype X] [Fintype Y] [Fintype Z] [Fintype T],
    Nonempty X → Nonempty Y → Nonempty Z → Nonempty T →
    ∀ (g : QuadripartiteGraph X Y Z T)
      (f : X → Y → Z → ℝ) (u : X → Y → T → ℝ) (v : Y → Z → T → ℝ),
      (∀ x y z, |f x y z| ≤ 1 ∧
        f x y z = f x y z * (edgeVal (g.xy x y) * edgeVal (g.xz x z) * edgeVal (g.yz y z))) →
      (∀ x y t, |u x y t| ≤ 1 ∧
        u x y t = u x y t * (edgeVal (g.xy x y) * edgeVal (g.xt x t) * edgeVal (g.yt y t))) →
      (∀ y z t, |v y z t| ≤ 1 ∧ v y z t = v y z t * triangleYZT g (y,z,t)) →
      (mean (fun a : Y × Z × T =>
        mean (fun x : X => f x a.1 a.2.1 * u x a.1 a.2.2 * v a.1 a.2.1 a.2.2)))^8 ≤
        firstWorkedBound g f

open GowersHypergraphReadback in
open Finset in
variable {X Y Z T : Type} in
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem GowersHypergraphReadback.provePrintedFirstWorkedInequality : printedFirstWorkedInequality := by
  intro X Y Z T instX instY instZ instT neX neY neZ neT g f u v hf hu hv
  let _ := neX
  let _ := neY
  let _ := neZ
  let _ := neT
  have hfE (x : X) (y : Y) (z : Z) := supported_edges
    (edgeVal_binary (g.xy x y)) (edgeVal_binary (g.xz x z))
    (edgeVal_binary (g.yz y z)) (hf x y z).2
  have huE (x : X) (y : Y) (t : T) := supported_edges
    (edgeVal_binary (g.xy x y)) (edgeVal_binary (g.xt x t))
    (edgeVal_binary (g.yt y t)) (hu x y t).2
  have triBinary a : triangleYZT g a = 0 ∨ triangleYZT g a = 1 :=
    binary_mul (binary_mul (edgeVal_binary _) (edgeVal_binary _)) (edgeVal_binary _)
  have ztBinary x a : supportZT g x a = 0 ∨ supportZT g x a = 1 :=
    binary_mul (binary_mul (binary_mul (edgeVal_binary _) (edgeVal_binary _))
      (binary_mul (edgeVal_binary _) (edgeVal_binary _))) (edgeVal_binary _)
  have xyBinary x y : supportXY g x y = 0 ∨ supportXY g x y = 1 :=
    binary_mul (binary_mul (edgeVal_binary _) (edgeVal_binary _))
      (binary_mul (edgeVal_binary _) (edgeVal_binary _))
  have tBinary x y t : supportT g x y t = 0 ∨ supportT g x y t = 1 :=
    binary_mul (binary_mul (edgeVal_binary _) (edgeVal_binary _))
      (binary_mul (edgeVal_binary _) (edgeVal_binary _))
  let F (x : X) (a : Y × Z × T) :=
    f x a.1 a.2.1 * u x a.1 a.2.2 * edgeVal (g.zt a.2.1 a.2.2)
  let H (a : Y × Z × T) := mean (fun x : X => f x a.1 a.2.1 * u x a.1 a.2.2 * v a.1 a.2.1 a.2.2)
  have hH a : H a = mean (fun x => F x a) * v a.1 a.2.1 a.2.2 := by
    rw [← mean_mul_constant_right]
    apply congrArg mean
    funext x
    have hEdge : v a.1 a.2.1 a.2.2 * edgeVal (g.zt a.2.1 a.2.2) = v a.1 a.2.1 a.2.2 := by
      rcases edgeVal_binary (g.zt a.2.1 a.2.2) with he | he
      · have hz := (hv a.1 a.2.1 a.2.2).2
        simp [triangleYZT, he] at hz
        simp [he,hz]
      · simp [he]
    unfold F
    linear_combination (-f x a.1 a.2.1 * u x a.1 a.2.2) * hEdge
  have hHsupport a : H a = triangleYZT g a * H a := by
    rw [hH]
    linear_combination (mean (fun x => F x a)) * (hv a.1 a.2.1 a.2.2).2
  have hFirstSquare :
      (mean H)^2 ≤ mean (triangleYZT g) * mean (fun a => (mean (fun x => F x a))^2) := by
    apply (support_mean_cs (triangleYZT g) H triBinary hHsupport).trans
    apply mul_le_mul_of_nonneg_left _ (mean_nonnegative fun a => binary_nonnegative (triBinary a))
    exact mean_monotone_finite fun a => by
      rw [hH]
      exact sq_mul_le_of_abs_le_one (hv a.1 a.2.1 a.2.2).1
  have hFirst : (mean H)^8 ≤ (mean (triangleYZT g))^4 *
      mean (fun a => (mean (fun x => F x a))^2)^4 := by
    have hh := pow_le_pow_left₀ (sq_nonneg (mean H)) hFirstSquare 4
    simpa only [mul_pow, ← pow_mul, show 2 * 4 = (8 : ℕ) by decide] using hh
  let B (x : X × X) (y : Y) (a : Z × T) :=
    (f x.1 y a.1 * f x.2 y a.1) * (u x.1 y a.2 * u x.2 y a.2) * edgeVal (g.zt a.1 a.2)
  have hFirstExpand :
      mean (fun a => (mean (fun x => F x a))^2) =
        mean (fun x : X × X => mean (fun a : Z × T => mean (fun y : Y => B x y a))) := by
    rw [square_mean_exchange]
    apply congrArg mean
    funext x
    rw [mean_prod]
    rw [mean_exchange]
    apply congrArg mean
    funext a
    apply congrArg mean
    funext y
    have hEdge := binary_sq (edgeVal_binary (g.zt a.1 a.2))
    dsimp [F, B]
    linear_combination
      (f x.1 y a.1 * f x.2 y a.1 * (u x.1 y a.2 * u x.2 y a.2)) * hEdge
  have hFirstFinal :
      (mean H)^8 ≤ (mean (triangleYZT g))^4 *
        mean (fun x : X × X => (mean (fun a : Z × T => mean (fun y : Y => B x y a)))^4) := by
    apply hFirst.trans
    rw [hFirstExpand]
    exact mul_le_mul_of_nonneg_left (fourth_mean_le _) (by positivity)
  apply hFirstFinal.trans
  unfold firstWorkedBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mean_monotone_finite
  intro x
  let Bmean (a : Z × T) := mean (fun y : Y => B x y a)
  have hBsupport a : Bmean a = supportZT g x a * Bmean a := by
    rw [← mean_mul_constant_left]
    apply congrArg mean
    funext y
    rcases hfE x.1 y a.1 with hz | ⟨_, h₁, _⟩
    · simp [B,hz]
    rcases hfE x.2 y a.1 with hz | ⟨_, h₂, _⟩
    · simp [B,hz]
    rcases huE x.1 y a.2 with hz | ⟨_, h₃, _⟩
    · simp [B,hz]
    rcases huE x.2 y a.2 with hz | ⟨_, h₄, _⟩
    · simp [B,hz]
    rcases edgeVal_binary (g.zt a.1 a.2) with hz | hz
    all_goals simp [B, supportZT, h₁, h₂, h₃, h₄, hz]
  have hSecond : (mean Bmean)^4 ≤
      mean (supportZT g x)^2 * mean (fun a => (Bmean a)^2)^2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg (mean Bmean))
      (support_mean_cs (supportZT g x) Bmean (ztBinary x) hBsupport) 2
    simpa only [mul_pow, ← pow_mul, show 2*2 = (4 : ℕ) by decide] using hh
  let C (y : Y × Y) (a : Z × T) :=
    fourValues f x y a.1 * fourValues u x y a.2 * edgeVal (g.zt a.1 a.2)
  have hExpandB : mean (fun a => (Bmean a)^2) = mean (fun y : Y × Y => mean (C y)) := by
    unfold Bmean
    rw [square_mean_exchange]
    apply congrArg mean
    funext y
    apply congrArg mean
    funext a
    have hEdge := binary_sq (edgeVal_binary (g.zt a.1 a.2))
    dsimp [B, C, fourValues]
    linear_combination
      ((f x.1 y.1 a.1 * f x.2 y.1 a.1) * (f x.1 y.2 a.1 * f x.2 y.2 a.1) *
        ((u x.1 y.1 a.2 * u x.2 y.1 a.2) * (u x.1 y.2 a.2 * u x.2 y.2 a.2))) * hEdge
  have hCsupport y : mean (C y) = supportXY g x y * mean (C y) := by
    rw [← mean_mul_constant_left]
    apply congrArg mean
    funext a
    rcases hfE x.1 y.1 a.1 with hz | ⟨h₁, _, _⟩
    · simp [C, fourValues, hz]
    rcases hfE x.2 y.1 a.1 with hz | ⟨h₂, _, _⟩
    · simp [C, fourValues, hz]
    rcases hfE x.1 y.2 a.1 with hz | ⟨h₃, _, _⟩
    · simp [C, fourValues, hz]
    rcases hfE x.2 y.2 a.1 with hz | ⟨h₄, _, _⟩
    · simp [C, fourValues, hz]
    simp [supportXY, h₁, h₂, h₃, h₄]
  have hThird : mean (fun a => (Bmean a)^2)^2 ≤
      mean (supportXY g x) * mean (fun y : Y × Y => (mean (C y))^2) := by
    rw [hExpandB]
    exact support_mean_cs (supportXY g x) (fun y => mean (C y)) (xyBinary x) hCsupport
  change (mean Bmean)^4 ≤ _
  apply hSecond.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply hThird.trans
  apply mul_le_mul_of_nonneg_left _ (mean_nonnegative fun y => binary_nonnegative (xyBinary x y))
  apply mean_monotone_finite
  intro y
  let D (t : T) := mean (fun z : Z => fourValues f x y z * edgeVal (g.zt z t))
  let W (t : T) := fourValues u x y t
  have hWabs t : |W t| ≤ 1 := by
    unfold W fourValues
    simp only [abs_mul]
    apply (mul_le_mul (mul_le_mul (hu x.1 y.1 t).1 (hu x.2 y.1 t).1 (abs_nonneg _) zero_le_one)
      (mul_le_mul (hu x.1 y.2 t).1 (hu x.2 y.2 t).1 (abs_nonneg _) zero_le_one)
      (by positivity) (by positivity)).trans
    norm_num
  have hWT t : W t = supportT g x y t * W t := by
    rcases huE x.1 y.1 t with hz | ⟨_, h₁, h₅⟩
    · simp [W, fourValues, hz]
    rcases huE x.2 y.1 t with hz | ⟨_, h₂, _⟩
    · simp [W, fourValues, hz]
    rcases huE x.1 y.2 t with hz | ⟨_, _, h₆⟩
    · simp [W, fourValues, hz]
    simp [supportT, h₁, h₂, h₅, h₆]
  have hCend : mean (C y) = mean (fun t : T => D t * W t) := by
    rw [mean_prod, mean_exchange]
    apply congrArg mean
    funext t
    unfold D
    rw [← mean_mul_constant_right]
    apply congrArg mean
    funext z
    simp only [C, W]
    ring
  rw [hCend]
  apply (support_mean_cs (supportT g x y) (fun t => D t * W t) (tBinary x y)
    (fun t => by linear_combination D t * hWT t)).trans
  apply mul_le_mul_of_nonneg_left _ (mean_nonnegative fun t => binary_nonnegative (tBinary x y t))
  apply mean_monotone_finite
  intro t
  have hDecode : (D t)^2 = mean (fun z : Z × Z =>
      fourValues f x y z.1 * fourValues f x y z.2 *
        (edgeVal (g.zt z.1 t) * edgeVal (g.zt z.2 t))) := by
    unfold D
    rw [mean_pair_square]
    apply congrArg mean
    funext z
    ring
  rcases tBinary x y t with hz | hz
  · have hW0 := hWT t
    rw [hz, zero_mul] at hW0
    simp [hW0, hz, mean, meanOn]
  · simp only [hz, mul_one]
    convert sq_mul_le_of_abs_le_one (a := D t) (hWabs t) using 1
    rw [hDecode]








open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_mul_right [Fintype U] (f : U → ℝ) (a : ℝ) :
    mean (fun u => f u * a) = mean f * a := by
  unfold mean meanOn
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_mul_left [Fintype U] (f : U → ℝ) (a : ℝ) :
    mean (fun u => a * f u) = a * mean f := by
  unfold mean meanOn
  rw [← Finset.mul_sum, mul_div_assoc]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_product [Fintype U] [Fintype V] (f : U → ℝ) (g : V → ℝ) :
    mean (fun u => mean (fun v => f u * g v)) = mean f * mean g := by
  simp only [average_mul_left, average_mul_right]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_comm [Fintype U] [Fintype V] (f : U → V → ℝ) :
    mean (fun u => mean (fun v => f u v)) = mean (fun v => mean (fun u => f u v)) := by
  unfold mean meanOn
  simp only [Finset.card_univ, ← Finset.sum_div]
  rw [div_div, div_div, Finset.sum_comm (f := f), mul_comm]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_cs [Fintype U] (f g : U → ℝ) :
    (mean (fun u => f u * g u))^2 ≤ mean (fun u => (f u)^2) * mean (fun u => (g u)^2) := by
  unfold mean meanOn
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_mono [Fintype U] {f g : U → ℝ} (h : ∀ u, f u ≤ g u) : mean f ≤ mean g := by
  unfold mean meanOn
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => h u)) (Nat.cast_nonneg _)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_nonneg [Fintype U] {f : U → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ mean f := by
  unfold mean meanOn
  exact div_nonneg (Finset.sum_nonneg (fun u _ => h u)) (Nat.cast_nonneg _)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.average_abs_le [Fintype U] (f : U → ℝ) : |mean f| ≤ mean (fun u => |f u|) := by
  unfold mean meanOn
  rw [abs_div, abs_of_nonneg (show 0 ≤ ((Finset.univ : Finset U).card : ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
noncomputable def GowersHypergraphReadback.octXT [Fintype X] [Fintype T] (g : X → T → ℝ) : ℝ :=
  mean (fun x => mean (fun x' => mean (fun t => mean (fun t' =>
    (g x t * g x' t) * (g x t' * g x' t')))))

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.octXT_as_square [Fintype X] [Fintype T] (g : X → T → ℝ) :
    octXT g = mean (fun x => mean (fun x' => (mean (fun t => g x t * g x' t))^2)) := by
  unfold octXT
  simp only [average_product (fun t => g _ t * g _ t), pow_two]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.rectangle_quartic [Fintype X] [Fintype T] (f : X → ℝ) (h : T → ℝ)
    (g : X → T → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : mean (fun x => (f x)^2) ≤ a) (hh : mean (fun t => (h t)^2) ≤ b) :
    (mean (fun t => h t * mean (fun x => f x * g x t)))^4
      ≤ a^2 * b^2 * octXT g := by
  let F := fun t => mean (fun x => f x * g x t)
  let second := mean (fun t => (F t)^2)
  let M := mean (fun t => h t * F t)
  have hs : 0 ≤ second := average_nonneg (fun t => sq_nonneg (F t))
  have hc₁ : M^2 ≤ b * second := by
    exact (average_cs h F).trans (mul_le_mul_of_nonneg_right hh hs)
  have hchange : second = mean (fun x => mean (fun x' =>
      (f x * f x') * mean (fun t => g x t * g x' t))) := by
    unfold second F
    simp only [pow_two, ← average_product]
    rw [average_comm (fun t x => mean (fun x' => (f x * g x t) * (f x' * g x' t)))]
    apply congrArg mean
    funext x
    rw [average_comm (fun t x' => (f x * g x t) * (f x' * g x' t))]
    apply congrArg mean
    funext x'
    have hterm : (fun t => (f x * g x t) * (f x' * g x' t)) =
        (fun t => (f x * f x') * (g x t * g x' t)) := by
      funext t
      ring
    rw [hterm, average_mul_left]
  have hcsPair := average_cs
    (fun p : X × X => f p.1 * f p.2) (fun p => mean (fun t => g p.1 t * g p.2 t))
  simp only [mean_prod] at hcsPair
  have hfactors : mean (fun x => mean (fun x' => (f x * f x')^2)) =
      (mean (fun x => (f x)^2))^2 := by
    calc
      _ = mean (fun x => mean (fun x' => (f x)^2 * (f x')^2)) := by simp only [mul_pow]
      _ = _ := by rw [average_product, pow_two]
  have ho : 0 ≤ octXT g := by
    rw [octXT_as_square]
    exact average_nonneg (fun x => average_nonneg (fun _ => sq_nonneg _))
  rw [← hchange, hfactors, ← octXT_as_square] at hcsPair
  have hc₂ : second^2 ≤ a^2 * octXT g :=
    hcsPair.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (average_nonneg (fun _ => sq_nonneg _)) hf _) ho)
  change M^4 ≤ (a^2 * b^2) * octXT g
  calc
    M^4 = (M^2)^2 := by ring
    _ ≤ (b * second)^2 := pow_le_pow_left₀ (sq_nonneg _) hc₁ _
    _ = b^2 * second^2 := by ring
    _ ≤ b^2 * (a^2 * octXT g) := mul_le_mul_of_nonneg_left hc₂ (sq_nonneg _)
    _ = _ := by ring

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
noncomputable def GowersHypergraphReadback.supportMask [DecidableEq U] (P : Finset U) (u : U) : ℝ :=
  if u ∈ P then 1 else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
noncomputable def GowersHypergraphReadback.edgeMask (b : Bool) : ℝ := if b then 1 else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
structure GowersHypergraphReadback.FourPartiteGraph (X Y Z T : Type) where
  xy : X → Y → Bool
  xz : X → Z → Bool
  xt : X → T → Bool
  yz : Y → Z → Bool
  yt : Y → T → Bool
  zt : Z → T → Bool

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
noncomputable def GowersHypergraphReadback.centeredXT [DecidableEq X] [DecidableEq T]
    (P : Finset X) (S : Finset T) (G : FourPartiteGraph X Y Z T) (x : X) (t : T) : ℝ :=
  if x ∈ P ∧ t ∈ S then
    edgeMask (G.xt x t) - meanOn (P ×ˢ S) (fun p => edgeMask (G.xt p.1 p.2))
  else 0

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.sq_le_supportMask [DecidableEq U] (P : Finset U) (f : U → ℝ)
    (h0 : ∀ u ∉ P, f u = 0) (h1 : ∀ u, f u ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ u, (f u)^2 ≤ supportMask P u := by
  intro u
  by_cases hu : u ∈ P
  · simp only [supportMask, hu, ite_true]
    rcases h1 u with ⟨hl, hr⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1 + f u by linarith)]
  · simp [supportMask, hu, h0 u hu]

open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.supportMask_nonneg [DecidableEq U] (P : Finset U) (u : U) :
    0 ≤ supportMask P u := by unfold supportMask; split_ifs <;> norm_num


open GowersHypergraphReadback in
open scoped BigOperators in
variable {U V W X Y Z T : Type} in
theorem GowersHypergraphReadback.workedQuarticEstimate [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
    (P : Finset X) (Q : Finset Y) (R : Finset Z) (S : Finset T)
    (G : FourPartiteGraph X Y Z T)
    (hxy : ∀ x y, G.xy x y = true → x ∈ P ∧ y ∈ Q)
    (hxz : ∀ x z, G.xz x z = true → x ∈ P ∧ z ∈ R)
    (_hxt : ∀ x t, G.xt x t = true → x ∈ P ∧ t ∈ S)
    (_hyz : ∀ y z, G.yz y z = true → y ∈ Q ∧ z ∈ R)
    (hyt : ∀ y t, G.yt y t = true → y ∈ Q ∧ t ∈ S)
    (hzt : ∀ z t, G.zt z t = true → z ∈ R ∧ t ∈ S)
    (f : X → Y → Z → ℝ) (hf : ∀ x y z, f x y z ∈ Set.Icc (-1 : ℝ) 1)
    (hs : ∀ x y z, f x y z ≠ 0 → G.xy x y = true ∧ G.xz x z = true ∧ G.yz y z = true) :
    (mean (fun y => mean (fun z => mean (fun t => mean (fun x =>
      f x y z * centeredXT P S G x t * edgeMask (G.yt y t) * edgeMask (G.zt z t))))))^4
      ≤ (mean (supportMask P))^2 * (mean (supportMask Q))^4 *
        (mean (supportMask R))^4 * (mean (supportMask S))^2 * octXT (centeredXT P S G) := by
  classical
  let dy := mean (supportMask Q)
  let dz := mean (supportMask R)
  let g := centeredXT P S G
  let a := mean (supportMask P)
  let b := mean (supportMask S)
  let h (p : Y × Z) (t : T) := edgeMask (G.yt p.1 t) * edgeMask (G.zt p.2 t)
  let L (p : Y × Z) := mean (fun t => h p t * mean (fun x => f x p.1 p.2 * g x t))
  have ha : 0 ≤ a := average_nonneg (supportMask_nonneg P)
  have hb : 0 ≤ b := average_nonneg (supportMask_nonneg S)
  have hquartic (p : Y × Z) : (L p)^4 ≤ a^2 * b^2 * octXT g := by
    apply rectangle_quartic _ _ _ _ _ ha hb
    · apply average_mono (sq_le_supportMask P _ ?_ (fun x => hf x p.1 p.2))
      intro x hx
      by_contra H
      exact hx (hxy _ _ (hs _ _ _ H).1).1
    · apply average_mono (sq_le_supportMask S _ ?_ ?_)
      · intro t ht
        cases he : G.yt p.1 t with
        | false => simp [h, edgeMask, he]
        | true => exact False.elim (ht (hyt _ _ he).2)
      · intro t
        unfold h edgeMask
        split_ifs <;> norm_num
  have heq : (fun y => mean (fun z => mean (fun t => mean (fun x =>
      f x y z * g x t * edgeMask (G.yt y t) * edgeMask (G.zt z t))))) =
      (fun y => mean (fun z => L (y,z))) := by
    funext y
    congr 1
    funext z
    congr 1
    funext t
    unfold h
    rw [← average_mul_left]
    congr 1
    funext x
    ring
  change (mean (fun y => mean (fun z => mean (fun t => mean (fun x =>
      f x y z * g x t * edgeMask (G.yt y t) * edgeMask (G.zt z t))))))^4
      ≤ a^2 * dy^4 * dz^4 * b^2 * octXT g
  rw [heq, ← mean_prod L]
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Y × Z))
    (fun p => |L p|) Finset.univ_nonempty
  let M := |L p|
  have hM : 0 ≤ M := abs_nonneg _
  have habs4 (u : ℝ) : |u|^4 = u^4 := by
    rcases le_total 0 u with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg]
      ring
  have hMfour : M^4 ≤ a^2 * b^2 * octXT g := by
    rw [show M^4 = (L p)^4 from habs4 _]
    exact hquartic p
  have hzero (q : Y × Z) (hq : q.1 ∉ Q ∨ q.2 ∉ R) : L q = 0 := by
    have hf0 (x : X) : f x q.1 q.2 = 0 := by
      by_contra H
      exact hq.elim (fun hq => hq (hxy _ _ (hs _ _ _ H).1).2)
        (fun hr => hr (hxz _ _ (hs _ _ _ H).2.1).2)
    unfold L
    simp [hf0, mean, meanOn]
  have hu (q : Y × Z) : |L q| ≤ (supportMask Q q.1 * supportMask R q.2) * M := by
    by_cases hy : q.1 ∈ Q
    · by_cases hz : q.2 ∈ R
      · simpa [supportMask, hy, hz, M] using hp q (Finset.mem_univ q)
      · simp [supportMask, hy, hz, hzero q (Or.inr hz)]
    · simp [supportMask, hy, hzero q (Or.inl hy)]
  have hweight : mean (fun q : Y × Z => (supportMask Q q.1 * supportMask R q.2) * M) =
      dy * dz * M := by
    rw [average_mul_right, mean_prod, average_product]
  have hAvg : |mean L| ≤ dy * dz * M :=
    (average_abs_le L).trans ((average_mono hu).trans_eq hweight)
  calc
    _ = |mean L|^4 := (habs4 _).symm
    _ ≤ (dy * dz * M)^4 := pow_le_pow_left₀ (abs_nonneg _) hAvg _
    _ = (dy^4 * dz^4) * M^4 := by ring
    _ ≤ (dy^4 * dz^4) * (a^2 * b^2 * octXT g) :=
      mul_le_mul_of_nonneg_left hMfour (by positivity)
    _ = _ := by ring






open GowersHypergraphReadback in
open Finset in
noncomputable def GowersHypergraphReadback.adjacencyValue {V : Type} (G : SimpleGraph V)
    (v w : V) : ℝ := by
  classical
  exact if G.Adj v w then 1 else 0

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.adjacencyValue_bounds {V : Type} (G : SimpleGraph V) (v w : V) :
    0 ≤ adjacencyValue G v w ∧ adjacencyValue G v w ≤ 1 := by
  classical
  by_cases h : G.Adj v w <;> simp [adjacencyValue, h]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.cut_difference_sum {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (d : ℝ) :
    (∑ v ∈ A, ∑ w ∈ B, (adjacencyValue G v w - d)) =
      ((G.edgeDensity A B : ℝ) - d) * ((A.card : ℝ) * B.card) := by
  classical
  rw [← Finset.sum_product']
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have hs : (∑ p ∈ A ×ˢ B, adjacencyValue G p.1 p.2) = (G.interedges A B).card := by
    rw [G.interedges_def]
    calc
      _ = ∑ p ∈ A ×ˢ B, if G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : G.Adj p.1 p.2 <;> simp [adjacencyValue,h]
      _ = _ := Finset.sum_boole (R := ℝ) (fun p : V × V => G.Adj p.1 p.2) (A ×ˢ B)
  rw [hs]
  have hc : ((G.edgeDensity A B : ℚ) : ℝ) * ((A.card : ℝ) * B.card) =
      (G.interedges A B).card := by
    simp only [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    by_cases h : (A.card : ℝ) * B.card = 0
    · have hz : (G.interedges A B).card = 0 := by
        have hx : A.card * B.card = 0 := by exact_mod_cast h
        exact Nat.eq_zero_of_le_zero (hx ▸ G.card_interedges_le_mul A B)
      simp [h, hz]
    · exact div_mul_cancel₀ _ h
  linarith

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.regular_rectangle {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 ≤ ε) {S T A B : Finset V}
    (hregular : printRegular G ε S T) (hA : A ⊆ S) (hB : B ⊆ T) :
    |∑ v ∈ A, ∑ w ∈ B, (adjacencyValue G v w - (G.edgeDensity S T : ℝ))|
      ≤ ε * ((S.card : ℝ) * T.card) := by
  have hAcard : (A.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hA
  have hBcard : (B.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hB
  have hde0 : (0 : ℝ) ≤ (G.edgeDensity S T : ℝ) := by exact_mod_cast G.edgeDensity_nonneg S T
  have hde1 : (G.edgeDensity S T : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one S T
  by_cases hlarge : ε * (S.card : ℝ) ≤ A.card ∧ ε * (T.card : ℝ) ≤ B.card
  · rw [cut_difference_sum, abs_mul,
      abs_of_nonneg (show 0 ≤ (A.card : ℝ) * B.card by positivity)]
    calc
      _ ≤ ε * ((A.card : ℝ) * B.card) := mul_le_mul_of_nonneg_right
        (hregular A hA B hB hlarge.1 hlarge.2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hAcard hBcard (by positivity) (by positivity)) hε
  · have hcut : (A.card : ℝ) * B.card ≤ ε * ((S.card : ℝ) * T.card) := by
      push Not at hlarge
      by_cases hsmall : (A.card : ℝ) < ε * S.card
      · simpa [mul_assoc] using
          mul_le_mul hsmall.le hBcard (by positivity : 0 ≤ (B.card : ℝ))
            (by positivity : 0 ≤ ε * S.card)
      · have hs : (B.card : ℝ) ≤ ε * T.card := (hlarge (le_of_not_gt hsmall)).le
        calc
          _ ≤ (S.card : ℝ) * (ε * T.card) :=
            mul_le_mul hAcard hs (by positivity) (by positivity)
          _ = _ := by ring
    calc
      _ ≤ ∑ v ∈ A, ∑ w ∈ B, |adjacencyValue G v w - (G.edgeDensity S T : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        exact fun v _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ A, ∑ _w ∈ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro w _
        obtain ⟨h₀,h₁⟩ := adjacencyValue_bounds G v w
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = (A.card : ℝ) * B.card := by simp [nsmul_eq_mul]
      _ ≤ _ := hcut

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.normalized_regular_rectangle {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : printRegular G ε S T) (P : S → Prop) (Q : T → Prop)
    [DecidablePred P] [DecidablePred Q] :
    |mean (fun p : S × T => if P p.1 ∧ Q p.2
        then adjacencyValue G p.1 p.2 - (G.edgeDensity S T : ℝ) else 0)| ≤ ε := by
  classical
  let A₀ := Finset.univ.filter P
  let B₀ := Finset.univ.filter Q
  let A := A₀.map (Function.Embedding.subtype fun x => x ∈ S)
  let B := B₀.map (Function.Embedding.subtype fun x => x ∈ T)
  have hA : A ⊆ S := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    exact a.property
  have hB : B ⊆ T := by
    intro b hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    exact b.property
  have hsum :
      (∑ p : S × T, if P p.1 ∧ Q p.2
        then adjacencyValue G p.1 p.2 - (G.edgeDensity S T : ℝ) else 0) =
        ∑ a ∈ A, ∑ b ∈ B, (adjacencyValue G a b - (G.edgeDensity S T : ℝ)) := by
    have hfilter : Finset.univ.filter (fun p : S × T => P p.1 ∧ Q p.2) = A₀ ×ˢ B₀ := by
      ext p
      simp [A₀, B₀]
    rw [← Finset.sum_filter, hfilter, Finset.sum_product]
    simp only [A, B, Finset.sum_map, Function.Embedding.subtype_apply]
  have hd : 0 < (S.card : ℝ) * T.card := by
    exact mul_pos (by exact_mod_cast hS.card_pos) (by exact_mod_cast hT.card_pos)
  unfold mean meanOn
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Nat.cast_mul, hsum, abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).2 (regular_rectangle G hε hreg hA hB)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_difference {A : Type} [Fintype A] (f g : A → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean meanOn
  rw [Finset.sum_sub_distrib, sub_div]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.mean_constant_product {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean meanOn
  rw [← Finset.mul_sum, mul_div_assoc]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.abs_mean_le_bound {A : Type} [Fintype A] [Nonempty A]
    {f : A → ℝ} {ε : ℝ} (h : ∀ a, |f a| ≤ ε) : |mean f| ≤ ε := by
  unfold mean meanOn
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ((Finset.univ : Finset A).card : ℝ))]
  have hc : (0 : ℝ) < Finset.card (Finset.univ : Finset A) := by
    rw [Finset.card_univ]
    positivity
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ a : A, |f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, ε := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.telescope_mean_products {A E : Type} [Fintype A] [Nonempty A] [DecidableEq E]
    (f : E → A → ℝ) (density : E → ℝ) (F : Finset E) {ε : ℝ}
    (hd : ∀ e, 0 ≤ density e ∧ density e ≤ 1)
    (hc : ∀ e ∈ F, ∀ S ⊆ F, e ∉ S →
      |mean (fun a => (f e a - density e) * ∏ i ∈ S, f i a)| ≤ ε) :
    |mean (fun a => ∏ i ∈ F, f i a) - ∏ i ∈ F, density i| ≤ F.card * ε := by
  induction F using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert e F he ih =>
    have hr := ih (fun j hj S hS hjS => hc j (Finset.mem_insert_of_mem hj) S
      (hS.trans (Finset.subset_insert _ _)) hjS)
    have hcut := hc e (Finset.mem_insert_self _ _) F (Finset.subset_insert _ _) he
    simp_rw [Finset.prod_insert he]
    have hsplit :
        mean (fun a => f e a * ∏ i ∈ F, f i a) -
          density e * (∏ i ∈ F, density i) =
        mean (fun a => (f e a - density e) * ∏ i ∈ F, f i a) +
          density e * (mean (fun a => ∏ i ∈ F, f i a) - ∏ i ∈ F, density i) := by
      simp_rw [sub_mul, mean_difference, mean_constant_product]
      ring
    rw [hsplit]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (hd e).1]
    have hscale : density e * |mean (fun a => ∏ i ∈ F, f i a) - ∏ i ∈ F, density i|
        ≤ F.card * ε :=
      (mul_le_mul_of_nonneg_right (hd e).2 (abs_nonneg _)).trans (by simpa using hr)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    linarith

open GowersHypergraphReadback in
open Finset in
noncomputable def GowersHypergraphReadback.splitPair {k : ℕ} (W : Fin k → Type) {i j : Fin k} (hij : i ≠ j) :
    ((v : Fin k) → W v) ≃
      (W i × W j) × ((v : {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.symm⟩}) → W v.val.val) := by
  let first := Equiv.piSplitAt i W
  let second := Equiv.piSplitAt (⟨j, hij.symm⟩ : {v : Fin k // v ≠ i})
    (fun v => W v.val)
  exact first.trans ((Equiv.prodCongr (Equiv.refl (W i)) second).trans (Equiv.prodAssoc _ _ _).symm)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.splitPair_apply {k : ℕ} (W : Fin k → Type) {i j : Fin k} (hij : i ≠ j)
    (v : (l : Fin k) → W l) :
    splitPair W hij v =
      ((v i, v j), fun (l : {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.symm⟩}) => v l.val.val) := rfl

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.splitPair_fill_first {k : ℕ} {W : Fin k → Type} {i j : Fin k} (hij : i ≠ j)
    (p : (W i × W j) × ((v : {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.symm⟩}) → W v.val.val)) :
    (splitPair W hij).symm p i = p.1.1 := by
  have h := (splitPair W hij).apply_symm_apply p
  rw [splitPair_apply] at h
  exact congrArg (fun r => r.1.1) h

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.splitPair_fill_second {k : ℕ} {W : Fin k → Type} {i j : Fin k} (hij : i ≠ j)
    (p : (W i × W j) × ((v : {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.symm⟩}) → W v.val.val)) :
    (splitPair W hij).symm p j = p.1.2 := by
  have h := (splitPair W hij).apply_symm_apply p
  rw [splitPair_apply] at h
  exact congrArg (fun r => r.1.2) h

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.splitPair_fill_other {k : ℕ} {W : Fin k → Type} {i j : Fin k} (hij : i ≠ j)
    (p : (W i × W j) × ((v : {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.symm⟩}) → W v.val.val))
    {l : Fin k} (hi : l ≠ i) (hj : l ≠ j) :
    (splitPair W hij).symm p l = p.2 ⟨⟨l, hi⟩, fun he => hj (congrArg Subtype.val he)⟩ := by
  have h := (splitPair W hij).apply_symm_apply p
  rw [splitPair_apply] at h
  exact congrArg (fun r => r.2 ⟨⟨l, hi⟩, fun he => hj (congrArg Subtype.val he)⟩) h

open GowersHypergraphReadback in
open Finset in
noncomputable def GowersHypergraphReadback.checkEdge {V : Type} {k : ℕ} (G : SimpleGraph V)
    (W : Fin k → Finset V) (H : SimpleGraph (Fin k))
    (e : Fin k × Fin k) (x : (l : Fin k) → W l) : ℝ := by
  classical
  exact if H.Adj e.1 e.2 ↔ G.Adj (x e.1) (x e.2) then 1 else 0

open GowersHypergraphReadback in
open Finset in
noncomputable def GowersHypergraphReadback.expectedEdge {V : Type} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k))
    (e : Fin k × Fin k) : ℝ := by
  classical
  exact if H.Adj e.1 e.2 then (G.edgeDensity (W e.1) (W e.2) : ℝ)
    else 1 - (G.edgeDensity (W e.1) (W e.2) : ℝ)

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.expectedEdge_bounds {V : Type} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k)) (e : Fin k × Fin k) :
    0 ≤ expectedEdge G W H e ∧ expectedEdge G W H e ≤ 1 := by
  classical
  have h₀ : (0 : ℝ) ≤ (G.edgeDensity (W e.1) (W e.2) : ℝ) := by
    exact_mod_cast G.edgeDensity_nonneg (W e.1) (W e.2)
  have h₁ : (G.edgeDensity (W e.1) (W e.2) : ℝ) ≤ 1 := by
    exact_mod_cast G.edgeDensity_le_one (W e.1) (W e.2)
  unfold expectedEdge
  split <;> constructor <;> linarith

open GowersHypergraphReadback in
open Finset in
set_option maxHeartbeats 1000000 in
theorem GowersHypergraphReadback.induced_check_product {V : Type} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k)) :
    inducedSamplingProbability G W H = mean (fun x => ∏ e ∈ orderedPairs k, checkEdge G W H e x) := by
  classical
  calc
    inducedSamplingProbability G W H =
      mean (fun x : (i : Fin k) → W i => if ∀ i j, H.Adj i j ↔ G.Adj (x i) (x j) then 1 else 0) := by
        rw [mean_of_indicator]
        simp [inducedSamplingProbability]
    _ = _ := ?_
  apply congrArg mean
  funext x
  simp only [checkEdge]
  let P (p : Fin k × Fin k) := H.Adj p.1 p.2 ↔ G.Adj (x p.1) (x p.2)
  have h : (∀ i j, H.Adj i j ↔ G.Adj (x i) (x j)) ↔ ∀ e ∈ orderedPairs k, P e := by
    constructor
    · intro hh e _
      exact hh e.1 e.2
    · intro hh i j
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hh (i,j) (by simp [orderedPairs, hij])
      · subst j
        simp
      · rw [H.adj_comm, G.adj_comm]
        exact hh (j,i) (by simp [orderedPairs, hij])
  by_cases hAll : ∀ i j, H.Adj i j ↔ G.Adj (x i) (x j)
  · rw [ite_eq_left hAll]
    symm
    apply Finset.prod_eq_one
    intro e he
    simp [hAll e.1 e.2]
  · rw [ite_eq_right hAll]
    have hsome : ¬ (∀ e ∈ orderedPairs k, P e) := fun hh => hAll (h.mpr hh)
    push Not at hsome
    obtain ⟨e,he,hbad⟩ := hsome
    symm
    exact Finset.prod_eq_zero he (by simp [show ¬ (H.Adj e.1 e.2 ↔ G.Adj (x e.1) (x e.2)) from hbad])

open GowersHypergraphReadback in
open Finset in
set_option maxHeartbeats 1000000 in
theorem GowersHypergraphReadback.single_pair_replacement {V : Type} [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Fin k → Finset V) (H : SimpleGraph (Fin k))
    (hW : ∀ i, (W i).Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∀ i j, printRegular G ε (W i) (W j))
    (e : Fin k × Fin k) (he : e ∈ orderedPairs k)
    (S : Finset (Fin k × Fin k)) (hS : S ⊆ orderedPairs k) (hnot : e ∉ S) :
    |mean (fun x => (checkEdge G W H e x - expectedEdge G W H e) *
      ∏ p ∈ S, checkEdge G W H p x)| ≤ ε := by
  classical
  letI : ∀ i, Nonempty (W i) := fun i => by
    obtain ⟨a,ha⟩ := hW i
    exact ⟨⟨a,ha⟩⟩
  let i := e.1
  let j := e.2
  have hij : i < j := by simpa [orderedPairs, i, j] using he
  let R := {v : {v : Fin k // v ≠ i} // v ≠ ⟨j, hij.ne.symm⟩}
  let Vrest := (v : R) → W v.val.val
  let split := splitPair (fun l => ↥(W l)) hij.ne
  let fill (a : W i) (b : W j) (x : Vrest) := split.symm ((a,b),x)
  have atI a b x : fill a b x i = a := splitPair_fill_first hij.ne _
  have atJ a b x : fill a b x j = b := splitPair_fill_second hij.ne _
  have sameExceptJ a b b' x l (hl : l ≠ j) : fill a b x l = fill a b' x l := by
    by_cases h : l = i
    · subst l
      rw [atI,atI]
    · have hfirst := splitPair_fill_other (W := fun l => ↥(W l)) hij.ne ((a,b),x) h hl
      have hsecond := splitPair_fill_other (W := fun l => ↥(W l)) hij.ne ((a,b'),x) h hl
      exact hfirst.trans hsecond.symm
  have sameExceptI a a' b x l (hl : l ≠ i) : fill a b x l = fill a' b x l := by
    by_cases h : l = j
    · subst l
      rw [atJ,atJ]
    · have hfirst := splitPair_fill_other (W := fun l => ↥(W l)) hij.ne ((a,b),x) hl h
      have hsecond := splitPair_fill_other (W := fun l => ↥(W l)) hij.ne ((a',b),x) hl h
      exact hfirst.trans hsecond.symm
  let hits (l : Fin k) (p : Fin k × Fin k) := p.1 = l ∨ p.2 = l
  have noBoth p (hp : p ∈ S) : ¬ (hits i p ∧ hits j p) := by
    intro hh
    have hlt : p.1 < p.2 := by simpa [orderedPairs] using hS hp
    have hneq : p ≠ e := fun h => hnot (h ▸ hp)
    rcases hh.1 with hi | hi <;> rcases hh.2 with hj | hj
    · exact hij.ne (hi.symm.trans hj)
    · exact hneq (Prod.ext hi hj)
    · exact (not_lt_of_ge (hi ▸ hj ▸ hij.le)) hlt
    · exact hij.ne (hi.symm.trans hj)
  let a₀ : W i := Classical.choice (inferInstance : Nonempty (W i))
  let b₀ : W j := Classical.choice (inferInstance : Nonempty (W j))
  let F := fun x => (checkEdge G W H e x - expectedEdge G W H e) *
    ∏ p ∈ S, checkEdge G W H p x
  have hmean : mean F = mean (fun x : Vrest => mean (fun ab : W i × W j => F (fill ab.1 ab.2 x))) := by
    rw [← mean_equiv split.symm F, mean_prod, mean_exchange]
  change |mean F| ≤ ε
  rw [hmean]
  apply abs_mean_le_bound
  intro x
  let P (a : W i) : Prop := ∀ p ∈ S, hits i p → checkEdge G W H p (fill a b₀ x) = 1
  let Q (b : W j) : Prop := ∀ p ∈ S, hits j p → checkEdge G W H p (fill a₀ b x) = 1
  let Fixed : Prop := ∀ p ∈ S, ¬hits i p → ¬hits j p → checkEdge G W H p (fill a₀ b₀ x) = 1
  have hSame {v v' : (l : Fin k) → W l} {p : Fin k × Fin k}
      (h₁ : v p.1 = v' p.1) (h₂ : v p.2 = v' p.2) :
      checkEdge G W H p v = checkEdge G W H p v' := by
    simp [checkEdge,h₁,h₂]
  have matchAll a b :
      (∀ p ∈ S, checkEdge G W H p (fill a b x) = 1) ↔ P a ∧ Q b ∧ Fixed := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro p hp hi
        have hn : ¬hits j p := fun hj => noBoth p hp ⟨hi,hj⟩
        have hn' : p.1 ≠ j ∧ p.2 ≠ j := not_or.mp hn
        rw [← hSame (sameExceptJ a b b₀ x p.1 hn'.1) (sameExceptJ a b b₀ x p.2 hn'.2)]
        exact h p hp
      · intro p hp hj
        have hn : ¬hits i p := fun hi => noBoth p hp ⟨hi,hj⟩
        have hn' : p.1 ≠ i ∧ p.2 ≠ i := not_or.mp hn
        rw [← hSame (sameExceptI a a₀ b x p.1 hn'.1) (sameExceptI a a₀ b x p.2 hn'.2)]
        exact h p hp
      · intro p hp hi hj
        have hi' : p.1 ≠ i ∧ p.2 ≠ i := not_or.mp hi
        have hj' : p.1 ≠ j ∧ p.2 ≠ j := not_or.mp hj
        rw [← hSame (sameExceptI a a₀ b₀ x p.1 hi'.1) (sameExceptI a a₀ b₀ x p.2 hi'.2)]
        rw [← hSame (sameExceptJ a b b₀ x p.1 hj'.1) (sameExceptJ a b b₀ x p.2 hj'.2)]
        exact h p hp
    · rintro ⟨hP,hQ,hR⟩ p hp
      by_cases hi : hits i p
      · have hn : ¬hits j p := fun hj => noBoth p hp ⟨hi,hj⟩
        have hn' : p.1 ≠ j ∧ p.2 ≠ j := not_or.mp hn
        rw [hSame (sameExceptJ a b b₀ x p.1 hn'.1) (sameExceptJ a b b₀ x p.2 hn'.2)]
        exact hP p hp hi
      · by_cases hj : hits j p
        · have hi' : p.1 ≠ i ∧ p.2 ≠ i := not_or.mp hi
          rw [hSame (sameExceptI a a₀ b x p.1 hi'.1) (sameExceptI a a₀ b x p.2 hi'.2)]
          exact hQ p hp hj
        · have hi' : p.1 ≠ i ∧ p.2 ≠ i := not_or.mp hi
          have hj' : p.1 ≠ j ∧ p.2 ≠ j := not_or.mp hj
          rw [hSame (sameExceptI a a₀ b x p.1 hi'.1) (sameExceptI a a₀ b x p.2 hi'.2)]
          rw [hSame (sameExceptJ a₀ b b₀ x p.1 hj'.1) (sameExceptJ a₀ b b₀ x p.2 hj'.2)]
          exact hR p hp hi hj
  have hprod a b : (∏ p ∈ S, checkEdge G W H p (fill a b x)) =
      if P a ∧ Q b ∧ Fixed then 1 else 0 := by
    by_cases hAll : P a ∧ Q b ∧ Fixed
    · rw [ite_eq_left hAll]
      exact Finset.prod_eq_one ((matchAll a b).mpr hAll)
    · rw [ite_eq_right hAll]
      have hsome : ¬ (∀ p ∈ S, checkEdge G W H p (fill a b x) = 1) :=
        fun hh => hAll ((matchAll a b).mp hh)
      push Not at hsome
      obtain ⟨p,hp,hbad⟩ := hsome
      apply Finset.prod_eq_zero hp
      by_cases heq : H.Adj p.1 p.2 ↔ G.Adj (fill a b x p.1) (fill a b x p.2)
      · exact False.elim (hbad (by simp [checkEdge,heq]))
      · simp [checkEdge,heq]
  let centered (ab : W i × W j) := adjacencyValue G ab.1 ab.2 - (G.edgeDensity (W i) (W j) : ℝ)
  have hc : |mean (fun ab : W i × W j => if P ab.1 ∧ Q ab.2 then centered ab else 0)| ≤ ε :=
    normalized_regular_rectangle G (hW i) (hW j) hε (hreg i j) P Q
  by_cases hR : Fixed
  · by_cases hAdj : H.Adj i j
    · have hEq : (fun ab : W i × W j => F (fill ab.1 ab.2 x)) =
          fun ab => if P ab.1 ∧ Q ab.2 then centered ab else 0 := by
        funext ab
        have hCe : checkEdge G W H e (fill ab.1 ab.2 x) - expectedEdge G W H e = centered ab := by
          change checkEdge G W H (i,j) (fill ab.1 ab.2 x) - expectedEdge G W H (i,j) = centered ab
          simp [checkEdge, expectedEdge, hAdj, atI, atJ, centered, adjacencyValue]
        unfold F
        rw [hCe, hprod]
        by_cases hab : P ab.1 ∧ Q ab.2 <;> simp [hR,hab]
      simpa only [hEq] using hc
    · have hEq :
          (fun ab : W i × W j => F (fill ab.1 ab.2 x)) =
          fun ab => (-1 : ℝ) * (if P ab.1 ∧ Q ab.2 then centered ab else 0) := by
        funext ab
        have hCe : checkEdge G W H e (fill ab.1 ab.2 x) - expectedEdge G W H e = -centered ab := by
          change checkEdge G W H (i,j) (fill ab.1 ab.2 x) - expectedEdge G W H (i,j) = -centered ab
          simp only [checkEdge, expectedEdge, hAdj, false_iff, atI, atJ, centered, adjacencyValue, ite_false]
          split <;> simp_all <;> ring
        unfold F
        rw [hCe, hprod]
        by_cases hab : P ab.1 ∧ Q ab.2 <;> simp [hR, hab]
      rw [hEq, mean_constant_product]
      simpa using hc
  · have hzero : (fun ab : W i × W j => F (fill ab.1 ab.2 x)) = fun _ => 0 := by
      funext ab
      unfold F
      rw [hprod]
      simp [hR]
    rw [hzero, mean_const, abs_zero]
    exact hε

open GowersHypergraphReadback in
open Finset in
theorem GowersHypergraphReadback.provePrintedTheorem12 : theorem12Printed := by
  intro α hα k
  let ε := α / ((orderedPairs k).card + 1 : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro V dv G dg W H hW hreg
  letI : ∀ i, Nonempty (W i) := fun i => by
    obtain ⟨a,ha⟩ := hW i
    exact ⟨⟨a,ha⟩⟩
  rw [induced_check_product]
  change |mean (fun a => ∏ e ∈ orderedPairs k, checkEdge G W H e a) -
    ∏ e ∈ orderedPairs k, expectedEdge G W H e| ≤ α
  apply (telescope_mean_products _ _ _ (expectedEdge_bounds G W H)
    (single_pair_replacement G W H hW hε.le hreg)).trans
  have hden : (0 : ℝ) < (orderedPairs k).card + 1 := by positivity
  rw [show ((orderedPairs k).card : ℝ) * ε = ε * (orderedPairs k).card by ring]
  dsimp [ε]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  nlinarith





open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.theorem11Printed : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.parts.card ≤ K₀ ∧ P.IsEquipartition ∧
            ((allNonregular G ε P.parts).card : ℝ) ≤ ε * (P.parts.card : ℝ)^2

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.theorem13Printed : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ((G.cliqueFinset 3).card : ℝ) ≤ c * (Fintype.card V : ℝ)^3 →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          ((G.edgeFinset.card : ℝ) - G'.edgeFinset.card) ≤ a * (Fintype.card V : ℝ)^2 ∧
          G'.CliqueFree 3

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.corollary15Printed : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, 0 < N ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ A.card → positiveProgression A

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.lemma62Printed : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n r : ℕ},
    0 < n → ∀ δ : ℝ, 0 < δ → δ < 1 → δ⁻¹ ≤ (r : ℝ) →
      ∀ v : Fin n → E, (∀ i, ‖v i‖^2 ≤ 1) → ‖meanVector v‖^2 ≤ δ →
        mean (fun s : Fin r → Fin n => ‖meanVector (fun i => v (s i))‖^2) ≤ 2 * δ

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.lemma64Printed : Prop :=
  ∀ {k : ℕ} {X : Fin k → Type} [∀ i, Nonempty (X i)]
    (f : FullAssignment X → ℝ),
    (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) → ∀ ψ : FullAssignment X,
      ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
        (∀ i x, G i x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ φ, octFaceProduct f φ ψ = ∏ i, G i (withoutCoord i φ)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.lemma65Printed : Prop :=
  ∀ {k : ℕ} {X : Fin k → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (F : FullAssignment X → ℝ),
    (∀ x, F x ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ x, F x ≠ 0 → ∀ A : Finset (Fin k), A.card < k → (fun i : A => x i) ∈ H A) →
    ∀ η : ℝ, η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      ∃ E : FullAssignment X → FullAssignment X → ℝ,
        (∀ ψ φ, ternary (E ψ φ)) ∧ (∀ ψ φ, E ψ φ ≠ 0 → octSkeletonHom H φ ψ) ∧
        (∀ ψ, ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
          (∀ i x, ternary (G i x)) ∧
          ∀ φ, E ψ φ = ∏ i, G i (withoutCoord i φ)) ∧
        η * properOctDensity H Finset.univ < mean (fun φ => mean (fun ψ => F φ * E ψ φ))

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
def GowersHypergraphReadback.lemma71Printed : Prop :=
  ∀ {r : ℕ} {X : Fin r → Type} (P : ∀ A, Face X A → ℕ) (k : ℕ) (x : ∀ i, X i),
    IsPartiteKChain k (generatedChain P k x) ∧
      (k ≤ r → ∃ a ∈ generatedChain P k x, a.1.card = k)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
theorem GowersHypergraphReadback.proveLemma71Printed : lemma71Printed := by
  intro r X P k x
  exact ⟨lemma71 P k x, generatedChain_has_size_k_face P k x⟩

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
noncomputable def GowersHypergraphReadback.octahedronMultiplicityPrinted : Prop :=
  ∀ {I : Type} [DecidableEq I] [Fintype I],
    (∀ C : Finset I, Fintype.card (C → Bool) = 2^C.card) ∧
    ∀ (η : ℝ) (δ : Finset I → ℝ),
      η * (∏ C ∈ (Finset.univ : Finset I).powerset, ∏ _ : C → Bool, δ C) =
        η * ∏ C ∈ (Finset.univ : Finset I).powerset, (δ C)^(2^C.card)

open GowersHypergraphReadback in
open Finset in
open scoped BigOperators in
theorem GowersHypergraphReadback.proveOctahedronMultiplicityPrinted : octahedronMultiplicityPrinted := by
  intro I ideq fintypeI
  exact ⟨octahedron_multiplicity, octahedral_density_product⟩

open GowersHypergraphReadback Finset in
noncomputable def claim_1 : Prop := 

  ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.parts.card ≤ K₀ ∧ P.IsEquipartition ∧
            ((allNonregular G ε P.parts).card : ℝ) ≤ ε * (P.parts.card : ℝ)^2

theorem prove_claim_1 : claim_1 := @GowersHypergraphReadback.theorem11

open GowersHypergraphReadback Finset in
noncomputable def claim_2 : Prop := 

  ∀ α : ℝ, 0 < α → ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W : Fin k → Finset V) (H : SimpleGraph (Fin k)),
      (∀ i, (W i).Nonempty) →
      (∀ i j, printRegular G ε (W i) (W j)) →
      |inducedSamplingProbability G W H - independentPairPrediction G W H| ≤ α

theorem prove_claim_2 : claim_2 := @GowersHypergraphReadback.provePrintedTheorem12

open GowersHypergraphReadback Finset in
noncomputable def claim_3 : Prop := 

  ∀ a : ℝ, 0 < a →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ((G.cliqueFinset 3).card : ℝ) ≤ c * (Fintype.card V : ℝ)^3 →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          ((G.edgeFinset.card : ℝ) - G'.edgeFinset.card) ≤ a * (Fintype.card V : ℝ)^2 ∧
          G'.CliqueFree 3

theorem prove_claim_3 : claim_3 := @GowersHypergraphReadback.theorem13

open GowersHypergraphReadback Finset in
noncomputable def claim_4 : Prop := 

  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ A : Finset (ℕ × ℕ), A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N →
      δ * (N : ℝ)^2 ≤ A.card → positiveCorner A

theorem prove_claim_4 : claim_4 := @GowersHypergraphReadback.corollary14

open GowersHypergraphReadback Finset in
noncomputable def claim_5 : Prop := 

  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, 0 < N ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ A.card → positiveProgression A

theorem prove_claim_5 : claim_5 := @GowersHypergraphReadback.corollary15

open GowersHypergraphReadback Finset in
noncomputable def claim_6 : Prop := 

  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ A ∈ H, A.card = 3) →
      ((simplicesOn H 3).card : ℝ) ≤ c * (Fintype.card V : ℝ)^4 →
      ∃ H' ⊆ H, ((H \ H').card : ℝ) ≤ a * (Fintype.card V : ℝ)^3 ∧
        simplicesOn H' 3 = ∅

open GowersHypergraphReadback Finset in
noncomputable def claim_7 : Prop := 

  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ A : Finset (GridPoint 3), (∀ x ∈ A, InGrid N x) →
      δ * (N : ℝ)^3 ≤ A.card →
      ∃ (α : GridPoint 3) (d : ℤ), 0 < d ∧ α ∈ A ∧
        ∀ i, axisShift α d i ∈ A

open GowersHypergraphReadback Finset in
noncomputable def claim_8 : Prop := by
  classical
  exact
    ∀ (r t k : ℕ) (hk : k ≤ r) (hrt : r ≤ t)
      (X : Fin r → Type) [∀ j, Fintype (X j)]
      (part : Fin t → Fin r) (hpart : ∀ i : Fin r, part (Fin.castLE hrt i) = i)
      (J : Finset (Finset (Fin t))) (H : Finset (Finset (Σ j, X j))),
      IsLabelledPartiteChain part J →
      IsLabelledPartiteChain Sigma.fst H →
      initialIndices (hk.trans hrt) ∉ J →
      (∀ A, A ⊂ initialIndices (hk.trans hrt) → A ∈ J) →
      ∃ (U : Fin t → Finset ℕ) (hzero : ∀ i : Fin r, 0 ∈ U (Fin.castLE hrt i))
        (hone : ∀ i : Fin k, 1 ∈ U (Fin.castLE (hk.trans hrt) i))
        (K : Finset (Finset (CopyVertex U))),
        IsLabelledPartiteChain (part ∘ Sigma.fst) K ∧
        (∀ B ∈ K, B.card < k) ∧
        (∀ B ∈ K, B.image Sigma.fst ∈ J) ∧
        (∀ A ∈ J, A.card < k → (K.filter (fun B => B.image Sigma.fst = A)).card = 2^k) ∧
        (∀ (f : ((j : Fin r) → X j) → ℝ)
          (g : Finset (Fin t) → ((i : Fin t) → X (part i)) → ℝ),
          (∀ A ∈ J, ∀ τ, g A τ ∈ Set.Icc (-1 : ℝ) 1) →
          (∀ A ∈ J, ∀ τ τ', (∀ i : A, τ i = τ' i) → g A τ = g A τ') →
          (∀ A ∈ J, ∀ τ, A.image (fun i => ⟨part i, τ i⟩) ∉ H → g A τ = 0) →
          (mean (fun τ => f (fun j => cast (congrArg X (hpart j)) (τ (Fin.castLE hrt j))) *
            ∏ A ∈ J, g A τ))^(2^k) ≤
          mean (fun ω =>
            (∏ ε : Fin k → Bool, f (copiedPrimary (hk := hk) (hrt := hrt) hpart hzero hone ω ε)) *
            ∏ B ∈ K, if B.image (fun v => ⟨part v.1, ω v⟩) ∈ H then 1 else 0))

theorem refute_claim_8 : ¬ claim_8 := @GowersHypergraphReadback.lemma41_refuted

open GowersHypergraphReadback Finset in
noncomputable def claim_9 : Prop := 

  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J K : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] (H : HostFaces X) (ε : ℝ),
      IsLabelledPartiteChain part J → IsLabelledPartiteChain part K → DownwardClosed H →
      chainIsQuasirandom part J k ε H →
      (∃ φ : Fin t → Fin t, IsLabelledHom part K J φ ∧
        ∀ A ∈ J, (K.filter (fun B => B.image φ = A)).card ≤ 2^k) →
      chainIsQuasirandom part K (k - 1)
        (nestedError J (fun A => relativeDensity H (A.image part)) k ε 1) H

theorem refute_claim_9 : ¬ claim_9 := @GowersHypergraphReadback.lemma51_large_tolerance_refuted

open GowersHypergraphReadback Finset in
noncomputable def claim_10 : Prop := 

  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J J₁ : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (ε : ℝ)
    (g : Finset (Fin t) → ((v : Fin t) → X (part v)) → ℝ),
      IsLabelledPartiteChain part J → IsLabelledPartiteChain part J₁ → J₁ ⊆ J →
      DownwardClosed H →
      (∀ A ∈ J₁, IsSupportedAFunction part A H (g A)) →
      (∃ A ∈ J \ J₁, A.card = k) → (∀ A ∈ J \ J₁, A.card ≤ k) →
      chainIsQuasirandom part J k ε H →
      |mean (fun x => (∏ A ∈ J₁, g A x) * ∏ A ∈ J \ J₁, hostEdgeIndicator part A H x) -
        mean (fun x => (∏ A ∈ J₁, g A x) * ∏ A ∈ J \ J₁, relativeDensity H (A.image part))|
        ≤ ε * ((J \ J₁).card : ℝ) * ∏ A ∈ J, relativeDensity H (A.image part)

open GowersHypergraphReadback Finset in
noncomputable def claim_11 : Prop := 

  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t)))
    (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (ε : ℝ),
      IsLabelledPartiteChain part J → DownwardClosed H →
      (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
      chainIsQuasirandom part J k (ε / J.card) H →
      |homProbability part J H - ∏ A ∈ J, relativeDensity H (A.image part)| ≤
        ε * ∏ A ∈ J, relativeDensity H (A.image part)

open GowersHypergraphReadback Finset in
noncomputable def claim_12 : Prop := 
  ∀ {α β : Type} [inst : Fintype α] [inst_1 : Fintype β] [inst_2 : DecidableEq β] (p : α → β) (f : α → ℝ)
    (level : β → ℝ),
    (∀ (x : α), f x ∈ Set.Icc (-1) 1) →
      (∀ (x : α), level (p x) ∈ Set.Icc (-1) 1) →
        ((mean fun x => f x * level (p x)) ^ 2 / mean fun x => level (p x) ^ 2) ≤ partitionEnergy p f

theorem prove_claim_12 : claim_12 := @GowersHypergraphReadback.lemma61

open GowersHypergraphReadback Finset in
noncomputable def claim_13 : Prop := 

  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n r : ℕ},
    0 < n → ∀ δ : ℝ, 0 < δ → δ < 1 → δ⁻¹ ≤ (r : ℝ) →
      ∀ v : Fin n → E, (∀ i, ‖v i‖^2 ≤ 1) → ‖meanVector v‖^2 ≤ δ →
        mean (fun s : Fin r → Fin n => ‖meanVector (fun i => v (s i))‖^2) ≤ 2 * δ

theorem prove_claim_13 : claim_13 := @GowersHypergraphReadback.lemma62

open GowersHypergraphReadback Finset in
noncomputable def claim_14 : Prop := 

  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H →
    ∀ (r : ℕ) (ε η : ℝ), 0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
      ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
      chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
      ∀ f : TopSupport H → ℝ, (∀ v, f v ∈ Set.Icc (-1 : ℝ) 1) →
        η * properOctDensity H Finset.univ < octahedralMean Finset.univ (supportExtension H f) →
        canIncreaseTopEnergy H r f (η^2 / 32)

open GowersHypergraphReadback Finset in
noncomputable def claim_15 : Prop := 

  ∀ {k : ℕ} {X : Fin k → Type} [∀ i, Nonempty (X i)]
    (f : FullAssignment X → ℝ),
    (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) → ∀ ψ : FullAssignment X,
      ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
        (∀ i x, G i x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ φ, octFaceProduct f φ ψ = ∏ i, G i (withoutCoord i φ)

theorem prove_claim_15 : claim_15 := @GowersHypergraphReadback.lemma64

open GowersHypergraphReadback Finset in
noncomputable def claim_16 : Prop := 

  ∀ {k : ℕ} {X : Fin k → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X) (F : FullAssignment X → ℝ),
    (∀ x, F x ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ x, F x ≠ 0 → ∀ A : Finset (Fin k), A.card < k → (fun i : A => x i) ∈ H A) →
    ∀ η : ℝ, η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      ∃ E : FullAssignment X → FullAssignment X → ℝ,
        (∀ ψ φ, ternary (E ψ φ)) ∧ (∀ ψ φ, E ψ φ ≠ 0 → octSkeletonHom H φ ψ) ∧
        (∀ ψ, ∃ G : (i : Fin k) → MissingCoordinate X i → ℝ,
          (∀ i x, ternary (G i x)) ∧
          ∀ φ, E ψ φ = ∏ i, G i (withoutCoord i φ)) ∧
        η * properOctDensity H Finset.univ < mean (fun φ => mean (fun ψ => F φ * E ψ φ))

theorem prove_claim_16 : claim_16 := @GowersHypergraphReadback.lemma65_source

open GowersHypergraphReadback Finset in
noncomputable def claim_17 : Prop := 

  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H → ∀ (ε η : ℝ),
    ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
    chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
    ∀ (F : FullAssignment X → ℝ) (E : FullAssignment X → FullAssignment X → ℝ),
      (∀ φ, F φ ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ φ, F φ ≠ 0 → supportAtTop H φ) →
      η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      (∀ ψ, ternaryFactorFamily (E ψ)) →
      (∀ ψ φ, E ψ φ ≠ 0 → octSkeletonHom H φ ψ) →
      η * properOctDensity H Finset.univ < mean (fun φ => mean (fun ψ => F φ * E ψ φ)) →
      mean (fun φ => (mean (fun ψ => E ψ φ))^2) ≤ 2 * doubleOctDensity H

open GowersHypergraphReadback Finset in
noncomputable def claim_18 : Prop := 

  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H → ∀ (r : ℕ) (ε η : ℝ),
    0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
    ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
    chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
    ∀ F : FullAssignment X → ℝ,
      (∀ φ, F φ ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ φ, F φ ≠ 0 → supportAtTop H φ) →
      η * properOctDensity H Finset.univ <
        mean (fun φ => mean (fun ψ => F φ * octFaceProduct F φ ψ)) →
      ∃ E : Fin r → FullAssignment X → ℝ,
        (∀ i, ternaryFactorFamily (E i)) ∧
        (∀ i φ, E i φ ≠ 0 → supportAtTop H φ) ∧
        η / 2 * properOctDensity H Finset.univ ≤ mean (fun i => mean (fun φ => F φ * E i φ)) ∧
        mean (fun φ => (mean (fun i => E i φ))^2) ≤
          (8 * doubleOctDensity H / (η * properOctDensity H Finset.univ)) *
            mean (fun i => mean (fun φ => F φ * E i φ))

open GowersHypergraphReadback Finset in
noncomputable def claim_19 : Prop := 

  ∀ k : ℕ, 0 < k → ∀ (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (H : HostFaces X), lowerHost H →
    ∀ (r : ℕ) (ε η : ℝ), 0 < r → (doubleOctDensity H)⁻¹ ≤ (r : ℝ) →
      ε ≤ ((doubleOctSkeleton k).card : ℝ)⁻¹ →
      chainIsQuasirandom Prod.fst (doubleOctSkeleton k) (k - 1) ε H →
      ∀ T : Set (Face X Finset.univ), T ⊆ TopSupport H →
        η * (properOctDensity H Finset.univ * (linkedTopDensity H T)^(2^k)) <
          octahedralMean Finset.univ (balanceTop H T) →
        canIncreaseTopEnergy H r (indicatorTop T) ((linkedTopDensity H T)^2 + η^2 / 32)

theorem refute_claim_19 : ¬ claim_19 := @GowersHypergraphReadback.corollary68_refuted

open GowersHypergraphReadback Finset in
noncomputable def claim_20 : Prop := 

  ∀ {r : ℕ} {X : Fin r → Type} (P : ∀ A, Face X A → ℕ) (k : ℕ) (x : ∀ i, X i),
    IsPartiteKChain k (generatedChain P k x) ∧
      (k ≤ r → ∃ a ∈ generatedChain P k x, a.1.card = k)

theorem prove_claim_20 : claim_20 := @GowersHypergraphReadback.proveLemma71Printed

open GowersHypergraphReadback Finset in
noncomputable def claim_21 : Prop := 
  ∀ {r : ℕ} {X : Fin r → Type} (P : (A : Finset (Fin r)) → Face X A → ℕ) (k : ℕ) (x y : (i : Fin r) → X i)
    (A : Finset (Fin r)), A.card ≤ k → component P A x = component P A y ∨ Disjoint (component P A x) (component P A y)

theorem prove_claim_21 : claim_21 := @GowersHypergraphReadback.lemma72

open GowersHypergraphReadback Finset in
noncomputable def claim_22 : Prop := 

  ∀ (r t k : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t))),
    IsLabelledPartiteChain part J →
    (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
    ∀ ε : ℝ, 0 < ε → ε ≤ (J.card : ℝ)⁻¹ →
    ∀ n : Finset (Fin r) → ℕ,
    ∃ m : Finset (Fin r) → ℕ,
      ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
        (P : PartitionLabels X k n), UsesEveryLabel P →
        ∃ Q : PartitionLabels X k m, partitionQualityConclusion part J ε X P Q

theorem refute_claim_22 : ¬ claim_22 := @GowersHypergraphReadback.theorem73_exact_refuted

open GowersHypergraphReadback Finset in
noncomputable def claim_23 : Prop := 
  ∀ {α β : Type} [inst : Fintype α] [inst_1 : Fintype β] [inst_2 : DecidableEq β] {γ δ : Type}
    [inst_3 : Fintype γ] [inst_4 : DecidableEq γ] [inst_5 : Fintype δ] [inst_6 : DecidableEq δ] (p : α → β) (q : α → γ)
    (q' : α → δ) (coarse : δ → γ), (∀ (x : α), q x = coarse (q' x)) → partitionsEnergy p q ≤ partitionsEnergy p q'

theorem prove_claim_23 : claim_23 := @GowersHypergraphReadback.lemma81

open GowersHypergraphReadback Finset in
noncomputable def claim_24 : Prop := 
  ∀ {r : ℕ} {X : Fin r → Type} [inst : (i : Fin r) → Fintype (X i)] [∀ (i : Fin r), Nonempty (X i)] (ε : ℝ),
    0 < ε →
      ∀ (k : ℕ) (n : Finset (Fin r) → ℕ) (P : (A : Finset (Fin r)) → A.card ≤ k → Face X A → Fin (n A))
        (A : Finset (Fin r)) (hA : A.card ≤ k),
        (mean fun x => if conditionalCellDensity (weakLabels P A hA) (P A hA) (faceOf X x A) < ε / ↑(n A) then 1 else 0) ≤
          ε

theorem prove_claim_24 : claim_24 := @GowersHypergraphReadback.lemma82

open GowersHypergraphReadback Finset in
noncomputable def claim_25 : Prop := 

  ∀ (r k : ℕ) (ε : ℝ), 0 < ε →
  ∃ sizeRule : (Finset (Fin r) → ℕ) → ℕ,
    ∀ (t : ℕ) (part : Fin t → Fin r) (J : Finset (Finset (Fin t))),
      IsLabelledPartiteChain part J →
      (∃ A ∈ J, A.card = k) → (∀ A ∈ J, A.card ≤ k) →
      ε ≤ (J.card : ℝ)⁻¹ →
      ∃ benefit : ℕ → (Finset (Fin r) → ℕ) → ℝ,
        (∀ s ≤ k, ∀ n : Finset (Fin r) → ℕ, 0 < benefit s (upperSizes n s)) ∧
        ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
          (n : Finset (Fin r) → ℕ) (P : PartitionLabels X k n), UsesEveryLabel P →
          ε ≤ 1 - uniformQualityProbability part J ε P →
          ∃ (A : Finset (Fin r)) (hA : A.card ≤ k)
            (m : Finset (Fin r) → ℕ) (Q : PartitionLabels X k m),
            UsesEveryLabel Q ∧ Refines P Q ∧
            (∀ C (hC : C.card ≤ k), ¬(C ⊂ A ∧ C.card = A.card - 1) →
              SameCellsAt P Q C hC ∧ partitionSystemEnergy P C hC ≤ partitionSystemEnergy Q C hC) ∧
            partitionSystemEnergy P A hA + benefit A.card (upperSizes n A.card) ≤
              partitionSystemEnergy Q A hA ∧
            (∀ C, C ⊂ A → C.card = A.card - 1 → m C = sizeRule (subfaceSizes n C))

open GowersHypergraphReadback Finset in
noncomputable def claim_26 : Prop := 

  ∀ k : ℕ, 0 < k → ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (X : Fin (k + 1) → Type) [∀ i, Fintype (X i)]
      (H : (i : Fin (k + 1)) → Set (Face X (topFaceIndex i))),
      (finiteSetCard (partiteSimplices H) : ℝ) ≤ c * ∏ i, (Fintype.card (X i) : ℝ) →
      ∃ H' : (i : Fin (k + 1)) → Set (Face X (topFaceIndex i)),
        (∀ i, H' i ⊆ H i ∧
          (finiteSetCard (H i \ H' i) : ℝ) ≤ a * (omittedPartGridSize X i : ℝ)) ∧
        partiteSimplices H' = ∅

open GowersHypergraphReadback Finset in
noncomputable def claim_27 : Prop := 

  ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ∀ A : Finset (GridPoint k), (∀ x ∈ A, InGrid N x) →
        δ * (N : ℝ)^k ≤ A.card →
        ∃ (α : GridPoint k) (d : ℤ), d ≠ 0 ∧ α ∈ A ∧
          ∀ i, axisShift α d i ∈ A

open GowersHypergraphReadback Finset in
noncomputable def claim_28 : Prop := 

  ∀ δ : ℝ, 0 < δ → ∀ r : ℕ, 0 < r → ∀ X : Finset (GridPoint r),
    ∃ N : ℕ, 0 < N ∧
      ∀ A : Finset (GridPoint r), (∀ x ∈ A, InGrid N x) →
        δ * (N : ℝ)^r ≤ A.card →
        ∃ (a : GridPoint r) (d : ℕ), 0 < d ∧ ∀ x ∈ X, scaledTranslate a d x ∈ A

open GowersHypergraphReadback Finset in
noncomputable def claim_29 : Prop := 

  ∀ (X Y Z T : Type) [Fintype X] [Fintype Y] [Fintype Z] [Fintype T],
    Nonempty X → Nonempty Y → Nonempty Z → Nonempty T →
    ∀ (g : QuadripartiteGraph X Y Z T)
      (f : X → Y → Z → ℝ) (u : X → Y → T → ℝ) (v : Y → Z → T → ℝ),
      (∀ x y z, |f x y z| ≤ 1 ∧
        f x y z = f x y z * (edgeVal (g.xy x y) * edgeVal (g.xz x z) * edgeVal (g.yz y z))) →
      (∀ x y t, |u x y t| ≤ 1 ∧
        u x y t = u x y t * (edgeVal (g.xy x y) * edgeVal (g.xt x t) * edgeVal (g.yt y t))) →
      (∀ y z t, |v y z t| ≤ 1 ∧ v y z t = v y z t * triangleYZT g (y,z,t)) →
      (mean (fun a : Y × Z × T =>
        mean (fun x : X => f x a.1 a.2.1 * u x a.1 a.2.2 * v a.1 a.2.1 a.2.2)))^8 ≤
        firstWorkedBound g f

theorem prove_claim_29 : claim_29 := @GowersHypergraphReadback.provePrintedFirstWorkedInequality

open GowersHypergraphReadback Finset in
noncomputable def claim_30 : Prop := 
  ∀ {X Y Z T : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]
    [inst_3 : Fintype T] [Nonempty Y] [Nonempty Z] [inst_6 : DecidableEq X] [inst_7 : DecidableEq Y]
    [inst_8 : DecidableEq Z] [inst_9 : DecidableEq T] (P : Finset X) (Q : Finset Y) (R : Finset Z) (S : Finset T)
    (G : FourPartiteGraph X Y Z T),
    (∀ (x : X) (y : Y), G.xy x y = true → x ∈ P ∧ y ∈ Q) →
      (∀ (x : X) (z : Z), G.xz x z = true → x ∈ P ∧ z ∈ R) →
        (∀ (x : X) (t : T), G.xt x t = true → x ∈ P ∧ t ∈ S) →
          (∀ (y : Y) (z : Z), G.yz y z = true → y ∈ Q ∧ z ∈ R) →
            (∀ (y : Y) (t : T), G.yt y t = true → y ∈ Q ∧ t ∈ S) →
              (∀ (z : Z) (t : T), G.zt z t = true → z ∈ R ∧ t ∈ S) →
                ∀ (f : X → Y → Z → ℝ),
                  (∀ (x : X) (y : Y) (z : Z), f x y z ∈ Set.Icc (-1) 1) →
                    (∀ (x : X) (y : Y) (z : Z), f x y z ≠ 0 → G.xy x y = true ∧ G.xz x z = true ∧ G.yz y z = true) →
                      (mean fun y =>
                            mean fun z =>
                              mean fun t =>
                                mean fun x =>
                                  f x y z * centeredXT P S G x t * edgeMask (G.yt y t) * edgeMask (G.zt z t)) ^
                          4 ≤
                        mean (supportMask P) ^ 2 * mean (supportMask Q) ^ 4 * mean (supportMask R) ^ 4 *
                            mean (supportMask S) ^ 2 *
                          octXT (centeredXT P S G)

theorem prove_claim_30 : claim_30 := @GowersHypergraphReadback.workedQuarticEstimate

open GowersHypergraphReadback Finset in
noncomputable def claim_31 : Prop := 

  ∀ {I : Type} [DecidableEq I] [Fintype I],
    (∀ C : Finset I, Fintype.card (C → Bool) = 2^C.card) ∧
    ∀ (η : ℝ) (δ : Finset I → ℝ),
      η * (∏ C ∈ (Finset.univ : Finset I).powerset, ∏ _ : C → Bool, δ C) =
        η * ∏ C ∈ (Finset.univ : Finset I).powerset, (δ C)^(2^C.card)

theorem prove_claim_31 : claim_31 := @GowersHypergraphReadback.proveOctahedronMultiplicityPrinted

open GowersHypergraphReadback Finset in
noncomputable def claim_32 : Prop := 
  ∀ {r : ℕ} {X : Fin r → Type} (P : (A : Finset (Fin r)) → Face X A → ℕ) (k : ℕ),
    IsChainDecomposition k (Set.range (generatedChain P k))

theorem prove_claim_32 : claim_32 := @GowersHypergraphReadback.chainDecomposition

open GowersHypergraphReadback Finset in
noncomputable def claim_33 : Prop := 
  ∀ {I : Type} [inst : DecidableEq I] [Fintype I] (k : ℕ) (A : Finset I),
    A.card ≤ k - 1 → (cubeWithout (↥A) 1 ∪ cubeWithout (↥A) 2).card = 2 ^ (A.card + 1) - 1

theorem prove_claim_33 : claim_33 := @GowersHypergraphReadback.double_octahedron_multiplicity

open GowersHypergraphReadback Finset in
noncomputable def claim_34 : Prop := 
  ∀ {V A B : Type} [inst : Fintype V] [inst_1 : Fintype A] [inst_2 : DecidableEq A]
    [inst_3 : Fintype B] [inst_4 : DecidableEq B] [Nonempty V] (p : V → A) (q : V → B),
    (partitionsEnergy p q = mean fun x => densityInCell p q (p x) (q x)) ∧ partitionsEnergy p q ≤ 1

theorem prove_claim_34 : claim_34 := @GowersHypergraphReadback.partitionsEnergy_value_and_bound

end Audit.A4259
