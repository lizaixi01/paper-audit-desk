import Mathlib
import Audit.A7277

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8289

open Audit.A7277

open Finset
open scoped Pointwise

variable {α β : Type} [DecidableEq β] {U : Finset α} {V : Finset β}

def fiberOf (U : Finset α) (f : α → β) (b : β) := U.filter (fun a => f a = b)

theorem totalBound (U : Finset α) (f : α → β) (V : Finset β) :
    ∑ y ∈ V, ((fiberOf U f y).card:ℝ) ≤ (U.card:ℝ) := by
  rw [← Nat.cast_sum]
  unfold fiberOf
  rw [sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem manyFibers (f : α → β) {t : ℝ} (h : ∀ y ∈ V, t ≤ ((fiberOf U f y).card:ℝ)) :
    (V.card:ℝ) * t ≤ (U.card:ℝ) := by
  have hs := (sum_le_sum h).trans (totalBound U f V)
  rwa [sum_const,nsmul_eq_mul] at hs

variable {A P T : Finset ℤ} {δ t : ℝ} {x y : ℤ}

def pairSum (p : ℤ × ℤ) := p.1+p.2
def pairDiff (p : ℤ × ℤ) := p.1-p.2

def ways (A : Finset ℤ) (s : ℤ) := (fiberOf (A ×ˢ A) pairSum s).card

theorem energyWays (A : Finset ℤ) :
    (additiveEnergy A:ℝ) = ∑ x ∈ A, ∑ y ∈ A, (ways A (x+y):ℝ) := by
  change ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun p => p.1.1+p.1.2=p.2.1+p.2.2)).card:ℝ) = _
  rw [card_filter,sum_product]
  simp only [Nat.cast_sum,sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold ways fiberOf pairSum
  rw [card_filter,sum_product,Nat.cast_sum]
  simp only [Nat.cast_sum]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => by simp [eq_comm])

theorem waysBound (A : Finset ℤ) (s : ℤ) : (ways A s:ℝ) ≤ A.card := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  intro p hp q hq he
  have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  unfold pairSum at h
  exact Prod.ext he (add_left_cancel (by rwa [he] at h))

noncomputable def frequent (A : Finset ℤ) (δ : ℝ) :=
  ((A ×ˢ A).image pairSum).filter (fun s => δ*A.card ≤ (ways A s:ℝ))

def neighbors (A P : Finset ℤ) (x : ℤ) := A.filter (fun y => x+y ∈ P)

theorem popularSize (hA : A.Nonempty) (hδ : 0 < δ) :
    ((frequent A δ).card:ℝ) ≤ A.card/δ := by
  have hh := manyFibers (U:=A ×ˢ A) (V:=frequent A δ) (t:=δ*A.card)
    pairSum (fun _ hs => (mem_filter.mp hs).2)
  rw [card_product,Nat.cast_mul,← mul_assoc] at hh
  exact (le_div_iff₀ hδ).mpr (le_of_mul_le_mul_right hh (Nat.cast_pos.mpr hA.card_pos))

theorem popularEnergy (A : Finset ℤ) (hδ : 0 < δ) :
    (additiveEnergy A:ℝ) ≤ δ*(A.card:ℝ)^3 +
      (A.card:ℝ) * ∑ x ∈ A, ((neighbors A (frequent A δ) x).card:ℝ) := by
  have hw (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) :
      (ways A (x+y):ℝ) ≤ δ*A.card +
        (A.card:ℝ)*(if x+y ∈ frequent A δ then 1 else 0) := by
    split
    next => rw [mul_one];exact (waysBound _ _).trans (le_add_of_nonneg_left (by positivity))
    next hn =>
      rw [mul_zero,add_zero]
      exact le_of_not_ge (fun he => hn (mem_filter.mpr ⟨mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,he⟩))
  rw [energyWays]
  apply (sum_le_sum (fun x hx => sum_le_sum (fun y hy => hw x y hx hy))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_boole,neighbors]
  exact le_of_eq (by ring)

def common (A P : Finset ℤ) (x y : ℤ) :=
  A.filter (fun z => x+z ∈ P ∧ y+z ∈ P)

noncomputable def failures (A P : Finset ℤ) (t : ℝ) (T : Finset ℤ) : ℝ :=
  ∑ p ∈ T ×ˢ T, if ((common A P p.1 p.2).card:ℝ) < t then 1 else 0

noncomputable def badRow (A P : Finset ℤ) (t : ℝ) (T : Finset ℤ) (x : ℤ) :=
  T.filter (fun y => ((common A P x y).card:ℝ)<t)

theorem rowTotal (A P : Finset ℤ) (t : ℝ) (T : Finset ℤ) :
    failures A P t T = ∑ x ∈ T, ((badRow A P t T x).card:ℝ) := by
  rw [failures,sum_product]
  simp only [sum_boole,badRow]

theorem pairsAt (A P : Finset ℤ) (z : ℤ) :
    neighbors A P z ×ˢ neighbors A P z =
      (A ×ˢ A).filter (fun p => p.1+z ∈ P ∧ p.2+z ∈ P) := by
  ext p
  simp only [neighbors,mem_product,mem_filter,add_comm z]
  tauto

-- Each pair with fewer than t common neighbors is counted fewer than
-- t times across all neighborhoods.
theorem countFailures (A P : Finset ℤ) (ht : 0 ≤ t) :
    (∑ z ∈ A, failures A P t (neighbors A P z)) ≤ (A.card:ℝ)^2*t := by
  unfold failures
  simp_rw [pairsAt,sum_filter]
  rw [sum_comm]
  apply le_trans (b:=∑ _p ∈ A ×ˢ A, t)
  · apply sum_le_sum
    intro p _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((common A P p.1 p.2).card:ℝ)*(if _ then 1 else 0) ≤ _
    split
    next h => rw [mul_one];exact h.le
    next => rw [mul_zero];exact ht
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul,sq]

theorem energyEdges (hA : A.Nonempty) (hδ : 0 < δ)
    (he : 2*δ*(A.card:ℝ)^3 ≤ (additiveEnergy A:ℝ)) :
    δ*(A.card:ℝ)^2 ≤ ∑ z ∈ A, ((neighbors A (frequent A δ) z).card:ℝ) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hA.card_pos : (0:ℝ) < A.card)
  linarith [popularEnergy A hδ]

-- Average a weighted difference to find one large neighborhood with
-- at most one eighth of its ordered pairs deficient.
theorem chooseNeighborhood (hA : A.Nonempty) (hδ : 0 < δ)
    (he : δ*(A.card:ℝ)^2 ≤ ∑ z ∈ A, ((neighbors A P z).card:ℝ)) :
    ∃ T ⊆ A, δ*A.card/2 ≤ (T.card:ℝ) ∧
      failures A P (δ^2/32*A.card) T ≤ (T.card:ℝ)^2/8 := by
  let t := δ^2/32*A.card
  let w := δ*A.card/16
  have hN : (0:ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hw : 0 < w := by unfold w;positivity
  have hs : (∑ z ∈ A, (failures A P t (neighbors A P z) + δ^2*A.card^2/32)) ≤
      ∑ z ∈ A, w*((neighbors A P z).card:ℝ) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have hf := countFailures A P (show 0 ≤ t by unfold t;positivity)
    have hm := mul_le_mul_of_nonneg_left he hw.le
    unfold w at hm ⊢
    unfold t at hf ⊢
    linarith
  obtain ⟨z,hz,hh⟩ := exists_le_of_sum_le hA hs
  let T := neighbors A P z
  have hp : 0 ≤ failures A P t T := by rw [rowTotal];positivity
  have hsize : δ*A.card/2 ≤ (T.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hw
    apply le_trans _ hh
    change w * _ ≤ failures A P t T + _
    unfold w
    linarith
  refine ⟨T,filter_subset _ _,hsize,?_⟩
  change failures A P t T + _ ≤ w*(T.card:ℝ) at hh
  unfold w at hh
  change failures A P t T ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α:=ℝ) T.card)]

noncomputable def core (A P : Finset ℤ) (t : ℝ) (T : Finset ℤ) :=
  T.filter (fun x => ((badRow A P t T x).card:ℝ) ≤ T.card/4)

theorem coreBound (hT : 0 < (T.card:ℝ)) (hf : failures A P t T ≤ (T.card:ℝ)^2/8) :
    (T.card:ℝ)/2 ≤ (core A P t T).card := by
  let B := core A P t T
  have hs : B ⊆ T := filter_subset _ _
  have hh (x : ℤ) (hx : x ∈ T \ B) : (T.card:ℝ)/4 ≤ (badRow A P t T x).card := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h => hx' (mem_filter.mpr ⟨hx,h.le⟩)
  rw [rowTotal] at hf
  have hle := (sum_le_sum hh).trans
    ((sum_le_sum_of_subset_of_nonneg (sdiff_subset : T \ B ⊆ T)
      (fun _ _ _ => Nat.cast_nonneg _)).trans hf)
  rw [sum_const,nsmul_eq_mul] at hle
  have he : ((T \ B).card:ℝ) + B.card = T.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  change (T.card:ℝ)/2 ≤ B.card
  apply le_of_mul_le_mul_right _ hT
  nlinarith [congrArg (fun a : ℝ => a*T.card) he]

noncomputable def middle (A P : Finset ℤ) (t : ℝ) (T : Finset ℤ) (x y : ℤ) :=
  T \ (badRow A P t T x ∪ badRow A P t T y)

theorem middleSize (hx : x ∈ core A P t T) (hy : y ∈ core A P t T) :
    (T.card:ℝ)/2 ≤ (middle A P t T x y).card := by
  let D := badRow A P t T x ∪ badRow A P t T y
  have hs : D ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : ((middle A P t T x y).card:ℝ) + D.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hh : (D.card:ℝ) ≤ (badRow A P t T x).card + ((badRow A P t T y).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  linarith [(mem_filter.mp hx).2,(mem_filter.mp hy).2]

abbrev FourInts := (ℤ × ℤ) × ℤ × ℤ

def fourTerms (P : Finset ℤ) := (P ×ˢ P) ×ˢ (P ×ˢ P)
def alternateSum (w : FourInts) := w.1.1 - w.1.2 + w.2.1 - w.2.2
def pathLabels (x y z : ℤ) (p : ℤ × ℤ) : FourInts :=
  ((x+p.1,z+p.1),z+p.2,y+p.2)

def pathsAt (A P : Finset ℤ) (x y z : ℤ) :=
  (common A P x z ×ˢ common A P y z).image (pathLabels x y z)

theorem labelsRecover {x y z w : ℤ} {p q : ℤ × ℤ}
    (he : pathLabels x y z p = pathLabels x y w q) : z=w ∧ p=q := by
  simp only [pathLabels,Prod.mk.injEq] at he
  exact ⟨by omega,Prod.ext (by omega) (by omega)⟩

theorem pathsSize {z : ℤ} (hz : z ∈ middle A P t T x y) (ht : 0 ≤ t) :
    t^2 ≤ ((pathsAt A P x y z).card:ℝ) := by
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have h₁ : t ≤ (common A P x z).card := le_of_not_gt
    (fun hw => hz' (mem_union_left _ (mem_filter.mpr ⟨hz,hw⟩)))
  have h₂ : t ≤ (common A P y z).card := le_of_not_gt
    (fun hw => hz' (mem_union_right _ (mem_filter.mpr ⟨hz,hw⟩)))
  have hi : Function.Injective (pathLabels x y z) := fun _ _ he => (labelsRecover he).2
  rw [pathsAt,card_image_of_injective _ hi,card_product,Nat.cast_mul,sq]
  exact mul_le_mul h₁ h₂ ht (Nat.cast_nonneg _)

-- For a fixed difference the two endpoints are fixed witnesses.
-- All length-four paths yield distinct quadruples of popular sums.
theorem manyPaths (hx : x ∈ core A P t T) (hy : y ∈ core A P t T) (ht : 0 ≤ t) :
    (T.card:ℝ)/2 * t^2 ≤ ((fiberOf (fourTerms P) alternateSum (x-y)).card:ℝ) := by
  let D := middle A P t T x y
  have hd : (↑D : Set ℤ).PairwiseDisjoint (pathsAt A P x y) := by
    intro z _ w _ hn
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨u,_,hu⟩ := mem_image.mp hp
    obtain ⟨v,_,hv⟩ := mem_image.mp hp'
    exact hn (labelsRecover (hu.trans hv.symm)).1
  have hs : D.biUnion (pathsAt A P x y) ⊆ fiberOf (fourTerms P) alternateSum (x-y) := by
    intro p hp
    obtain ⟨z,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp h
    simp only [mem_product,common,mem_filter] at hu
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu.1.2.1,hu.1.2.2⟩,
      mem_product.mpr ⟨hu.2.2.2,hu.2.2.1⟩⟩,?_⟩
    simp only [pathLabels,alternateSum]
    ring
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hs))
  rw [card_biUnion hd,Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_right (middleSize hx hy) (sq_nonneg t)).trans
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hz => pathsSize hz ht

theorem finalEstimate {n p d m δ : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hP : p ≤ n/δ) (hT : δ*n/2 ≤ m)
    (hh : d * (m/2 * (δ^2/32*n)^2) ≤ p^4) :
    d ≤ (4096/δ^9)*n := by
  let r := δ*n/4 * (δ^2/32*n)^2
  have hr : 0 < r := by unfold r;positivity
  apply le_of_mul_le_mul_right _ hr
  calc
    d*r ≤ d * (m/2 * (δ^2/32*n)^2) := by
      unfold r
      apply mul_le_mul_of_nonneg_left _ hd
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ p^4 := hh
    _ ≤ (n/δ)^4 := pow_le_pow_left₀ hp hP _
    _ = _ := by unfold r;field_simp;ring

theorem differenceBound (hA : A.Nonempty) (hδ : 0 < δ)
    (hT : δ*A.card/2 ≤ (T.card:ℝ)) :
    let B := core A (frequent A δ) (δ^2/32*A.card) T
    ((differenceSet B).card:ℝ) ≤ 4096/δ^9*A.card := by
  intro B
  let t := δ^2/32*A.card
  let P := frequent A δ
  have ht : 0 ≤ t := by unfold t;positivity
  have hh : ∀ d ∈ differenceSet B,
      (T.card:ℝ)/2*t^2 ≤ ((fiberOf (fourTerms P) alternateSum d).card:ℝ) := by
    intro d hd
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hd
    exact manyPaths (mem_product.mp hx).1 (mem_product.mp hx).2 ht
  have hv := manyFibers alternateSum hh
  have he : ((fourTerms P).card:ℝ) = (P.card:ℝ)^4 := by
    simp only [fourTerms,card_product,Nat.cast_mul]
    ring
  rw [he] at hv
  exact finalEstimate (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hδ (popularSize hA hδ) hT hv

theorem prove_claim_4 : Audit.A7277.claim_4 := by
  intro c hc
  let δ := c/2
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨δ/4,4096/δ^9,by positivity,by positivity,?_⟩
  intro A h
  rcases A.eq_empty_or_nonempty with he|ha
  · subst A
    exact ⟨∅,Subset.refl _,by simp,by simp [differenceSet]⟩
  have he := energyEdges ha hδ (by rwa [show 2*δ = c by unfold δ;ring])
  obtain ⟨T,hT,hsize,hf⟩ := chooseNeighborhood ha hδ he
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hh := coreBound (lt_of_lt_of_le (by positivity) hsize) hf
  exact ⟨core A (frequent A δ) (δ^2/32*A.card) T,(filter_subset _ _).trans hT,
    by linarith only [hh,hsize],differenceBound ha hδ hsize⟩

end Sub.S8289
