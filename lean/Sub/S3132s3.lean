import Mathlib
import Audit.A3132
import Audit.A3132s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s3

open Audit.A3132 Audit.A3132s3 Equiv Equiv.Perm Finset

private theorem noOne {n : ℕ} (s : Perm (Fin n)) : 1 ∉ s.cycleType := by
  intro h
  exact (lt_irrefl 1) (one_lt_of_mem_cycleType h)

private theorem counts {n : ℕ} (s : Perm (Fin n)) (i : ℕ) :
    (permPartition s).parts.count i = cycCount n s i := by
  change (s.cycleType + Multiset.replicate (n - s.support.card) 1).count i = _
  rw [Multiset.count_add,Multiset.count_replicate,cycCount]
  by_cases e : i = 1
  · subst i
    simp only [Multiset.count_eq_zero_of_notMem (noOne s),ite_true,zero_add]
    have u : s.support = univ.filter (fun x => ¬s x = x) := by
      ext x
      simp
    have le := card_filter_add_card_filter_not (s := univ) (fun x => s x = x)
    rw [u]
    rw [card_univ,Fintype.card_fin] at le
    omega
  · simp [e,Ne.symm e]

private theorem realise {n : ℕ} (p : Nat.Partition n) :
    ∃ s : Perm (Fin n), permPartition s = p := by
  let m := p.parts.filter (fun i => i ≠ 1)
  have split : m + Multiset.replicate (p.parts.count 1) 1 = p.parts := by
    apply Multiset.ext.mpr
    intro i
    rw [Multiset.count_add,Multiset.count_replicate]
    by_cases e : i = 1 <;> simp [m,Multiset.count_filter,e,Ne.symm]
  have w := congrArg Multiset.sum split
  rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one,p.parts_sum] at w
  have t : ∀ a ∈ m, 2 ≤ a := by
    intro a ha
    obtain ⟨mem,ne⟩ := Multiset.mem_filter.mp ha
    have pos := p.parts_pos mem
    omega
  obtain ⟨s,g⟩ := (exists_with_cycleType_iff (Fin n) (m := m)).mpr
    ⟨by rw [Fintype.card_fin];omega,t⟩
  refine ⟨s,Nat.Partition.ext ?_⟩
  change s.cycleType + Multiset.replicate (n - s.support.card) 1 = p.parts
  rw [← sum_cycleType s,g,show n - m.sum = p.parts.count 1 by omega,split]

private theorem bounded {n : ℕ} (p : Nat.Partition n) :
    ∀ i, i ∉ Icc 1 n → p.parts.count i = 0 := by
  intro i hi
  apply Multiset.count_eq_zero_of_notMem
  exact fun e => hi (mem_Icc.mpr ⟨p.parts_pos e,Nat.Partition.le_of_mem_parts e⟩)

private theorem weight {n : ℕ} (p : Nat.Partition n) :
    (∑ i ∈ Icc 1 n, i * p.parts.count i) = n := by
  have fin : p.parts.toFinset ⊆ Icc 1 n := fun i h =>
    mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp h),
      Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp h)⟩
  have e := p.parts_sum
  rw [Finset.sum_multiset_count] at e
  rw [← sum_subset fin]
  · simpa only [smul_eq_mul,mul_comm] using e
  · intro x _ hx
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hx),mul_zero]

private theorem cycEq {n : ℕ} (s t : Perm (Fin n)) :
    permPartition t = permPartition s ↔ IsConj s t := by
  rw [isConj_iff_cycleType_eq]
  constructor
  · intro e
    apply Multiset.ext.mpr
    intro i
    by_cases h : i = 1
    · rw [h,Multiset.count_eq_zero_of_notMem (noOne s), Multiset.count_eq_zero_of_notMem (noOne t)]
    · have z := congrArg (fun p : Nat.Partition n => p.parts.count i) e.symm
      simpa only [counts,cycCount,ite_eq_right_iff,h,ite_false] using z
  · intro e
    apply Nat.Partition.ext
    change t.cycleType + Multiset.replicate (n - t.support.card) 1 =
      s.cycleType + Multiset.replicate (n - s.support.card) 1
    rw [← sum_cycleType t,← sum_cycleType s,e]

private def family {n : ℕ} (p : Nat.Partition n) : Finset (Perm (Fin n)) :=
  univ.filter (fun t => permPartition t = p)

private def commuting {n : ℕ} (s : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter (fun t => t*s = s*t)

private theorem splitClass {n : ℕ} (s : Perm (Fin n)) :
    (family (permPartition s)).card * (commuting s).card = n.factorial := by
  have base := card_isConj_mul_eq s
  rw [← nat_card_centralizer, Fintype.card_fin] at base
  have a : Nat.card {h : Perm (Fin n) | IsConj s h} = (family (permPartition s)).card := by
    rw [Nat.card_coe_set_eq,← Set.ncard_coe_finset]
    congr 1
    ext t
    simp [family,cycEq]
  have b : Nat.card (Subgroup.centralizer ({s} : Set (Perm (Fin n)))) = (commuting s).card := by
    rw [← Set.ncard_coe_finset,← Nat.card_coe_set_eq]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    simp only [Subgroup.mem_centralizer_singleton_iff,commuting,mem_coe,mem_filter,mem_univ,true_and]
    rfl
  rwa [a,b] at base

private theorem asSet {n : ℕ} (p : Nat.Partition n) :
    conjClassCycleType n (fun i => p.parts.count i) = ↑(family p) := by
  ext s
  simp only [conjClassCycleType,Set.mem_setOf_eq,family,mem_coe,mem_filter,mem_univ,true_and,
    Nat.Partition.ext_iff,Multiset.ext,counts]

private theorem commuteCard {n : ℕ} (s : Perm (Fin n)) :
    Set.ncard {t : Perm (Fin n) | t*s = s*t} = (commuting s).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t
  simp [commuting]

private theorem divides {n : ℕ} (s : Perm (Fin n)) (w : ℕ) (e : (commuting s).card = w) :
    w ∣ n.factorial := by
  have b := splitClass s
  rw [e,mul_comm] at b
  exact ⟨_,b.symm⟩

theorem solution : Audit.A3132.claim_3 ↔ Audit.A3132s3.claim_1 := by
  constructor
  · intro h n p _ _ s hs
    have e : p = fun i => (permPartition s).parts.count i := by
      funext i
      rw [counts]
      exact (hs i).symm
    rw [e,asSet,Set.ncard_coe_finset,commuteCard]
    obtain ⟨a,b⟩ := h n (permPartition s)
    have t : (commuting s).card = symP n (permPartition s) :=
      b s (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    refine ⟨?_, t⟩
    change (family (permPartition s)).card = n.factorial / symP n (permPartition s)
    apply (Nat.cast_injective (R := ℚ))
    rw [Nat.cast_div_charZero (divides s _ t)]
    exact a
  · intro h n p
    obtain ⟨s,rfl⟩ := realise p
    let P := permPartition s
    have data := h n (fun i => P.parts.count i) (weight P) (bounded P)
    rw [asSet,Set.ncard_coe_finset] at data
    have d : (family P).card = n.factorial / symP n P ∧ (commuting s).card = symP n P := by
      have r := data s (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      rw [commuteCard] at r
      exact r
    refine ⟨?_,?_⟩
    · change ((family P).card : ℚ) = _ / (symP n P : ℚ)
      rw [d.1,Nat.cast_div_charZero (divides s _ d.2)]
    · intro a ha
      exact (commuteCard a).symm.trans (data a ha).2

end Sub.S3132s3
