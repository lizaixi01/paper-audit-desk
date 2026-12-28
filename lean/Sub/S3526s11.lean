import Mathlib
import Audit.A3526
import Audit.A3526s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s11

open Audit.A3526 Audit.A3526s11 Finset
open scoped Classical

private def shift (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro i j e; exact Fin.ext (Nat.succ.inj e)

private theorem ground (n : ℕ) : Icc 1 n = (univ.map (shift n)) := by
  ext i
  rw [mem_Icc,mem_map]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨Nat.succ_pos _,v.isLt⟩

private def part (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  (mapEmbedding (shift n)).toEmbedding

private def fam (n : ℕ) : Finset (Finset (Fin n)) ↪ Finset (Finset ℕ) :=
  (mapEmbedding (part n)).toEmbedding

private theorem pieces (n k : ℕ) :
    kSubsets n k = (univ.powersetCard k).map (part n) := by
  rw [kSubsets,ground,powersetCard_map]
  rfl

private def shiftSeq (m l t : ℕ) : Sample m l t ↪ (Fin t → Finset ℕ) where
  toFun B i := part m (B i)
  inj' := by
    intro p q eq
    funext i
    exact (part m).injective (congrFun eq i)

private theorem lifted (m l t : ℕ) :
    tMatchingSpace m l t = (MatchingSamples m l t).map (shiftSeq m l t) := by
  ext B
  rw [tMatchingSpace,mem_filter,Fintype.mem_piFinset,mem_map]
  constructor
  · rintro ⟨sub,dis⟩
    have matchB (i : Fin t) : ∃ A, A ∈ (univ : Finset (Fin m)).powersetCard l ∧
        part m A = B i := by
      have h := sub i
      rwa [pieces,mem_map] at h
    choose A ok eq using matchB
    refine ⟨A,mem_filter.mpr ⟨mem_univ _,fun i => (mem_powersetCard.mp (ok i)).2,?_⟩,
      funext eq⟩
    intro i j ne
    have d := dis i j ne
    rw [← eq i,← eq j] at d
    exact disjoint_iff_inter_eq_empty.mp ((disjoint_map (shift m)).mp d)
  · rintro ⟨A,h,rfl⟩
    obtain ⟨ok,dis⟩ := (mem_filter.mp h).2
    constructor
    · intro i
      rw [pieces,mem_map]
      exact ⟨A i,mem_powersetCard.mpr ⟨subset_univ _,ok i⟩,rfl⟩
    · exact fun i j ne => (disjoint_map (shift m)).mpr (disjoint_iff_inter_eq_empty.mpr (dis i j ne))

private theorem centered {α : Type} (Ω : Finset α) (X Y : α → ℝ) :
    unifCov Ω X Y = unifExp Ω (fun x => X x * Y x) - unifExp Ω X * unifExp Ω Y := by
  by_cases h : Ω = ∅
  · subst Ω
    simp [unifCov, unifExp]
  have p : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  unfold unifCov unifExp
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  field_simp
  ring

private theorem cov (m l t : ℕ) (G : Finset (Finset (Fin m))) (i j : Fin t) :
    unifCov (tMatchingSpace m l t) (etaInd (fam m G) i) (etaInd (fam m G) j) =
      MatchingCovariance m l t G i j := by
  have ind (x : Sample m l t) (i : Fin t) :
      etaInd (fam m G) i (shiftSeq m l t x) = η m l t G i x := by
    unfold etaInd η
    change (if part m (x i) ∈ G.map (part m) then (1:ℝ) else 0) = _
    simp only [mem_map']
  rw [centered,lifted]
  simp only [unifExp,sum_map,card_map,ind,MatchingCovariance,MatchingMean]

private theorem power (m l : ℕ) :
    (univ : Finset (Finset (Fin m))).filter (fun A => A.card = l) =
    univ.powersetCard l := by
  ext
  simp [mem_powersetCard]

theorem solution : Audit.A3526.claim_11 ↔ Audit.A3526s11.claim_1 := by
  constructor
  · intro h m l t hn G sub
    dsimp only
    intro i j ne
    rw [power] at sub
    have inc : fam m G ⊆ kSubsets m l := by
      rw [pieces]
      exact map_subset_map.mpr sub
    have z := h m l t hn _ inc i j ne
    rw [cov] at z
    have c : (fam m G).card = G.card := card_map _
    rwa [c] at z
  · intro h m l t hn F sub
    dsimp only
    intro i j ne
    rw [pieces,subset_map_iff] at sub
    obtain ⟨G,sub,rfl⟩ := sub
    have hf := h m l t hn G (by rwa [power]) i j ne
    rw [card_map]
    rw [← cov] at hf
    exact hf

end Sub.S3526s11
