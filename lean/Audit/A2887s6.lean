import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s6

open scoped BigOperators InnerProductSpace

structure Partition (d n : ℕ) where
  length : Fin d → ℕ
  monotone_rows : Antitone length
  total_boxes : ∑ i : Fin d, length i = n

def rowStart {d n : ℕ} (P : Partition d n) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), P.length j

private theorem rowPosition_lt {d n : ℕ} (P : Partition d n)
    (i : Fin d) (c : Fin (P.length i)) : rowStart P i + c.val < n := by
  have hsub : Finset.univ.filter (fun j : Fin d => j < i) ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
  have hle : rowStart P i ≤ ∑ j ∈ Finset.univ.erase i, P.length j :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := P.length) hsub (fun _ _ _ => Nat.zero_le _)
  have hbound := Nat.add_le_add_right hle (P.length i)
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), P.total_boxes] at hbound
  exact lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _) hbound

private theorem rowEnd_le {d n : ℕ} (P : Partition d n) {i j : Fin d}
    (h : i < j) : rowStart P i + P.length i ≤ rowStart P j := by
  have hsub : insert i (Finset.univ.filter (fun r : Fin d => r < i)) ⊆
      Finset.univ.filter (fun r : Fin d => r < j) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with hri | hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,hri.symm ▸ h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,lt_trans (Finset.mem_filter.mp hr).2 h⟩
  have hnot : i ∉ Finset.univ.filter (fun r : Fin d => r < i) :=
    fun hi => (lt_irrefl i) (Finset.mem_filter.mp hi).2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := P.length) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hnot, add_comm (P.length i)] at hsum
  exact hsum

def labelBox {d n : ℕ} (P : Partition d n) (b : Σ i : Fin d, Fin (P.length i)) : Fin n :=
  ⟨rowStart P b.1 + b.2.val,rowPosition_lt P b.1 b.2⟩

private theorem labelBox_injective {d n : ℕ} (P : Partition d n) : Function.Injective (labelBox P) := by
  intro a b hab
  have hv : rowStart P a.1 + a.2.val = rowStart P b.1 + b.2.val := congrArg Fin.val hab
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · have hl := (Nat.add_lt_add_left a.2.isLt (rowStart P a.1)).trans_le (rowEnd_le P h)
    exact absurd hv (ne_of_lt (hl.trans_le (Nat.le_add_right _ _)))
  · rcases a with ⟨i,c⟩
    rcases b with ⟨j,e⟩
    change i=j at h
    subst j
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv)))
  · have hl := (Nat.add_lt_add_left b.2.isLt (rowStart P b.1)).trans_le (rowEnd_le P h)
    exact absurd hv.symm (ne_of_lt (hl.trans_le (Nat.le_add_right _ _)))

noncomputable def labeling {d n : ℕ} (P : Partition d n) :
    (Σ i : Fin d, Fin (P.length i)) ≃ Fin n :=
  Equiv.ofBijective (labelBox P) ((Fintype.bijective_iff_injective_and_card (labelBox P)).mpr
    ⟨labelBox_injective P, by
      rw [Fintype.card_sigma, Fintype.card_fin]
      calc
        (∑ i : Fin d, Fintype.card (Fin (P.length i))) = ∑ i : Fin d, P.length i :=
          Finset.sum_congr rfl (fun i _ => Fintype.card_fin (P.length i))
        _ = n := P.total_boxes⟩)

noncomputable def rowNumber {d n : ℕ} (P : Partition d n) (k : Fin n) : Fin d :=
  ((labeling P).symm k).1

noncomputable def columnNumber {d n : ℕ} (P : Partition d n) (k : Fin n) : ℕ :=
  ((labeling P).symm k).2.val

abbrev TensorSpace (d n : ℕ) := EuclideanSpace ℂ (Fin n → Fin d)

noncomputable def basisVector {d n : ℕ} (a : Fin n → Fin d) : TensorSpace d n :=
  EuclideanSpace.single a (1 : ℂ)

noncomputable def permutation {d n : ℕ} (s : Equiv.Perm (Fin n)) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  { toFun := fun v => WithLp.toLp 2 (fun a => v.ofLp (a ∘ s))
    map_add' := fun v w => by ext a; rfl
    map_smul' := fun c v => by ext a; rfl }

def rowPermutations {d n : ℕ} (P : Partition d n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {s | ∀ k : Fin n, rowNumber P (s k) = rowNumber P k}
  mul_mem' := fun {s t} hs ht k => by
    change rowNumber P (s (t k)) = rowNumber P k
    rw [hs (t k),ht k]
  one_mem' := fun k => rfl
  inv_mem' := fun {s} hs k => by
    have hh := hs (s.symm k)
    change rowNumber P (s (s.symm k)) = rowNumber P (s.symm k) at hh
    rw [s.apply_symm_apply k] at hh
    exact hh.symm

def columnPermutations {d n : ℕ} (P : Partition d n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {s | ∀ k : Fin n, columnNumber P (s k) = columnNumber P k}
  mul_mem' := fun {s t} hs ht k => by
    change columnNumber P (s (t k)) = columnNumber P k
    rw [hs (t k),ht k]
  one_mem' := fun k => rfl
  inv_mem' := fun {s} hs k => by
    have hh := hs (s.symm k)
    change columnNumber P (s (s.symm k)) = columnNumber P (s.symm k) at hh
    rw [s.apply_symm_apply k] at hh
    exact hh.symm

noncomputable instance {d n : ℕ} (P : Partition d n) :
    DecidablePred (· ∈ rowPermutations P) :=
  fun s => Fintype.decidableForallFintype (p := fun k : Fin n => rowNumber P (s k) = rowNumber P k)

noncomputable instance {d n : ℕ} (P : Partition d n) :
    DecidablePred (· ∈ columnPermutations P) :=
  fun s => Fintype.decidableForallFintype (p := fun k : Fin n => columnNumber P (s k) = columnNumber P k)

noncomputable def symmetrizeRows {d n : ℕ} (P : Partition d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ s : rowPermutations P, permutation s.val

noncomputable def antisymmetrizeColumns {d n : ℕ} (P : Partition d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ s : columnPermutations P, ((Equiv.Perm.sign s.val : ℤ) : ℂ) • permutation s.val

noncomputable def young {d n : ℕ} (P : Partition d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  (antisymmetrizeColumns P).comp (symmetrizeRows P)

def nextLength {d n : ℕ} (P : Partition d n) (i : Fin d) : ℕ :=
  if h : i.val+1 < d then P.length ⟨i.val+1,h⟩ else 0

def printedFactor {d n : ℕ} (P : Partition d n) : ℕ :=
  ∏ i : Fin d, (i.val+1)^(P.length i - nextLength P i)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d n : ℕ) (P : Partition d n), 1 ≤ d →
    ∀ a b : Fin n → Fin d,
      (printedFactor P : ℂ) * inner ℂ (symmetrizeRows P (basisVector a)) (young P (basisVector b)) =
        inner ℂ (young P (basisVector a)) (young P (basisVector b))

end Audit.A2887s6
