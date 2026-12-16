import Audit.A5082
import Audit.A5082s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5155

open Audit.A5082
open Audit.A5082s12 (Ranking agreement strictResults extremes)

private theorem tally {n m : ℕ} (P : Fin m → Ranking n) (r : Ranking n) :
    2 * kemenyObj P r + 2 * (agreement P r : ℝ) =
    ∑ _ : Fin m, ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1 := by
  let a := fun (t : Fin m) (i j : Fin n) =>
    if r i < r j ∧ P t i < P t j then (1 : ℝ) else 0
  have ha : (agreement P r : ℝ) = ∑ t, ∑ i, ∑ j, a t i j := by
    simp [agreement, a]
  rw [ha, two_mul (∑ t, ∑ i, ∑ j, a t i j)]
  unfold kemenyObj
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hs : (∑ i, ∑ j, a t i j) = ∑ i, ∑ j, a t j i := Finset.sum_comm
  rw [congrArg (fun b => (∑ i, ∑ j, a t i j) + b) hs]
  unfold kemenyDist
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [permRanking, a]
  have hr := r.injective.ne hij
  have hp := (P t).injective.ne hij
  simp only [permRanking, ite_eq_right hij, binarySign, sub_nonneg, Nat.cast_le, ← Fin.le_def, a]
  rcases lt_or_gt_of_ne hr with hr|hr <;> rcases lt_or_gt_of_ne hp with hp|hp <;>
    norm_num [hr, hp, hr.not_ge, hp.not_ge, hr.le, hp.le, hr.not_gt, hp.not_gt]

private theorem rowTotal {n : ℕ} (r : Ranking n) (i : Fin n) :
    (∑ j, permRanking r i j) = 2 * ((r i).val : ℝ) + 1 - n := by
  let g := fun j : Fin n => (if j < r i then (2 : ℝ) else 0) +
    (if j = r i then 1 else 0) - 1
  have he : ∀ j, permRanking r i j = g (r j) := by
    intro j
    by_cases h : i = j
    · subst j
      simp [g, permRanking]
    have h' := r.injective.ne h
    simp only [g, permRanking, ite_eq_right h, ite_eq_right (Ne.symm h'), binarySign, sub_nonneg,
      Nat.cast_le, ← Fin.le_def]
    rcases lt_or_gt_of_ne h' with a|a <;> norm_num [a, a.le, a.not_ge, a.not_gt]
  simp_rw [he]
  rw [Equiv.sum_comp r g]
  have hf : Finset.univ.filter (fun j => j < r i) = Finset.Iio (r i) := by ext; simp
  simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, hf]
  simp [Fin.card_Iio]
  <;> ring

private theorem bTotal {n m : ℕ} (P : Fin m → Ranking n) (i : Fin n) :
    bordaScore P i = (m : ℝ) * (n - 1 : ℝ) - 2 * (↑(∑ t, (P t i).val) : ℝ) := by
  unfold bordaScore
  simp_rw [rowTotal]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  <;> ring

private theorem profileMatch {n m : ℕ} (P : Fin m → Ranking n) (k b : Ranking n) :
    ((∀ r, r ≠ k → kemenyObj P k < kemenyObj P r) ∧
    (∀ i j, b i < b j ↔ bordaScore P j < bordaScore P i)) ↔ strictResults P k b := by
  unfold strictResults
  apply and_congr
  · refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [← Nat.cast_lt (α := ℝ)]
    constructor <;> intro h <;> linarith [tally P k, tally P r]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [bTotal, bTotal, ← Nat.cast_lt (α := ℝ) (m := ∑ t, (P t i).val)]
    exact iff_congr Iff.rfl (by constructor <;> intro h <;> linarith)

private theorem endMatch {n : ℕ} (hn : 2 ≤ n) (k b : Ranking n) :
    b (k.symm ⟨0, by omega⟩) < b (k.symm ⟨n-1, by omega⟩) ↔ extremes k b := by
  let lo : Fin n := ⟨0, by omega⟩
  let hi : Fin n := ⟨n-1, by omega⟩
  have h₁ : ∀ i, k i ≤ k (k.symm hi) := by
    intro i
    rw [Equiv.apply_symm_apply]
    exact Fin.le_def.mpr (by simp [hi]; omega)
  have h₂ : ∀ i, k (k.symm lo) ≤ k i := by
    intro i
    rw [Equiv.apply_symm_apply]
    exact Fin.le_def.mpr (Nat.zero_le _)
  constructor
  · intro h i j ha hb
    rw [k.injective (le_antisymm (h₁ i) (ha _)), k.injective (le_antisymm (hb _) (h₂ j))]
    exact h
  · exact fun h => h _ _ h₁ h₂

theorem solution : Audit.A5082.claim_12 ↔ Audit.A5082s12.claim_1 := by
  constructor
  · rintro ⟨ha,hb⟩ n hn k b
    constructor
    · rintro ⟨m,hm,P,hP⟩
      obtain ⟨h₁,h₂⟩ := (profileMatch P k b).mpr hP
      obtain ⟨u,v⟩ := ha n m hn hm P k b h₁ h₂
      exact ⟨(endMatch hn k b).mp u, (endMatch hn b k).mp v⟩
    · rintro ⟨u,v⟩
      obtain ⟨m,hm,P,hP⟩ := hb n hn k b ((endMatch hn k b).mpr u) ((endMatch hn b k).mpr v)
      exact ⟨m,hm,P,(profileMatch P k b).mp hP⟩
  · intro h
    constructor
    · intro n m hn hm P k b ha hb
      obtain ⟨u,v⟩ := (h n hn k b).mp ⟨m,hm,P,(profileMatch P k b).mp ⟨ha,hb⟩⟩
      exact ⟨(endMatch hn k b).mpr u, (endMatch hn b k).mpr v⟩
    · intro n hn k b
      dsimp only
      intro u v
      obtain ⟨m,hm,P,hP⟩ := (h n hn k b).mpr ⟨(endMatch hn k b).mp u, (endMatch hn b k).mp v⟩
      exact ⟨m,hm,P,(profileMatch P k b).mpr hP⟩

end Sub.S5155
