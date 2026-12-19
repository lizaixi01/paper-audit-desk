import Mathlib
import Audit.A6802

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7591

open Audit.A6802


open Audit.A6802

def neb3 : Fin 3 → Finset (Fin 3) := ![{1, 2}, {0}, {0}]

def prof3 : Fin 3 → Option (ℝ × Finset (Fin 3)) := ![none, some (1, {}), some (0, {})]

lemma neb3_zero : neb3 0 = {1, 2} := rfl
lemma neb3_one : neb3 1 = {0} := rfl
lemma neb3_two : neb3 2 = {0} := rfl
lemma prof3_zero : prof3 0 = none := rfl
lemma prof3_one : prof3 1 = some (1, {}) := rfl
lemma prof3_two : prof3 2 = some (0, {}) := rfl

lemma upd_zero : exUpdateVal prof3 2 2 0 = prof3 0 := by simp [exUpdateVal]
lemma upd_one : exUpdateVal prof3 2 2 1 = prof3 1 := by simp [exUpdateVal]
lemma upd_two : exUpdateVal prof3 2 2 2 = some (2, {}) := by simp [exUpdateVal, prof3_two]

lemma recv_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exReceived neb3 0 a 1 := by
  apply Relation.ReflTransGen.single
  exact Or.inl ⟨rfl, by simp [neb3_zero]⟩

lemma recv_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exReceived neb3 0 a 2 := by
  apply Relation.ReflTransGen.single
  exact Or.inl ⟨rfl, by simp [neb3_zero]⟩

lemma rw12 (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exReceivedWithout neb3 0 a 1 2 := by
  apply Relation.ReflTransGen.single
  exact ⟨by decide, by decide, Or.inl ⟨rfl, by simp [neb3_zero]⟩⟩

lemma rw21 (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exReceivedWithout neb3 0 a 2 1 := by
  apply Relation.ReflTransGen.single
  exact ⟨by decide, by decide, Or.inl ⟨rfl, by simp [neb3_zero]⟩⟩

lemma not_crit_zero_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 0 1 :=
  fun hc => hc.1 rfl

lemma not_crit_zero_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 0 2 :=
  fun hc => hc.1 rfl

lemma not_crit_one_zero (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 1 0 :=
  fun hc => hc.2.1 rfl

lemma not_crit_one_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 1 1 :=
  fun hc => hc.2.2.1 rfl

lemma not_crit_one_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 1 2 :=
  fun hc => hc.2.2.2.2.2.2 (rw12 a)

lemma not_crit_two_zero (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 2 0 :=
  fun hc => hc.2.1 rfl

lemma not_crit_two_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 2 1 :=
  fun hc => hc.2.2.2.2.2.2 (rw21 a)

lemma not_crit_two_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : ¬ exCritical neb3 0 a 2 2 :=
  fun hc => hc.2.2.1 rfl

lemma c4_exD_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exD neb3 0 a 1 = {1} := by
  ext j
  fin_cases j
  · simp [exD, not_crit_one_zero a]
  · simp [exD]
  · simp [exD, not_crit_one_two a]

lemma c4_exD_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exD neb3 0 a 2 = {2} := by
  ext j
  fin_cases j
  · simp [exD, not_crit_two_zero a]
  · simp [exD, not_crit_two_one a]
  · simp [exD]

lemma c4_exC_one (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exC neb3 0 a 1 = {1} := by
  ext j
  fin_cases j
  · simp [exC, not_crit_zero_one a]
  · simp [exC]
  · simp [exC, not_crit_two_one a]

lemma c4_exC_two (a : Fin 3 → Option (ℝ × Finset (Fin 3))) : exC neb3 0 a 2 = {2} := by
  ext j
  fin_cases j
  · simp [exC, not_crit_zero_two a]
  · simp [exC, not_crit_one_two a]
  · simp [exC]

lemma part_orig : exParticipants 0 prof3 = {1, 2} := by
  ext j
  fin_cases j <;> simp [exParticipants, prof3_one, prof3_two]

lemma part_upd : exParticipants 0 (exUpdateVal prof3 2 2) = {1, 2} := by
  ext j
  fin_cases j <;> simp [exParticipants, upd_one, upd_two, prof3_one]

lemma report_one : exReport prof3 1 = 1 := by simp [exReport, prof3_one]
lemma report_two : exReport prof3 2 = 0 := by simp [exReport, prof3_two]
lemma report_one_upd : exReport (exUpdateVal prof3 2 2) 1 = 1 := by simp [exReport, upd_one, prof3_one]
lemma report_two_upd : exReport (exUpdateVal prof3 2 2) 2 = 2 := by simp [exReport, upd_two]

lemma pickMaxNat_sing {n : ℕ} (f : Fin n → ℕ) (d : Fin n) : exPickMaxNat {d} f d = d := by
  rw [exPickMaxNat]
  split
  · next h => simpa using (Classical.choose_spec h).1
  · rfl

lemma pickMaxReal_eq {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} {d x : Fin n}
    (hx : x ∈ B) (hmax : ∀ y ∈ B, f y ≤ f x)
    (huniq : ∀ y ∈ B, (∀ z ∈ B, f z ≤ f y) → y = x) :
    exPickMaxReal B f d = x := by
  rw [exPickMaxReal]
  split
  · next h =>
      exact huniq (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2
  · next h => exact absurd ⟨x, hx, hmax⟩ h

lemma m_orig : exPickMaxReal (exParticipants 0 prof3) (fun i => exReport prof3 i) 0 = 1 := by
  apply pickMaxReal_eq
  · rw [part_orig]; simp
  · intro y hy
    rw [part_orig] at hy
    fin_cases y
    · simp at hy
    · simp [report_one]
    · simp [report_two, report_one]
  · intro y hy hall
    rw [part_orig] at hy
    fin_cases y
    · simp at hy
    · rfl
    · have h1 := hall 1 (by rw [part_orig]; simp)
      simp [report_one, report_two] at h1
      exact absurd h1 (by norm_num)

lemma m_upd : exPickMaxReal (exParticipants 0 (exUpdateVal prof3 2 2)) (fun i => exReport (exUpdateVal prof3 2 2) i) 0 = 2 := by
  apply pickMaxReal_eq
  · rw [part_upd]; simp
  · intro y hy
    rw [part_upd] at hy
    fin_cases y
    · simp at hy
    · simp [report_one_upd, report_two_upd]
    · simp [report_two_upd]
  · intro y hy hall
    rw [part_upd] at hy
    fin_cases y
    · simp at hy
    · have h2 := hall 2 (by rw [part_upd]; simp)
      simp [report_one_upd, report_two_upd] at h2
    · rfl

lemma cand_orig :
    (Finset.univ.filter (fun x =>
      x ∈ exC neb3 0 prof3 1 ∧ prof3 x ≠ none ∧
      (x = 1 ∨ exReport prof3 x = exVStar prof3 (exNegD 0 (exD neb3 0 prof3 (exNext neb3 0 prof3 1 x)))))) = {1} := by
  ext x
  fin_cases x
  · simp [c4_exC_one, prof3_zero]
  · simp [c4_exC_one, prof3_one]
  · simp [c4_exC_one]

lemma cand_upd :
    (Finset.univ.filter (fun x =>
      x ∈ exC neb3 0 (exUpdateVal prof3 2 2) 2 ∧ exUpdateVal prof3 2 2 x ≠ none ∧
      (x = 2 ∨ exReport (exUpdateVal prof3 2 2) x = exVStar (exUpdateVal prof3 2 2) (exNegD 0 (exD neb3 0 (exUpdateVal prof3 2 2) (exNext neb3 0 (exUpdateVal prof3 2 2) 2 x)))))) = {2} := by
  ext x
  fin_cases x
  · simp [c4_exC_two, upd_zero]
  · simp [c4_exC_two]
  · simp [c4_exC_two, upd_two]

lemma winner_orig : exWinner neb3 0 prof3 = 1 := by
  rw [exWinner, m_orig]
  simp only [cand_orig]
  exact pickMaxNat_sing _ 1

lemma winner_upd : exWinner neb3 0 (exUpdateVal prof3 2 2) = 2 := by
  rw [exWinner, m_upd]
  simp only [cand_upd]
  exact pickMaxNat_sing _ 2

lemma pay_orig : exPayIDM neb3 0 prof3 2 = 0 := by
  simp [exPayIDM, winner_orig, c4_exC_one]

lemma negD_two_upd : exNegD 0 (exD neb3 0 (exUpdateVal prof3 2 2) 2) = {1} := by
  ext j
  fin_cases j <;> simp [exNegD, c4_exD_two]

lemma vstar_singleton {n : ℕ} (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) :
    exVStar a {i} = if a i = none then 0 else exReport a i := by
  rw [exVStar]
  by_cases h : a i = none
  · have hf : ({i} : Finset (Fin n)).filter (fun j => a j ≠ none) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact fun hh => hh h
    rw [hf, if_pos h]
    rfl
  · have hf : ({i} : Finset (Fin n)).filter (fun j => a j ≠ none) = {i} := by
      rw [Finset.filter_eq_self]
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact h
    rw [hf, if_neg h]
    rfl

lemma vstar_one_upd : exVStar (exUpdateVal prof3 2 2) {1} = 1 := by
  rw [vstar_singleton]
  have hne : exUpdateVal prof3 2 2 1 ≠ none := by rw [upd_one]; exact Option.some_ne_none _
  simp [hne, exReport, upd_one, prof3_one]

lemma pay_upd : exPayIDM neb3 0 (exUpdateVal prof3 2 2) 2 = 1 := by
  simp [exPayIDM, winner_upd, negD_two_upd, vstar_one_upd]

lemma neb3_ok : ∀ i, i ∉ neb3 i ∧ neb3 i ≠ ∅ := by
  intro i
  fin_cases i <;> simp [neb3]

lemma feasible3 : exFeasible neb3 0 prof3 := by
  constructor
  · intro i hi hrecv
    fin_cases i
    · exact absurd rfl hi
    · exact absurd (recv_one prof3) hrecv
    · exact absurd (recv_two prof3) hrecv
  · intro i hi v r hvr
    fin_cases i <;> simp_all [prof3, neb3] <;> nlinarith

theorem refute_claim_4 : ¬ Audit.A6802.claim_4 := by
  intro h
  have hmain := h 3 0 neb3 neb3_ok prof3 feasible3 2 (by decide) 2 (by norm_num)
  rw [pay_upd, pay_orig] at hmain
  norm_num at hmain

open Audit.A6802

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma iterDiff_le_succ (init : Finset ι) (diff : ι → Finset ι) (n : ℕ) :
    iterDiff init diff n ⊆ iterDiff init diff (n + 1) :=
  Finset.subset_union_left

lemma iterDiff_mono (init : Finset ι) (diff : ι → Finset ι) : Monotone (iterDiff init diff) :=
  monotone_nat_of_le_succ (fun n => iterDiff_le_succ init diff n)

lemma reachSet_eq_iterDiff_card (init : Finset ι) (diff : ι → Finset ι) :
    reachSet init diff = iterDiff init diff (Fintype.card ι) := by
  apply Finset.Subset.antisymm
  · intro j hj
    rw [reachSet, Finset.mem_biUnion] at hj
    obtain ⟨n, hn, hjn⟩ := hj
    rw [Finset.mem_range] at hn
    exact iterDiff_mono init diff (Nat.le_of_lt_succ hn) hjn
  · intro j hj
    rw [reachSet, Finset.mem_biUnion]
    exact ⟨Fintype.card ι, Finset.mem_range.mpr (Nat.lt_succ_self _), hj⟩

lemma iterDiff_mono_diff {d1 d2 : ι → Finset ι} (h : ∀ y, d1 y ⊆ d2 y) (init : Finset ι) :
    ∀ n, iterDiff init d1 n ⊆ iterDiff init d2 n
  | 0 => Finset.Subset.refl _
  | n + 1 => by
      intro z hz
      rw [iterDiff, stepSet, Finset.mem_union] at hz
      rw [iterDiff, stepSet, Finset.mem_union]
      rcases hz with hz | hz
      · exact Or.inl (iterDiff_mono_diff h init n hz)
      · rw [Finset.mem_biUnion] at hz
        obtain ⟨y, hy, hzy⟩ := hz
        exact Or.inr (Finset.mem_biUnion.mpr ⟨y, iterDiff_mono_diff h init n hy, h y hzy⟩)

lemma reachSet_mono_diff {d1 d2 : ι → Finset ι} (h : ∀ y, d1 y ⊆ d2 y) (init : Finset ι) :
    reachSet init d1 ⊆ reachSet init d2 := by
  rw [reachSet_eq_iterDiff_card, reachSet_eq_iterDiff_card]
  exact iterDiff_mono_diff h init _

lemma iterDiff_update_subset_of_not_mem {init : Finset ι} {diff : ι → Finset ι} {x : ι}
    (hx : x ∉ reachSet init diff) :
    ∀ n ≤ Fintype.card ι, iterDiff init diff n ⊆ iterDiff init (Function.update diff x ∅) n ∪ {x}
  | 0, _ => by
      intro j hj
      exact Finset.mem_union.mpr (Or.inl hj)
  | n + 1, hle => by
      have ih := iterDiff_update_subset_of_not_mem hx n (Nat.le_of_succ_le hle)
      have hS : iterDiff init diff n ⊆ reachSet init diff := by
        intro j hj
        rw [reachSet, Finset.mem_biUnion]
        exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_succ_le hle)), hj⟩
      intro y hy
      rw [iterDiff, stepSet, Finset.mem_union] at hy
      rw [iterDiff, stepSet, Finset.mem_union]
      rcases hy with hy | hy
      · rcases Finset.mem_union.mp (ih hy) with hy' | hy'
        · exact Or.inl (Finset.mem_union.mpr (Or.inl hy'))
        · exact absurd (Finset.mem_singleton.mp hy' ▸ hS hy) hx
      · rw [Finset.mem_biUnion] at hy
        obtain ⟨z, hzS, hzy⟩ := hy
        have hzx : z ≠ x := fun e => hx (hS (e ▸ hzS))
        have hzT : z ∈ iterDiff init (Function.update diff x ∅) n := by
          rcases Finset.mem_union.mp (ih hzS) with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.mp h) hzx
        exact Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨z, hzT, by simpa [Function.update, hzx] using hzy⟩)))

lemma reachSet_update_of_not_mem {init : Finset ι} {diff : ι → Finset ι} {x : ι}
    (hx : x ∉ reachSet init diff) :
    reachSet init (Function.update diff x ∅) = reachSet init diff := by
  apply Finset.Subset.antisymm
  · exact reachSet_mono_diff (fun y => by
      by_cases hy : y = x
      · subst hy
        simp
      · simp [Function.update, hy]) init
  · intro j hj
    rw [reachSet_eq_iterDiff_card] at hj ⊢
    rcases Finset.mem_union.mp (iterDiff_update_subset_of_not_mem hx (Fintype.card ι) le_rfl hj) with h | h
    · exact h
    · have hx' : x ∉ iterDiff init diff (Fintype.card ι) :=
        fun hh => hx (by rwa [reachSet_eq_iterDiff_card])
      exact absurd (Finset.mem_singleton.mp h ▸ hj) hx'

lemma dSet_eq_singleton_of_not_mem {init : Finset ι} {diff : ι → Finset ι} {x : ι}
    (hx : x ∉ reachSet init diff) : dSet init diff x = {x} := by
  rw [dSet]
  apply Finset.Subset.antisymm
  · intro j hj
    rw [Finset.mem_filter] at hj
    rcases hj.2 with h | ⟨hreach, hnot⟩
    · exact Finset.mem_singleton.mpr h
    · rw [reachSet_update_of_not_mem hx] at hnot
      exact absurd hreach hnot
  · intro j hj
    rw [Finset.mem_singleton] at hj
    simp [dSet, hj]

lemma topVal_nonneg {S : Finset ι} {bid : ι → ℝ} (hbid : ∀ j, 0 ≤ bid j) : 0 ≤ topVal S bid := by
  rw [topVal]
  split
  · next h =>
      obtain ⟨j, hj⟩ := h
      exact le_trans (hbid j) (Finset.le_sup' bid hj)
  · exact le_rfl

lemma topVal_mono {S T : Finset ι} {bid : ι → ℝ} (hST : S ⊆ T) (hbid : ∀ j, 0 ≤ bid j) :
    topVal S bid ≤ topVal T bid := by
  rw [topVal, topVal]
  split
  · next hS =>
      split
      · next hT => exact Finset.sup'_le _ _ (fun y hy => Finset.le_sup' bid (hST hy))
      · next hT =>
          obtain ⟨j, hj⟩ := hS
          exact absurd ⟨j, hST hj⟩ hT
  · exact topVal_nonneg hbid

lemma seq_zero_mem_of_good {init : Finset ι} {diff : ι → Finset ι} {bid : ι → ℝ} {m : ι}
    {n : ℕ} {seq : ℕ → ι} (hgood : IdmSeqGood init diff bid m n seq) :
    seq 0 ∈ reachSet init diff := by
  have hn : 0 < n := hgood.1
  have hm : m ∈ reachSet init diff := hgood.2.2.1
  by_contra hx
  have hd : dSet init diff (seq 0) = {seq 0} := dSet_eq_singleton_of_not_mem hx
  have hmem : m ∈ dSet init diff (seq 0) := hgood.2.2.2.2.1 0 hn
  rw [hd, Finset.mem_singleton] at hmem
  exact hx (hmem ▸ hm)

lemma sum_range_telescope {α : Type*} [AddCommGroup α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel

lemma sum_pay_eq {init : Finset ι} {diff : ι → Finset ι} {bid : ι → ℝ} {m : ι}
    {n : ℕ} {seq : ℕ → ι} {wp : ℕ} {pay : ι → ℝ}
    (hgood : IdmSeqGood init diff bid m n seq) (hwin : IdmWinnerIdx init diff bid n seq wp)
    (hpay : IdmPayRel init diff bid seq wp pay) :
    ∑ i, pay i = topVal (reachSet init diff \ dSet init diff (seq 0)) bid := by
  have hwp : wp < n := hwin.1
  have hinj : ∀ k1 k2, k1 < n → k2 < n → seq k1 = seq k2 → k1 = k2 := hgood.2.2.2.2.2.2.1
  have hS : ∀ i, i ∉ (Finset.range (wp + 1)).image seq → pay i = 0 := by
    intro i hi
    have hnot : ∀ k, k ≤ wp → seq k ≠ i := by
      intro k hk hki
      exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hki⟩)
    rcases hpay i with ⟨hi1, -⟩ | ⟨k, hk, hki, -⟩ | ⟨-, hpi⟩
    · exact absurd hi1.symm (hnot wp le_rfl)
    · exact absurd hki (hnot k (le_of_lt hk))
    · exact hpi
  have hsum1 : ∑ i, pay i = ∑ i ∈ (Finset.range (wp + 1)).image seq, pay i :=
    (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hS x hx)).symm
  have hsum2 : ∑ i ∈ (Finset.range (wp + 1)).image seq, pay i =
      ∑ k ∈ Finset.range (wp + 1), pay (seq k) := by
    rw [Finset.sum_image]
    intro k1 hk1 k2 hk2 heq
    exact hinj k1 k2 (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk1)) hwp)
      (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk2)) hwp) heq
  have hsum3 : ∑ k ∈ Finset.range (wp + 1), pay (seq k) =
      (∑ k ∈ Finset.range wp, pay (seq k)) + pay (seq wp) :=
    Finset.sum_range_succ _ _
  have hpay_k : ∀ k, k < wp → pay (seq k) =
      topVal (reachSet init diff \ dSet init diff (seq k)) bid -
        topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid := by
    intro k hk
    have hkn : k < n := lt_trans hk hwp
    rcases hpay (seq k) with ⟨h1, h2⟩ | ⟨j, hj, hji, h2⟩ | ⟨h3, -⟩
    · exact absurd (hinj k wp hkn hwp h1) (Nat.ne_of_lt hk)
    · rw [h2, show j = k from hinj j k (lt_trans hj hwp) hkn hji]
    · exact absurd rfl (h3 k (le_of_lt hk))
  have hpay_wp : pay (seq wp) = topVal (reachSet init diff \ dSet init diff (seq wp)) bid := by
    rcases hpay (seq wp) with ⟨-, h2⟩ | ⟨j, hj, hji, -⟩ | ⟨h3, -⟩
    · exact h2
    · exact absurd (hinj j wp (lt_trans hj hwp) hwp hji) (Nat.ne_of_lt hj)
    · exact absurd rfl (h3 wp le_rfl)
  have hstep : ∑ k ∈ Finset.range wp, pay (seq k) =
      ∑ k ∈ Finset.range wp,
        (topVal (reachSet init diff \ dSet init diff (seq k)) bid -
          topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid) :=
    Finset.sum_congr rfl (fun k hk => hpay_k k (Finset.mem_range.mp hk))
  have htel : ∑ k ∈ Finset.range wp,
      (topVal (reachSet init diff \ dSet init diff (seq k)) bid -
        topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid) =
      topVal (reachSet init diff \ dSet init diff (seq 0)) bid -
        topVal (reachSet init diff \ dSet init diff (seq wp)) bid :=
    sum_range_telescope (fun k => topVal (reachSet init diff \ dSet init diff (seq k)) bid) wp
  rw [hsum1, hsum2, hsum3, hstep, htel, hpay_wp]
  ring

lemma exists_vcgWinner_spec (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ)
    (hR : (reachSet init diff).Nonempty) :
    ∃ w ∈ reachSet init diff, vcgWinner (reachSet init diff) bid = some w ∧
      bid w = topVal (reachSet init diff) bid := by
  have hspec := Classical.choose_spec (Finset.exists_max_image (reachSet init diff) bid hR)
  refine ⟨Classical.choose (Finset.exists_max_image (reachSet init diff) bid hR), hspec.1, ?_, ?_⟩
  · rw [vcgWinner, dif_pos hR]
  · rw [topVal, dif_pos hR]
    exact (le_antisymm (Finset.sup'_le _ _ (fun y hy => hspec.2 y hy)) (Finset.le_sup' bid hspec.1)).symm

lemma vcgAlloc_eq {init : Finset ι} {diff : ι → Finset ι} {bid : ι → ℝ} {w : ι}
    (hw : vcgWinner (reachSet init diff) bid = some w) (i : ι) :
    vcgAlloc init diff bid i = if i = w then 1 else 0 := by
  rw [vcgAlloc, hw]
  by_cases hi : i = w
  · simp [hi]
  · have hwi : ¬ w = i := fun h => hi h.symm
    simp [hi, hwi]

lemma sum_vcgPay_eq (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ)
    (hR : (reachSet init diff).Nonempty) :
    ∑ i, vcgPay init diff bid i =
      (∑ i ∈ reachSet init diff, topVal (reachSet init diff \ dSet init diff i) bid) -
        (((reachSet init diff).card : ℝ) - 1) * topVal (reachSet init diff) bid := by
  obtain ⟨w, hwR, hw, hbw⟩ := exists_vcgWinner_spec init diff bid hR
  have hsumR : ∑ i, vcgPay init diff bid i = ∑ i ∈ reachSet init diff, vcgPay init diff bid i :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [vcgPay]
      simp [hi])).symm
  rw [hsumR]
  have hstep : ∀ i ∈ reachSet init diff, vcgPay init diff bid i =
      topVal (reachSet init diff \ dSet init diff i) bid -
        (topVal (reachSet init diff) bid - vcgAlloc init diff bid i * bid i) := by
    intro i hi
    rw [vcgPay]
    simp [hi]
  rw [Finset.sum_congr rfl hstep]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  have halloc : ∑ i ∈ reachSet init diff, vcgAlloc init diff bid i * bid i =
      topVal (reachSet init diff) bid := by
    have h1 : ∀ i ∈ reachSet init diff, vcgAlloc init diff bid i * bid i =
        if w = i then bid i else 0 := by
      intro i _
      rw [vcgAlloc_eq hw i]
      by_cases hi : i = w
      · simp [hi]
      · have hwi : ¬ w = i := fun h => hi h.symm
        simp [hi, hwi]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos hwR, hbw]
  rw [halloc]
  ring

theorem prove_claim_7 : Audit.A6802.claim_7 := by
  intro ι instF instD init diff bid hbid hR n seq wp pay hdata hpay
  obtain ⟨m, hgood, hwin⟩ := hdata
  have hpayeq := sum_pay_eq hgood hwin hpay
  have hvcgeq := sum_vcgPay_eq init diff bid hR
  have hseq0 : seq 0 ∈ reachSet init diff := seq_zero_mem_of_good hgood
  have hbound :
      ∑ i ∈ reachSet init diff, topVal (reachSet init diff \ dSet init diff i) bid ≤
        topVal (reachSet init diff \ dSet init diff (seq 0)) bid +
          (((reachSet init diff).card : ℝ) - 1) * topVal (reachSet init diff) bid := by
    have hsplit :
        ∑ i ∈ reachSet init diff, topVal (reachSet init diff \ dSet init diff i) bid =
          topVal (reachSet init diff \ dSet init diff (seq 0)) bid +
            ∑ i ∈ (reachSet init diff).erase (seq 0),
              topVal (reachSet init diff \ dSet init diff i) bid := by
      rw [← Finset.add_sum_erase _ _ hseq0]
    have hle :
        ∑ i ∈ (reachSet init diff).erase (seq 0),
            topVal (reachSet init diff \ dSet init diff i) bid ≤
          (((reachSet init diff).card : ℝ) - 1) * topVal (reachSet init diff) bid := by
      have h1 :
          ∑ i ∈ (reachSet init diff).erase (seq 0),
              topVal (reachSet init diff \ dSet init diff i) bid ≤
            ∑ i ∈ (reachSet init diff).erase (seq 0), topVal (reachSet init diff) bid :=
        Finset.sum_le_sum (fun i _ => topVal_mono (Finset.sdiff_subset) hbid)
      have h2 :
          ∑ i ∈ (reachSet init diff).erase (seq 0), topVal (reachSet init diff) bid =
            (((reachSet init diff).erase (seq 0)).card : ℝ) * topVal (reachSet init diff) bid := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h2] at h1
      rwa [Finset.card_erase_of_mem hseq0, Nat.cast_sub (Finset.card_pos.mpr hR), Nat.cast_one] at h1
    rw [hsplit]
    linarith [hle]
  constructor
  · rw [hpayeq]
    exact topVal_nonneg hbid
  · rw [hpayeq, hvcgeq]
    linarith [hbound]

end Sub.S7591
