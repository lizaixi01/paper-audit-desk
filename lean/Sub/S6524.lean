import Mathlib
import Audit.A2373

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6524

/-
  Proof of Audit.A2373.claim_1:
  overpartitionCount n k marked m = kPartitionCount n k marked (m + (k - 1) * marked)
  for all k >= 1, marked, m, n, via explicit bijection on (S, U) pairs.
-/

def extractS (p : List (ℕ × Bool)) : Finset ℕ :=
  ((p.filter Prod.snd).map Prod.fst).toFinset

def extractU (p : List (ℕ × Bool)) : Multiset ℕ :=
  Multiset.ofList ((p.filter (fun x => !x.2)).map Prod.fst)

def buildList : ℕ → Finset ℕ → Multiset ℕ → List (ℕ × Bool)
  | 0, _, _ => []
  | m + 1, S, U =>
    let r := U.count (m + 1)
    if m + 1 ∈ S then
      (m + 1, true) :: (List.replicate r (m + 1, false) ++ buildList m S U)
    else
      List.replicate r (m + 1, false) ++ buildList m S U

lemma choices_bounds : ∀ M n p, p ∈ Audit.A2373.choices M n →
    ∀ x ∈ p, 1 ≤ x.1 ∧ x.1 ≤ M := by
  intro M
  induction M with
  | zero =>
    intro n p hp x hx
    unfold Audit.A2373.choices at hp
    split_ifs at hp <;> simp_all
  | succ m ih =>
    intro n p hp x hx
    unfold Audit.A2373.choices at hp
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨k, _, rfl⟩
    by_cases hk : k = 0
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at hpl
      have ⟨h1, h2⟩ := ih _ _ hpl x hx
      exact ⟨h1, by omega⟩
    · have hk' : (k == 0) = false := beq_false_of_ne hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hpl
      rcases hpl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := List.eq_of_mem_replicate hx; subst this; exact ⟨by omega, le_rfl⟩
        · have ⟨h1, h2⟩ := ih _ _ ht x hx; exact ⟨h1, by omega⟩
      · simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · exact ⟨by omega, le_rfl⟩
        · have := List.eq_of_mem_replicate hx; subst this; exact ⟨by omega, le_rfl⟩
        · have ⟨h1, h2⟩ := ih _ _ ht x hx; exact ⟨h1, by omega⟩

lemma filter_fst_replicate_append (v : ℕ) (b : Bool) (r : ℕ) (t : List (ℕ × Bool))
    (ht : ∀ x ∈ t, x.1 ≠ v) :
    ((List.replicate r (v, b) ++ t).filter (fun x => x.1 == v)).length = r := by
  rw [List.filter_append, List.length_append]
  have h1 : (List.replicate r (v, b)).filter (fun x => x.1 == v) = List.replicate r (v, b) := by
    rw [List.filter_eq_self]
    intro x hx; rw [List.eq_of_mem_replicate hx]; simp
  have h2 : t.filter (fun x => x.1 == v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; simp [ht x hx]
  rw [h1, h2, List.length_replicate]; simp

lemma choices_nodup : ∀ M n, (Audit.A2373.choices M n).Nodup := by
  intro M
  induction M with
  | zero =>
    intro n; unfold Audit.A2373.choices; split_ifs <;> simp
  | succ m ih =>
    intro n
    unfold Audit.A2373.choices
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨k, _, rfl⟩
      by_cases hk : k = 0
      · simp only [hk, beq_self_eq_true, ↓reduceIte]; exact ih _
      · have hk' : (k == 0) = false := beq_false_of_ne hk
        simp only [hk', Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · exact (ih _).map (fun _ _ h => List.append_cancel_left h)
        · exact (ih _).map (fun _ _ h => List.append_cancel_left (List.cons.inj h).2)
        · intro a ha b hb hab
          rw [List.mem_map] at ha hb
          rcases ha with ⟨t1, _, rfl⟩; rcases hb with ⟨t2, _, rfl⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp [List.replicate_succ] at hab
    · rw [List.pairwise_map]
      refine (List.nodup_range).pairwise_of_forall_ne fun k1 hk1 k2 hk2 hne => ?_
      intro a ha hb
      have hcnt : ∀ k, ∀ p ∈ (if k == 0 then Audit.A2373.choices m (n - k * (m + 1)) else
          ((Audit.A2373.choices m (n - k * (m + 1))).map fun t => List.replicate k (m + 1, false) ++ t) ++
          ((Audit.A2373.choices m (n - k * (m + 1))).map fun t =>
            (m + 1, true) :: (List.replicate (k - 1) (m + 1, false) ++ t))),
          (p.filter (fun x => x.1 == m + 1)).length = k := by
        intro k p hp
        by_cases hk : k = 0
        · simp only [hk, beq_self_eq_true, ↓reduceIte] at hp
          rw [hk, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; have := (choices_bounds m _ p hp x hx).2; simp; omega
        · have hk' : (k == 0) = false := beq_false_of_ne hk
          simp only [hk', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · exact filter_fst_replicate_append (m + 1) false k t (fun x hx => by
              have := (choices_bounds m _ t ht x hx).2; omega)
          · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
            rw [filter_fst_replicate_append (m + 1) false (k - 1) t (fun x hx => by
              have := (choices_bounds m _ t ht x hx).2; omega)]
            omega
      have h1 := hcnt k1 a ha
      have h2 := hcnt k2 a hb
      exact hne (h1.symm.trans h2)

lemma buildList_congr {M : ℕ} {S1 S2 : Finset ℕ} {U1 U2 : Multiset ℕ}
    (hS : ∀ v, 1 ≤ v → v ≤ M → (v ∈ S1 ↔ v ∈ S2))
    (hU : ∀ v, 1 ≤ v → v ≤ M → U1.count v = U2.count v) :
    buildList M S1 U1 = buildList M S2 U2 := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold buildList
    have h1 := hS (m + 1) (by omega) le_rfl
    have h2 := hU (m + 1) (by omega) le_rfl
    have hrec := ih (fun v hv1 hv2 => hS v hv1 (by omega)) (fun v hv1 hv2 => hU v hv1 (by omega))
    rw [h2, hrec]
    by_cases hm : m + 1 ∈ S1
    · rw [if_pos hm, if_pos (h1.mp hm)]
    · rw [if_neg hm, if_neg (fun h => hm (h1.mpr h))]

lemma multiset_sum_filter_ne (U : Multiset ℕ) (v : ℕ) :
    U.sum = U.count v * v + (U.filter (· ≠ v)).sum := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hav : a = v
    · subst hav
      rw [Multiset.sum_cons, Multiset.count_cons_self, Multiset.filter_cons_of_neg s (by simp)]
      linarith
    · rw [Multiset.sum_cons, Multiset.count_cons_of_ne (Ne.symm hav),
        Multiset.filter_cons_of_pos s hav, Multiset.sum_cons]
      linarith

lemma buildList_mem_choices : ∀ M n (S : Finset ℕ) (U : Multiset ℕ),
    (∀ v ∈ S, 1 ≤ v ∧ v ≤ M) → (∀ v ∈ U, 1 ≤ v ∧ v ≤ M) →
    S.sum id + U.sum = n → buildList M S U ∈ Audit.A2373.choices M n := by
  intro M
  induction M with
  | zero =>
    intro n S U hS hU hsum
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by have := hS v hv; omega
    have hU0 : U = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv => by have := hU v hv; omega
    subst hS0 hU0; simp at hsum; subst hsum; simp [buildList, Audit.A2373.choices]
  | succ m ih =>
    intro n S U hS hU hsum
    set r := U.count (m + 1)
    set S' := S.erase (m + 1)
    set U' := U.filter (· ≠ m + 1)
    have hS'_b : ∀ v ∈ S', 1 ≤ v ∧ v ≤ m := fun v hv => by
      have ⟨h1, h2⟩ := hS v (Finset.mem_of_mem_erase hv)
      have hne := Finset.ne_of_mem_erase hv
      exact ⟨h1, by omega⟩
    have hU'_b : ∀ v ∈ U', 1 ≤ v ∧ v ≤ m := fun v hv => by
      rcases Multiset.mem_filter.mp hv with ⟨hvm, hne⟩
      have ⟨h1, h2⟩ := hU v hvm
      exact ⟨h1, by omega⟩
    have hrec_eq : buildList m S U = buildList m S' U' := by
      refine buildList_congr (fun v _ hv2 => ?_) (fun v _ hv2 => ?_)
      · simp [S', show v ≠ m + 1 by omega]
      · simp [U', Multiset.count_filter, show v ≠ m + 1 by omega]
    have hU_sum := multiset_sum_filter_ne U (m + 1)
    unfold buildList Audit.A2373.choices
    rw [List.mem_flatten]
    by_cases hm : m + 1 ∈ S
    · rw [if_pos hm, hrec_eq]
      have hS_sum : S.sum id = (m + 1) + S'.sum id := by
        have := Finset.add_sum_erase S id hm; simpa [S'] using this.symm
      set k := r + 1
      have hk_tot : k * (m + 1) + (S'.sum id + U'.sum) = n := by
        have : r * (m + 1) + U'.sum = U.sum := hU_sum.symm
        dsimp only [k]; linarith
      have hk_sum : S'.sum id + U'.sum = n - k * (m + 1) := by omega
      have hk_mem : k ∈ List.range (n / (m + 1) + 1) := by
        rw [List.mem_range]
        have := (Nat.le_div_iff_mul_le (show 0 < m + 1 by omega)).mpr (show k * (m + 1) ≤ n by omega)
        omega
      refine ⟨_, List.mem_map.mpr ⟨k, hk_mem, rfl⟩, ?_⟩
      have hk0 : (k == 0) = false := beq_false_of_ne (by dsimp only [k]; omega)
      simp only [hk0, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      right
      refine ⟨buildList m S' U', ih _ S' U' hS'_b hU'_b hk_sum, ?_⟩
      simp [k, r]
    · rw [if_neg hm, hrec_eq]
      have hS_eq : S' = S := Finset.erase_eq_of_notMem hm
      have hr_tot : r * (m + 1) + (S'.sum id + U'.sum) = n := by
        rw [hS_eq]; have : r * (m + 1) + U'.sum = U.sum := hU_sum.symm; linarith
      have hr_sum : S'.sum id + U'.sum = n - r * (m + 1) := by omega
      have hr_mem : r ∈ List.range (n / (m + 1) + 1) := by
        rw [List.mem_range]
        have := (Nat.le_div_iff_mul_le (show 0 < m + 1 by omega)).mpr (show r * (m + 1) ≤ n by omega)
        omega
      refine ⟨_, List.mem_map.mpr ⟨r, hr_mem, rfl⟩, ?_⟩
      by_cases hr0 : r = 0
      · have hr0' : U.count (m + 1) = 0 := hr0
        simp only [hr0, hr0', beq_self_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append]
        have hr_sum0 : S'.sum id + U'.sum = n := by rw [hr0, zero_mul, Nat.sub_zero] at hr_sum; exact hr_sum
        exact ih _ S' U' hS'_b hU'_b (by simpa [hr0] using hr_sum0)
      · have hr0' : (r == 0) = false := beq_false_of_ne hr0
        simp only [hr0', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
        left
        exact ⟨buildList m S' U', ih _ S' U' hS'_b hU'_b hr_sum, rfl⟩

lemma choices_mem_extract : ∀ M n p, p ∈ Audit.A2373.choices M n →
    p = buildList M (extractS p) (extractU p) ∧
    (∀ v ∈ extractS p, 1 ≤ v ∧ v ≤ M) ∧
    (∀ v ∈ extractU p, 1 ≤ v ∧ v ≤ M) ∧
    (extractS p).sum id + (extractU p).sum = n := by
  intro M
  induction M with
  | zero =>
    intro n p hp
    unfold Audit.A2373.choices at hp
    by_cases hn : n = 0
    · subst hn; simp at hp; subst hp; simp [buildList, extractS, extractU]
    · have : (n == 0) = false := beq_false_of_ne hn; simp [this] at hp
  | succ m ih =>
    intro n p hp
    unfold Audit.A2373.choices at hp
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨k, hk, rfl⟩
    have hk_le : k * (m + 1) ≤ n := by
      rw [List.mem_range] at hk
      exact (Nat.le_div_iff_mul_le (show 0 < m + 1 by omega)).mp (by omega)
    by_cases hk0 : k = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte, zero_mul, Nat.sub_zero] at hpl
      have ⟨hp_eq, hS_b, hU_b, hsum⟩ := ih n p hpl
      have hmS : m + 1 ∉ extractS p := fun h => by have := (hS_b _ h).2; omega
      have hmU : (extractU p).count (m + 1) = 0 := Multiset.count_eq_zero.mpr fun h => by have := (hU_b _ h).2; omega
      refine ⟨?_, fun v hv => ⟨(hS_b v hv).1, by have := (hS_b v hv).2; omega⟩,
        fun v hv => ⟨(hU_b v hv).1, by have := (hU_b v hv).2; omega⟩, hsum⟩
      unfold buildList; rw [if_neg hmS, hmU, List.replicate_zero, List.nil_append]; exact hp_eq
    · have hk0' : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hpl
      rcases hpl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have ⟨ht_eq, hS_b, hU_b, hsum⟩ := ih (n - k * (m + 1)) t ht
        have hS_eq : extractS (List.replicate k (m + 1, false) ++ t) = extractS t := by
          unfold extractS
          have hf : (List.replicate k (m + 1, false)).filter Prod.snd = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp
          rw [List.filter_append, hf, List.nil_append]
        have hU_eq : extractU (List.replicate k (m + 1, false) ++ t) =
            Multiset.replicate k (m + 1) + extractU t := by
          unfold extractU
          have hf : (List.replicate k (m + 1, false)).filter (fun x => !x.2) =
              List.replicate k (m + 1, false) := by
            rw [List.filter_eq_self]; intro x hx; rw [List.eq_of_mem_replicate hx]; rfl
          rw [List.filter_append, hf, List.map_append, List.map_replicate, ← Multiset.coe_add]
          rfl
        have hmS : m + 1 ∉ extractS t := fun h => by have := (hS_b _ h).2; omega
        have hmU : (extractU t).count (m + 1) = 0 := Multiset.count_eq_zero.mpr fun h => by have := (hU_b _ h).2; omega
        rw [hS_eq, hU_eq]
        refine ⟨?_, fun v hv => ⟨(hS_b v hv).1, by have := (hS_b v hv).2; omega⟩, ?_, ?_⟩
        · unfold buildList
          rw [if_neg hmS, Multiset.count_add, Multiset.count_replicate_self, hmU, add_zero]
          have htail : t = buildList m (extractS t) (Multiset.replicate k (m + 1) + extractU t) := by
            refine ht_eq.trans (buildList_congr (fun _ _ _ => Iff.rfl) (fun v _ hv2 => ?_))
            rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
          exact congrArg (List.replicate k (m + 1, false) ++ ·) htail
        · intro v hv
          rcases Multiset.mem_add.mp hv with hv | hv
          · rw [Multiset.eq_of_mem_replicate hv]; exact ⟨by omega, le_rfl⟩
          · exact ⟨(hU_b v hv).1, by have := (hU_b v hv).2; omega⟩
        · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega
      · have ⟨ht_eq, hS_b, hU_b, hsum⟩ := ih (n - k * (m + 1)) t ht
        have hS_eq : extractS ((m + 1, true) :: (List.replicate (k - 1) (m + 1, false) ++ t)) =
            insert (m + 1) (extractS t) := by
          unfold extractS
          have hf : (List.replicate (k - 1) (m + 1, false)).filter Prod.snd = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp
          simp [List.filter_append, hf]
        have hU_eq : extractU ((m + 1, true) :: (List.replicate (k - 1) (m + 1, false) ++ t)) =
            Multiset.replicate (k - 1) (m + 1) + extractU t := by
          unfold extractU
          have hf : (List.replicate (k - 1) (m + 1, false)).filter (fun x => !x.2) =
              List.replicate (k - 1) (m + 1, false) := by
            rw [List.filter_eq_self]; intro x hx; rw [List.eq_of_mem_replicate hx]; rfl
          simp [List.filter_append, hf, List.map_append, List.map_replicate, ← Multiset.coe_add]
          rfl
        have hmS : m + 1 ∉ extractS t := fun h => by have := (hS_b _ h).2; omega
        have hmU : (extractU t).count (m + 1) = 0 := Multiset.count_eq_zero.mpr fun h => by have := (hU_b _ h).2; omega
        rw [hS_eq, hU_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold buildList
          rw [if_pos (Finset.mem_insert_self _ _), Multiset.count_add, Multiset.count_replicate_self, hmU, add_zero]
          have htail : t = buildList m (insert (m + 1) (extractS t)) (Multiset.replicate (k - 1) (m + 1) + extractU t) := by
            refine ht_eq.trans (buildList_congr (fun v _ hv2 => by simp [show v ≠ m + 1 by omega]) (fun v _ hv2 => ?_))
            rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
          exact congrArg (fun l => (m + 1, true) :: (List.replicate (k - 1) (m + 1, false) ++ l)) htail
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ⟨by omega, le_rfl⟩
          · exact ⟨(hS_b v hv).1, by have := (hS_b v hv).2; omega⟩
        · intro v hv
          rcases Multiset.mem_add.mp hv with hv | hv
          · rw [Multiset.eq_of_mem_replicate hv]; exact ⟨by omega, le_rfl⟩
          · exact ⟨(hU_b v hv).1, by have := (hU_b v hv).2; omega⟩
        · rw [Finset.sum_insert hmS, id_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          have h1 : (m + 1) + (k - 1) * (m + 1) = k * (m + 1) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [Nat.add_sub_cancel]; ring
          have h2 : (extractS t).sum id + (extractU t).sum + k * (m + 1) = n := by omega
          linarith

lemma buildList_extract_stats : ∀ M (S : Finset ℕ) (U : Multiset ℕ),
    (∀ v ∈ S, 1 ≤ v ∧ v ≤ M) → (∀ v ∈ U, 1 ≤ v ∧ v ≤ M) →
    extractS (buildList M S U) = S ∧
    extractU (buildList M S U) = U ∧
    (buildList M S U).length = S.card + U.card ∧
    ((buildList M S U).filter Prod.snd).length = S.card ∧
    (∀ v, 1 ≤ v → v ≤ M →
      ((buildList M S U).filter (fun x => x.1 == v)).length = (if v ∈ S then 1 else 0) + U.count v) := by
  intro M
  induction M with
  | zero =>
    intro S U hS hU
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by have := hS v hv; omega
    have hU0 : U = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv => by have := hU v hv; omega
    subst hS0 hU0; simp [buildList, extractS, extractU]
  | succ m ih =>
    intro S U hS hU
    set r := U.count (m + 1)
    set S' := S.erase (m + 1)
    set U' := U.filter (· ≠ m + 1)
    have hS'_b : ∀ v ∈ S', 1 ≤ v ∧ v ≤ m := fun v hv =>
      ⟨(hS v (Finset.mem_of_mem_erase hv)).1, by have := (hS v (Finset.mem_of_mem_erase hv)).2; have := Finset.ne_of_mem_erase hv; omega⟩
    have hU'_b : ∀ v ∈ U', 1 ≤ v ∧ v ≤ m := fun v hv =>
      ⟨(hU v (Multiset.mem_filter.mp hv).1).1, by have := (hU v (Multiset.mem_filter.mp hv).1).2; have := (Multiset.mem_filter.mp hv).2; omega⟩
    have hrec_eq : buildList m S U = buildList m S' U' :=
      buildList_congr (fun v _ hv2 => by simp [S', show v ≠ m + 1 by omega])
        (fun v _ hv2 => by simp [U', Multiset.count_filter, show v ≠ m + 1 by omega])
    have ⟨hES, hEU, hlen, hflt, hcnt⟩ := ih S' U' hS'_b hU'_b
    have hU_split : Multiset.replicate r (m + 1) + U' = U := by
      ext v
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hv : v = m + 1
      · subst hv; simp [r]
      · simp [hv, Ne.symm hv]
    have hU_card : r + U'.card = U.card := by
      have := congrArg Multiset.card hU_split; simpa using this
    have hrep_S : (List.replicate r (m + 1, false)).filter Prod.snd = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp
    have hrep_U : (List.replicate r (m + 1, false)).filter (fun x => !x.2) = List.replicate r (m + 1, false) := by
      rw [List.filter_eq_self]; intro x hx; rw [List.eq_of_mem_replicate hx]; rfl
    unfold buildList
    rw [hrec_eq, show U.count (m + 1) = r from rfl]
    by_cases hm : m + 1 ∈ S
    · rw [if_pos hm]
      have hS_ins : insert (m + 1) S' = S := Finset.insert_erase hm
      have hS_card : 1 + S'.card = S.card := by
        have := Finset.card_erase_of_mem hm; have := Finset.card_pos.mpr ⟨m + 1, hm⟩; dsimp only [S']; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold extractS at hES ⊢; simp [List.filter_append, hrep_S, hES, hS_ins]
      · unfold extractU at hEU ⊢
        simp [List.filter_append, hrep_U, List.map_append, List.map_replicate, ← Multiset.coe_add, hEU]
        exact hU_split
      · simp [hlen]; omega
      · simp [List.filter_append, hrep_S, hflt]; omega
      · intro v hv1 hv2
        by_cases hvm : v = m + 1
        · subst hvm
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons, if_pos hm]
          rw [filter_fst_replicate_append (m + 1) false r (buildList m S' U') (fun x hx => by
            have := (choices_bounds m (S'.sum id + U'.sum) _ (buildList_mem_choices m _ S' U' hS'_b hU'_b rfl) x hx).2
            omega)]
          omega
        · have hne_b : ((m + 1) == v) = false := beq_false_of_ne (Ne.symm hvm)
          have hrep_0 : (List.replicate r (m + 1, false)).filter (fun x => x.1 == v) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp [hne_b]
          simp only [List.filter_cons, hne_b, Bool.false_eq_true, ↓reduceIte, List.filter_append, hrep_0, List.nil_append]
          rw [hcnt v hv1 (by omega)]
          simp [S', U', hvm, Multiset.count_filter]
    · rw [if_neg hm]
      have hS_eq : S' = S := Finset.erase_eq_of_notMem hm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold extractS at hES ⊢; rw [← hS_eq]; simp [List.filter_append, hrep_S, hES]
      · unfold extractU at hEU ⊢
        simp [List.filter_append, hrep_U, List.map_append, List.map_replicate, ← Multiset.coe_add, hEU]
        exact hU_split
      · rw [← hS_eq]; simp [hlen]; omega
      · rw [← hS_eq]; simp [List.filter_append, hrep_S, hflt]
      · intro v hv1 hv2
        by_cases hvm : v = m + 1
        · subst hvm
          rw [if_neg hm, zero_add]
          exact filter_fst_replicate_append (m + 1) false r (buildList m S' U') (fun x hx => by
            have := (choices_bounds m (S'.sum id + U'.sum) _ (buildList_mem_choices m _ S' U' hS'_b hU'_b rfl) x hx).2
            omega)
        · have hne_b : ((m + 1) == v) = false := beq_false_of_ne (Ne.symm hvm)
          have hrep_0 : (List.replicate r (m + 1, false)).filter (fun x => x.1 == v) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp [hne_b]
          simp only [List.filter_append, hrep_0, List.nil_append]
          rw [hcnt v hv1 (by omega)]
          simp [S', U', hvm, Multiset.count_filter]

lemma all_bar_iff (p : List (ℕ × Bool)) (P : ℕ → Bool) :
    (p.all fun (v, bar) => !bar || P v) = true ↔ ∀ v ∈ extractS p, P v = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Prod.forall, extractS,
    List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · intro h v hv
    rcases hv with ⟨⟨v', b⟩, ⟨hm, hb⟩, rfl⟩
    rcases h v' b hm with h0 | hP
    · simp_all
    · exact hP
  · intro h v b hm
    cases b
    · left; rfl
    · right; exact h v ⟨(v, true), ⟨hm, rfl⟩, rfl⟩

theorem solution : Audit.A2373.claim_1 := by
  intro k marked m n hk
  unfold Audit.A2373.overpartitionCount Audit.A2373.kPartitionCount
  set L1 := (Audit.A2373.choices n n).filter fun p =>
    (p.all fun (v, bar) => !bar || v % k == 0) &&
      (p.filter Prod.snd).length == marked && p.length == m
  set L2 := (Audit.A2373.choices n n).filter fun p =>
    (p.all fun (v, bar) => !bar || (p.filter fun x => x.1 == v).length >= k) &&
      (p.filter Prod.snd).length == marked && p.length == m + (k - 1) * marked
  have hnd1 : L1.Nodup := (choices_nodup n n).filter _
  have hnd2 : L2.Nodup := (choices_nodup n n).filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  let phi : List (ℕ × Bool) → List (ℕ × Bool) := fun p =>
    let S' := (extractS p).image (· / k)
    let U' := extractU p + (k - 1) • S'.val
    buildList n S' U'
  let psi : List (ℕ × Bool) → List (ℕ × Bool) := fun q =>
    let S := (extractS q).image (k * ·)
    let U := extractU q - (k - 1) • (extractS q).val
    buildList n S U
  have hphi_mem : ∀ p ∈ L1.toFinset, phi p ∈ L2.toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp ⊢
    rcases hp with ⟨hp_ch, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hdiv_b, hmk⟩, hlen⟩
    have hdiv : ∀ v ∈ extractS p, v % k = 0 := fun v hv => by
      have := (all_bar_iff p (fun v => v % k == 0)).mp hdiv_b v hv
      exact beq_iff_eq.mp this
    have ⟨hp_eq, hS_b, hU_b, hsum⟩ := choices_mem_extract n n p hp_ch
    have ⟨_, _, hlen_eq, hmk_eq, _⟩ := buildList_extract_stats n (extractS p) (extractU p) hS_b hU_b
    rw [← hp_eq] at hlen_eq hmk_eq
    set S := extractS p; set U := extractU p
    set S' := S.image (· / k)
    set U' := U + (k - 1) • S'.val
    have hinj : Set.InjOn (· / k) (S : Set ℕ) := fun a ha b hb hab => by
      dsimp only at hab
      have ha' := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv a ha))
      have hb' := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv b hb))
      rw [← ha', ← hb', hab]
    have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hinj
    have hS'_sum : k * S'.sum id = S.sum id := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv v hv))
    have hS'_b : ∀ r ∈ S', 1 ≤ r ∧ r ≤ n := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
      have ⟨hv1, hvn⟩ := hS_b v hv
      have hdv := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv v hv))
      have hr1 : 1 ≤ v / k := by
        by_contra h
        have h0 : v / k = 0 := Nat.eq_zero_of_not_pos h
        rw [h0, mul_zero] at hdv; omega
      exact ⟨hr1, le_trans (Nat.div_le_self v k) hvn⟩
    have hU'_b : ∀ u ∈ U', 1 ≤ u ∧ u ≤ n := fun u hu => by
      rcases Multiset.mem_add.mp hu with hu | hu
      · exact hU_b u hu
      · exact hS'_b u (Finset.mem_def.mpr (Multiset.mem_of_mem_nsmul hu))
    have hsum' : S'.sum id + U'.sum = n := by
      have hns : ((k - 1) • S'.val).sum = (k - 1) * S'.sum id := by
        rw [Multiset.sum_nsmul, smul_eq_mul]
        change (k - 1) * S'.val.sum = (k - 1) * (S'.val.map id).sum
        simp
      rw [Multiset.sum_add, hns]
      have : S'.sum id + (k - 1) * S'.sum id = k * S'.sum id := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have hch' : phi p ∈ Audit.A2373.choices n n := buildList_mem_choices n n S' U' hS'_b hU'_b hsum'
    have ⟨hES', hEU', hlen', hmk', hcnt'⟩ := buildList_extract_stats n S' U' hS'_b hU'_b
    refine ⟨hch', ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, by change ((buildList n S' U').filter Prod.snd).length = marked; omega⟩, ?_⟩
    · rw [all_bar_iff (phi p) (fun v => decide (((phi p).filter fun x => x.1 == v).length ≥ k))]
      intro r hr
      change r ∈ extractS (buildList n S' U') at hr
      rw [hES'] at hr
      have ⟨hr1, hrn⟩ := hS'_b r hr
      rw [decide_eq_true_eq]
      change ((buildList n S' U').filter (fun x => x.1 == r)).length ≥ k
      rw [hcnt' r hr1 hrn, if_pos hr]
      have hc : (k - 1) ≤ U'.count r := by
        rw [Multiset.count_add, Multiset.count_nsmul, Multiset.nodup_iff_count_eq_one.mp S'.nodup r hr, mul_one]
        omega
      omega
    · change (buildList n S' U').length = m + (k - 1) * marked
      have hU'_card : U'.card = U.card + (k - 1) * S'.card := by
        rw [Multiset.card_add, Multiset.card_nsmul]; rfl
      have hmk_S' : S'.card = marked := by omega
      rw [hmk_S'] at hU'_card
      omega
  have hpsi_mem : ∀ q ∈ L2.toFinset, psi q ∈ L1.toFinset := by
    intro q hq
    rw [List.mem_toFinset, List.mem_filter] at hq ⊢
    rcases hq with ⟨hq_ch, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hk_b, hmk⟩, hlen⟩
    have ⟨hq_eq, hS'_b, hU'_b, hsum'⟩ := choices_mem_extract n n q hq_ch
    have ⟨_, _, hlen_eq, hmk_eq, hcnt_eq⟩ := buildList_extract_stats n (extractS q) (extractU q) hS'_b hU'_b
    rw [← hq_eq] at hlen_eq hmk_eq hcnt_eq
    set S' := extractS q; set U' := extractU q
    have hcnt_ge : ∀ r ∈ S', k - 1 ≤ U'.count r := fun r hr => by
      have h1 := (all_bar_iff q (fun v => decide ((q.filter fun x => x.1 == v).length ≥ k))).mp hk_b r hr
      have h2 : k ≤ (q.filter fun x => x.1 == r).length := of_decide_eq_true h1
      rw [hcnt_eq r (hS'_b r hr).1 (hS'_b r hr).2, if_pos hr] at h2
      omega
    have hle_U' : (k - 1) • S'.val ≤ U' := by
      rw [Multiset.le_iff_count]
      intro r
      rw [Multiset.count_nsmul]
      by_cases hr : r ∈ S'
      · rw [Multiset.nodup_iff_count_eq_one.mp S'.nodup r hr, mul_one]; exact hcnt_ge r hr
      · rw [Multiset.count_eq_zero.mpr hr, mul_zero]; exact Nat.zero_le _
    set S := S'.image (k * ·)
    set U := U' - (k - 1) • S'.val
    have hinj : Set.InjOn (k * ·) (S' : Set ℕ) := fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
    have hS_card : S.card = S'.card := Finset.card_image_of_injOn hinj
    have hS_sum : S.sum id = k * S'.sum id := by
      rw [Finset.sum_image hinj, Finset.mul_sum]; rfl
    have hU'_split : U + (k - 1) • S'.val = U' := tsub_add_cancel_of_le hle_U'
    have hsum : S.sum id + U.sum = n := by
      have h1 := congrArg Multiset.sum hU'_split
      rw [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul] at h1
      have h2 : S'.sum id + (k - 1) * S'.sum id = k * S'.sum id := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have hval : S'.val.sum = S'.sum id := by
        change S'.val.sum = (S'.val.map id).sum
        simp
      rw [hval] at h1
      omega
    have hS_b : ∀ v ∈ S, 1 ≤ v ∧ v ≤ n := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
      have ⟨hr1, _⟩ := hS'_b r hr
      have h1 : 1 ≤ k * r := Nat.mul_pos (by omega) (by omega)
      have h2 : k * r ≤ S.sum id := by
        have hmem : k * r ∈ S := Finset.mem_image.mpr ⟨r, hr, rfl⟩
        simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hU_b : ∀ u ∈ U, 1 ≤ u ∧ u ≤ n := fun u hu => hU'_b u (Multiset.mem_of_le (Multiset.sub_le_self _ _) hu)
    have hch : psi q ∈ Audit.A2373.choices n n := buildList_mem_choices n n S U hS_b hU_b hsum
    have ⟨hES, _, hlen_p, hmk_p, _⟩ := buildList_extract_stats n S U hS_b hU_b
    refine ⟨hch, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, by change ((buildList n S U).filter Prod.snd).length = marked; omega⟩, ?_⟩
    · rw [all_bar_iff (psi q) (fun v => v % k == 0)]
      intro v hv
      change v ∈ extractS (buildList n S U) at hv
      rw [hES] at hv
      rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      simp [Nat.mul_mod_right]
    · change (buildList n S U).length = m
      have hU_card : U.card + (k - 1) * S'.card = U'.card := by
        have := congrArg Multiset.card hU'_split
        rw [Multiset.card_add, Multiset.card_nsmul] at this
        exact this
      have hmk_S' : S'.card = marked := by omega
      rw [hmk_S'] at hU_card
      omega
  refine Finset.card_bij (fun p _ => phi p) hphi_mem ?_ ?_
  · intro p1 hp1 p2 hp2 heq
    have hinv : ∀ p ∈ L1.toFinset, psi (phi p) = p := by
      intro p hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      rcases hp with ⟨hp_ch, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hdiv : ∀ v ∈ extractS p, v % k = 0 := fun v hv =>
        beq_iff_eq.mp ((all_bar_iff p (fun v => v % k == 0)).mp hcond.1.1 v hv)
      have ⟨hp_eq, hS_b, hU_b, _⟩ := choices_mem_extract n n p hp_ch
      set S := extractS p; set U := extractU p
      set S' := S.image (· / k); set U' := U + (k - 1) • S'.val
      have hS'_b : ∀ r ∈ S', 1 ≤ r ∧ r ≤ n := fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
        have ⟨hv1, hvn⟩ := hS_b v hv
        have hdv := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv v hv))
        have hr1 : 1 ≤ v / k := by
          by_contra h
          have h0 : v / k = 0 := Nat.eq_zero_of_not_pos h
          rw [h0, mul_zero] at hdv; omega
        exact ⟨hr1, le_trans (Nat.div_le_self v k) hvn⟩
      have hU'_b : ∀ u ∈ U', 1 ≤ u ∧ u ≤ n := fun u hu => by
        rcases Multiset.mem_add.mp hu with hu | hu
        · exact hU_b u hu
        · exact hS'_b u (Finset.mem_def.mpr (Multiset.mem_of_mem_nsmul hu))
      have ⟨hES', hEU', _, _, _⟩ := buildList_extract_stats n S' U' hS'_b hU'_b
      dsimp only [psi, phi]
      change buildList n ((extractS (buildList n S' U')).image (k * ·))
        (extractU (buildList n S' U') - (k - 1) • (extractS (buildList n S' U')).val) = p
      rw [hES', hEU']
      have hS_back : S'.image (k * ·) = S := by
        ext v; simp only [S', Finset.mem_image]
        constructor
        · rintro ⟨r, ⟨w, hw, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv w hw))]
        · intro hv
          exact ⟨v / k, ⟨v, hv, rfl⟩, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdiv v hv))⟩
      have hU_back : U' - (k - 1) • S'.val = U := add_tsub_cancel_right U ((k - 1) • S'.val)
      rw [hS_back, hU_back, ← hp_eq]
    rw [← hinv p1 hp1, ← hinv p2 hp2, heq]
  · intro q hq
    refine ⟨psi q, hpsi_mem q hq, ?_⟩
    rw [List.mem_toFinset, List.mem_filter] at hq
    rcases hq with ⟨hq_ch, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have ⟨hq_eq, hS'_b, hU'_b, hsum'⟩ := choices_mem_extract n n q hq_ch
    have ⟨_, _, _, _, hcnt_eq⟩ := buildList_extract_stats n (extractS q) (extractU q) hS'_b hU'_b
    rw [← hq_eq] at hcnt_eq
    set S' := extractS q; set U' := extractU q
    have hcnt_ge : ∀ r ∈ S', k - 1 ≤ U'.count r := fun r hr => by
      have h1 := (all_bar_iff q (fun v => decide ((q.filter fun x => x.1 == v).length ≥ k))).mp hcond.1.1 r hr
      have h2 : k ≤ (q.filter fun x => x.1 == r).length := of_decide_eq_true h1
      rw [hcnt_eq r (hS'_b r hr).1 (hS'_b r hr).2, if_pos hr] at h2
      omega
    have hle_U' : (k - 1) • S'.val ≤ U' := by
      rw [Multiset.le_iff_count]; intro r; rw [Multiset.count_nsmul]
      by_cases hr : r ∈ S'
      · rw [Multiset.nodup_iff_count_eq_one.mp S'.nodup r hr, mul_one]; exact hcnt_ge r hr
      · rw [Multiset.count_eq_zero.mpr hr, mul_zero]; exact Nat.zero_le _
    set S := S'.image (k * ·); set U := U' - (k - 1) • S'.val
    have hU'_split : U + (k - 1) • S'.val = U' := tsub_add_cancel_of_le hle_U'
    have hS_sum : S.sum id = k * S'.sum id := by
      rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab), Finset.mul_sum]; rfl
    have hsum : S.sum id + U.sum = n := by
      have h1 := congrArg Multiset.sum hU'_split
      rw [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul] at h1
      have h2 : S'.sum id + (k - 1) * S'.sum id = k * S'.sum id := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have hval : S'.val.sum = S'.sum id := by
        change S'.val.sum = (S'.val.map id).sum
        simp
      rw [hval] at h1
      omega
    have hS_b : ∀ v ∈ S, 1 ≤ v ∧ v ≤ n := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
      have ⟨hr1, _⟩ := hS'_b r hr
      have h1 : 1 ≤ k * r := Nat.mul_pos (by omega) (by omega)
      have h2 : k * r ≤ S.sum id := by
        simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      omega
    have hU_b : ∀ u ∈ U, 1 ≤ u ∧ u ≤ n := fun u hu => hU'_b u (Multiset.mem_of_le (Multiset.sub_le_self _ _) hu)
    have ⟨hES, hEU, _, _, _⟩ := buildList_extract_stats n S U hS_b hU_b
    dsimp only [phi, psi]
    change buildList n ((extractS (buildList n S U)).image (· / k))
      (extractU (buildList n S U) + (k - 1) • ((extractS (buildList n S U)).image (· / k)).val) = q
    rw [hES, hEU]
    have hS'_back : S.image (· / k) = S' := by
      ext r; simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r', hr', rfl⟩, rfl⟩; rwa [Nat.mul_div_cancel_left r' (by omega)]
      · intro hr; exact ⟨k * r, ⟨r, hr, rfl⟩, Nat.mul_div_cancel_left r (by omega)⟩
    rw [hS'_back, hU'_split, ← hq_eq]

end Sub.S6524
