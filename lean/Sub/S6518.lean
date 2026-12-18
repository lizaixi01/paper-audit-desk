import Mathlib
import Audit.A2419

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6518

-- Proof of Audit.A2419.claim_1 (Matsunaga's Bell number identity via signed Stirling & singleton-block decomposition)

private def betaN (k : ℕ) : ℕ :=
  ((Audit.A2419.blockHistories k).filter (fun row => row.all (fun x => decide (1 < x)))).length

private def descFact (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => descFact x k * (x - (k : ℤ))

private lemma signedStirling_zero_right (n : ℕ) (hn : 1 ≤ n) :
    Audit.A2419.signedStirling n 0 = 0 := by
  cases n with
  | zero => omega
  | succ m => rfl

private lemma signedStirling_eq_zero_of_lt : ∀ (n k : ℕ), n < k →
    Audit.A2419.signedStirling n k = 0
  | 0, k, hk => by
    cases k with
    | zero => omega
    | succ m => rfl
  | n + 1, 0, hk => by omega
  | n + 1, k + 1, hk => by
    simp only [Audit.A2419.signedStirling]
    rw [signedStirling_eq_zero_of_lt n k (by omega),
      signedStirling_eq_zero_of_lt n (k + 1) (by omega)]
    ring

private lemma sum_signedStirling (x : ℤ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range (k + 1), Audit.A2419.signedStirling k j * x ^ j = descFact x k
  | 0 => by simp [Audit.A2419.signedStirling, descFact]
  | k + 1 => by
    rw [Finset.sum_range_succ']
    simp only [signedStirling_zero_right (k + 1) (by omega), zero_mul, add_zero]
    simp only [Audit.A2419.signedStirling, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ Finset.range (k + 1), Audit.A2419.signedStirling k j * x ^ (j + 1) =
        descFact x k * x := by
      rw [← sum_signedStirling x k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    have h2 : ∑ j ∈ Finset.range (k + 1),
        (k : ℤ) * Audit.A2419.signedStirling k (j + 1) * x ^ (j + 1) =
        (k : ℤ) * descFact x k := by
      cases k with
      | zero => simp [descFact]
      | succ m =>
        have hshift : ∑ j ∈ Finset.range (m + 2),
            Audit.A2419.signedStirling (m + 1) (j + 1) * x ^ (j + 1) =
            ∑ j ∈ Finset.range (m + 2), Audit.A2419.signedStirling (m + 1) j * x ^ j := by
          rw [Finset.sum_range_succ (fun j => Audit.A2419.signedStirling (m + 1) (j + 1) * x ^ (j + 1)) (m + 1)]
          rw [signedStirling_eq_zero_of_lt (m + 1) (m + 2) (by omega), zero_mul, add_zero]
          rw [Finset.sum_range_succ' (fun j => Audit.A2419.signedStirling (m + 1) j * x ^ j) (m + 1)]
          rw [signedStirling_zero_right (m + 1) (by omega), zero_mul, add_zero]
        calc ∑ j ∈ Finset.range (m + 2), ((m + 1 : ℕ) : ℤ) * Audit.A2419.signedStirling (m + 1) (j + 1) * x ^ (j + 1)
            = ((m + 1 : ℕ) : ℤ) * ∑ j ∈ Finset.range (m + 2), Audit.A2419.signedStirling (m + 1) (j + 1) * x ^ (j + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ((m + 1 : ℕ) : ℤ) * descFact x (m + 1) := by rw [hshift, sum_signedStirling x (m + 1)]
    rw [h1, h2, descFact]
    ring

private lemma descFact_mul_factorial (n : ℕ) : ∀ k : ℕ, k ≤ n →
    descFact (n : ℤ) k * ((n - k).factorial : ℤ) = (n.factorial : ℤ)
  | 0, _ => by simp [descFact]
  | k + 1, hk => by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have ih := descFact_mul_factorial n k (by omega)
    rw [descFact, mul_assoc]
    have hstep : ((n : ℤ) - (k : ℤ)) * ((n - (k + 1)).factorial : ℤ) = ((n - k).factorial : ℤ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      have : ((n - (k + 1) : ℕ) : ℤ) + 1 = (n : ℤ) - (k : ℤ) := by omega
      rw [this]
    rw [hstep, ih]

private lemma descFact_eq_choose_mul_factorial {n k : ℕ} (hk : k ≤ n) :
    descFact (n : ℤ) k = (n.choose k : ℤ) * (k.factorial : ℤ) := by
  have h1 := descFact_mul_factorial n k hk
  have h2 : ((n.choose k : ℤ) * (k.factorial : ℤ)) * ((n - k).factorial : ℤ) = (n.factorial : ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hne : ((n - k).factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma sum_signedStirling_range {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range n, Audit.A2419.signedStirling k (j + 1) * (n : ℤ) ^ (j + 1) =
      (n.choose k : ℤ) * (k.factorial : ℤ) := by
  have hsub : Finset.range k ⊆ Finset.range n := Finset.range_mono hkn
  have hsum_eq : ∑ j ∈ Finset.range n, Audit.A2419.signedStirling k (j + 1) * (n : ℤ) ^ (j + 1) =
      ∑ j ∈ Finset.range k, Audit.A2419.signedStirling k (j + 1) * (n : ℤ) ^ (j + 1) := by
    symm
    apply Finset.sum_subset hsub
    intro j _ hjk
    simp only [Finset.mem_range] at hjk
    rw [signedStirling_eq_zero_of_lt k (j + 1) (by omega), zero_mul]
  rw [hsum_eq]
  have hfull := sum_signedStirling (n : ℤ) k
  rw [Finset.sum_range_succ', signedStirling_zero_right k hk1, zero_mul, add_zero] at hfull
  rw [hfull, descFact_eq_choose_mul_factorial hkn]

private lemma matsunaga_eq_sum : ∀ (n j : ℕ), 1 ≤ j →
    Audit.A2419.matsunaga n j =
      ∑ k ∈ Finset.Icc 2 n, ((n.factorial / k.factorial : ℕ) : ℤ) *
        (betaN k : ℤ) * Audit.A2419.signedStirling k j
  | 0, j, _ => by simp [Audit.A2419.matsunaga]
  | 1, j, _ => by simp [Audit.A2419.matsunaga]
  | n + 2, j, hj => by
    by_cases hjn : n + 2 < j
    · have hl : Audit.A2419.matsunaga (n + 2) j = 0 := by
        simp [Audit.A2419.matsunaga, hjn]
      rw [hl]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn := (Finset.mem_Icc.mp hk).2
      rw [signedStirling_eq_zero_of_lt k j (by omega), mul_zero]
    · have hl : Audit.A2419.matsunaga (n + 2) j =
          ((n + 2 : ℕ) : ℤ) * Audit.A2419.matsunaga (n + 1) j +
            (betaN (n + 2) : ℤ) * Audit.A2419.signedStirling (n + 2) j := by
        have hne0 : j ≠ 0 := by omega
        simp [Audit.A2419.matsunaga, hne0, hjn, betaN]
      rw [hl, matsunaga_eq_sum (n + 1) j hj]
      have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
      congr 1
      · rw [Nat.div_self (Nat.factorial_pos (n + 2))]; simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
        have hdvd : k.factorial ∣ (n + 1).factorial := Nat.factorial_dvd_factorial hkn
        have hdiv : (n + 2) * ((n + 1).factorial / k.factorial) = (n + 2).factorial / k.factorial := by
          symm; rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
        have hdivZ : ((n + 2 : ℕ) : ℤ) * (((n + 1).factorial / k.factorial : ℕ) : ℤ) =
            (((n + 2).factorial / k.factorial : ℕ) : ℤ) := by exact_mod_cast hdiv
        rw [← mul_assoc, ← mul_assoc, hdivZ]

private lemma list_sum_range_eq_finset_sum {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma algebraic_reduction {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℤ) +
      ((List.range n).map (fun j : ℕ => Audit.A2419.matsunaga n (j + 1) * (n : ℤ) ^ (j + 1))).sum =
    (n.factorial : ℤ) * (∑ k ∈ Finset.range (n + 1), (n.choose k * betaN k : ℕ) : ℤ) := by
  rw [list_sum_range_eq_finset_sum]
  have hsum : ∑ j ∈ Finset.range n, Audit.A2419.matsunaga n (j + 1) * (n : ℤ) ^ (j + 1) =
      (n.factorial : ℤ) * ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℤ) * (betaN k : ℤ) := by
    have h1 : ∀ j ∈ Finset.range n,
        Audit.A2419.matsunaga n (j + 1) * (n : ℤ) ^ (j + 1) =
        ∑ k ∈ Finset.Icc 2 n, ((n.factorial / k.factorial : ℕ) : ℤ) * (betaN k : ℤ) *
          (Audit.A2419.signedStirling k (j + 1) * (n : ℤ) ^ (j + 1)) := by
      intro j _
      rw [matsunaga_eq_sum n (j + 1) (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.mul_sum, sum_signedStirling_range (by omega) hkn]
    have hfac : (n.factorial / k.factorial) * k.factorial = n.factorial :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkn)
    have hfacZ : (((n.factorial / k.factorial : ℕ) : ℤ) * (k.factorial : ℤ)) = (n.factorial : ℤ) := by
      exact_mod_cast hfac
    calc (((n.factorial / k.factorial : ℕ) : ℤ) * (betaN k : ℤ)) *
            ((n.choose k : ℤ) * (k.factorial : ℤ))
        = ((((n.factorial / k.factorial : ℕ) : ℤ) * (k.factorial : ℤ)) *
            ((n.choose k : ℤ) * (betaN k : ℤ))) := by ring
      _ = (n.factorial : ℤ) * ((n.choose k : ℤ) * (betaN k : ℤ)) := by rw [hfacZ]
  rw [hsum]
  have hb0 : betaN 0 = 1 := by decide
  have hb1 : betaN 1 = 0 := by decide
  have hsplit : (∑ k ∈ Finset.range (n + 1), (n.choose k * betaN k : ℕ) : ℤ) =
      1 + ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℤ) * (betaN k : ℤ) := by
    push_cast
    rcases n with _ | m
    · omega
    · rw [Finset.sum_range_succ', Nat.choose_zero_right, hb0, Nat.cast_one, mul_one]
      cases m with
      | zero => simp [hb1]
      | succ m' =>
        rw [Finset.sum_range_succ', Nat.choose_one_right, hb1, Nat.cast_zero, mul_zero, add_zero]
        have hIcc : Finset.Icc 2 (m' + 2) = (Finset.range (m' + 1)).image (· + 2) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h2, hm⟩ => ⟨k - 2, by omega, by omega⟩, fun ⟨a, ha, heq⟩ => by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega), add_comm]
  rw [hsplit]
  ring

-- Combinatorial part: bijection between blockHistories n and set partitions of Fin n

private def partHistories : (n : ℕ) → List (List (Finset (Fin n)))
  | 0 => [[]]
  | n + 1 => (partHistories n).flatMap fun blocks =>
      let lifted := blocks.map fun B => B.map Fin.castSuccEmb
      ({Fin.last n} :: lifted) ::
        (List.range lifted.length).map fun idx => lifted.modify idx (insert (Fin.last n))

private def isPartition {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

private lemma fin_cases_last {n : ℕ} (x : Fin (n + 1)) :
    x = Fin.last n ∨ ∃ y : Fin n, Fin.castSucc y = x := by
  by_cases h : x = Fin.last n
  · exact Or.inl h
  · have hlt : x.val < n := by
      have := x.isLt
      have hne : x.val ≠ n := fun hv => h (Fin.ext hv)
      omega
    exact Or.inr ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩

private lemma nodup_getElem_inj {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

private lemma partHistories_map_card : ∀ n : ℕ,
    (partHistories n).map (fun blocks => blocks.map Finset.card) =
      Audit.A2419.blockHistories n
  | 0 => rfl
  | n + 1 => by
    simp only [partHistories, Audit.A2419.blockHistories, List.map_flatMap]
    rw [← partHistories_map_card n, List.flatMap_map]
    congr 1
    funext blocks
    simp only [List.map_cons, List.map_map, Function.comp_def, Finset.card_singleton,
      Finset.card_map, List.length_map]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    have hmod : ∀ (l : List (Finset (Fin n))) (k : ℕ),
        ((l.map (fun B => B.map Fin.castSuccEmb)).modify k (insert (Fin.last n))).map Finset.card =
        (l.map Finset.card).modify k (· + 1) := by
      intro l k
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_modify]
      split_ifs
      · have hi : i < l.length := by simpa using hi1
        have hnot : Fin.last n ∉ l[i].map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro a _ h; exact Fin.castSucc_ne_last a h
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
      · rw [Finset.card_map]
    exact hmod blocks idx

private lemma blockHistories_length (n : ℕ) :
    (Audit.A2419.blockHistories n).length = (partHistories n).length := by
  rw [← partHistories_map_card n, List.length_map]

private lemma betaN_eq_partHistories (n : ℕ) :
    betaN n = ((partHistories n).filter
      (fun blocks => blocks.all (fun B => decide (1 < B.card)))).length := by
  unfold betaN
  rw [← partHistories_map_card n, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun blocks _ => ?_
  simp [List.all_map, Function.comp_def]

private lemma mem_partHistories_nodup_and_part : ∀ (n : ℕ) (blocks : List (Finset (Fin n))),
    blocks ∈ partHistories n →
      blocks.Nodup ∧ isPartition blocks.toFinset
  | 0, blocks, h => by
    simp only [partHistories, List.mem_singleton] at h
    subst h
    refine ⟨List.nodup_nil, fun B hB => by simp at hB, by simp, ?_⟩
    ext x; exact Fin.elim0 x
  | n + 1, blocks, h => by
    simp only [partHistories, List.mem_flatMap] at h
    obtain ⟨bs, hbs, hmem⟩ := h
    obtain ⟨hnodup, hne, hdisj, hcov⟩ := mem_partHistories_nodup_and_part n bs hbs
    let lifted := bs.map fun B => B.map Fin.castSuccEmb
    have hnot_last : ∀ B ∈ lifted, Fin.last n ∉ B := by
      intro B hB
      obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hB
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro a _ heq; exact Fin.castSucc_ne_last a heq
    have hlift_inj : Function.Injective (fun B : Finset (Fin n) => B.map Fin.castSuccEmb) := by
      intro B₁ B₂ hB
      ext x
      have := Finset.ext_iff.mp hB (Fin.castSucc x)
      simpa using this
    have hlift_nodup : lifted.Nodup := hnodup.map hlift_inj
    have hlift_ne : ∀ B ∈ lifted, B.Nonempty := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨x, hx⟩ := hne B₀ (List.mem_toFinset.mpr hB₀)
      exact ⟨Fin.castSucc x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hlift_disj : ∀ B₁ ∈ lifted, ∀ B₂ ∈ lifted, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
      intro B₁ hB₁ B₂ hB₂ hne12
      obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
      have hneA : A₁ ≠ A₂ := fun h => hne12 (by rw [h])
      have hd : Disjoint A₁ A₂ := hdisj (List.mem_toFinset.mpr hA₁) (List.mem_toFinset.mpr hA₂) hneA
      rw [Finset.disjoint_left] at hd ⊢
      intro x hx1 hx2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_map.mp hx2
      have := Fin.castSucc_injective n heq
      subst this
      exact hd ha₁ ha₂
    have hlift_cov : ∀ x : Fin n, ∃ B ∈ lifted, Fin.castSucc x ∈ B := by
      intro x
      have hx : x ∈ bs.toFinset.biUnion id := by rw [hcov]; exact Finset.mem_univ x
      obtain ⟨B₀, hB₀, hxB⟩ := Finset.mem_biUnion.mp hx
      exact ⟨B₀.map Fin.castSuccEmb, List.mem_map_of_mem (List.mem_toFinset.mp hB₀),
        Finset.mem_map.mpr ⟨x, hxB, rfl⟩⟩
    rcases List.mem_cons.mp hmem with rfl | hmod
    · refine ⟨List.nodup_cons.mpr ⟨fun hc => hnot_last _ hc (Finset.mem_singleton_self _), hlift_nodup⟩,
        ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp (List.mem_toFinset.mp hB) with rfl | hBl
        · exact Finset.singleton_nonempty _
        · exact hlift_ne B hBl
      · intro B₁ hB₁ B₂ hB₂ hne12
        rcases List.mem_cons.mp (List.mem_toFinset.mp hB₁) with rfl | h1 <;>
          rcases List.mem_cons.mp (List.mem_toFinset.mp hB₂) with rfl | h2
        · exact absurd rfl hne12
        · exact Finset.disjoint_singleton_left.mpr (hnot_last B₂ h2)
        · exact Finset.disjoint_singleton_right.mpr (hnot_last B₁ h1)
        · exact hlift_disj B₁ h1 B₂ h2 hne12
      · ext x
        simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq, Finset.mem_univ, iff_true]
        rcases fin_cases_last x with rfl | ⟨y, rfl⟩
        · exact ⟨{Fin.last n}, List.mem_cons_self, Finset.mem_singleton_self _⟩
        · obtain ⟨B, hB, hy⟩ := hlift_cov y
          exact ⟨B, List.mem_cons_of_mem _ hB, hy⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmod
      rw [List.mem_range] at hidx
      let L' := lifted.modify idx (insert (Fin.last n))
      have hL'_len : L'.length = lifted.length := List.length_modify _ _ _
      have hL'_get : ∀ k : ℕ, (hk : k < lifted.length) →
          L'[k]'(hL'_len ▸ hk) = if idx = k then insert (Fin.last n) lifted[k] else lifted[k] := by
        intro k hk
        simp only [L', List.getElem_modify]
      have hL'_nodup : L'.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hi' : i < lifted.length := hL'_len ▸ hi
        have hj' : j < lifted.length := hL'_len ▸ hj
        change L'[i]'hi = L'[j]'hj at hij
        rw [hL'_get i hi', hL'_get j hj'] at hij
        split_ifs at hij with h1 h2 h2
        · exact Fin.ext (h1.symm.trans h2)
        · exfalso
          exact hnot_last lifted[j] (List.getElem_mem hj') (hij ▸ Finset.mem_insert_self _ _)
        · exfalso
          exact hnot_last lifted[i] (List.getElem_mem hi') (hij.symm ▸ Finset.mem_insert_self _ _)
        · exact Fin.ext (nodup_getElem_inj hlift_nodup hi' hj' hij)
      refine ⟨hL'_nodup, ?_, ?_, ?_⟩
      · intro B hB
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hB)
        have hk' : k < lifted.length := hL'_len ▸ hk
        rw [hL'_get k hk']
        split_ifs
        · exact Finset.insert_nonempty _ _
        · exact hlift_ne _ (List.getElem_mem hk')
      · intro B₁ hB₁ B₂ hB₂ hne12
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hB₁)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hB₂)
        have hij : i ≠ j := fun h => hne12 (by subst h; rfl)
        have hi' : i < lifted.length := hL'_len ▸ hi
        have hj' : j < lifted.length := hL'_len ▸ hj
        have hd0 : Disjoint lifted[i] lifted[j] :=
          hlift_disj _ (List.getElem_mem hi') _ (List.getElem_mem hj') (fun h =>
            hij (nodup_getElem_inj hlift_nodup hi' hj' h))
        rw [hL'_get i hi', hL'_get j hj']
        split_ifs with h1 h2 h2
        · omega
        · exact Finset.disjoint_insert_left.mpr ⟨hnot_last _ (List.getElem_mem hj'), hd0⟩
        · exact Finset.disjoint_insert_right.mpr ⟨hnot_last _ (List.getElem_mem hi'), hd0⟩
        · exact hd0
      · ext x
        simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq, Finset.mem_univ, iff_true]
        rcases fin_cases_last x with rfl | ⟨y, rfl⟩
        · refine ⟨L'[idx]'(hL'_len ▸ hidx), List.getElem_mem _, ?_⟩
          rw [hL'_get idx hidx, if_pos rfl]
          exact Finset.mem_insert_self _ _
        · obtain ⟨B, hB, hy⟩ := hlift_cov y
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
          refine ⟨L'[k]'(hL'_len ▸ hk), List.getElem_mem _, ?_⟩
          rw [hL'_get k hk]
          split_ifs
          · exact Finset.mem_insert_of_mem hy
          · exact hy

private lemma toFinset_partHistories_bij : ∀ n : ℕ,
    ((partHistories n).map List.toFinset).Nodup ∧
      ∀ P : Finset (Finset (Fin n)), isPartition P → P ∈ (partHistories n).map List.toFinset
  | 0 => by
    refine ⟨by simp [partHistories], fun P ⟨hne, _, _⟩ => ?_⟩
    have hP : P = ∅ := by
      ext B; simp only [Finset.notMem_empty, iff_false]
      intro hB; obtain ⟨x, _⟩ := hne B hB; exact Fin.elim0 x
    simp [partHistories, hP]
  | n + 1 => by
    obtain ⟨ih_nodup, ih_surj⟩ := toFinset_partHistories_bij n
    -- Restriction of a partition P of Fin (n+1) to Fin n
    let restrictBlock : Finset (Fin (n + 1)) → Finset (Fin n) :=
      fun B => Finset.univ.filter fun x : Fin n => Fin.castSucc x ∈ B
    let restrictPart : Finset (Finset (Fin (n + 1))) → Finset (Finset (Fin n)) :=
      fun P => (P.image restrictBlock).erase ∅
    have hrestrict_map : ∀ B : Finset (Fin n), restrictBlock (B.map Fin.castSuccEmb) = B := by
      intro B; ext x; simp [restrictBlock]
    have hrestrict_ins : ∀ B : Finset (Fin n),
        restrictBlock (insert (Fin.last n) (B.map Fin.castSuccEmb)) = B := by
      intro B; ext x
      simp only [restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun h => by rcases h with h1 | ⟨a, ha, h2⟩; exact absurd h1 (Fin.castSucc_ne_last x); rwa [← Fin.castSucc_injective n h2],
        fun hx => Or.inr ⟨x, hx, rfl⟩⟩
    have hrestrict_sing : restrictBlock {Fin.last n} = ∅ := by
      ext x; simp [restrictBlock, Fin.castSucc_ne_last]
    have hrestrict_step : ∀ (bs : List (Finset (Fin n))) (h : bs ∈ partHistories n),
        let lifted := bs.map fun B => B.map Fin.castSuccEmb
        restrictPart ({Fin.last n} :: lifted).toFinset = bs.toFinset ∧
        ∀ idx < lifted.length, restrictPart (lifted.modify idx (insert (Fin.last n))).toFinset = bs.toFinset := by
      intro bs hbs
      have hne := (mem_partHistories_nodup_and_part n bs hbs).2.1
      let lifted := bs.map fun B => B.map Fin.castSuccEmb
      constructor
      · ext B
        simp only [restrictPart, Finset.mem_erase, Finset.mem_image, List.mem_toFinset,
          List.mem_cons, lifted, List.mem_map]
        constructor
        · rintro ⟨hBne, A, rfl | ⟨B₀, hB₀, rfl⟩, rfl⟩
          · exact absurd hrestrict_sing hBne
          · rwa [hrestrict_map]
        · intro hB
          refine ⟨(hne B (List.mem_toFinset.mpr hB)).ne_empty, B.map Fin.castSuccEmb,
            Or.inr ⟨B, hB, rfl⟩, hrestrict_map B⟩
      · intro idx hidx
        let L' := lifted.modify idx (insert (Fin.last n))
        ext B
        simp only [restrictPart, Finset.mem_erase, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨hBne, A, hA, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
          have hk' : k < lifted.length := by rw [← List.length_modify (l := lifted) (f := insert (Fin.last n)) (i := idx)]; exact hk
          have hkbs : k < bs.length := by simpa [lifted] using hk'
          have hget : L'[k]'hk = if idx = k then insert (Fin.last n) (bs[k].map Fin.castSuccEmb)
              else bs[k].map Fin.castSuccEmb := by
            simp only [L', List.getElem_modify, lifted, List.getElem_map]
          rw [hget]
          split_ifs
          · rw [hrestrict_ins]; exact List.getElem_mem hkbs
          · rw [hrestrict_map]; exact List.getElem_mem hkbs
        · intro hB
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
          have hkl : k < lifted.length := by simpa [lifted] using hk
          have hget : L'[k]'(by simpa [L'] using hkl) =
              if idx = k then insert (Fin.last n) (bs[k].map Fin.castSuccEmb)
              else bs[k].map Fin.castSuccEmb := by
            simp only [L', List.getElem_modify, lifted, List.getElem_map]
          refine ⟨(hne _ (List.mem_toFinset.mpr (List.getElem_mem hk))).ne_empty,
            L'[k]'(by simpa [L'] using hkl), List.getElem_mem _, ?_⟩
          rw [hget]
          split_ifs
          · exact hrestrict_ins _
          · exact hrestrict_map _
    constructor
    · -- Nodup of (partHistories (n + 1)).map List.toFinset
      have hflat : (partHistories (n + 1)).map List.toFinset =
          (partHistories n).flatMap fun bs =>
            let lifted := bs.map fun B => B.map Fin.castSuccEmb
            (({Fin.last n} :: lifted) ::
              (List.range lifted.length).map fun idx => lifted.modify idx (insert (Fin.last n))).map List.toFinset := by
        simp [partHistories, List.map_flatMap]
      rw [hflat, List.nodup_flatMap]
      refine ⟨fun bs hbs => ?_, ?_⟩
      · let lifted := bs.map fun B => B.map Fin.castSuccEmb
        have hnodup_bs := (mem_partHistories_nodup_and_part n bs hbs).1
        have hne_bs := (mem_partHistories_nodup_and_part n bs hbs).2.1
        have hlift_inj : Function.Injective (fun B : Finset (Fin n) => B.map Fin.castSuccEmb) := by
          intro B₁ B₂ hB; ext x; have := Finset.ext_iff.mp hB (Fin.castSucc x); simpa using this
        have hlift_nodup : lifted.Nodup := hnodup_bs.map hlift_inj
        simp only [List.map_cons, List.map_map, Function.comp_def, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          obtain ⟨idx, hidx, heq⟩ := List.mem_map.mp hmem
          rw [List.mem_range] at hidx
          have hsing : {Fin.last n} ∈ (lifted.modify idx (insert (Fin.last n))).toFinset := by
            rw [heq]; simp
          rw [List.mem_toFinset] at hsing
          obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hsing
          have hk' : k < lifted.length := by simpa using hk
          have hkbs : k < bs.length := by simpa [lifted] using hk'
          have hget : (lifted.modify idx (insert (Fin.last n)))[k]'hk =
              if idx = k then insert (Fin.last n) (bs[k].map Fin.castSuccEmb)
              else bs[k].map Fin.castSuccEmb := by
            simp only [List.getElem_modify, lifted, List.getElem_map]
          rw [hget] at hk_eq
          obtain ⟨a, ha⟩ := hne_bs bs[k] (List.mem_toFinset.mpr (List.getElem_mem hkbs))
          have ha_mem : Fin.castSucc a ∈ ({Fin.last n} : Finset (Fin (n + 1))) := by
            rw [← hk_eq]
            split_ifs
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            · exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
          exact Fin.castSucc_ne_last a (Finset.mem_singleton.mp ha_mem)
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro i hi j hj hij
          rw [List.mem_range] at hi hj
          have hmem_i : insert (Fin.last n) lifted[i] ∈ (lifted.modify j (insert (Fin.last n))).toFinset := by
            rw [← hij, List.mem_toFinset]
            have hget : (lifted.modify i (insert (Fin.last n)))[i]'(by rw [List.length_modify]; exact hi) =
                insert (Fin.last n) lifted[i] := by simp [List.getElem_modify]
            rw [← hget]; exact List.getElem_mem _
          rw [List.mem_toFinset] at hmem_i
          obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hmem_i
          have hk' : k < lifted.length := by rwa [List.length_modify] at hk
          have hget : (lifted.modify j (insert (Fin.last n)))[k]'hk =
              if j = k then insert (Fin.last n) lifted[k] else lifted[k] := by
            simp only [List.getElem_modify]
          rw [hget] at hk_eq
          by_cases hkj : j = k
          · rw [if_pos hkj] at hk_eq
            have hli : lifted[k] = lifted[i] := by
              have hnot : ∀ t (ht : t < lifted.length), Fin.last n ∉ lifted[t] := by
                intro t ht
                obtain ⟨B₀, _, hB₀⟩ := List.mem_map.mp (List.getElem_mem ht)
                rw [← hB₀]
                simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
                intro a _ h; exact Fin.castSucc_ne_last a h
              have := congrArg (fun S => S.erase (Fin.last n)) hk_eq
              simpa [Finset.erase_insert (hnot k hk'), Finset.erase_insert (hnot i hi)] using this
            have hki := nodup_getElem_inj hlift_nodup hk' hi hli
            omega
          · rw [if_neg hkj] at hk_eq
            obtain ⟨B₀, _, hB₀⟩ := List.mem_map.mp (List.getElem_mem hk')
            have hlast : Fin.last n ∈ B₀.map Fin.castSuccEmb := by
              rw [hB₀, hk_eq]; exact Finset.mem_insert_self _ _
            obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hlast
            exact absurd ha (Fin.castSucc_ne_last a)
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        intro P hPa hPb
        have hbs_ne : (partHistories n)[a].toFinset ≠ (partHistories n)[b].toFinset := fun h => by
          have := nodup_getElem_inj ih_nodup (by simpa using ha) (by simpa using hb) (by simpa using h)
          omega
        have hres : ∀ (bs : List (Finset (Fin n))) (hbs : bs ∈ partHistories n),
            P ∈ (({Fin.last n} :: bs.map (fun B => B.map Fin.castSuccEmb)) ::
              (List.range (bs.map (fun B => B.map Fin.castSuccEmb)).length).map
                fun idx => (bs.map (fun B => B.map Fin.castSuccEmb)).modify idx (insert (Fin.last n))).map List.toFinset →
            restrictPart P = bs.toFinset := by
          intro bs hbs hP
          rcases List.mem_cons.mp hP with rfl | hmod
          · exact (hrestrict_step bs hbs).1
          · rw [List.map_map] at hmod
            obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmod
            rw [List.mem_range] at hidx
            exact (hrestrict_step bs hbs).2 idx hidx
        have h1 := hres _ (List.getElem_mem ha) hPa
        have h2 := hres _ (List.getElem_mem hb) hPb
        exact hbs_ne (h1.symm.trans h2)
    · -- Surjectivity onto partitions of Fin (n + 1)
      intro P ⟨hne, hdisj, hcov⟩
      have hres_part : isPartition (restrictPart P) := by
        refine ⟨fun B hB => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1, ?_, ?_⟩
        · intro B₁ hB₁ B₂ hB₂ hne12
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB₁).2
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB₂).2
          have hneA : A₁ ≠ A₂ := fun h => hne12 (by rw [h])
          have hd : Disjoint A₁ A₂ := hdisj hA₁ hA₂ hneA
          rw [Finset.disjoint_left] at hd
          exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
            hd (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
        · ext x
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          have hx : Fin.castSucc x ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
          obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
          have hxR : x ∈ restrictBlock A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩
          exact ⟨restrictBlock A, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨x, hxR⟩,
            Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩, hxR⟩
      obtain ⟨bs, hbs, hbs_eq⟩ := List.mem_map.mp (ih_surj (restrictPart P) hres_part)
      have hlast_cov : Fin.last n ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
      obtain ⟨A₀, hA₀, hlastA₀⟩ := Finset.mem_biUnion.mp hlast_cov
      have hother_no_last : ∀ A ∈ P, A ≠ A₀ → Fin.last n ∉ A := fun A hA hneA hmem =>
        Finset.disjoint_left.mp (hdisj hA hA₀ hneA) hmem hlastA₀
      have hmap_back : ∀ A ∈ P, Fin.last n ∉ A → (restrictBlock A).map Fin.castSuccEmb = A := by
        intro A hA hno
        ext x
        simp only [Finset.mem_map, restrictBlock, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => by
          rcases fin_cases_last x with rfl | ⟨y, rfl⟩
          · exact absurd hx hno
          · exact ⟨y, hx, rfl⟩⟩
      let lifted := bs.map fun B => B.map Fin.castSuccEmb
      by_cases hsing : A₀ = {Fin.last n}
      · refine List.mem_map.mpr ⟨{Fin.last n} :: lifted, ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨bs, hbs, List.mem_cons_self⟩
        · ext A
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, lifted, List.mem_map]
          constructor
          · rintro (rfl | ⟨B, hB, rfl⟩)
            · exact hsing ▸ hA₀
            · have hBmem : B ∈ restrictPart P := hbs_eq ▸ List.mem_toFinset.mpr hB
              obtain ⟨hBne, hBimg⟩ := Finset.mem_erase.mp hBmem
              obtain ⟨A', hA', hA'eq⟩ := Finset.mem_image.mp hBimg
              have hneA₀ : A' ≠ A₀ := fun h => by
                subst h; rw [hsing, hrestrict_sing] at hA'eq; exact hBne hA'eq.symm
              rw [← hA'eq, hmap_back A' hA' (hother_no_last A' hA' hneA₀)]
              exact hA'
          · intro hA
            by_cases hAA₀ : A = A₀
            · exact Or.inl (hAA₀.trans hsing)
            · right
              have hno := hother_no_last A hA hAA₀
              have hRne : restrictBlock A ≠ ∅ := by
                intro hemp
                obtain ⟨x, hx⟩ := hne A hA
                have := hmap_back A hA hno
                rw [hemp, Finset.map_empty] at this
                rw [← this] at hx; exact Finset.notMem_empty x hx
              have hRmem : restrictBlock A ∈ bs := List.mem_toFinset.mp (hbs_eq.symm ▸
                Finset.mem_erase.mpr ⟨hRne, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩)
              exact ⟨restrictBlock A, hRmem, hmap_back A hA hno⟩
      · have hR₀ne : restrictBlock A₀ ≠ ∅ := by
          intro hemp
          apply hsing
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hlastA₀⟩
          rcases fin_cases_last x with rfl | ⟨y, rfl⟩
          · rfl
          · have hy : y ∈ restrictBlock A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hemp] at hy; exact absurd hy (Finset.notMem_empty y)
        have hR₀mem : restrictBlock A₀ ∈ bs := List.mem_toFinset.mp (hbs_eq.symm ▸
          Finset.mem_erase.mpr ⟨hR₀ne, Finset.mem_image.mpr ⟨A₀, hA₀, rfl⟩⟩)
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hR₀mem
        have hidx_l : idx < lifted.length := by simpa [lifted] using hidx
        have hA₀_eq : insert (Fin.last n) ((restrictBlock A₀).map Fin.castSuccEmb) = A₀ := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, restrictBlock, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
          exact ⟨fun h => by rcases h with rfl | ⟨a, ha, rfl⟩; exact hlastA₀; exact ha,
            fun hx => by
              rcases fin_cases_last x with rfl | ⟨y, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨y, hx, rfl⟩⟩
        let L' := lifted.modify idx (insert (Fin.last n))
        refine List.mem_map.mpr ⟨L', ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨bs, hbs, List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_l, rfl⟩)⟩
        · ext A
          simp only [List.mem_toFinset]
          constructor
          · intro hA
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
            have hk' : k < lifted.length := by simpa [L'] using hk
            have hkbs : k < bs.length := by simpa [lifted] using hk'
            have hget : L'[k]'hk = if idx = k then insert (Fin.last n) (bs[k].map Fin.castSuccEmb)
                else bs[k].map Fin.castSuccEmb := by
              simp only [L', List.getElem_modify, lifted, List.getElem_map]
            rw [hget]
            by_cases hki : idx = k
            · subst hki; rw [if_pos rfl, hidx_eq, hA₀_eq]; exact hA₀
            · rw [if_neg hki]
              have hbk_ne : bs[k] ≠ restrictBlock A₀ := fun h => by
                have hnod := (mem_partHistories_nodup_and_part n bs hbs).1
                exact hki (nodup_getElem_inj hnod hidx hkbs (hidx_eq.trans h.symm))
              have hBmem : bs[k] ∈ restrictPart P := hbs_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hkbs)
              obtain ⟨A', hA', hA'eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hBmem).2
              have hneA₀ : A' ≠ A₀ := fun h => hbk_ne (hA'eq.symm.trans (by rw [h]))
              rw [← hA'eq, hmap_back A' hA' (hother_no_last A' hA' hneA₀)]
              exact hA'
          · intro hA
            by_cases hAA₀ : A = A₀
            · subst hAA₀
              have hget : L'[idx]'(by rw [List.length_modify]; exact hidx_l) = A := by
                simp only [L', List.getElem_modify, lifted, List.getElem_map, ↓reduceIte, hidx_eq, hA₀_eq]
              rw [← hget]; exact List.getElem_mem _
            · have hno := hother_no_last A hA hAA₀
              have hRne : restrictBlock A ≠ ∅ := by
                intro hemp
                obtain ⟨x, hx⟩ := hne A hA
                have := hmap_back A hA hno
                rw [hemp, Finset.map_empty] at this
                rw [← this] at hx; exact Finset.notMem_empty x hx
              have hRmem : restrictBlock A ∈ bs := List.mem_toFinset.mp (hbs_eq.symm ▸
                Finset.mem_erase.mpr ⟨hRne, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩)
              obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hRmem
              have hki : idx ≠ k := fun h => by
                subst h
                have heqR : restrictBlock A = restrictBlock A₀ := hk_eq.symm.trans hidx_eq
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hRne
                have hx1 : Fin.castSucc x ∈ A := (Finset.mem_filter.mp hx).2
                have hxR0 : x ∈ restrictBlock A₀ := heqR ▸ hx
                have hx2 : Fin.castSucc x ∈ A₀ := (Finset.mem_filter.mp hxR0).2
                exact Finset.disjoint_left.mp (hdisj hA hA₀ hAA₀) hx1 hx2
              have hkl : k < lifted.length := by simpa [lifted] using hk
              have hget : L'[k]'(by rw [List.length_modify]; exact hkl) = A := by
                simp only [L', List.getElem_modify, lifted, List.getElem_map, if_neg hki, hk_eq]
                exact hmap_back A hA hno
              rw [← hget]; exact List.getElem_mem _

private noncomputable def allParts (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical exact Finset.univ.filter isPartition

private noncomputable def noSingParts (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical exact (allParts n).filter fun P => ∀ B ∈ P, 1 < B.card

private lemma card_allParts_eq (n : ℕ) : (allParts n).card = (Audit.A2419.blockHistories n).length := by
  classical
  rw [blockHistories_length n]
  obtain ⟨hnod, hsurj⟩ := toFinset_partHistories_bij n
  have hset : ((partHistories n).map List.toFinset).toFinset = allParts n := by
    ext P
    simp only [List.mem_toFinset, allParts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp h; exact (mem_partHistories_nodup_and_part n bs hbs).2,
      hsurj P⟩
  rw [← hset, List.toFinset_card_of_nodup hnod, List.length_map]

private lemma card_noSingParts_eq (n : ℕ) : (noSingParts n).card = betaN n := by
  classical
  rw [betaN_eq_partHistories n]
  obtain ⟨hnod, hsurj⟩ := toFinset_partHistories_bij n
  have hnod_f : (((partHistories n).filter (fun blocks => blocks.all (fun B => decide (1 < B.card)))).map List.toFinset).Nodup :=
    hnod.sublist ((List.filter_sublist).map List.toFinset)
  have hset : (((partHistories n).filter (fun blocks => blocks.all (fun B => decide (1 < B.card)))).map List.toFinset).toFinset =
      noSingParts n := by
    ext P
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq,
      noSingParts, allParts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨bs, ⟨hbs, hall⟩, rfl⟩
      exact ⟨(mem_partHistories_nodup_and_part n bs hbs).2, fun B hB => hall B (List.mem_toFinset.mp hB)⟩
    · rintro ⟨hpart, hall⟩
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (hsurj P hpart)
      exact ⟨bs, ⟨hbs, fun B hB => hall B (List.mem_toFinset.mpr hB)⟩, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hnod_f, List.length_map]

private lemma bell_eq_sum_choose_beta (n : ℕ) :
    (Audit.A2419.blockHistories n).length =
      ∑ k ∈ Finset.range (n + 1), n.choose k * betaN k := by
  classical
  rw [← card_allParts_eq n]
  let nonSing : Finset (Finset (Fin n)) → Finset (Fin n) :=
    fun P => (P.filter fun B => 1 < B.card).biUnion id
  have hfiber : ∀ S : Finset (Fin n),
      ((allParts n).filter fun P => nonSing P = S).card = (noSingParts S.card).card := by
    intro S
    let k := S.card
    let emb : Fin k ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
    let liftQ : Finset (Finset (Fin k)) → Finset (Finset (Fin n)) :=
      fun Q => Q.image (fun B => B.image emb) ∪ Sᶜ.image (fun x => {x})
    symm
    apply Finset.card_bij (fun Q _ => liftQ Q)
    · intro Q hQ
      simp only [noSingParts, allParts, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      obtain ⟨⟨hneQ, hdisjQ, hcovQ⟩, hbigQ⟩ := hQ
      have hcard_img : ∀ B ∈ Q, (B.image emb).card = B.card :=
        fun B _ => Finset.card_image_of_injective B emb.injective
      have hsubS : ∀ B ∈ Q, B.image emb ⊆ S := by
        intro B _ x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact S.orderEmbOfFin_mem rfl a
      have hpart : isPartition (liftQ Q) := by
        refine ⟨?_, ?_, ?_⟩
        · intro A hA
          rcases Finset.mem_union.mp hA with h1 | h2
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
            exact (hneQ B hB).image emb
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.singleton_nonempty x
        · intro A₁ hA₁ A₂ hA₂ hne12
          rcases Finset.mem_union.mp hA₁ with h1 | h1 <;> rcases Finset.mem_union.mp hA₂ with h2 | h2
          · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h2
            have hd : Disjoint B₁ B₂ := hdisjQ hB₁ hB₂ (fun h => hne12 (by rw [h]))
            rw [Finset.disjoint_left] at hd
            exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
              obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx1
              obtain ⟨a₂, ha₂, hax⟩ := Finset.mem_image.mp hx2
              exact hd ha₁ ((emb.injective hax) ▸ ha₂)
          · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_compl.mp hx) (hsubS B₁ hB₁ h)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_compl.mp hx) (hsubS B₂ hB₂ h)
          · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_singleton.mpr fun h => hne12 (by rw [h])
        · ext x
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, liftQ, Finset.mem_union]
          by_cases hx : x ∈ S
          · let a : Fin k := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
            have ha_emb : emb a = x := by
              change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : Fin n) = x; simp
            have ha_cov : a ∈ Q.biUnion id := by rw [hcovQ]; exact Finset.mem_univ a
            obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha_cov
            exact ⟨B.image emb, Or.inl (Finset.mem_image.mpr ⟨B, hB, rfl⟩),
              Finset.mem_image.mpr ⟨a, haB, ha_emb⟩⟩
          · exact ⟨{x}, Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_compl.mpr hx, rfl⟩),
              Finset.mem_singleton_self x⟩
      refine ⟨hpart, ?_⟩
      ext x
      simp only [nonSing, Finset.mem_biUnion, Finset.mem_filter, id_eq, liftQ, Finset.mem_union]
      constructor
      · rintro ⟨A, ⟨hA | hA, hbig⟩, hxA⟩
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          exact hsubS B hB hxA
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hA
          simp at hbig
      · intro hx
        let a : Fin k := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
        have ha_emb : emb a = x := by
          change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : Fin n) = x; simp
        have ha_cov : a ∈ Q.biUnion id := by rw [hcovQ]; exact Finset.mem_univ a
        obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha_cov
        refine ⟨B.image emb, ⟨Or.inl (Finset.mem_image.mpr ⟨B, hB, rfl⟩), ?_⟩,
          Finset.mem_image.mpr ⟨a, haB, ha_emb⟩⟩
        rw [hcard_img B hB]; exact hbigQ B hB
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      have hbig1 := (Finset.mem_filter.mp hQ₁).2
      have hbig2 := (Finset.mem_filter.mp hQ₂).2
      have hf_eq : (liftQ Q₁).filter (fun A => 1 < A.card) = (liftQ Q₂).filter (fun A => 1 < A.card) := by
        rw [heq]
      have himg_eq : ∀ Q, (∀ B ∈ Q, 1 < B.card) →
          (liftQ Q).filter (fun A => 1 < A.card) = Q.image (fun B => B.image emb) := by
        intro Q hbig
        ext A
        simp only [Finset.mem_filter, liftQ, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨B, hB, rfl⟩ | ⟨x, _, rfl⟩, hA⟩
          · exact ⟨B, hB, rfl⟩
          · simp at hA
        · rintro ⟨B, hB, rfl⟩
          exact ⟨Or.inl ⟨B, hB, rfl⟩, by rw [Finset.card_image_of_injective B emb.injective]; exact hbig B hB⟩
      rw [himg_eq Q₁ hbig1, himg_eq Q₂ hbig2] at hf_eq
      ext B
      have hB_img := Finset.ext_iff.mp hf_eq (B.image emb)
      simp only [Finset.mem_image] at hB_img
      have hinj : Function.Injective (fun B : Finset (Fin k) => B.image emb) := fun B₁ B₂ h => by
        ext a; have := Finset.ext_iff.mp h (emb a); simpa [Finset.mem_image, emb.injective.eq_iff] using this
      exact ⟨fun h1 => by obtain ⟨B', hB', he⟩ := hB_img.mp ⟨B, h1, rfl⟩; rwa [← hinj he],
        fun h2 => by obtain ⟨B', hB', he⟩ := hB_img.mpr ⟨B, h2, rfl⟩; rwa [← hinj he]⟩
    · intro P hP
      simp only [Finset.mem_filter, allParts, Finset.mem_univ, true_and] at hP
      obtain ⟨⟨hneP, hdisjP, hcovP⟩, hnonSing⟩ := hP
      let Pbig := P.filter fun A => 1 < A.card
      let pullB : Finset (Fin n) → Finset (Fin k) := fun A => Finset.univ.filter fun a => emb a ∈ A
      let Q : Finset (Finset (Fin k)) := Pbig.image pullB
      have hpull_img : ∀ A ∈ Pbig, (pullB A).image emb = A := by
        intro A hA
        have hsub : A ⊆ S := by
          rw [← hnonSing]; intro x hx; exact Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
        ext x
        simp only [Finset.mem_image, pullB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => by
          let a : Fin k := (S.orderIsoOfFin rfl).symm ⟨x, hsub hx⟩
          have ha : emb a = x := by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hsub hx⟩) : Fin n) = x; simp
          exact ⟨a, ha ▸ hx, ha⟩⟩
      have hQ_mem : Q ∈ noSingParts k := by
        simp only [noSingParts, allParts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro B hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
          have h1 := hpull_img A hA
          have hneA := hneP A (Finset.mem_filter.mp hA).1
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.image_empty] at h1
          exact hneA.ne_empty h1.symm
        · intro B₁ hB₁ B₂ hB₂ hne12
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
          have hd : Disjoint A₁ A₂ := hdisjP (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 (fun h => hne12 (by rw [h]))
          rw [Finset.disjoint_left] at hd
          exact Finset.disjoint_left.mpr fun a ha1 ha2 =>
            hd (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
        · ext a
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          have haS : emb a ∈ S := S.orderEmbOfFin_mem rfl a
          rw [← hnonSing] at haS
          obtain ⟨A, hA, hmemA⟩ := Finset.mem_biUnion.mp haS
          exact ⟨pullB A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemA⟩⟩
        · intro B hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
          have h1 := congrArg Finset.card (hpull_img A hA)
          rw [Finset.card_image_of_injective _ emb.injective] at h1
          rw [h1]
          exact (Finset.mem_filter.mp hA).2
      refine ⟨Q, hQ_mem, ?_⟩
      ext A
      simp only [liftQ, Finset.mem_union, Finset.mem_image, Q]
      constructor
      · rintro (⟨B, ⟨A', hA', rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩)
        · rw [hpull_img A' hA']; exact (Finset.mem_filter.mp hA').1
        · have hx_cov : x ∈ P.biUnion id := by rw [hcovP]; exact Finset.mem_univ x
          obtain ⟨A', hA', hxA'⟩ := Finset.mem_biUnion.mp hx_cov
          have hcard1 : A'.card = 1 := by
            have hneA' := Finset.card_pos.mpr (hneP A' hA')
            by_contra hne1
            have hbig : A' ∈ Pbig := Finset.mem_filter.mpr ⟨hA', by omega⟩
            have hxS : x ∈ S := hnonSing ▸ Finset.mem_biUnion.mpr ⟨A', hbig, hxA'⟩
            exact (Finset.mem_compl.mp hx) hxS
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
          have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxA')
          subst hxy; rwa [← hy]
      · intro hA
        by_cases hbig : 1 < A.card
        · left
          have hAb : A ∈ Pbig := Finset.mem_filter.mpr ⟨hA, hbig⟩
          exact ⟨pullB A, ⟨A, hAb, rfl⟩, hpull_img A hAb⟩
        · right
          have hcard1 : A.card = 1 := by
            have := Finset.card_pos.mpr (hneP A hA); omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
          refine ⟨x, Finset.mem_compl.mpr fun hxS => ?_, rfl⟩
          rw [← hnonSing] at hxS
          obtain ⟨A', hA', hxA'⟩ := Finset.mem_biUnion.mp hxS
          have hneAA' : ({x} : Finset (Fin n)) ≠ A' := fun h => by
            have := (Finset.mem_filter.mp hA').2; rw [← h] at this; simp at this
          exact Finset.disjoint_left.mp (hdisjP hA (Finset.mem_filter.mp hA').1 hneAA')
            (Finset.mem_singleton_self x) hxA'
  have hsum_S : (allParts n).card = ∑ S : Finset (Fin n), (noSingParts S.card).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := nonSing) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun S _ => hfiber S
  rw [hsum_S]
  have hgroup : ∑ S : Finset (Fin n), (noSingParts S.card).card =
      ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        (noSingParts S.card).card := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun S _ => ?_) _
    rw [Finset.mem_range]
    have := Finset.card_le_univ S
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
      (noSingParts S.card).card =
      ∑ _S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), (noSingParts k).card :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_noSingParts_eq k]
  congr 1
  have hpow : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem solution : Audit.A2419.claim_1 := by
  intro n hn
  dsimp only [Audit.A2419.statedBellFormula]
  rw [algebraic_reduction hn, bell_eq_sum_choose_beta n]
  simp only [Int.ofNat_eq_natCast, Nat.cast_sum, Nat.cast_mul]

end Sub.S6518
