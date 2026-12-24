import Mathlib
import Audit.A9154

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9668

lemma aux637_E_zero {F : Type} [Field F] (x : F) (n : ℕ) :
    Audit.A9154.elementaryPowerSymmetric F x n 0 = 1 := by
  unfold Audit.A9154.elementaryPowerSymmetric
  have hfilter : (Finset.univ.filter
      (fun s : Finset (Fin n) => s.card = 0)) = {∅} := by
    ext s
    simp [Finset.card_eq_zero]
  rw [hfilter]
  simp

lemma aux637_E_rec {F : Type} [Field F] (x : F) (n i : ℕ) :
    Audit.A9154.elementaryPowerSymmetric F x (n + 1) (i + 1) =
      Audit.A9154.elementaryPowerSymmetric F x n (i + 1) +
        x ^ n * Audit.A9154.elementaryPowerSymmetric F x n i := by
  classical
  unfold Audit.A9154.elementaryPowerSymmetric
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s : Finset (Fin (n + 1)) => s.card = i + 1))
    (fun s => Fin.last n ∈ s) (fun s => ∏ j ∈ s, x ^ j.val)]
  have hlast_notin : ∀ t : Finset (Fin n),
      Fin.last n ∉ t.map Fin.castSuccEmb := by
    intro t hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    have hval : (Fin.last n).val = j.val := by
      rw [← hj]
      rfl
    simp at hval
    omega
  have hprod_map : ∀ t : Finset (Fin n),
      (∏ j ∈ t.map Fin.castSuccEmb, x ^ j.val) =
        ∏ j ∈ t, x ^ j.val := by
    intro t
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    rfl
  have hpreimage : ∀ s : Finset (Fin (n + 1)),
      (Finset.univ.filter (fun j : Fin n => Fin.castSucc j ∈ s)).map
          Fin.castSuccEmb =
        if Fin.last n ∈ s then s.erase (Fin.last n) else s := by
    intro s
    ext y
    by_cases hylast : y = Fin.last n
    · subst hylast
      by_cases hlasts : Fin.last n ∈ s <;> simp [hlast_notin, hlasts]
    · have hyval : y.val < n := by
        have h1 : y.val ≤ n := Nat.le_of_lt_succ y.isLt
        have h2 : y.val ≠ n := by
          intro h
          apply hylast
          exact Fin.ext h
        omega
      set j : Fin n := Fin.castLT y hyval with hj
      have hcast : Fin.castSucc j = y := Fin.ext rfl
      by_cases hlasts : Fin.last n ∈ s
      · rw [if_pos hlasts]
        constructor
        · intro hymem
          rw [Finset.mem_map] at hymem
          obtain ⟨j', hj'mem, hj'⟩ := hymem
          rw [Finset.mem_filter] at hj'mem
          rw [Finset.mem_erase]
          exact ⟨hylast, hj' ▸ hj'mem.2⟩
        · intro hymem
          rw [Finset.mem_erase] at hymem
          rw [Finset.mem_map]
          exact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hcast ▸ hymem.2⟩, hcast⟩
      · rw [if_neg hlasts]
        constructor
        · intro hymem
          rw [Finset.mem_map] at hymem
          obtain ⟨j', hj'mem, hj'⟩ := hymem
          rw [Finset.mem_filter] at hj'mem
          exact hj' ▸ hj'mem.2
        · intro hymem
          rw [Finset.mem_map]
          exact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hcast ▸ hymem⟩, hcast⟩
  have hpart_not : (∑ s ∈ (Finset.univ.filter
        (fun s : Finset (Fin (n + 1)) => s.card = i + 1)).filter
        (fun s => ¬ Fin.last n ∈ s), ∏ j ∈ s, x ^ j.val) =
      ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin n) => t.card = i + 1),
        ∏ j ∈ t, x ^ j.val := by
    apply Finset.sum_bij' (fun s _ =>
      Finset.univ.filter (fun j : Fin n => Fin.castSucc j ∈ s))
      (fun t _ => t.map Fin.castSuccEmb)
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap := hpreimage s
      rw [if_neg hs.2] at hmap
      have hcard : (Finset.univ.filter
          (fun j : Fin n => Fin.castSucc j ∈ s)).card = s.card := by
        rw [← Finset.card_map, hmap]
      omega
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by rw [Finset.card_map]; exact ht.2⟩,
        hlast_notin t⟩
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      have hmap := hpreimage s
      rw [if_neg hs.2] at hmap
      exact hmap
    · intro t ht
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        rw [Finset.mem_map] at hj
        obtain ⟨j', hj't, hj'⟩ := hj
        have : j' = j := Fin.castSucc_inj.mp hj'
        rwa [← this]
      · intro hj
        rw [Finset.mem_map]
        exact ⟨j, hj, rfl⟩
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      have hmap := hpreimage s
      rw [if_neg hs.2] at hmap
      conv_lhs => rw [← hmap]
      exact hprod_map _
  have hpart_in : (∑ s ∈ (Finset.univ.filter
        (fun s : Finset (Fin (n + 1)) => s.card = i + 1)).filter
        (fun s => Fin.last n ∈ s), ∏ j ∈ s, x ^ j.val) =
      x ^ n * ∑ t ∈ Finset.univ.filter
        (fun t : Finset (Fin n) => t.card = i), ∏ j ∈ t, x ^ j.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij' (fun s _ =>
      Finset.univ.filter (fun j : Fin n => Fin.castSucc j ∈ s))
      (fun t _ => insert (Fin.last n) (t.map Fin.castSuccEmb))
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap := hpreimage s
      rw [if_pos hs.2] at hmap
      have hcard1 : (Finset.univ.filter
          (fun j : Fin n => Fin.castSucc j ∈ s)).card =
          (s.erase (Fin.last n)).card := by
        rw [← hmap, Finset.card_map]
      rw [Finset.card_erase_of_mem hs.2, hs.1.2] at hcard1
      omega
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem (hlast_notin t), Finset.card_map, ht.2]
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      have hmap := hpreimage s
      rw [if_pos hs.2] at hmap
      rw [hmap, Finset.insert_erase hs.2]
    · intro t ht
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        rw [Finset.mem_insert] at hj
        rcases hj with hj | hj
        · exfalso
          have hval := congrArg Fin.val hj
          simp at hval
          have hjlt := j.isLt
          omega
        · rw [Finset.mem_map] at hj
          obtain ⟨j', hj't, hj'⟩ := hj
          have : j' = j := Fin.castSucc_inj.mp hj'
          rwa [← this]
      · intro hj
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_filter] at hs
      have hmap := hpreimage s
      rw [if_pos hs.2] at hmap
      have hseq : s = insert (Fin.last n)
          ((Finset.univ.filter
            (fun j : Fin n => Fin.castSucc j ∈ s)).map
            Fin.castSuccEmb) := by
        rw [hmap, Finset.insert_erase hs.2]
      conv_lhs => rw [hseq]
      rw [Finset.prod_insert (hlast_notin _), hprod_map]
      simp
  rw [hpart_in, hpart_not]
  ring

lemma aux637_cleared {F : Type} [Field F] (x : F) :
    ∀ n i : ℕ, i ≤ n →
      Audit.A9154.elementaryPowerSymmetric F x n i *
          (∏ j ∈ Finset.range i, (1 - x ^ (j + 1))) =
        x ^ (Nat.choose i 2) *
          (∏ j ∈ Finset.range i, (1 - x ^ (n - i + j + 1))) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [aux637_E_zero]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [aux637_E_zero]
    | succ i =>
      by_cases hin : i = n
      · rw [hin]
        have hE : Audit.A9154.elementaryPowerSymmetric F x (n + 1) (n + 1) =
            x ^ (Nat.choose (n + 1) 2) := by
          unfold Audit.A9154.elementaryPowerSymmetric
          have hfilter : (Finset.univ.filter
              (fun s : Finset (Fin (n + 1)) => s.card = n + 1)) =
              {Finset.univ} := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · intro hcard
              exact Finset.eq_univ_of_card s (by simp [hcard])
            · intro rfl
              simp
          rw [hfilter]
          simp only [Finset.sum_singleton]
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun j => j) (n + 1),
            Finset.sum_range_id, Nat.choose_two_right]
        rw [hE]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        congr 2
        omega
      · have hi_le : i < n := by omega
        have hrec := aux637_E_rec x n i
        have ih1 := ih (i + 1) (by omega)
        have ih0 := ih i (by omega)
        have hD : (∏ j ∈ Finset.range (i + 1), (1 - x ^ (j + 1))) =
            (∏ j ∈ Finset.range i, (1 - x ^ (j + 1))) *
              (1 - x ^ (i + 1)) := Finset.prod_range_succ _ _
        have hprod1 : (∏ j ∈ Finset.range (i + 1),
              (1 - x ^ (n - (i + 1) + j + 1))) =
            (1 - x ^ (n - i)) *
              (∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j))) := by
          rw [Finset.prod_range_succ', mul_comm]
          congr 1
          · congr 2
            omega
          · apply Finset.prod_congr rfl
            intro j _
            congr 2
            omega
        have hprod2 : (∏ j ∈ Finset.range (i + 1),
              (1 - x ^ (n + 1 - (i + 1) + j + 1))) =
            (∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j))) *
              (1 - x ^ (n + 1)) := by
          rw [Finset.prod_range_succ]
          congr 1
          · apply Finset.prod_congr rfl
            intro j _
            congr 2
            omega
          · congr 2
            omega
        have hprod3 : (∏ j ∈ Finset.range i,
              (1 - x ^ (n - i + j + 1))) =
            ∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j)) := by
          apply Finset.prod_congr rfl
          intro j _
          congr 2
          omega
        have hchoose : Nat.choose (i + 1) 2 = Nat.choose i 2 + i := by
          have h := Nat.choose_succ_succ i 1
          simpa [Nat.choose_one_right, add_comm] using h
        have hkey : x ^ i * (1 - x ^ (n - i)) +
            x ^ n * (1 - x ^ (i + 1)) =
            x ^ i * (1 - x ^ (n + 1)) := by
          have e1 : i + (n - i) = n := by omega
          have e2 : n + (i + 1) = n + i + 1 := by omega
          have e3 : i + (n + 1) = n + i + 1 := by omega
          rw [mul_sub, mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_add,
            e1, e2, e3]
          ring
        calc Audit.A9154.elementaryPowerSymmetric F x (n + 1) (i + 1) *
                (∏ j ∈ Finset.range (i + 1), (1 - x ^ (j + 1)))
            = (Audit.A9154.elementaryPowerSymmetric F x n (i + 1) *
                  (∏ j ∈ Finset.range (i + 1), (1 - x ^ (j + 1)))) +
                x ^ n * (1 - x ^ (i + 1)) *
                  (Audit.A9154.elementaryPowerSymmetric F x n i *
                    (∏ j ∈ Finset.range i, (1 - x ^ (j + 1)))) := by
              rw [hrec, hD]
              ring
          _ = x ^ (Nat.choose (i + 1) 2) *
                  ((1 - x ^ (n - i)) *
                    (∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j)))) +
                x ^ n * (1 - x ^ (i + 1)) *
                  (x ^ (Nat.choose i 2) *
                    (∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j)))) := by
              rw [ih1, ih0, hprod1, hprod3]
          _ = x ^ (Nat.choose (i + 1) 2) *
                ((∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j))) *
                  (1 - x ^ (n + 1))) := by
              rw [hchoose, pow_add]
              linear_combination
                (x ^ (Nat.choose i 2) *
                  (∏ j ∈ Finset.range i, (1 - x ^ (n - i + 1 + j)))) * hkey
          _ = x ^ (Nat.choose (i + 1) 2) *
                (∏ j ∈ Finset.range (i + 1),
                  (1 - x ^ (n + 1 - (i + 1) + j + 1))) := by
              rw [hprod2]

theorem prove_claim_1 : Audit.A9154.claim_1 := by
  intro F _ x n i hn hi1 hin hne
  have hcleared := aux637_cleared x n i hin
  have hDne : (∏ j ∈ Finset.range i, (1 - x ^ (j + 1))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact hne j (Finset.mem_range.mpr (by omega))
  rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hDne,
    ← Nat.choose_two_right]
  exact hcleared

end Sub.S9668
