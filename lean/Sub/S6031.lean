import Mathlib
import Audit.A5277
import Audit.A5277s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6031

theorem solution : Audit.A5277.claim_18 ↔ Audit.A5277s18.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb alphaCheck alphaHat hCheck hHat t Q hQ0 hQt hQlt hQcol hcard x
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hCheckEq : ∀ j, alphaCheck j = P.lower j := by
      intro j
      apply le_antisymm
      · have hmem : alphaCheck j ∈ P.lowerSet j := by
          rcases (hCheck j).2.2 with h0 | ⟨i, hi⟩
          · rw [h0]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        exact Finset.le_max' (P.lowerSet j) _ hmem
      · have hmem : P.lower j ∈ P.lowerSet j :=
          Finset.max'_mem (P.lowerSet j) (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hmem with h0 | hmem2
        · rw [h0]
          exact (hCheck j).1
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem2
          exact hi ▸ (hCheck j).2.1 i
    have hHatEq : ∀ j, alphaHat j = P.upper j := by
      intro j
      apply le_antisymm
      · obtain ⟨i, hi⟩ := (hHat j).2
        rw [← hi]
        exact P.a_le_upper i j
      · obtain ⟨i, hi⟩ := P.upper_attained j
        rw [← hi]
        exact (hHat j).1 i
    have hfun1 : alphaCheck = P.lower := funext hCheckEq
    have hfun2 : alphaHat = P.upper := funext hHatEq
    subst hfun1
    subst hfun2
    obtain ⟨_, huni⟩ := h P
    have ht : ∀ j, t j = P.t j := by
      intro j
      have e : P.above j =
          (Finset.univ.filter fun i => P.lower j < A i j).image fun i => A i j := by
        unfold Audit.A5277.DataA.above Audit.A5277.DataA.column
        rw [Finset.filter_image]
      unfold Audit.A5277.DataA.t
      rw [e, hcard j]
    have hlt : ∀ j {a b : ℕ}, a < b → b ≤ P.t j → Q j a < Q j b := by
      intro j a b hab hb
      have hb' : b ≤ t j := by rw [ht j]; exact hb
      clear hb
      revert hab hb'
      induction b with
      | zero => intro h1 _; exact absurd h1 (by omega)
      | succ b ih =>
          intro hab' hb''
          by_cases hlt_ab : a < b
          · exact lt_trans (ih hlt_ab (by omega)) (hQlt j b (by omega))
          · have hab_eq : a = b := by omega
            rw [hab_eq]
            exact hQlt j b (by omega)
    have hQmem : ∀ j k, k ≤ P.t j → Q j k ∈ P.Q j := by
      intro j k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hQ0 j]
        exact Finset.mem_insert_self _ _
      · obtain ⟨i, hi⟩ := hQcol j k (by omega) (by rw [ht j]; exact hk)
        rw [hi]
        have hgt : P.lower j < P.a i j := by
          have hlt0 := hlt j hkpos (by omega : k ≤ P.t j)
          rw [hQ0 j, hi] at hlt0
          exact hlt0
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hgt⟩)
    have henum : ∀ j k, k ≤ P.t j → Q j k = P.q j k := by
      intro j k hk
      have hcard : (P.Q j).card = P.t j + 1 := P.Q_card j
      have hkcard : k < (P.Q j).card := by rw [hcard]; omega
      have hk' : k < P.t j + 1 := by omega
      have hstrict : StrictMono (fun i : Fin (P.t j + 1) => Q j i.val) := by
        intro a b hab
        exact hlt j hab (by omega)
      have hf : ∀ i : Fin (P.t j + 1), Q j i.val ∈ P.Q j :=
        fun i => hQmem j i.val (by omega)
      have huniq := Finset.orderEmbOfFin_unique hcard hf hstrict
      have e1 : Q j k = (P.Q j).orderEmbOfFin hcard ⟨k, hk'⟩ :=
        congrFun huniq ⟨k, hk'⟩
      have e2 : P.q j k = (P.Q j).orderEmbOfFin hcard ⟨k, hk'⟩ := by
        unfold Audit.A5277.DataA.q
        rw [dite_eq_left hkcard, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      exact e1.trans e2.symm
    have hQle : ∀ j k, k ≤ t j → Q j k ≤ Q j (t j) := by
      intro j k hk
      have hmono : Monotone (fun l => Q j (min l (t j))) := by
        apply monotone_nat_of_le_succ
        intro l
        by_cases hl : l < t j
        · have h1 : min l (t j) = l := min_eq_left hl.le
          have h2 : min (l + 1) (t j) = l + 1 := min_eq_left (by omega)
          rw [h1, h2]
          exact (hQlt j l hl).le
        · have h1 : min l (t j) = t j := min_eq_right (le_of_not_gt hl)
          have h2 : min (l + 1) (t j) = t j := min_eq_right (by omega)
          rw [h1, h2]
      have hh := hmono hk
      simp only [min_eq_left hk, min_eq_right le_rfl] at hh
      exact hh
    constructor
    · rintro ⟨kf, hkf0, hkf1, hbox, hbandEq, hbandNe, htot⟩
      have hkK : P.K kf := by
        intro j
        unfold Audit.A5277.DataA.Kj
        by_cases heq : P.lower j = P.upper j
        · rw [if_pos heq]; exact hkf0 j heq
        · have hkb := hkf1 j heq
          rw [if_neg heq, ← ht j]
          exact ⟨by omega, hkb.2⟩
      have hb6 : ∀ j, P.band6 j (kf j) (x j) := by
        intro j
        unfold Audit.A5277.DataA.band6
        by_cases heq : P.lower j = P.upper j
        · rw [if_pos heq]
          exact (hbandEq j heq).trans ((hQ0 j).trans (P.q_zero j).symm)
        · have hkb := hkf1 j heq
          have hkb2 : kf j ≤ P.t j := by rw [← ht j]; exact hkb.2
          rw [if_neg heq, ← henum j (kf j - 1) (by omega), ← henum j (kf j) hkb2]
          exact hbandNe j heq
      have htot6 : ∀ i, ∑ j, P.term6 i j (kf j) (x j) = P.b i := by
        intro i
        calc ∑ j, P.term6 i j (kf j) (x j)
            = ∑ j, min (P.a i j) (x j) :=
              Finset.sum_congr rfl (fun j _ => P.term6_eq i j (hkK j) (hb6 j))
          _ = P.b i := htot i
      have hmin : P.minSol x := by
        have hmem : x ∈ ⋃ k ∈ {k : Audit.A5277.Col P → ℕ | P.K k},
            {x : Audit.A5277.Vec P | P.eq6 k x} := by
          simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
          exact ⟨kf, hkK, hb6, htot6⟩
        rw [← huni] at hmem
        exact hmem
      exact ⟨hmin.1.1, hmin.1.2, hmin.2⟩
    · rintro ⟨hbox, htot, hmin⟩
      have hsol : P.sol x := ⟨hbox, htot⟩
      have hminP : P.minSol x :=
        ⟨hsol, fun y hy hle => hmin y ⟨hy.1, hy.2⟩ hle⟩
      have hxle : x ≤ P.upper := hsol.min_iff.mp hminP
      have hxge : P.lower ≤ x := hsol.lower_le
      have hex : ∀ j, ∃ k, (P.lower j = P.upper j → k = 0) ∧
          (P.lower j ≠ P.upper j → 1 ≤ k ∧ k ≤ t j) ∧
          (P.lower j = P.upper j → x j = Q j 0) ∧
          (P.lower j ≠ P.upper j → Q j (k - 1) ≤ x j ∧ x j ≤ Q j k) := by
        intro j
        by_cases heq : P.lower j = P.upper j
        · exact ⟨0, fun _ => rfl, fun hne => (hne heq).elim, fun _ =>
            (le_antisymm ((hxle j).trans_eq heq.symm) (hxge j)).trans
            (hQ0 j).symm, fun hne => (hne heq).elim⟩
        · by_cases hxeq : x j = P.upper j
          · refine ⟨t j, fun h => (heq h).elim, fun _ => ⟨?_, le_rfl⟩, fun h =>
              (heq h).elim, fun _ => ?_⟩
            · by_contra h0
              have ht0 : t j = 0 := Nat.eq_zero_of_le_zero (by omega)
              have hup : P.upper j = P.lower j := by rw [← hQt j, ht0, hQ0 j]
              exact heq hup.symm
            · exact ⟨(hQle j (t j - 1) (by omega)).trans_eq ((hQt j).trans hxeq.symm),
                (hxeq.trans (hQt j).symm).le⟩
          · have hlt : x j < P.upper j := lt_of_le_of_ne (hxle j) hxeq
            have hex2 : ∃ k, k ≤ t j ∧ x j < Q j k :=
              ⟨t j, le_rfl, by rw [hQt j]; exact hlt⟩
            have hkspec := Nat.find_spec hex2
            have hkpos : 0 < Nat.find hex2 := by
              by_contra h0
              have hk0 : Nat.find hex2 = 0 := Nat.eq_zero_of_le_zero (by omega)
              rw [hk0, hQ0 j] at hkspec
              exact (hxge j).not_gt hkspec.2
            refine ⟨Nat.find hex2, fun h => (heq h).elim, fun _ => ⟨hkpos, hkspec.1⟩,
              fun h => (heq h).elim, fun _ => ⟨?_, hkspec.2.le⟩⟩
            apply le_of_not_gt
            intro hgt
            have hle := Nat.find_min' hex2 ⟨(Nat.sub_le _ _).trans hkspec.1, hgt⟩
            omega
      let kf : Fin n → ℕ := fun j => Classical.choose (hex j)
      refine ⟨kf, fun j => (Classical.choose_spec (hex j)).1,
        fun j => (Classical.choose_spec (hex j)).2.1,
        hsol.1, fun j => (Classical.choose_spec (hex j)).2.2.1,
        fun j => (Classical.choose_spec (hex j)).2.2.2, hsol.2⟩
  · intro h P
    have hCheck : ∀ j, 0 ≤ P.lower j ∧
        (∀ i, P.b i - ∑ k ∈ Finset.univ.erase j, P.a i k ≤ P.lower j) ∧
        (P.lower j = 0 ∨ ∃ i, P.lower j = P.b i - ∑ k ∈ Finset.univ.erase j, P.a i k) := by
      intro j
      refine ⟨P.lower_nonneg j, fun i => Finset.le_max' (P.lowerSet j) _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_⟩
      have hmem : P.lower j ∈ P.lowerSet j :=
        Finset.max'_mem (P.lowerSet j) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hmem with h0 | hmem2
      · exact Or.inl h0
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem2
        exact Or.inr ⟨i, hi.symm⟩
    have hHat : ∀ j, (∀ i, P.a i j ≤ P.upper j) ∧ ∃ i, P.a i j = P.upper j := by
      intro j
      exact ⟨fun i => P.a_le_upper i j, P.upper_attained j⟩
    have hcard : ∀ j, ((Finset.univ.filter fun i => P.lower j < P.a i j).image
        fun i => P.a i j).card = P.t j := by
      intro j
      have hset : ((Finset.univ.filter fun i => P.lower j < P.a i j).image
          fun i => P.a i j) = P.above j := by
        ext z
        constructor
        · intro hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_filter] at hi
          change (P.a i j) ∈ (P.column j).filter (fun w => P.lower j < w)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi.2⟩
        · intro hz
          have hz' : z ∈ (P.column j).filter (fun w => P.lower j < w) := hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz'
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
          exact Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz2⟩, rfl⟩
      rw [hset, show P.t j = (P.above j).card from rfl]
    have he : {x : Audit.A5277.Vec P | P.minSol x} =
        ⋃ k ∈ {k : Audit.A5277.Col P → ℕ | P.K k},
          {x : Audit.A5277.Vec P | P.eq6 k x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hmin
        have hvalid : P.lower ≤ P.upper := hmin.1.valid
        have hiff := h P.m P.n P.hm P.hn P.a P.b
          (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb P.lower P.upper hCheck hHat
          P.t (fun j k => P.q j k) (fun j => P.q_zero j)
          (fun j => P.q_last hvalid j)
          (fun j k hk => P.q_lt j (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk))
          (fun j k hk ht => by obtain ⟨i, hi⟩ := P.q_col j hk ht; exact ⟨i, hi.symm⟩)
          hcard
        obtain ⟨kf, hkf0, hkf1, hbox, hbandEq, hbandNe, htot⟩ :=
          (hiff x).mpr ⟨hmin.1.1, hmin.1.2, hmin.2⟩
        have hkK : P.K kf := by
          intro j
          unfold Audit.A5277.DataA.Kj
          by_cases heq : P.lower j = P.upper j
          · rw [if_pos heq]; exact hkf0 j heq
          · rw [if_neg heq]; exact hkf1 j heq
        have hb6 : ∀ j, P.band6 j (kf j) (x j) := by
          intro j
          unfold Audit.A5277.DataA.band6
          by_cases heq : P.lower j = P.upper j
          · rw [if_pos heq]; exact hbandEq j heq
          · rw [if_neg heq]; exact hbandNe j heq
        refine ⟨kf, hkK, hb6, fun i => ?_⟩
        calc ∑ j, P.term6 i j (kf j) (x j)
            = ∑ j, min (P.a i j) (x j) :=
              Finset.sum_congr rfl (fun j _ => P.term6_eq i j (hkK j) (hb6 j))
          _ = P.b i := htot i
      · rintro ⟨k, hkK, heq6⟩
        have hsol : P.sol x := (Audit.A5277.DataA.eq6_iff hkK x).mp heq6 |>.1
        exact hsol.min_iff.mpr (fun j => (P.band6_bounds j (hkK j) (heq6.1 j)).2)
    refine ⟨?_, he⟩
    rw [Audit.A5277.DataA.algorithm1]
    by_cases hlow : P.sol P.lower
    · rw [if_pos hlow]
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rw [hx]
        exact ⟨hlow, fun y hy hle => le_antisymm hle (hy.lower_le)⟩
      · intro hmin
        exact (hmin.2 P.lower hlow hmin.1.lower_le).symm
    · rw [if_neg hlow]
      exact he.symm

end Sub.S6031
