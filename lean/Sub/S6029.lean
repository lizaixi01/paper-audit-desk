import Mathlib
import Audit.A5277
import Audit.A5277s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6029

theorem solution : Audit.A5277.claim_19 ↔ Audit.A5277s19.claim_1 := by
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
    · rintro ⟨mf, kf, hmf, hkf, hbox, hnone, hband, htot⟩
      have hsol : P.sol x := ⟨hbox, htot⟩
      have hvalid : P.lower ≤ P.upper := hsol.valid
      have ht0 : ∀ j, P.lower j = P.upper j → P.t j = 0 := by
        intro j heq
        by_contra hne
        have hpos : 0 < P.t j := Nat.pos_of_ne_zero hne
        have hlt : P.q j 0 < P.q j (P.t j) := P.q_lt j hpos le_rfl
        rw [P.q_zero j, P.q_last hvalid j] at hlt
        exact hlt.ne heq
      have hM : P.M mf := by
        intro j
        rcases hmf j with hsome | hnone2
        · rw [hsome]
          obtain ⟨hk1, hk2⟩ := hkf j (kf j) hsome
          have hkb2 : kf j ≤ P.t j := by rw [← ht j]; exact hk2
          refine ⟨?_, by omega⟩
          unfold Audit.A5277.DataA.Kj
          by_cases heq : P.lower j = P.upper j
          · rw [if_pos heq]
            have h0 : P.t j = 0 := ht0 j heq
            omega
          · rw [if_neg heq]
            exact ⟨by omega, hkb2⟩
        · rw [hnone2]
          trivial
      have hb9 : ∀ j, P.band9 j (mf j) (x j) := by
        intro j
        rcases hmf j with hsome | hnone2
        · rw [hsome]
          show P.q j (kf j - 1) ≤ x j ∧ x j < P.q j (kf j)
          have hkb := hkf j (kf j) hsome
          have hkb2 : kf j ≤ P.t j := by rw [← ht j]; exact hkb.2
          rw [← henum j (kf j - 1) (by omega), ← henum j (kf j) hkb2]
          exact hband j (kf j) hsome
        · rw [hnone2]
          exact hnone j hnone2
      have htot9 : ∀ i, ∑ j, P.term9 i j (mf j) (x j) = P.b i := by
        intro i
        calc ∑ j, P.term9 i j (mf j) (x j)
            = ∑ j, min (P.a i j) (x j) :=
              Finset.sum_congr rfl (fun j _ => P.term9_eq i j (hM j) (hb9 j))
          _ = P.b i := htot i
      have hmax : P.maxSol x := by
        have hmem : x ∈ ⋃ m ∈ {m : Fin P.n → Audit.A5277.ChoiceM | P.M m},
            {x : Audit.A5277.Vec P | P.eq9 m x} := by
          simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
          exact ⟨mf, hM, hb9, htot9⟩
        rw [← huni] at hmem
        exact hmem
      exact ⟨hmax.1.1, hmax.1.2, fun y hy hle => hmax.2 y ⟨hy.1, hy.2⟩ hle⟩
    · intro hmax
      obtain ⟨hbox, htot, hmax⟩ := hmax
      have hsol : P.sol x := ⟨hbox, htot⟩
      have hmaxP : P.maxSol x :=
        ⟨hsol, fun y hy hle => hmax y ⟨hy.1, hy.2⟩ hle⟩
      have hxlt : ∀ j, x j ≠ 1 → x j < P.upper j :=
        hsol.max_iff.mp hmaxP
      have hxge : P.lower ≤ x := hsol.lower_le
      have hex : ∀ j, ∃ (mf : Option ℕ) (k : ℕ),
          (mf = some k ∨ mf = none) ∧
          (∀ k', mf = some k' → 1 ≤ k' ∧ k' ≤ t j) ∧
          (mf = none → x j = 1) ∧
          (∀ k', mf = some k' → Q j (k' - 1) ≤ x j ∧ x j < Q j k') := by
        intro j
        by_cases hx1 : x j = 1
        · exact ⟨none, 0, Or.inr rfl, fun k' hk => by simp at hk,
            fun _ => hx1, fun k' hk => by simp at hk⟩
        · have hlt : x j < P.upper j := hxlt j hx1
          have hex2 : ∃ k, k ≤ t j ∧ x j < Q j k :=
            ⟨t j, le_rfl, by rw [hQt j]; exact hlt⟩
          have hkspec := Nat.find_spec hex2
          have hkpos : 0 < Nat.find hex2 := by
            by_contra h0
            have h00 : Nat.find hex2 = 0 := Nat.eq_zero_of_le_zero (by omega)
            have hlt0 : x j < P.lower j := by
              have h2 := Nat.find_spec hex2
              rw [h00, hQ0 j] at h2
              exact h2.2
            exact (hxge j).not_gt hlt0
          refine ⟨some (Nat.find hex2), Nat.find hex2, Or.inl rfl,
            fun k' hk => ?_, fun h => by simp at h, fun k' hk => ?_⟩
          · have : k' = Nat.find hex2 := by injection hk with h; exact h.symm
            rw [this]
            exact ⟨hkpos, hkspec.1⟩
          · have : k' = Nat.find hex2 := by injection hk with h; exact h.symm
            rw [this]
            refine ⟨?_, hkspec.2⟩
            apply le_of_not_gt
            intro hgt
            have hle := Nat.find_min' hex2 ⟨(Nat.sub_le _ _).trans hkspec.1, hgt⟩
            omega
      let mf : Fin n → Option ℕ := fun j => Classical.choose (hex j)
      let kf : Fin n → ℕ := fun j => Classical.choose (Classical.choose_spec (hex j))
      refine ⟨mf, kf, fun j => (Classical.choose_spec (Classical.choose_spec (hex j))).1,
        fun j k' hk => (Classical.choose_spec (Classical.choose_spec (hex j))).2.1 k' hk,
        hsol.1, fun j h => (Classical.choose_spec (Classical.choose_spec (hex j))).2.2.1 h,
        fun j k' hk => (Classical.choose_spec (Classical.choose_spec (hex j))).2.2.2 k' hk, hsol.2⟩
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
    have he : {x : Audit.A5277.Vec P | P.maxSol x} =
        ⋃ m ∈ {m : Fin P.n → Audit.A5277.ChoiceM | P.M m},
          {x : Audit.A5277.Vec P | P.eq9 m x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hmax
        have hvalid : P.lower ≤ P.upper := hmax.1.valid
        have hiff := h P.m P.n P.hm P.hn P.a P.b
          (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb P.lower P.upper hCheck hHat
          P.t (fun j k => P.q j k) (fun j => P.q_zero j)
          (fun j => P.q_last hvalid j)
          (fun j k hk => P.q_lt j (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk))
          (fun j k hk ht => by obtain ⟨i, hi⟩ := P.q_col j hk ht; exact ⟨i, hi.symm⟩)
          hcard
        obtain ⟨mf, kf, hmf, hkf, hbox, hnone, hband, htot⟩ :=
          (hiff x).mpr ⟨hmax.1.1, hmax.1.2, fun y hy hle => hmax.2 y ⟨hy.1, hy.2⟩ hle⟩
        have ht0 : ∀ j, P.lower j = P.upper j → P.t j = 0 := by
          intro j heq
          by_contra hne
          have hpos : 0 < P.t j := Nat.pos_of_ne_zero hne
          have hlt : P.q j 0 < P.q j (P.t j) := P.q_lt j hpos le_rfl
          rw [P.q_zero j, P.q_last hvalid j] at hlt
          exact hlt.ne heq
        have hM : P.M mf := by
          intro j
          rcases hmf j with hsome | hnone2
          · rw [hsome]
            obtain ⟨hk1, hk2⟩ := hkf j (kf j) hsome
            refine ⟨?_, by omega⟩
            unfold Audit.A5277.DataA.Kj
            by_cases heq : P.lower j = P.upper j
            · rw [if_pos heq]
              have h0 : P.t j = 0 := ht0 j heq
              omega
            · rw [if_neg heq]
              exact ⟨hk1, hk2⟩
          · rw [hnone2]
            trivial
        have hb9 : ∀ j, P.band9 j (mf j) (x j) := by
          intro j
          rcases hmf j with hsome | hnone2
          · rw [hsome]
            show P.q j (kf j - 1) ≤ x j ∧ x j < P.q j (kf j)
            exact hband j (kf j) hsome
          · rw [hnone2]
            exact hnone j hnone2
        refine ⟨mf, hM, hb9, fun i => ?_⟩
        calc ∑ j, P.term9 i j (mf j) (x j)
            = ∑ j, min (P.a i j) (x j) :=
              Finset.sum_congr rfl (fun j _ => P.term9_eq i j (hM j) (hb9 j))
          _ = P.b i := htot i
      · rintro ⟨m, hM, heq9⟩
        have hsol : P.sol x := (Audit.A5277.DataA.eq9_iff hM x).mp heq9 |>.1
        exact hsol.max_iff.mpr (fun j hne =>
          (P.band9_bounds j (hM j) (heq9.1 j)).2.1 hne)
    refine ⟨?_, he⟩
    rw [Audit.A5277.DataA.algorithm2]
    by_cases hone : P.sol 1
    · rw [if_pos hone]
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rw [hx]
        exact ⟨hone, fun y hy hle => le_antisymm (fun j => (hy.1 j).2) hle⟩
      · intro hmax
        exact (hmax.2 1 hone (fun j => (hmax.1.1 j).2)).symm
    · rw [if_neg hone]
      exact he.symm

end Sub.S6029
