import Audit.A2498

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6451

-- Proof of Audit.A2498.claim_19 (Heng-Ding-Zhou Theorem 18: minimal ternary linear codes)
-- Completely elementary integer-algebra proof via QuadraticAlgebra ℤ (-1) (-1) and Krawtchouk sums.

private abbrev Z3Ring := QuadraticAlgebra ℤ (-1) (-1)

private def omZ : Z3Ring := QuadraticAlgebra.omega

private lemma omZ_sq : omZ ^ 2 = -1 - omZ := by
  unfold omZ
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  ext <;> simp <;> ring

private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_add_eq_zero_iff (x y : ZMod 3) : x + y = 0 ↔ x = 2 * y := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;> decide

private lemma zmod3_add_two_mul_eq_zero_iff (x y : ZMod 3) : x + 2 * y = 0 ↔ x = y := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;> decide

private lemma zmod3_two_mul_eq_zero_iff (x : ZMod 3) : 2 * x = 0 ↔ x = 0 := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

private lemma zmod3_two_mul_two_add (x : ZMod 3) : 2 * x + 2 * x = x := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

private lemma zmod3_add_self_eq_two_mul (x : ZMod 3) : x + x = 2 * x := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

private lemma omZ_cube : omZ ^ 3 = 1 := by
  calc omZ ^ 3 = omZ ^ 2 * omZ := by ring
    _ = (-1 - omZ) * omZ := by rw [omZ_sq]
    _ = -omZ - omZ ^ 2 := by ring
    _ = -omZ - (-1 - omZ) := by rw [omZ_sq]
    _ = 1 := by ring

private def chi3 (z : ZMod 3) : Z3Ring :=
  omZ ^ z.val

private lemma chi3_zero : chi3 0 = 1 := by
  simp [chi3]

private lemma chi3_add (a b : ZMod 3) : chi3 (a + b) = chi3 a * chi3 b := by
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  have h12 : ((1 : ZMod 3) + 2) = 0 := by decide
  have h21 : ((2 : ZMod 3) + 1) = 0 := by decide
  have h11 : ((1 : ZMod 3) + 1) = 2 := by decide
  have h22 : ((2 : ZMod 3) + 2) = 1 := by decide
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp [chi3_zero]
  · simp [chi3_zero]
  · simp [chi3_zero]
  · simp [chi3_zero]
  · rw [h11]; simp only [chi3, h1, h2]; ring
  · rw [h12, chi3_zero]; simp only [chi3, h1, h2]; calc (1 : Z3Ring) = omZ ^ 3 := omZ_cube.symm
      _ = omZ ^ 1 * omZ ^ 2 := by ring
  · simp [chi3_zero]
  · rw [h21, chi3_zero]; simp only [chi3, h1, h2]; calc (1 : Z3Ring) = omZ ^ 3 := omZ_cube.symm
      _ = omZ ^ 2 * omZ ^ 1 := by ring
  · rw [h22]; simp only [chi3, h1, h2]; calc omZ ^ 1 = omZ ^ 3 * omZ := by rw [omZ_cube]; ring
      _ = omZ ^ 2 * omZ ^ 2 := by ring

private lemma chi3_one_add_two : chi3 1 + chi3 2 = -1 := by
  simp only [chi3]
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  rw [h1, h2, pow_one, omZ_sq]
  ring

private lemma chi3_nonzero_sum (a : ZMod 3) :
    chi3 (a * 1) + chi3 (a * 2) = ((if a = 0 then (2 : ℤ) else (-1 : ℤ)) : Z3Ring) := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp [chi3_zero]; ring
  · simp only [one_mul, show (1 : ZMod 3) ≠ 0 by decide, ite_false]
    simpa using chi3_one_add_two
  · have h1 : (2 : ZMod 3) * 1 = 2 := by decide
    have h2 : (2 : ZMod 3) * 2 = 1 := by decide
    simp only [h1, h2, show (2 : ZMod 3) ≠ 0 by decide, ite_false]
    rw [add_comm]
    simpa using chi3_one_add_two

private lemma chi3_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    chi3 (∑ i ∈ s, f i) = ∏ i ∈ s, chi3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi3_add, ih]

private def hamWt {m : ℕ} (x : Fin m → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card

private def suppSet {m : ℕ} (x : Fin m → ZMod 3) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => x i ≠ 0)

private lemma hamWt_neg {m : ℕ} (x : Fin m → ZMod 3) : hamWt (-x) = hamWt x := by
  unfold hamWt
  congr 1
  ext i
  simp

private lemma hamWt_smul_ne_zero {m : ℕ} {a : ZMod 3} (ha : a ≠ 0) (x : Fin m → ZMod 3) :
    hamWt (a • x) = hamWt x := by
  unfold hamWt
  congr 1
  ext i
  simp [ha]

private lemma gFun_eq_ite {m k : ℕ} (x : Fin m → ZMod 3) :
    Audit.A2498.gFun m k x = if 1 ≤ hamWt x ∧ hamWt x ≤ k then 1 else 0 := rfl

private lemma card_suppSet_eq {m : ℕ} (I : Finset (Fin m)) :
    (Finset.univ.filter (fun x : Fin m → ZMod 3 => suppSet x = I)).card = 2 ^ I.card := by
  let S : Finset (Fin m → ZMod 3) := Finset.univ.filter (fun x => suppSet x = I)
  let e : S ≃ (I → Bool) :=
    { toFun := fun x j => decide (x.1 j.1 = 1)
      invFun := fun b =>
        ⟨fun i => if h : i ∈ I then (if b ⟨i, h⟩ then 1 else 2) else 0, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext i
          simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ I
          · rw [dif_pos h]
            simp only [h, iff_true]
            cases b ⟨i, h⟩ <;> decide
          · rw [dif_neg h]
            simp [h]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        have hx' : suppSet x = I := (Finset.mem_filter.mp hx).2
        by_cases h : i ∈ I
        · rw [dif_pos h]
          have hmem : i ∈ suppSet x := hx'.symm ▸ h
          have hne : x i ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases zmod3_cases (x i) with h0 | h1 | h2
          · exact (hne h0).elim
          · simp only [h1]; decide
          · simp only [h2]; decide
        · rw [dif_neg h]
          by_contra hne
          have hne' : x i ≠ 0 := Ne.symm hne
          have hmem : i ∈ suppSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
          rw [hx'] at hmem
          exact h hmem
      right_inv := fun b => by
        ext ⟨i, hi⟩
        dsimp only
        simp only [dif_pos hi]
        cases b ⟨i, hi⟩ <;> decide }
  change S.card = 2 ^ I.card
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma card_sphere {m t : ℕ} :
    (Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = t)).card = 2 ^ t * Nat.choose m t := by
  have hpart :
      (Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = t)).card =
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
          (Finset.univ.filter (fun x : Fin m → ZMod 3 => suppSet x = I)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.subset_univ]
      constructor
      · intro h; exact ⟨suppSet x, h, rfl⟩
      · rintro ⟨I, hI, hEq⟩; change (suppSet x).card = t; rw [hEq, hI]
    · intro I _ J _ hIJ
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      have h1 := (Finset.mem_filter.mp hxI).2
      have h2 := (Finset.mem_filter.mp hxJ).2
      exact hIJ (h1.symm.trans h2)
  rw [hpart]
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
      (Finset.univ.filter (fun x : Fin m → ZMod 3 => suppSet x = I)).card = 2 ^ t := by
    intro I hI
    rw [card_suppSet_eq, (Finset.mem_powersetCard.mp hI).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_ball_pos {m k : ℕ} :
    (Finset.univ.filter (fun x : Fin m → ZMod 3 => 1 ≤ hamWt x ∧ hamWt x ≤ k)).card =
      ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j := by
  have hpart :
      (Finset.univ.filter (fun x : Fin m → ZMod 3 => 1 ≤ hamWt x ∧ hamWt x ≤ k)).card =
        ∑ j ∈ Finset.Icc 1 k, (Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro h; exact ⟨hamWt x, h, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  rw [hpart]
  refine Finset.sum_congr rfl (fun j _ => card_sphere)

private lemma sum_chi3_suppSet {m : ℕ} (v : Fin m → ZMod 3) (I : Finset (Fin m)) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => suppSet x = I),
      chi3 (Audit.A2498.dotProd3 v x)) =
    (((-1 : ℤ) ^ (I ∩ suppSet v).card * (2 : ℤ) ^ (I \ suppSet v).card : ℤ) : Z3Ring) := by
  let S : Finset (Fin m → ZMod 3) := Finset.univ.filter (fun x => suppSet x = I)
  let e : (I → Bool) ≃ S :=
    { toFun := fun b =>
        ⟨fun i => if h : i ∈ I then (if b ⟨i, h⟩ then 1 else 2) else 0, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext i
          simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ I
          · rw [dif_pos h]
            simp only [h, iff_true]
            cases b ⟨i, h⟩ <;> decide
          · rw [dif_neg h]
            simp [h]⟩
      invFun := fun x j => decide (x.1 j.1 = 1)
      left_inv := fun b => by
        ext ⟨i, hi⟩
        dsimp only
        simp only [dif_pos hi]
        cases b ⟨i, hi⟩ <;> decide
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        have hx' : suppSet x = I := (Finset.mem_filter.mp hx).2
        by_cases h : i ∈ I
        · rw [dif_pos h]
          have hmem : i ∈ suppSet x := hx'.symm ▸ h
          have hne : x i ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases zmod3_cases (x i) with h0 | h1 | h2
          · exact (hne h0).elim
          · simp only [h1]; decide
          · simp only [h2]; decide
        · rw [dif_neg h]
          by_contra hne
          have hne' : x i ≠ 0 := Ne.symm hne
          have hmem : i ∈ suppSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
          rw [hx'] at hmem
          exact h hmem }
  have hsum_eq :
      (∑ x ∈ S, chi3 (Audit.A2498.dotProd3 v x)) =
      ∑ b : I → Bool, chi3 (Audit.A2498.dotProd3 v (e b).1) := by
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e (fun x : S => chi3 (Audit.A2498.dotProd3 v x.1))).symm
  change (∑ x ∈ S, chi3 (Audit.A2498.dotProd3 v x)) = _
  rw [hsum_eq]
  have hterm : ∀ b : I → Bool,
      chi3 (Audit.A2498.dotProd3 v (e b).1) =
        ∏ j : I, chi3 (v j.1 * (if b j then 1 else 2)) := by
    intro b
    unfold Audit.A2498.dotProd3
    rw [chi3_sum]
    have hsplit : (∏ i : Fin m, chi3 (v i * (e b).1 i)) =
        ∏ i ∈ I, chi3 (v i * (e b).1 i) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => ?_)
      simp [e, dif_neg hi, chi3_zero]
    rw [hsplit, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [e, dif_pos j.2]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : I) (c : Bool) => chi3 (v j.1 * (if c then 1 else 2)))]
  have hbool : ∀ j : I,
      (∑ c : Bool, chi3 (v j.1 * (if c then 1 else 2))) =
        ((if v j.1 = 0 then (2 : ℤ) else (-1 : ℤ)) : Z3Ring) := by
    intro j
    rw [Fintype.sum_bool]
    simp only [ite_true, ite_false]
    exact chi3_nonzero_sum (v j.1)
  simp_rw [hbool]
  rw [Finset.prod_coe_sort I (fun i => ((if v i = 0 then (2 : ℤ) else (-1 : ℤ)) : Z3Ring))]
  trans ((∏ i ∈ I, if v i = 0 then (2 : ℤ) else (-1 : ℤ) : ℤ) : Z3Ring)
  · rw [Int.cast_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hv : v i = 0 <;> simp [hv]
  congr 1
  have hpart : I = (I ∩ suppSet v) ∪ (I \ suppSet v) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (I ∩ suppSet v) (I \ suppSet v) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj]
  congr 1
  · have h1 : ∀ j ∈ I ∩ suppSet v, (if v j = 0 then (2 : ℤ) else (-1 : ℤ)) = -1 := by
      intro j hj
      have hne : v j ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      rw [if_neg hne]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  · have h2 : ∀ j ∈ I \ suppSet v, (if v j = 0 then (2 : ℤ) else (-1 : ℤ)) = 2 := by
      intro j hj
      have hnot : j ∉ suppSet v := (Finset.mem_sdiff.mp hj).2
      have hz : v j = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [if_pos hz]
    rw [Finset.prod_congr rfl h2, Finset.prod_const]

private lemma sum_chi3_sphere {m t : ℕ} (v : Fin m → ZMod 3) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = t),
      chi3 (Audit.A2498.dotProd3 v x)) =
    ((Audit.A2498.krawtchouk 3 t (hamWt v) m : ℤ) : Z3Ring) := by
  have hpart :
      (∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = t),
        chi3 (Audit.A2498.dotProd3 v x)) =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => suppSet x = I),
          chi3 (Audit.A2498.dotProd3 v x) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.subset_univ]
      constructor
      · intro h; exact ⟨suppSet x, h, rfl⟩
      · rintro ⟨I, hI, hEq⟩; change (suppSet x).card = t; rw [hEq, hI]
    · intro I _ J _ hIJ
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      exact hIJ ((Finset.mem_filter.mp hxI).2.symm.trans (Finset.mem_filter.mp hxJ).2)
  rw [hpart]
  simp_rw [sum_chi3_suppSet]
  rw [← Int.cast_sum]
  congr 1
  unfold Audit.A2498.krawtchouk
  have hnorm : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
  simp_rw [hnorm]
  -- Partition powersetCard t by j = (I ∩ suppSet v).card
  have hgroup :
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
        (-1 : ℤ) ^ (I ∩ suppSet v).card * (2 : ℤ) ^ (I \ suppSet v).card) =
      ∑ j ∈ Finset.range (t + 1),
        ∑ I ∈ ((Finset.univ : Finset (Fin m)).powersetCard t).filter
          (fun I => (I ∩ suppSet v).card = j),
          (-1 : ℤ) ^ (I ∩ suppSet v).card * (2 : ℤ) ^ (I \ suppSet v).card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro hI
        refine ⟨(I ∩ suppSet v).card, ?_, hI, rfl⟩
        have hle : (I ∩ suppSet v).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
        omega
      · rintro ⟨_, _, hI, _⟩; exact hI
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I hIi hIj
      exact hij ((Finset.mem_filter.mp hIi).2.symm.trans (Finset.mem_filter.mp hIj).2)
  rw [hgroup]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm : ∀ I ∈ ((Finset.univ : Finset (Fin m)).powersetCard t).filter
      (fun I => (I ∩ suppSet v).card = j),
      (-1 : ℤ) ^ (I ∩ suppSet v).card * (2 : ℤ) ^ (I \ suppSet v).card =
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (t - j) := by
    intro I hI
    obtain ⟨hIcard, hjEq⟩ := Finset.mem_filter.mp hI
    have hIc : I.card = t := (Finset.mem_powersetCard.mp hIcard).2
    have hdiff : (I \ suppSet v).card = t - j := by
      have hsum := Finset.card_sdiff_add_card_inter I (suppSet v)
      omega
    rw [hjEq, hdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Count subsets I of size t with |I ∩ suppSet v| = j
  have hcount :
      (((Finset.univ : Finset (Fin m)).powersetCard t).filter
        (fun I => (I ∩ suppSet v).card = j)).card =
      Nat.choose (hamWt v) j * Nat.choose (m - hamWt v) (t - j) := by
    let S := suppSet v
    let Sc := (Finset.univ : Finset (Fin m)) \ S
    have hSc_card : Sc.card = m - hamWt v := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      rfl
    have hbij :
        (((Finset.univ : Finset (Fin m)).powersetCard t).filter
          (fun I => (I ∩ S).card = j)).card =
        ((S.powersetCard j) ×ˢ (Sc.powersetCard (t - j))).card := by
      refine Finset.card_bij (fun I _ => (I ∩ S, I \ S)) ?_ ?_ ?_
      · intro I hI
        obtain ⟨hIt, hIj⟩ := Finset.mem_filter.mp hI
        have hIc : I.card = t := (Finset.mem_powersetCard.mp hIt).2
        have hdiff : (I \ S).card = t - j := by
          have := Finset.card_sdiff_add_card_inter I S; omega
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hIj⟩, ⟨?_, hdiff⟩⟩
        intro a ha
        rw [Finset.mem_sdiff] at ha ⊢
        exact ⟨Finset.mem_univ a, ha.2⟩
      · intro I₁ _ I₂ _ h
        have h1 : I₁ ∩ S = I₂ ∩ S := congrArg Prod.fst h
        have h2 : I₁ \ S = I₂ \ S := congrArg Prod.snd h
        ext a
        by_cases ha : a ∈ S
        · have := Finset.ext_iff.mp h1 a; simp [ha] at this; exact this
        · have := Finset.ext_iff.mp h2 a; simp [ha] at this; exact this
      · intro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        obtain ⟨⟨hAS, hAc⟩, ⟨hBSc, hBc⟩⟩ := hAB
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro a haA haB
          exact (Finset.mem_sdiff.mp (hBSc haB)).2 (hAS haA)
        refine ⟨A ∪ B, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
          · have : (A ∪ B) ∩ S = A := by
              ext a
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨haA | haB, haS⟩
                · exact haA
                · exact ((Finset.mem_sdiff.mp (hBSc haB)).2 haS).elim
              · intro haA; exact ⟨Or.inl haA, hAS haA⟩
            rw [this, hAc]
        · refine Prod.ext ?_ ?_
          · ext a
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨haA | haB, haS⟩
              · exact haA
              · exact ((Finset.mem_sdiff.mp (hBSc haB)).2 haS).elim
            · intro haA; exact ⟨Or.inl haA, hAS haA⟩
          · ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨haA | haB, haS⟩
              · exact (haS (hAS haA)).elim
              · exact haB
            · intro haB; exact ⟨Or.inr haB, (Finset.mem_sdiff.mp (hBSc haB)).2⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hSc_card]
    rfl
  rw [hcount]
  push_cast
  ring

private lemma card_dotProd3_eq_zero {m : ℕ} {v : Fin m → ZMod 3} (hv : v ≠ 0) :
    (Finset.univ.filter (fun x : Fin m → ZMod 3 => Audit.A2498.dotProd3 v x = 0)).card =
      3 ^ (m - 1) := by
  have hex : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by subst h; exact i₀.elim0)
  have hsum_split : ∀ f : Fin m → ZMod 3,
      (∑ i : Fin m, f i) = f i₀ + ∑ j : {j : Fin m // j ≠ i₀}, f j.1 := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  let Z : Finset (Fin m → ZMod 3) :=
    Finset.univ.filter (fun x => Audit.A2498.dotProd3 v x = 0)
  let e : Z ≃ ({j : Fin m // j ≠ i₀} → ZMod 3) :=
    { toFun := fun x j => x.1 j.1
      invFun := fun y =>
        ⟨fun i => if h : i = i₀ then -(v i₀)⁻¹ * ∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j
          else y ⟨i, h⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          unfold Audit.A2498.dotProd3
          rw [hsum_split]
          dsimp only
          rw [dif_pos rfl]
          have hsub :
              (∑ j : {j : Fin m // j ≠ i₀},
                v j.1 * (if h : j.1 = i₀ then
                  -(v i₀)⁻¹ * ∑ k : {k : Fin m // k ≠ i₀}, v k.1 * y k
                else y ⟨j.1, h⟩)) =
              ∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [dif_neg j.2]
          rw [hsub]
          have hmul : v i₀ * (-(v i₀)⁻¹ * ∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j) =
              -(∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j) := by
            have hv1 : v i₀ * (v i₀)⁻¹ = 1 := mul_inv_cancel₀ hi₀
            calc v i₀ * (-(v i₀)⁻¹ * ∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j)
                = -(v i₀ * (v i₀)⁻¹) * ∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j := by ring
              _ = -(∑ j : {j : Fin m // j ≠ i₀}, v j.1 * y j) := by rw [hv1]; ring
          rw [hmul, neg_add_cancel]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        have hx' : Audit.A2498.dotProd3 v x = 0 := (Finset.mem_filter.mp hx).2
        by_cases h : i = i₀
        · subst h
          rw [dif_pos rfl]
          unfold Audit.A2498.dotProd3 at hx'
          rw [hsum_split] at hx'
          have hx'' : v i * x i = -(∑ j : {j : Fin m // j ≠ i}, v j.1 * x j.1) :=
            eq_neg_of_add_eq_zero_left hx'
          calc -(v i)⁻¹ * ∑ j : {j : Fin m // j ≠ i}, v j.1 * x j.1
              = (v i)⁻¹ * -(∑ j : {j : Fin m // j ≠ i}, v j.1 * x j.1) := by ring
            _ = (v i)⁻¹ * (v i * x i) := by rw [← hx'']
            _ = ((v i)⁻¹ * v i) * x i := by ring
            _ = x i := by rw [inv_mul_cancel₀ hi₀, one_mul]
        · rw [dif_neg h]
      right_inv := fun y => by
        ext ⟨j, hj⟩
        dsimp only
        rw [dif_neg hj] }
  change Z.card = 3 ^ (m - 1)
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card]
  have hcard : Fintype.card {j : Fin m // j ≠ i₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]

private lemma subWt_smul_ne_zero {α : Type} [Fintype α] {a : ZMod 3} (ha : a ≠ 0)
    (c : α → ZMod 3) : Audit.A2498.subWt (a • c) = Audit.A2498.subWt c := by
  unfold Audit.A2498.subWt
  congr 1
  ext x
  simp [ha]

private lemma subWt_codeword_one {m k : ℕ} (hm : 1 ≤ m) {v : Fin m → ZMod 3} (hv : v ≠ 0) :
    (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, v)) : ℤ) =
      (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) + Audit.A2498.lloyd 3 k (hamWt v) m - 1 := by
  let S : Finset (Fin m → ZMod 3) :=
    Finset.univ.filter (fun x => 1 ≤ hamWt x ∧ hamWt x ≤ k)
  let Z0 : Finset (Fin m → ZMod 3) :=
    Finset.univ.filter (fun x => Audit.A2498.dotProd3 v x = 0)
  let S0 : Finset (Fin m → ZMod 3) := S.filter (fun x => Audit.A2498.dotProd3 v x = 0)
  let S1 : Finset (Fin m → ZMod 3) := S.filter (fun x => Audit.A2498.dotProd3 v x = 1)
  let S2 : Finset (Fin m → ZMod 3) := S.filter (fun x => Audit.A2498.dotProd3 v x = 2)
  have hS12 : S1.card = S2.card := by
    refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hxv⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hamWt_neg] at hxS ⊢
        exact hxS
      · have hneg : Audit.A2498.dotProd3 v (-x) = -Audit.A2498.dotProd3 v x := by
          unfold Audit.A2498.dotProd3
          simp [Finset.sum_neg_distrib]
        rw [hneg, hxv]
        decide
    · intro x₁ _ x₂ _ h; exact neg_inj.mp h
    · intro y hy
      obtain ⟨hyS, hyv⟩ := Finset.mem_filter.mp hy
      refine ⟨-y, Finset.mem_filter.mpr ⟨?_, ?_⟩, neg_neg y⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hamWt_neg] at hyS ⊢
        exact hyS
      · have hneg : Audit.A2498.dotProd3 v (-y) = -Audit.A2498.dotProd3 v y := by
          unfold Audit.A2498.dotProd3
          simp [Finset.sum_neg_distrib]
        rw [hneg, hyv]
        decide
  -- Sum chi3 over S ∪ {0} equals lloyd 3 k (hamWt v) m
  have hsum_ball :
      1 + ∑ x ∈ S, chi3 (Audit.A2498.dotProd3 v x) =
        ((Audit.A2498.lloyd 3 k (hamWt v) m : ℤ) : Z3Ring) := by
    unfold Audit.A2498.lloyd
    rw [Int.cast_sum]
    simp_rw [← sum_chi3_sphere v]
    rw [Finset.sum_range_succ']
    have hsp0 : Finset.univ.filter (fun x : Fin m → ZMod 3 => hamWt x = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        ext i
        by_contra hne
        have : 0 < hamWt x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
        omega
      · rintro rfl
        simp [hamWt]
    have hdot0 : Audit.A2498.dotProd3 v 0 = 0 := by simp [Audit.A2498.dotProd3]
    rw [hsp0, Finset.sum_singleton, hdot0, chi3_zero, add_comm]
    congr 1
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hamWt x - 1, by omega, by omega⟩
      · rintro ⟨t, ht, hwt⟩
        omega
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h1 := (Finset.mem_filter.mp hxi).2
      have h2 := (Finset.mem_filter.mp hxj).2
      omega
  have hsum_S :
      (∑ x ∈ S, chi3 (Audit.A2498.dotProd3 v x)) =
        (((S0.card : ℤ) - (S2.card : ℤ)) : Z3Ring) := by
    have hpart : S = S0 ∪ (S1 ∪ S2) := by
      ext x
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases zmod3_cases (Audit.A2498.dotProd3 v x) with h0 | h1 | h2
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr (Or.inl ⟨hx, h1⟩)
        · exact Or.inr (Or.inr ⟨hx, h2⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx12
      have h0 := (Finset.mem_filter.mp hx0).2
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · have h1 := (Finset.mem_filter.mp hx1).2; rw [h0] at h1; exact absurd h1 (by decide)
      · have h2 := (Finset.mem_filter.mp hx2).2; rw [h0] at h2; exact absurd h2 (by decide)
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h1] at h2; exact absurd h2 (by decide)
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd0, Finset.sum_union hd12]
    have h0 : ∑ x ∈ S0, chi3 (Audit.A2498.dotProd3 v x) = (S0.card : Z3Ring) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2, chi3_zero])]
      simp
    have h1 : ∑ x ∈ S1, chi3 (Audit.A2498.dotProd3 v x) = (S1.card : Z3Ring) * chi3 1 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
      simp [nsmul_eq_mul]
    have h2 : ∑ x ∈ S2, chi3 (Audit.A2498.dotProd3 v x) = (S2.card : Z3Ring) * chi3 2 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
      simp [nsmul_eq_mul]
    rw [h0, h1, h2, hS12]
    calc (S0.card : Z3Ring) + ((S2.card : Z3Ring) * chi3 1 + (S2.card : Z3Ring) * chi3 2)
        = (S0.card : Z3Ring) + (S2.card : Z3Ring) * (chi3 1 + chi3 2) := by ring
      _ = (S0.card : Z3Ring) + (S2.card : Z3Ring) * (-1) := by rw [chi3_one_add_two]
      _ = (((S0.card : ℤ) - (S2.card : ℤ)) : Z3Ring) := by push_cast; ring
  have hlloyd_eq : (1 : ℤ) + (S0.card : ℤ) - (S2.card : ℤ) =
      Audit.A2498.lloyd 3 k (hamWt v) m := by
    rw [hsum_S] at hsum_ball
    have hre := congrArg QuadraticAlgebra.re hsum_ball
    have hL : (1 + (((S0.card : ℤ) - (S2.card : ℤ)) : Z3Ring)).re =
        1 + (S0.card : ℤ) - (S2.card : ℤ) := by
      have : (1 + (((S0.card : ℤ) - (S2.card : ℤ)) : Z3Ring)) =
          (((1 + (S0.card : ℤ) - (S2.card : ℤ)) : ℤ) : Z3Ring) := by push_cast; ring
      rw [this]; rfl
    have hR : ((Audit.A2498.lloyd 3 k (hamWt v) m : ℤ) : Z3Ring).re =
        Audit.A2498.lloyd 3 k (hamWt v) m := rfl
    rw [hL, hR] at hre
    exact hre
  -- Now relate subWt to zeroSet = (Z0 \ S0) ∪ S2!
  let zeroAll : Finset (Fin m → ZMod 3) :=
    Finset.univ.filter (fun x => Audit.A2498.gFun m k x + Audit.A2498.dotProd3 v x = 0)
  have hzero_eq : zeroAll = (Z0 \ S0) ∪ S2 := by
    ext x
    dsimp only [zeroAll, Z0, S0, S2, S]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [gFun_eq_ite]
    by_cases hS : 1 ≤ hamWt x ∧ hamWt x ≤ k
    · rw [if_pos hS]
      simp only [hS, true_and, not_and, not_not]
      constructor
      · intro h
        right
        rcases zmod3_cases (Audit.A2498.dotProd3 v x) with h0 | h1 | h2
        · rw [h0] at h; exact absurd h (by decide)
        · rw [h1] at h; exact absurd h (by decide)
        · exact h2
      · rintro (⟨h0, hne⟩ | h2)
        · exact (hne h0).elim
        · rw [h2]; decide
    · rw [if_neg hS, zero_add]
      simp [hS]
  have hdisj_z : Disjoint (Z0 \ S0) S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hz : Audit.A2498.dotProd3 v x = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
    have h2' : Audit.A2498.dotProd3 v x = 2 := (Finset.mem_filter.mp h2).2
    rw [hz] at h2'; exact absurd h2' (by decide)
  have hS0_sub : S0 ⊆ Z0 := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
  have hzero_card : (zeroAll.card : ℤ) = (3 : ℤ) ^ (m - 1) - (S0.card : ℤ) + (S2.card : ℤ) := by
    rw [hzero_eq, Finset.card_union_of_disjoint hdisj_z, Finset.card_sdiff_of_subset hS0_sub]
    have hZ0c : Z0.card = 3 ^ (m - 1) := card_dotProd3_eq_zero hv
    have hle : S0.card ≤ Z0.card := Finset.card_le_card hS0_sub
    rw [hZ0c] at hle ⊢
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  have h0_mem : (0 : Fin m → ZMod 3) ∈ zeroAll := by
    simp [zeroAll, Audit.A2498.gFun, Audit.A2498.dotProd3]
  have hsubWt_eq :
      Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, v)) =
        3 ^ m - zeroAll.card := by
    have hcompl :
        (Finset.univ.filter (fun x : Fin m → ZMod 3 =>
          Audit.A2498.gFun m k x + Audit.A2498.dotProd3 v x ≠ 0)).card =
        3 ^ m - zeroAll.card := by
      have htot : zeroAll.card +
          (Finset.univ.filter (fun x : Fin m → ZMod 3 =>
            Audit.A2498.gFun m k x + Audit.A2498.dotProd3 v x ≠ 0)).card = 3 ^ m := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : zeroAll ∪ Finset.univ.filter (fun x : Fin m → ZMod 3 =>
              Audit.A2498.gFun m k x + Audit.A2498.dotProd3 v x ≠ 0) = Finset.univ := by
            ext x; simp [zeroAll, em]
          rw [hun, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    rw [← hcompl]
    unfold Audit.A2498.subWt
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      simp only [Audit.A2498.ternaryCodeMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hne⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := by
        intro h; subst h; exact hne (Finset.mem_filter.mp h0_mem).2
      refine ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [Audit.A2498.ternaryCodeMap] using hne
  have hle_tot : zeroAll.card ≤ 3 ^ m := by
    calc zeroAll.card ≤ (Finset.univ : Finset (Fin m → ZMod 3)).card := Finset.card_le_univ _
      _ = 3 ^ m := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hsubWt_eq, Nat.cast_sub hle_tot]
  push_cast
  rw [hzero_card]
  linarith

private lemma subWt_codeword {m k : ℕ} (hm : 1 ≤ m) (u : ZMod 3) (v : Fin m → ZMod 3) :
    (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (u, v)) : ℤ) =
      if u = 0 then (if v = 0 then 0 else (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1))
      else if v = 0 then ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ)
      else (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) + Audit.A2498.lloyd 3 k (hamWt v) m - 1 := by
  by_cases hu : u = 0
  · rw [if_pos hu]; subst hu
    by_cases hv : v = 0
    · rw [if_pos hv]; subst hv
      simp [Audit.A2498.subWt, Audit.A2498.ternaryCodeMap, Audit.A2498.dotProd3]
    · rw [if_neg hv]
      let Z0 : Finset (Fin m → ZMod 3) :=
        Finset.univ.filter (fun x => Audit.A2498.dotProd3 v x = 0)
      have hsub :
          Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (0, v)) =
            3 ^ m - 3 ^ (m - 1) := by
        have hcompl :
            (Finset.univ.filter (fun x : Fin m → ZMod 3 => Audit.A2498.dotProd3 v x ≠ 0)).card =
              3 ^ m - 3 ^ (m - 1) := by
          have htot : Z0.card +
              (Finset.univ.filter (fun x : Fin m → ZMod 3 => Audit.A2498.dotProd3 v x ≠ 0)).card =
              3 ^ m := by
            rw [← Finset.card_union_of_disjoint]
            · have hun : Z0 ∪ Finset.univ.filter (fun x : Fin m → ZMod 3 =>
                  Audit.A2498.dotProd3 v x ≠ 0) = Finset.univ := by
                ext x; simp [Z0, em]
              rw [hun, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
            · rw [Finset.disjoint_left]
              intro x h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hZ0c : Z0.card = 3 ^ (m - 1) := card_dotProd3_eq_zero hv
          omega
        rw [← hcompl]
        unfold Audit.A2498.subWt
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have hne := (Finset.mem_filter.mp hx).2
          simp only [Audit.A2498.ternaryCodeMap, LinearMap.coe_mk, AddHom.coe_mk, zero_mul,
            zero_add] at hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hne⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          have hne := (Finset.mem_filter.mp hx).2
          have hx0 : x ≠ 0 := by intro h; subst h; exact hne (by simp [Audit.A2498.dotProd3])
          refine ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa [Audit.A2498.ternaryCodeMap] using hne
      have hpow : 3 ^ (m - 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      rw [hsub, Nat.cast_sub hpow]
      push_cast
      rfl
  · rw [if_neg hu]
    by_cases hv : v = 0
    · rw [if_pos hv]; subst hv
      have hsub :
          Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (u, 0)) =
            ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j := by
        rw [← card_ball_pos]
        unfold Audit.A2498.subWt
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have hne := (Finset.mem_filter.mp hx).2
          simp only [Audit.A2498.ternaryCodeMap, LinearMap.coe_mk, AddHom.coe_mk,
            Audit.A2498.dotProd3, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            gFun_eq_ite] at hne
          have hcond : 1 ≤ hamWt x.1 ∧ hamWt x.1 ≤ k := by
            by_contra hc; rw [if_neg hc, mul_zero] at hne; exact hne rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hcond⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          have hcond := (Finset.mem_filter.mp hx).2
          have hx0 : x ≠ 0 := by
            intro h; subst h
            have : hamWt (0 : Fin m → ZMod 3) = 0 := by simp [hamWt]
            omega
          refine ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [Audit.A2498.ternaryCodeMap, LinearMap.coe_mk, AddHom.coe_mk,
            Audit.A2498.dotProd3, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            gFun_eq_ite, if_pos hcond, mul_one]
          exact hu
      rw [hsub]
      push_cast
      rfl
    · rw [if_neg hv]
      rcases zmod3_cases u with rfl | rfl | rfl
      · exact (hu rfl).elim
      · exact subWt_codeword_one hm hv
      · have hsmul :
            Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (2, v) =
              (2 : ZMod 3) • Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, -v) := by
          rw [← map_smul]
          congr 1
          apply Prod.ext
          · simp only [Prod.smul_fst, smul_eq_mul, mul_one]
          · ext i; simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
            rcases zmod3_cases (v i) with h | h | h <;> rw [h] <;> decide
        rw [hsmul, subWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0),
          subWt_codeword_one hm (neg_ne_zero.mpr hv), hamWt_neg]

-- Elementary combinatorial inequalities for 5 ≤ m, 2 ≤ k ≤ (m - 1) / 2
private lemma lloyd_abs_le {m k i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (him : i ≤ m) :
    |Audit.A2498.lloyd 3 k i m| ≤ (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) := by
  rw [Audit.A2498.prove_claim_2 3 m i k (by omega) hm hi him]
  unfold Audit.A2498.krawtchouk
  have hnorm : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
  simp_rw [hnorm]
  calc |∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * (Nat.choose (i - 1) j : ℤ) *
            (Nat.choose (m - 1 - (i - 1)) (k - j) : ℤ)|
      ≤ ∑ j ∈ Finset.range (k + 1),
          |(-1 : ℤ) ^ j * (2 : ℤ) ^ (k - j) * (Nat.choose (i - 1) j : ℤ) *
            (Nat.choose (m - 1 - (i - 1)) (k - j) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (2 : ℤ) ^ k * ((Nat.choose (i - 1) j : ℤ) *
            (Nat.choose (m - 1 - (i - 1)) (k - j) : ℤ)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (k - j)),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by omega) (Nat.sub_le k j)
    _ = (2 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose (i - 1) j : ℤ) * (Nat.choose (m - 1 - (i - 1)) (k - j) : ℤ) := by
        rw [← Finset.mul_sum]
    _ = (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) := by
        congr 1
        have hm1 : (i - 1) + (m - 1 - (i - 1)) = m - 1 := by omega
        have hnat := Nat.add_choose_eq (i - 1) (m - 1 - (i - 1)) k
        rw [hm1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => Nat.choose (i - 1) a * Nat.choose (m - 1 - (i - 1)) b) k] at hnat
        exact_mod_cast hnat.symm

private lemma lloyd_at_one {m k : ℕ} (hm : 1 ≤ m) :
    Audit.A2498.lloyd 3 k 1 m = (2 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) := by
  rw [Audit.A2498.prove_claim_2 3 m 1 k (by omega) hm (le_refl 1) hm]
  unfold Audit.A2498.krawtchouk
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have h0 : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)
    simp [h0]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim

private lemma two_mul_Tk_lt {m k : ℕ} (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ (m - 1) / 2) :
    2 * (2 ^ k * Nat.choose (m - 1) k) + 9 ≤ 3 ^ (m - 1) := by
  have hbinom : 3 ^ (m - 1) = ∑ j ∈ Finset.range m, 2 ^ j * Nat.choose (m - 1) j := by
    have h := add_pow (2 : ℕ) 1 (m - 1)
    rw [show (2 : ℕ) + 1 = 3 from rfl, show (m - 1) + 1 = m by omega] at h
    rw [h]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  have hsub : ({0, 1, k, k + 1} : Finset ℕ) ⊆ Finset.range m := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => 2 ^ j * Nat.choose (m - 1) j)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [← hbinom] at hle
  have h01 : (0 : ℕ) ∉ ({1, k, k + 1} : Finset ℕ) := by simp; omega
  have h1k : (1 : ℕ) ∉ ({k, k + 1} : Finset ℕ) := by simp; omega
  have hkk : k ∉ ({k + 1} : Finset ℕ) := by simp
  rw [Finset.sum_insert h01, Finset.sum_insert h1k, Finset.sum_insert hkk,
    Finset.sum_singleton] at hle
  have hT0 : 2 ^ 0 * Nat.choose (m - 1) 0 = 1 := by simp
  have hT1 : 2 ^ 1 * Nat.choose (m - 1) 1 = 2 * (m - 1) := by simp
  have hTk_lt : 2 ^ k * Nat.choose (m - 1) k ≤ 2 ^ (k + 1) * Nat.choose (m - 1) (k + 1) := by
    have hrec : Nat.choose (m - 1) (k + 1) * (k + 1) = Nat.choose (m - 1) k * (m - 1 - k) := by
      have h := Nat.choose_succ_right_eq (m - 1) k
      linarith
    have hmul : (2 ^ k * Nat.choose (m - 1) k) * (k + 1) ≤
        (2 ^ (k + 1) * Nat.choose (m - 1) (k + 1)) * (k + 1) := by
      calc (2 ^ k * Nat.choose (m - 1) k) * (k + 1)
          = 2 ^ k * (Nat.choose (m - 1) k * (k + 1)) := by ring
        _ ≤ 2 ^ k * (Nat.choose (m - 1) k * (2 * (m - 1 - k))) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_left
            omega
        _ = 2 ^ (k + 1) * (Nat.choose (m - 1) k * (m - 1 - k)) := by rw [pow_succ]; ring
        _ = 2 ^ (k + 1) * (Nat.choose (m - 1) (k + 1) * (k + 1)) := by rw [← hrec]
        _ = (2 ^ (k + 1) * Nat.choose (m - 1) (k + 1)) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  rw [hT0, hT1] at hle
  omega

private lemma one_add_wmin_le_pow {m k : ℕ} (hm : 5 ≤ m) (hkm : k ≤ (m - 1) / 2) :
    1 + ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j ≤ 3 ^ (m - 1) := by
  have hsum0 : 1 + ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j =
      ∑ j ∈ Finset.range (k + 1), 2 ^ j * Nat.choose m j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
    have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    simp only [pow_zero, Nat.choose_zero_right, mul_one]
  rw [hsum0]
  have hbinom : 3 ^ m = ∑ j ∈ Finset.range (m + 1), 2 ^ j * Nat.choose m j := by
    have h := add_pow (2 : ℕ) 1 m
    rw [show (2 : ℕ) + 1 = 3 from rfl] at h
    rw [h]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  let A : Finset ℕ := Finset.range (k + 1)
  let B : Finset ℕ := A.image (fun j => m - j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hxB
    have h1 : m - j < k + 1 := Finset.mem_range.mp hxA
    have h2 : j < k + 1 := Finset.mem_range.mp hjA
    omega
  have hsub : A ∪ B ⊆ Finset.range (m + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have := Finset.mem_range.mp hxA; omega
    · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hxB
      have := Finset.mem_range.mp hjA; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => 2 ^ j * Nat.choose m j)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [← hbinom, Finset.sum_union hdisj] at hle
  have hB_eq : ∑ x ∈ B, 2 ^ x * Nat.choose m x =
      ∑ j ∈ A, 2 ^ (m - j) * Nat.choose m (m - j) := by
    refine Finset.sum_image (fun a ha b hb hab => ?_)
    have ha' : a < k + 1 := Finset.mem_range.mp ha
    have hb' : b < k + 1 := Finset.mem_range.mp hb
    omega
  have h2A_le_B : 2 * ∑ j ∈ A, 2 ^ j * Nat.choose m j ≤
      ∑ j ∈ A, 2 ^ (m - j) * Nat.choose m (m - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    have hjm : j ≤ m := by omega
    rw [Nat.choose_symm hjm]
    have hpow : 2 * 2 ^ j ≤ 2 ^ (m - j) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * (2 ^ j * Nat.choose m j) = (2 * 2 ^ j) * Nat.choose m j := by ring
      _ ≤ 2 ^ (m - j) * Nat.choose m j := Nat.mul_le_mul_right _ hpow
  have h3pow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hB_eq, h3pow] at hle
  change ∑ j ∈ A, 2 ^ j * Nat.choose m j ≤ 3 ^ (m - 1)
  omega

private lemma Tk_lt_wmin {m k : ℕ} (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ (m - 1) / 2) :
    2 ^ k * Nat.choose (m - 1) k + 2 < ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j := by
  have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have hkmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_refl k⟩
  have h1nek : (1 : ℕ) ≠ k := by omega
  have hsub : ({1, k} : Finset ℕ) ⊆ Finset.Icc 1 k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => 2 ^ j * Nat.choose m j)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair h1nek] at hle
  have hch : Nat.choose (m - 1) k ≤ Nat.choose m k := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1]; exact Nat.choose_le_succ (m - 1) k
  have h1 : 2 ^ 1 * Nat.choose m 1 = 2 * m := by simp
  have hk' : 2 ^ k * Nat.choose (m - 1) k ≤ 2 ^ k * Nat.choose m k :=
    Nat.mul_le_mul_left _ hch
  omega

private lemma Tk_ge_24 {m k : ℕ} (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ (m - 1) / 2) :
    24 ≤ 2 ^ k * Nat.choose (m - 1) k := by
  have hpow : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hch : 6 ≤ Nat.choose (m - 1) k := by
    have h1 : Nat.choose 4 2 ≤ Nat.choose (m - 1) 2 := Nat.choose_le_choose 2 (by omega)
    have h2 : Nat.choose (m - 1) 2 ≤ Nat.choose (m - 1) k := by
      have : ∀ t : ℕ, 2 ≤ t → t ≤ (m - 1) / 2 → Nat.choose (m - 1) 2 ≤ Nat.choose (m - 1) t := by
        intro t ht htm
        induction t with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 1
          · subst hr; exact le_refl _
          · have hprev := ihr (by omega) (by omega)
            have hstep : Nat.choose (m - 1) r ≤ Nat.choose (m - 1) (r + 1) := by
              have hrec : Nat.choose (m - 1) (r + 1) * (r + 1) =
                  Nat.choose (m - 1) r * (m - 1 - r) := by
                have := Nat.choose_succ_right_eq (m - 1) r; linarith
              have hmul : Nat.choose (m - 1) r * (r + 1) ≤
                  Nat.choose (m - 1) (r + 1) * (r + 1) := by
                rw [hrec]; apply Nat.mul_le_mul_left; omega
              exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)
            exact hprev.trans hstep
      exact this k hk hkm
    have h42 : Nat.choose 4 2 = 6 := by decide
    omega
  nlinarith

-- Direct 3-line ternary covering weight identity:
-- If supp(v) ⊆ supp(u), then subWt(u + v) + subWt(u + 2•v) + subWt(v) = 2 * subWt(u)!
private lemma subWt_cover_identity {α : Type} [Fintype α] (u v : α → ZMod 3)
    (hcov : ∀ x : α, v x ≠ 0 → u x ≠ 0) :
    Audit.A2498.subWt (u + v) + Audit.A2498.subWt (u + (2 : ZMod 3) • v) +
      Audit.A2498.subWt v = 2 * Audit.A2498.subWt u := by
  have hind : ∀ c : α → ZMod 3,
      Audit.A2498.subWt c = ∑ x : α, if c x ≠ 0 then 1 else 0 := by
    intro c
    unfold Audit.A2498.subWt
    rw [Finset.sum_boole]
    simp
  rw [hind, hind, hind, hind, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx := hcov x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases zmod3_cases (u x) with hu | hu | hu <;> rcases zmod3_cases (v x) with hv | hv | hv
  · simp [hu, hv]
  · rw [hu, hv] at hx; exact absurd (hx (by decide)) (by decide)
  · rw [hu, hv] at hx; exact absurd (hx (by decide)) (by decide)
  · simp [hu, hv]
  · simp only [hu, hv]; decide
  · simp only [hu, hv]; decide
  · simp only [hu, hv]; decide
  · simp only [hu, hv]; decide
  · simp only [hu, hv]; decide

theorem solution : Audit.A2498.claim_19 := by
  intro m k hm hk hkm
  dsimp only
  have hm1 : 1 ≤ m := by omega
  let wmin : ℕ := ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j
  let wmax : ℕ := 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k - 1
  let Tk : ℕ := 2 ^ k * Nat.choose (m - 1) k
  have h2Tk : 2 * Tk + 9 ≤ 3 ^ (m - 1) := two_mul_Tk_lt hm hk hkm
  have hwmin_le : 1 + wmin ≤ 3 ^ (m - 1) := one_add_wmin_le_pow hm hkm
  have hTk_lt_wmin : Tk + 2 < wmin := Tk_lt_wmin hm hk hkm
  have hTk_ge : 24 ≤ Tk := Tk_ge_24 hm hk hkm
  have h3pow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  -- Useful shorthand for the weight of any codeword c(a, w)
  have hwt_formula : ∀ (a : ZMod 3) (w : Fin m → ZMod 3),
      (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a, w)) : ℤ) =
        if a = 0 then (if w = 0 then 0 else 2 * (3 : ℤ) ^ (m - 1))
        else if w = 0 then (wmin : ℤ)
        else 2 * (3 : ℤ) ^ (m - 1) + Audit.A2498.lloyd 3 k (hamWt w) m - 1 := by
    intro a w
    rw [subWt_codeword hm1 a w]
    have h3Z : (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) = 2 * (3 : ℤ) ^ (m - 1) := by
      have : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by exact_mod_cast h3pow
      linarith
    have hwminZ : ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) = (wmin : ℤ) := by
      dsimp only [wmin]; push_cast; rfl
    rw [h3Z, hwminZ]
  have hL_bound : ∀ (w : Fin m → ZMod 3), w ≠ 0 →
      -(Tk : ℤ) ≤ Audit.A2498.lloyd 3 k (hamWt w) m ∧
        Audit.A2498.lloyd 3 k (hamWt w) m ≤ (Tk : ℤ) := by
    intro w hw
    have hi1 : 1 ≤ hamWt w := by
      by_contra h
      have h0 : hamWt w = 0 := by omega
      apply hw
      ext i
      by_contra hne
      have : 0 < hamWt w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega
    have him : hamWt w ≤ m := by
      calc hamWt w ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have habs := lloyd_abs_le (k := k) hm1 hi1 him
    exact abs_le.mp (by exact_mod_cast habs)
  have hw_nonneg : ∀ (w : Fin m → ZMod 3), w ≠ 0 → 1 ≤ hamWt w ∧ hamWt w ≤ m := by
    intro w hw
    constructor
    · by_contra h
      apply hw; ext i; by_contra hne
      have : 0 < hamWt w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega
    · calc hamWt w ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
  -- Helper: check all 5 conjuncts!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: Minimality of ternaryCode (gFun m k)
    intro u hu v hv hcov
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    by_cases hu0 : u = 0
    · exfalso; apply hv0; ext x; by_contra hx; exact hu0 ▸ hcov x hx <| rfl
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨a, w₁⟩, rfl⟩ := hu
    obtain ⟨⟨b, w₂⟩, rfl⟩ := hv
    have hcov_id := subWt_cover_identity
      (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a, w₁))
      (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (b, w₂)) hcov
    have hcovZ :
        (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a + b, w₁ + w₂)) : ℤ) +
        (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a + 2 * b, w₁ + (2 : ZMod 3) • w₂)) : ℤ) +
        (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (b, w₂)) : ℤ) =
        2 * (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a, w₁)) : ℤ) := by
      have hadd1 : Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a, w₁) +
          Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (b, w₂) =
          Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a + b, w₁ + w₂) := by
        rw [← map_add]; rfl
      have hadd2 : Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a, w₁) +
          (2 : ZMod 3) • Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (b, w₂) =
          Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (a + 2 * b, w₁ + (2 : ZMod 3) • w₂) := by
        rw [← map_smul, ← map_add]; rfl
      rw [← hadd1, ← hadd2]
      exact_mod_cast hcov_id
    -- (a, w₁) and (b, w₂) are linearly independent in ZMod 3 × (Fin m → ZMod 3)
    have hpair_ne : ∀ c : ZMod 3, (b, w₂) ≠ c • (a, w₁) := by
      intro c h
      apply hnot c
      rw [h, map_smul]
    have h2TkZ : 2 * (Tk : ℤ) + 9 ≤ (3 : ℤ) ^ (m - 1) := by exact_mod_cast h2Tk
    have hwmin_leZ : 1 + (wmin : ℤ) ≤ (3 : ℤ) ^ (m - 1) := by exact_mod_cast hwmin_le
    have hTk_lt_wminZ : (Tk : ℤ) + 2 < (wmin : ℤ) := by exact_mod_cast hTk_lt_wmin
    have hTk_geZ : (24 : ℤ) ≤ (Tk : ℤ) := by exact_mod_cast hTk_ge
    -- Split by a, b : ZMod 3 (9 cases, each completely mechanical!)
    by_cases hb0 : b = 0
    · subst hb0
      have hw₂ : w₂ ≠ 0 := by
        intro h; subst h; exact hv0 (map_zero _)
      by_cases ha0 : a = 0
      · subst ha0
        have hw₁ : w₁ ≠ 0 := by intro h; subst h; exact hu0 (map_zero _)
        have hw12 : w₁ + w₂ ≠ 0 := by
          intro h
          apply hpair_ne 2
          apply Prod.ext (by simp)
          ext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.zero_apply] at hi
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          rw [add_comm] at hi
          exact (zmod3_add_eq_zero_iff (w₂ i) (w₁ i)).mp hi
        have hw122 : w₁ + (2 : ZMod 3) • w₂ ≠ 0 := by
          intro h
          apply hpair_ne 1
          apply Prod.ext (by simp)
          ext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          simp only [Prod.smul_snd, one_smul]
          exact ((zmod3_add_two_mul_eq_zero_iff (w₁ i) (w₂ i)).mp hi).symm
        rw [hwt_formula, hwt_formula, hwt_formula, hwt_formula] at hcovZ
        simp only [add_zero, mul_zero, ite_true, hw₁, hw₂, hw12, hw122, ite_false] at hcovZ
        have hpos : (0 : ℤ) < (3 : ℤ) ^ (m - 1) := by positivity
        linarith
      · -- a ≠ 0, b = 0: at most one of w₁, w₁ + w₂, w₁ + 2•w₂ is 0!
        have ha_add : a + 0 = a := add_zero a
        have ha_add2 : a + 2 * 0 = a := by ring
        rw [hwt_formula, hwt_formula, hwt_formula, hwt_formula] at hcovZ
        simp only [ha_add, ha_add2, ha0, ite_false, ite_true, hw₂] at hcovZ
        by_cases hw₁ : w₁ = 0
        · subst hw₁
          have h1 : (0 : Fin m → ZMod 3) + w₂ = w₂ := zero_add w₂
          have h2 : (0 : Fin m → ZMod 3) + (2 : ZMod 3) • w₂ = (2 : ZMod 3) • w₂ := zero_add _
          have h2ne : (2 : ZMod 3) • w₂ ≠ 0 := by
            intro h; apply hw₂; ext i
            have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            exact (zmod3_two_mul_eq_zero_iff (w₂ i)).mp hi
          simp only [h1, h2, hw₂, h2ne, ite_true, ite_false,
            hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
          obtain ⟨hLlo, _⟩ := hL_bound w₂ hw₂
          linarith
        · by_cases hw12 : w₁ + w₂ = 0
          · have hw2eq : w₁ = (2 : ZMod 3) • w₂ := by
              ext i
              have hi := congrFun hw12 i
              simp only [Pi.add_apply, Pi.zero_apply] at hi
              simp only [Pi.smul_apply, smul_eq_mul]
              exact (zmod3_add_eq_zero_iff (w₁ i) (w₂ i)).mp hi
            have hw122_eq : w₁ + (2 : ZMod 3) • w₂ = w₂ := by
              rw [hw2eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact zmod3_two_mul_two_add (w₂ i)
            simp only [hw₁, hw12, hw122_eq, hw₂, ite_true, ite_false] at hcovZ
            rw [hw2eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
            obtain ⟨_, hLhi⟩ := hL_bound w₂ hw₂
            linarith
          · by_cases hw122 : w₁ + (2 : ZMod 3) • w₂ = 0
            · have hw1eq : w₁ = w₂ := by
                ext i
                have hi := congrFun hw122 i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
                exact (zmod3_add_two_mul_eq_zero_iff (w₁ i) (w₂ i)).mp hi
              have hw12_eq : w₁ + w₂ = (2 : ZMod 3) • w₂ := by
                rw [hw1eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                exact zmod3_add_self_eq_two_mul (w₂ i)
              simp only [hw₁, hw12, hw122, ite_true, ite_false] at hcovZ
              rw [hw12_eq, hw1eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
              obtain ⟨_, hLhi⟩ := hL_bound w₂ hw₂
              linarith
            · simp only [hw₁, hw12, hw122, ite_false] at hcovZ
              obtain ⟨hL1lo, hL1hi⟩ := hL_bound w₁ hw₁
              obtain ⟨hL2lo, hL2hi⟩ := hL_bound (w₁ + w₂) hw12
              obtain ⟨hL3lo, hL3hi⟩ := hL_bound (w₁ + (2 : ZMod 3) • w₂) hw122
              linarith
    · -- b ≠ 0
      by_cases ha0 : a = 0
      · subst ha0
        have hw₁ : w₁ ≠ 0 := by intro h; subst h; exact hu0 (map_zero _)
        have h2b : (2 : ZMod 3) * b ≠ 0 := mul_ne_zero (by decide) hb0
        rw [hwt_formula, hwt_formula, hwt_formula, hwt_formula] at hcovZ
        simp only [zero_add, hb0, h2b, ite_true, ite_false, hw₁] at hcovZ
        by_cases hw₂ : w₂ = 0
        · subst hw₂
          have h1 : w₁ + (0 : Fin m → ZMod 3) = w₁ := add_zero w₁
          have h2 : w₁ + (2 : ZMod 3) • (0 : Fin m → ZMod 3) = w₁ := by simp
          simp only [h1, h2, hw₁, ite_true, ite_false] at hcovZ
          obtain ⟨hi1, him⟩ := hw_nonneg w₁ hw₁
          have h18 := Audit.A2498.prove_claim_18 m k (hamWt w₁) hm hk hkm hi1 him
          have hwminZ : ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) = (wmin : ℤ) := by
            dsimp only [wmin]; push_cast; rfl
          rw [hwminZ] at h18
          exact h18 (by linarith)
        · by_cases hw12 : w₁ + w₂ = 0
          · have hw2eq : w₂ = (2 : ZMod 3) • w₁ := by
              ext i
              have hi := congrFun hw12 i
              simp only [Pi.add_apply, Pi.zero_apply] at hi
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [add_comm] at hi
              exact (zmod3_add_eq_zero_iff (w₂ i) (w₁ i)).mp hi
            have hw122_eq : w₁ + (2 : ZMod 3) • w₂ = (2 : ZMod 3) • w₁ := by
              rw [hw2eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rcases zmod3_cases (w₁ i) with h | h | h <;> rw [h] <;> decide
            have hw122_ne : w₁ + (2 : ZMod 3) • w₂ ≠ 0 := by
              rw [hw122_eq]
              intro h; apply hw₁; ext i
              have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              exact (zmod3_two_mul_eq_zero_iff (w₁ i)).mp hi
            simp only [hw₂, hw12, hw122_ne, ite_true, ite_false] at hcovZ
            rw [hw122_eq, hw2eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
            obtain ⟨hi1, him⟩ := hw_nonneg w₁ hw₁
            have h18 := Audit.A2498.prove_claim_18 m k (hamWt w₁) hm hk hkm hi1 him
            have hwminZ : ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) = (wmin : ℤ) := by
              dsimp only [wmin]; push_cast; rfl
            rw [hwminZ] at h18
            exact h18 (by linarith)
          · by_cases hw122 : w₁ + (2 : ZMod 3) • w₂ = 0
            · have hw2eq : w₂ = w₁ := by
                ext i
                have hi := congrFun hw122 i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
                exact ((zmod3_add_two_mul_eq_zero_iff (w₁ i) (w₂ i)).mp hi).symm
              have hw12_eq : w₁ + w₂ = (2 : ZMod 3) • w₁ := by
                rw [hw2eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                exact zmod3_add_self_eq_two_mul (w₁ i)
              simp only [hw₂, hw12, hw122, ite_true, ite_false] at hcovZ
              rw [hw12_eq, hw2eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
              obtain ⟨hi1, him⟩ := hw_nonneg w₁ hw₁
              have h18 := Audit.A2498.prove_claim_18 m k (hamWt w₁) hm hk hkm hi1 him
              have hwminZ : ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (Nat.choose m j : ℤ) = (wmin : ℤ) := by
                dsimp only [wmin]; push_cast; rfl
              rw [hwminZ] at h18
              exact h18 (by linarith)
            · simp only [hw₂, hw12, hw122, ite_false] at hcovZ
              obtain ⟨hL1lo, hL1hi⟩ := hL_bound w₂ hw₂
              obtain ⟨hL2lo, hL2hi⟩ := hL_bound (w₁ + w₂) hw12
              obtain ⟨hL3lo, hL3hi⟩ := hL_bound (w₁ + (2 : ZMod 3) • w₂) hw122
              linarith
      · -- a ≠ 0 and b ≠ 0: either a + b = 0 or a + 2 * b = 0 (and the other is nonzero)!
        have hab_cases : (a + b = 0 ∧ a + 2 * b ≠ 0) ∨ (a + 2 * b = 0 ∧ a + b ≠ 0) := by
          rcases zmod3_cases a with rfl | rfl | rfl
          · exact (ha0 rfl).elim
          · rcases zmod3_cases b with rfl | rfl | rfl
            · exact (hb0 rfl).elim
            · right; decide
            · left; decide
          · rcases zmod3_cases b with rfl | rfl | rfl
            · exact (hb0 rfl).elim
            · left; decide
            · right; decide
        rw [hwt_formula, hwt_formula, hwt_formula, hwt_formula] at hcovZ
        simp only [ha0, hb0, ite_false] at hcovZ
        rcases hab_cases with ⟨hab0, hab2⟩ | ⟨hab20, hab1⟩
        · -- a + b = 0, so w₁ + w₂ ≠ 0 (since (b, w₂) ≠ 2 • (a, w₁))
          have hw12 : w₁ + w₂ ≠ 0 := by
            intro h
            apply hpair_ne 2
            apply Prod.ext
            · simp only [Prod.smul_fst, smul_eq_mul]
              rw [add_comm] at hab0
              exact (zmod3_add_eq_zero_iff b a).mp hab0
            · ext i
              have hi := congrFun h i
              simp only [Pi.add_apply, Pi.zero_apply] at hi
              simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
              rw [add_comm] at hi
              exact (zmod3_add_eq_zero_iff (w₂ i) (w₁ i)).mp hi
          simp only [hab0, hab2, hw12, ite_true, ite_false] at hcovZ
          by_cases hw₁ : w₁ = 0
          · subst hw₁
            have hw₂ : w₂ ≠ 0 := by intro h; subst h; exact hw12 (add_zero _)
            have hw122_eq : (0 : Fin m → ZMod 3) + (2 : ZMod 3) • w₂ = (2 : ZMod 3) • w₂ := zero_add _
            have hw122_ne : (0 : Fin m → ZMod 3) + (2 : ZMod 3) • w₂ ≠ 0 := by
              rw [hw122_eq]; intro h; apply hw₂; ext i
              have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              exact (zmod3_two_mul_eq_zero_iff (w₂ i)).mp hi
            simp only [hw₂, hw122_ne, ite_true, ite_false] at hcovZ
            rw [hw122_eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
            obtain ⟨hLlo, _⟩ := hL_bound w₂ hw₂
            linarith
          · by_cases hw₂ : w₂ = 0
            · subst hw₂
              have hw122_eq : w₁ + (2 : ZMod 3) • (0 : Fin m → ZMod 3) = w₁ := by simp
              simp only [hw₁, hw122_eq, ite_true, ite_false] at hcovZ
              obtain ⟨_, hLhi⟩ := hL_bound w₁ hw₁
              linarith
            · by_cases hw122 : w₁ + (2 : ZMod 3) • w₂ = 0
              · have hw2eq : w₁ = w₂ := by
                  ext i
                  have hi := congrFun hw122 i
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
                  exact (zmod3_add_two_mul_eq_zero_iff (w₁ i) (w₂ i)).mp hi
                simp only [hw₁, hw₂, hw122, ite_true, ite_false] at hcovZ
                rw [hw2eq] at hcovZ
                obtain ⟨_, hLhi⟩ := hL_bound w₂ hw₂
                linarith
              · simp only [hw₁, hw₂, hw122, ite_false] at hcovZ
                obtain ⟨hL1lo, hL1hi⟩ := hL_bound w₁ hw₁
                obtain ⟨hL2lo, hL2hi⟩ := hL_bound w₂ hw₂
                obtain ⟨hL3lo, hL3hi⟩ := hL_bound (w₁ + (2 : ZMod 3) • w₂) hw122
                linarith
        · -- a + 2 * b = 0, so w₁ + 2 • w₂ ≠ 0 (since (b, w₂) ≠ 1 • (a, w₁))
          have hw122 : w₁ + (2 : ZMod 3) • w₂ ≠ 0 := by
            intro h
            apply hpair_ne 1
            apply Prod.ext
            · simp only [Prod.smul_fst, one_smul]
              exact ((zmod3_add_two_mul_eq_zero_iff a b).mp hab20).symm
            · ext i
              have hi := congrFun h i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              simp only [Prod.smul_snd, one_smul]
              exact ((zmod3_add_two_mul_eq_zero_iff (w₁ i) (w₂ i)).mp hi).symm
          simp only [hab20, hab1, hw122, ite_true, ite_false] at hcovZ
          by_cases hw₁ : w₁ = 0
          · subst hw₁
            have hw₂ : w₂ ≠ 0 := by intro h; subst h; exact hw122 (by simp)
            have hw12_eq : (0 : Fin m → ZMod 3) + w₂ = w₂ := zero_add w₂
            simp only [hw₂, hw12_eq, ite_true, ite_false] at hcovZ
            obtain ⟨hLlo, _⟩ := hL_bound w₂ hw₂
            linarith
          · by_cases hw₂ : w₂ = 0
            · subst hw₂
              have hw12_eq : w₁ + (0 : Fin m → ZMod 3) = w₁ := add_zero w₁
              simp only [hw₁, hw12_eq, ite_true, ite_false] at hcovZ
              obtain ⟨_, hLhi⟩ := hL_bound w₁ hw₁
              linarith
            · by_cases hw12 : w₁ + w₂ = 0
              · have hw2eq : w₁ = (2 : ZMod 3) • w₂ := by
                  ext i
                  have hi := congrFun hw12 i
                  simp only [Pi.add_apply, Pi.zero_apply] at hi
                  simp only [Pi.smul_apply, smul_eq_mul]
                  exact (zmod3_add_eq_zero_iff (w₁ i) (w₂ i)).mp hi
                simp only [hw₁, hw₂, hw12, ite_true, ite_false] at hcovZ
                rw [hw2eq, hamWt_smul_ne_zero (by decide : (2 : ZMod 3) ≠ 0)] at hcovZ
                obtain ⟨_, hLhi⟩ := hL_bound w₂ hw₂
                linarith
              · simp only [hw₁, hw₂, hw12, ite_false] at hcovZ
                obtain ⟨hL1lo, hL1hi⟩ := hL_bound w₁ hw₁
                obtain ⟨hL2lo, hL2hi⟩ := hL_bound w₂ hw₂
                obtain ⟨hL3lo, hL3hi⟩ := hL_bound (w₁ + w₂) hw12
                linarith
  · -- Conjunct 2: wmin ≤ subWt c ≤ wmax for all nonzero c ∈ ternaryCode (gFun m k)
    intro c hc hc0
    obtain ⟨⟨a, w⟩, rfl⟩ := hc
    have hwt := hwt_formula a w
    have h2TkZ : 2 * (Tk : ℤ) + 9 ≤ (3 : ℤ) ^ (m - 1) := by exact_mod_cast h2Tk
    have hwmin_leZ : 1 + (wmin : ℤ) ≤ (3 : ℤ) ^ (m - 1) := by exact_mod_cast hwmin_le
    have hTk_geZ : (24 : ℤ) ≤ (Tk : ℤ) := by exact_mod_cast hTk_ge
    have hwmaxZ : (wmax : ℤ) = 2 * (3 : ℤ) ^ (m - 1) + (Tk : ℤ) - 1 := by
      dsimp only [wmax, Tk]
      have hpow : 3 ^ (m - 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      have hpos : 1 ≤ 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k := by omega
      rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_sub hpow]
      have h3Z : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by exact_mod_cast h3pow
      push_cast
      linarith
    by_cases ha : a = 0
    · subst ha
      have hw : w ≠ 0 := by intro h; subst h; exact hc0 (map_zero _)
      simp only [ite_true, hw, ite_false] at hwt
      constructor <;> omega
    · by_cases hw : w = 0
      · subst hw
        simp only [ha, ite_true, ite_false] at hwt
        constructor <;> omega
      · simp only [ha, hw, ite_false] at hwt
        obtain ⟨hLlo, hLhi⟩ := hL_bound w hw
        constructor <;> omega
  · -- Conjunct 3: ∃ c ∈ ternaryCode (gFun m k), subWt c = wmin
    refine ⟨Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, 0),
      ⟨(1, 0), rfl⟩, ?_⟩
    have hwt := hwt_formula 1 0
    simp only [one_ne_zero, ite_false, ite_true] at hwt
    exact_mod_cast hwt
  · -- Conjunct 4: ∃ c ∈ ternaryCode (gFun m k), subWt c = wmax
    let e0 : Fin m → ZMod 3 := fun i => if i = ⟨0, by omega⟩ then 1 else 0
    have he0_ne : e0 ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp [e0] at this
    have he0_wt : hamWt e0 = 1 := by
      unfold hamWt
      have : Finset.univ.filter (fun i : Fin m => e0 i ≠ 0) = {⟨0, by omega⟩} := by
        ext i
        simp only [e0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases h : i = ⟨0, by omega⟩
        · simp [h]
        · simp [h]
      rw [this, Finset.card_singleton]
    refine ⟨Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, e0),
      ⟨(1, e0), rfl⟩, ?_⟩
    have hwt := hwt_formula 1 e0
    simp only [one_ne_zero, he0_ne, ite_false, he0_wt] at hwt
    rw [lloyd_at_one hm1] at hwt
    have hwmaxZ : (wmax : ℤ) = 2 * (3 : ℤ) ^ (m - 1) + (Tk : ℤ) - 1 := by
      dsimp only [wmax, Tk]
      have hpow : 3 ^ (m - 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
      have hpos : 1 ≤ 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k := by omega
      rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_sub hpow]
      have h3Z : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by exact_mod_cast h3pow
      push_cast
      linarith
    have : (Audit.A2498.subWt (Audit.A2498.ternaryCodeMap (Audit.A2498.gFun m k) (1, e0)) : ℤ) =
        (wmax : ℤ) := by
      rw [hwt, hwmaxZ]
      dsimp only [Tk]
      push_cast
      rfl
    exact_mod_cast this
  · -- Conjunct 5: 3 * wmin ≤ 2 * wmax ↔ 3 * wmin ≤ 2 * (3^m - 3^(m-1)) + 2^(k+1) * C(m-1, k) - 2
    have h2wmax : 2 * wmax = 2 * (3 ^ m - 3 ^ (m - 1)) + 2 ^ (k + 1) * Nat.choose (m - 1) k - 2 := by
      dsimp only [wmax]
      have hpow2 : 2 ^ (k + 1) * Nat.choose (m - 1) k = 2 * (2 ^ k * Nat.choose (m - 1) k) := by
        rw [pow_succ']; ring
      rw [hpow2]
      have hpos : 1 ≤ 3 ^ m - 3 ^ (m - 1) + 2 ^ k * Nat.choose (m - 1) k := by omega
      omega
    rw [h2wmax]

end Sub.S6451
