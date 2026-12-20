import Mathlib
import Audit.A8808
import Audit.A8808s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8882

private theorem kkProperty_iff {X : Type} [Fintype X] (H : Finset (Finset X)) :
    Audit.A8808.kkProperty H ↔ Audit.A8808s2.IsNontrivialIncreasing H :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩

private theorem kkThreshold_iff {X : Type} [Fintype X] (H : Finset (Finset X)) (p : ℝ) :
    Audit.A8808.kkThreshold H p ↔ Audit.A8808s2.IsThreshold H p :=
  ⟨fun ⟨⟨h0, h1⟩, hm⟩ => ⟨h0, h1, hm⟩, fun ⟨h0, h1, hm⟩ => ⟨⟨h0, h1⟩, hm⟩⟩

private theorem isGreatest_kkWeakSmall_iff {X : Type} [Fintype X]
    (H : Finset (Finset X)) (qf : ℝ) :
    IsGreatest {p | Audit.A8808.kkWeakSmall H p} qf ↔ Audit.A8808s2.IsFracExpThreshold H qf := by
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, hw⟩, hmax⟩
    exact ⟨h0, h1, hw, fun p hp0 hp1 hpw => hmax ⟨⟨hp0, hp1⟩, hpw⟩⟩
  · rintro ⟨h0, h1, hw, hmax⟩
    exact ⟨⟨⟨h0, h1⟩, hw⟩, fun p ⟨⟨hp0, hp1⟩, hpw⟩ => hmax p hp0 hp1 hpw⟩

private theorem kkEll_eq_ellParam {X : Type} [DecidableEq X] (H : Finset (Finset X)) :
    Audit.A8808.kkEll H = Audit.A8808s2.ellParam H := by
  classical
  unfold Audit.A8808.kkEll Audit.A8808s2.ellParam
  rw [max_comm]
  congr 2
  ext A
  simp [Audit.A8808s2.IsMinimalIn]

private theorem empty_not_mem_of_nontrivial {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    ∅ ∉ H := by
  intro hem
  apply hH.2.2
  ext B
  simp only [Finset.mem_univ, iff_true]
  exact hH.1 ∅ hem B (Finset.empty_subset B)

private theorem univ_mem_of_nontrivial {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    Finset.univ ∈ H := by
  obtain ⟨A, hA⟩ := hH.2.1
  exact hH.1 A hA Finset.univ (Finset.subset_univ A)

private theorem prodMeasure_zero {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    Audit.A8808s2.prodMeasure 0 H = 0 := by
  unfold Audit.A8808s2.prodMeasure Audit.A8808s2.prodMeasureSet
  apply Finset.sum_eq_zero
  intro A hA
  have hne : A.card ≠ 0 := fun hc =>
    empty_not_mem_of_nontrivial hH (Finset.card_eq_zero.mp hc ▸ hA)
  simp [zero_pow hne]

private theorem prodMeasure_one {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    Audit.A8808s2.prodMeasure 1 H = 1 := by
  classical
  unfold Audit.A8808s2.prodMeasure Audit.A8808s2.prodMeasureSet
  have huniv : Finset.univ ∈ H := univ_mem_of_nontrivial hH
  rw [← Finset.add_sum_erase H _ huniv]
  have hrest : ∑ A ∈ H.erase Finset.univ,
      (1 : ℝ) ^ A.card * (1 - 1) ^ (Fintype.card X - A.card) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have hne : A ≠ Finset.univ := (Finset.mem_erase.mp hA).1
    have hlt : A.card < Fintype.card X := lt_of_le_of_ne A.card_le_univ fun heq =>
      hne (Finset.eq_univ_of_card A heq)
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  rw [hrest, add_zero]
  simp

private theorem continuous_prodMeasure {X : Type} [Fintype X] (H : Finset (Finset X)) :
    Continuous (fun p : ℝ => Audit.A8808s2.prodMeasure p H) := by
  unfold Audit.A8808s2.prodMeasure Audit.A8808s2.prodMeasureSet
  fun_prop

private theorem exists_threshold {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    ∃ pc : ℝ, Audit.A8808s2.IsThreshold H pc := by
  have h0 : Audit.A8808s2.prodMeasure 0 H ≤ (1 / 2 : ℝ) := by
    rw [prodMeasure_zero hH]; norm_num
  have h1 : (1 / 2 : ℝ) ≤ Audit.A8808s2.prodMeasure 1 H := by
    rw [prodMeasure_one hH]; norm_num
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_prodMeasure H).continuousOn
  obtain ⟨pc, hpc, heq⟩ := hivt ⟨h0, h1⟩
  exact ⟨pc, hpc.1, hpc.2, heq⟩

private theorem exists_fracExpThreshold {X : Type} [Fintype X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H) :
    ∃ qf : ℝ, Audit.A8808s2.IsFracExpThreshold H qf := by
  classical
  let Kbox : Set (ℝ × (Finset X → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Finset X => Set.Icc (0 : ℝ) 1)
  let C1 : Set (ℝ × (Finset X → ℝ)) :=
    ⋂ A ∈ H, {x : ℝ × (Finset X → ℝ) | 1 ≤ ∑ S ∈ A.powerset, x.2 S}
  let C2 : Set (ℝ × (Finset X → ℝ)) :=
    {x : ℝ × (Finset X → ℝ) | (∑ S : Finset X, x.2 S * x.1 ^ S.card) ≤ 1 / 2}
  let Cset : Set (ℝ × (Finset X → ℝ)) := Kbox ∩ (C1 ∩ C2)
  have hKcomp : IsCompact Kbox :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hC1 : IsClosed C1 := by
    refine isClosed_biInter fun A _ => isClosed_le continuous_const ?_
    have hcont : Continuous (fun x : ℝ × (Finset X → ℝ) => ∑ S ∈ A.powerset, x.2 S) := by
      fun_prop
    exact hcont
  have hC2 : IsClosed C2 := by
    refine isClosed_le ?_ continuous_const
    have hcont : Continuous (fun x : ℝ × (Finset X → ℝ) =>
        ∑ S : Finset X, x.2 S * x.1 ^ S.card) := by
      fun_prop
    exact hcont
  have hCcomp : IsCompact Cset := hKcomp.inter_right (hC1.inter hC2)
  have hEq : {p : ℝ | Audit.A8808.kkWeakSmall H p} = Prod.fst '' Cset := by
    ext p
    constructor
    · rintro ⟨hp, w, hw0, hcov, hsum⟩
      let w' : Finset X → ℝ := fun S => min (w S) 1
      refine ⟨(p, w'), ⟨⟨hp, fun S _ => ⟨le_min (hw0 S) zero_le_one, min_le_right _ _⟩⟩, ?_, ?_⟩, rfl⟩
      · simp only [C1, Set.mem_iInter, Set.mem_setOf_eq]
        intro A hA
        by_cases hbig : ∃ S ∈ A.powerset, 1 ≤ w S
        · obtain ⟨S₀, hS₀, hwS₀⟩ := hbig
          have h1 : w' S₀ = 1 := min_eq_right hwS₀
          have hle := Finset.single_le_sum (f := w') (fun S _ => le_min (hw0 S) zero_le_one) hS₀
          linarith
        · push_neg at hbig
          have hsame : ∑ S ∈ A.powerset, w' S = ∑ S ∈ A.powerset, w S := by
            apply Finset.sum_congr rfl
            intro S hS
            exact min_eq_left (hbig S hS).le
          rw [hsame]
          exact hcov A hA
      · simp only [C2, Set.mem_setOf_eq]
        have hle : ∑ S : Finset X, w' S * p ^ S.card ≤ ∑ S : Finset X, w S * p ^ S.card := by
          apply Finset.sum_le_sum
          intro S _
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hp.1 _)
        linarith
    · rintro ⟨⟨p', w⟩, ⟨⟨hp, hwbox⟩, hC1m, hC2m⟩, rfl⟩
      simp only [C1, Set.mem_iInter, Set.mem_setOf_eq] at hC1m
      simp only [C2, Set.mem_setOf_eq] at hC2m
      exact ⟨hp, w, fun S => (hwbox S (Set.mem_univ S)).1, hC1m, hC2m⟩
  have hcomp : IsCompact {p : ℝ | Audit.A8808.kkWeakSmall H p} := by
    rw [hEq]
    exact hCcomp.image continuous_fst
  have hne : {p : ℝ | Audit.A8808.kkWeakSmall H p}.Nonempty := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, fun S => if S ∈ H then 1 else 0, ?_, ?_, ?_⟩
    · intro S; dsimp only; split_ifs <;> norm_num
    · intro A hA
      have hA_mem : A ∈ A.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
      have hle := Finset.single_le_sum (f := fun S => if S ∈ H then (1 : ℝ) else 0)
        (fun S _ => by split_ifs <;> norm_num) hA_mem
      simpa [hA] using hle
    · have hz : (∑ S : Finset X, (if S ∈ H then (1 : ℝ) else 0) * (0 : ℝ) ^ S.card) = 0 := by
        apply Finset.sum_eq_zero
        intro S _
        split_ifs with hS
        · have hc : S.card ≠ 0 := fun hc =>
            empty_not_mem_of_nontrivial hH (Finset.card_eq_zero.mp hc ▸ hS)
          simp [zero_pow hc]
        · simp
      rw [hz]; norm_num
  obtain ⟨qf, hqf⟩ := hcomp.exists_isGreatest hne
  exact ⟨qf, (isGreatest_kkWeakSmall_iff H qf).mp hqf⟩

private def lift0 {X : Type} (a : X) (B : Finset {x : X // x ≠ a}) : Finset X :=
  B.map ⟨Subtype.val, Subtype.val_injective⟩

private def lift1 {X : Type} [DecidableEq X] (a : X) (B : Finset {x : X // x ≠ a}) : Finset X :=
  insert a (lift0 a B)

private theorem a_not_mem_lift0 {X : Type} (a : X) (B : Finset {x : X // x ≠ a}) :
    a ∉ lift0 a B := by
  simp [lift0]

private theorem lift0_injective {X : Type} (a : X) : Function.Injective (lift0 a) := by
  intro B₁ B₂ h
  ext x
  have hx := Finset.ext_iff.mp h x.1
  simpa [lift0] using hx

private theorem lift1_injective {X : Type} [DecidableEq X] (a : X) :
    Function.Injective (lift1 a) := by
  intro B₁ B₂ h
  apply lift0_injective a
  have := congrArg (fun S => S.erase a) h
  simpa [lift1, Finset.erase_insert (a_not_mem_lift0 a B₁),
    Finset.erase_insert (a_not_mem_lift0 a B₂)] using this

private theorem prodMeasure_split {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (H : Finset (Finset X)) (p : ℝ) :
    let H0 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift0 a B ∈ H)
    let H1 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift1 a B ∈ H)
    Audit.A8808s2.prodMeasure p H =
      (1 - p) * Audit.A8808s2.prodMeasure p H0 + p * Audit.A8808s2.prodMeasure p H1 := by
  intro H0 H1
  have hcardY : Fintype.card {x : X // x ≠ a} + 1 = Fintype.card X := by
    have h1 : Fintype.card {x : X // x ≠ a} = Fintype.card X - 1 := by
      simpa [ne_eq, Fintype.card_unique] using Fintype.card_subtype_compl (fun x : X => x = a)
    have hpos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  have hpart : H = H.filter (fun A => a ∉ A) ∪ H.filter (fun A => a ∈ A) := by
    ext A; by_cases ha : a ∈ A <;> simp [ha]
  have hdisj : Disjoint (H.filter (fun A => a ∉ A)) (H.filter (fun A => a ∈ A)) := by
    rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h1 h2
  unfold Audit.A8808s2.prodMeasure
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  have h0_eq : H.filter (fun A => a ∉ A) = H0.image (lift0 a) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, H0, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, ha⟩
      let B : Finset {x : X // x ≠ a} := Finset.univ.filter (fun y => y.1 ∈ A)
      have hEq : lift0 a B = A := by
        ext x
        simp only [lift0, B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, fun he => ha (he ▸ hx)⟩, hx, rfl⟩
      exact ⟨B, hEq.symm ▸ hA, hEq⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨hB, a_not_mem_lift0 a B⟩
  have h1_eq : H.filter (fun A => a ∈ A) = H1.image (lift1 a) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, H1, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, ha⟩
      let B : Finset {x : X // x ≠ a} := Finset.univ.filter (fun y => y.1 ∈ A)
      have hEq : lift1 a B = A := by
        ext x
        simp only [lift1, lift0, B, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact ha
          · exact hy
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨⟨x, hxa⟩, hx, rfl⟩
      exact ⟨B, hEq.symm ▸ hA, hEq⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨hB, Finset.mem_insert_self a _⟩
  rw [h0_eq, h1_eq, Finset.sum_image (fun x _ y _ h => lift0_injective a h),
    Finset.sum_image (fun x _ y _ h => lift1_injective a h),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro B _
    unfold Audit.A8808s2.prodMeasureSet
    have hc : (lift0 a B).card = B.card := Finset.card_map _
    have hle : B.card ≤ Fintype.card {x : X // x ≠ a} := B.card_le_univ
    have hsub : Fintype.card X - (lift0 a B).card = (Fintype.card {x : X // x ≠ a} - B.card) + 1 := by
      omega
    rw [hsub, hc, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro B _
    unfold Audit.A8808s2.prodMeasureSet
    have hc : (lift1 a B).card = B.card + 1 := by
      rw [lift1, Finset.card_insert_of_notMem (a_not_mem_lift0 a B), lift0, Finset.card_map]
    have hsub : Fintype.card X - (lift1 a B).card = Fintype.card {x : X // x ≠ a} - B.card := by
      omega
    rw [hsub, hc, pow_succ]
    ring

private theorem prodMeasure_monotone_aux :
    ∀ (n : ℕ) (X : Type) [Fintype X] [DecidableEq X],
      Fintype.card X = n →
      ∀ (H : Finset (Finset X)),
        (∀ A ∈ H, ∀ B : Finset X, A ⊆ B → B ∈ H) →
        ∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ 1 →
          Audit.A8808s2.prodMeasure p₁ H ≤ Audit.A8808s2.prodMeasure p₂ H := by
  intro n
  induction n with
  | zero =>
    intro X _ _ hcard H _ p₁ p₂ _ _ _
    unfold Audit.A8808s2.prodMeasure Audit.A8808s2.prodMeasureSet
    apply Finset.sum_le_sum
    intro A _
    have hA : A.card = 0 := by have := A.card_le_univ; omega
    rw [hA, hcard]; simp
  | succ k ih =>
    intro X _ _ hcard H hinc p₁ p₂ hp1 hle hp2
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    let H0 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift0 a B ∈ H)
    let H1 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift1 a B ∈ H)
    have hcardY : Fintype.card {x : X // x ≠ a} = k := by
      have h1 : Fintype.card {x : X // x ≠ a} = Fintype.card X - 1 := by
        simpa [ne_eq, Fintype.card_unique] using Fintype.card_subtype_compl (fun x : X => x = a)
      omega
    have hinc0 : ∀ B ∈ H0, ∀ C : Finset {x : X // x ≠ a}, B ⊆ C → C ∈ H0 := by
      intro B hB C hBC
      simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact hinc _ hB _ (Finset.map_subset_map.mpr hBC)
    have hinc1 : ∀ B ∈ H1, ∀ C : Finset {x : X // x ≠ a}, B ⊆ C → C ∈ H1 := by
      intro B hB C hBC
      simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact hinc _ hB _ (Finset.insert_subset_insert a (Finset.map_subset_map.mpr hBC))
    have hsub : H0 ⊆ H1 := by
      intro B hB
      simp only [H0, H1, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact hinc _ hB _ (Finset.subset_insert a _)
    have hm0 := ih {x : X // x ≠ a} hcardY H0 hinc0 p₁ p₂ hp1 hle hp2
    have hm1 := ih {x : X // x ≠ a} hcardY H1 hinc1 p₁ p₂ hp1 hle hp2
    have h01 : Audit.A8808s2.prodMeasure p₁ H0 ≤ Audit.A8808s2.prodMeasure p₁ H1 := by
      unfold Audit.A8808s2.prodMeasure
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun B _ _ => ?_
      unfold Audit.A8808s2.prodMeasureSet
      exact mul_nonneg (pow_nonneg hp1 _) (pow_nonneg (by linarith) _)
    rw [prodMeasure_split a H p₁, prodMeasure_split a H p₂]
    have hdiff :
        ((1 - p₂) * Audit.A8808s2.prodMeasure p₂ H0 + p₂ * Audit.A8808s2.prodMeasure p₂ H1) -
        ((1 - p₁) * Audit.A8808s2.prodMeasure p₁ H0 + p₁ * Audit.A8808s2.prodMeasure p₁ H1) =
        (1 - p₂) * (Audit.A8808s2.prodMeasure p₂ H0 - Audit.A8808s2.prodMeasure p₁ H0) +
        p₂ * (Audit.A8808s2.prodMeasure p₂ H1 - Audit.A8808s2.prodMeasure p₁ H1) +
        (p₂ - p₁) * (Audit.A8808s2.prodMeasure p₁ H1 - Audit.A8808s2.prodMeasure p₁ H0) := by
      ring
    have ht1 : 0 ≤ (1 - p₂) * (Audit.A8808s2.prodMeasure p₂ H0 - Audit.A8808s2.prodMeasure p₁ H0) :=
      mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ p₂ * (Audit.A8808s2.prodMeasure p₂ H1 - Audit.A8808s2.prodMeasure p₁ H1) :=
      mul_nonneg (by linarith) (by linarith)
    have ht3 : 0 ≤ (p₂ - p₁) * (Audit.A8808s2.prodMeasure p₁ H1 - Audit.A8808s2.prodMeasure p₁ H0) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

private theorem prodMeasure_strictMono {X : Type} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H)
    {p₁ p₂ : ℝ} (hp1 : 0 < p₁) (hlt : p₁ < p₂) (hp2 : p₂ < 1) :
    Audit.A8808s2.prodMeasure p₁ H < Audit.A8808s2.prodMeasure p₂ H := by
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image H Finset.card hH.2.1
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he; exact empty_not_mem_of_nontrivial hH (he ▸ hA)
  obtain ⟨a, haA⟩ := hAne
  let H0 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift0 a B ∈ H)
  let H1 : Finset (Finset {x : X // x ≠ a}) := Finset.univ.filter (fun B => lift1 a B ∈ H)
  have hinc0 : ∀ B ∈ H0, ∀ C : Finset {x : X // x ≠ a}, B ⊆ C → C ∈ H0 := by
    intro B hB C hBC
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    exact hH.1 _ hB _ (Finset.map_subset_map.mpr hBC)
  have hinc1 : ∀ B ∈ H1, ∀ C : Finset {x : X // x ≠ a}, B ⊆ C → C ∈ H1 := by
    intro B hB C hBC
    simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    exact hH.1 _ hB _ (Finset.insert_subset_insert a (Finset.map_subset_map.mpr hBC))
  have hsub : H0 ⊆ H1 := by
    intro B hB
    simp only [H0, H1, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    exact hH.1 _ hB _ (Finset.subset_insert a _)
  have hm0 := prodMeasure_monotone_aux (Fintype.card _) _ rfl H0 hinc0 p₁ p₂ hp1.le hlt.le hp2.le
  have hm1 := prodMeasure_monotone_aux (Fintype.card _) _ rfl H1 hinc1 p₁ p₂ hp1.le hlt.le hp2.le
  let B0 : Finset {x : X // x ≠ a} := Finset.univ.filter (fun y => y.1 ∈ A)
  have hlift0_eq : lift0 a B0 = A.erase a := by
    ext x
    simp only [lift0, B0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hne, hx⟩; exact ⟨⟨x, hne⟩, hx, rfl⟩
  have hlift1_eq : lift1 a B0 = A := by rw [lift1, hlift0_eq, Finset.insert_erase haA]
  have hB0_not : B0 ∉ H0 := by
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and, hlift0_eq]
    intro her
    have hle := hAmin (A.erase a) her
    have hltc : (A.erase a).card < A.card := Finset.card_erase_lt_of_mem haA
    omega
  have hB0_mem : B0 ∈ H1 := by
    simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, hlift1_eq]; exact hA
  have h01_lt : Audit.A8808s2.prodMeasure p₁ H0 < Audit.A8808s2.prodMeasure p₁ H1 := by
    unfold Audit.A8808s2.prodMeasure
    rw [← Finset.sum_sdiff hsub]
    have hB0sdiff : B0 ∈ H1 \ H0 := Finset.mem_sdiff.mpr ⟨hB0_mem, hB0_not⟩
    have hterm : 0 < Audit.A8808s2.prodMeasureSet p₁ B0 := by
      unfold Audit.A8808s2.prodMeasureSet
      exact mul_pos (pow_pos hp1 _) (pow_pos (by linarith) _)
    have hle_sum : Audit.A8808s2.prodMeasureSet p₁ B0 ≤
        ∑ B ∈ H1 \ H0, Audit.A8808s2.prodMeasureSet p₁ B := by
      refine Finset.single_le_sum (fun B _ => ?_) hB0sdiff
      unfold Audit.A8808s2.prodMeasureSet
      exact mul_nonneg (pow_nonneg hp1.le _) (pow_nonneg (by linarith) _)
    linarith
  rw [prodMeasure_split a H p₁, prodMeasure_split a H p₂]
  have hdiff :
      ((1 - p₂) * Audit.A8808s2.prodMeasure p₂ H0 + p₂ * Audit.A8808s2.prodMeasure p₂ H1) -
      ((1 - p₁) * Audit.A8808s2.prodMeasure p₁ H0 + p₁ * Audit.A8808s2.prodMeasure p₁ H1) =
      (1 - p₂) * (Audit.A8808s2.prodMeasure p₂ H0 - Audit.A8808s2.prodMeasure p₁ H0) +
      p₂ * (Audit.A8808s2.prodMeasure p₂ H1 - Audit.A8808s2.prodMeasure p₁ H1) +
      (p₂ - p₁) * (Audit.A8808s2.prodMeasure p₁ H1 - Audit.A8808s2.prodMeasure p₁ H0) := by
    ring
  have ht1 : 0 ≤ (1 - p₂) * (Audit.A8808s2.prodMeasure p₂ H0 - Audit.A8808s2.prodMeasure p₁ H0) :=
    mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ p₂ * (Audit.A8808s2.prodMeasure p₂ H1 - Audit.A8808s2.prodMeasure p₁ H1) :=
    mul_nonneg (by linarith) (by linarith)
  have ht3 : 0 < (p₂ - p₁) * (Audit.A8808s2.prodMeasure p₁ H1 - Audit.A8808s2.prodMeasure p₁ H0) :=
    mul_pos (by linarith) (by linarith)
  linarith

private theorem threshold_unique {X : Type} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} (hH : Audit.A8808s2.IsNontrivialIncreasing H)
    {p₁ p₂ : ℝ} (h1 : Audit.A8808s2.IsThreshold H p₁) (h2 : Audit.A8808s2.IsThreshold H p₂) :
    p₁ = p₂ := by
  have hp1_pos : 0 < p₁ := lt_of_le_of_ne h1.1 (fun heq => by
    have hm := h1.2.2; rw [← heq, prodMeasure_zero hH] at hm; norm_num at hm)
  have hp1_lt1 : p₁ < 1 := lt_of_le_of_ne h1.2.1 (fun heq => by
    have hm := h1.2.2; rw [heq, prodMeasure_one hH] at hm; norm_num at hm)
  have hp2_pos : 0 < p₂ := lt_of_le_of_ne h2.1 (fun heq => by
    have hm := h2.2.2; rw [← heq, prodMeasure_zero hH] at hm; norm_num at hm)
  have hp2_lt1 : p₂ < 1 := lt_of_le_of_ne h2.2.1 (fun heq => by
    have hm := h2.2.2; rw [heq, prodMeasure_one hH] at hm; norm_num at hm)
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exfalso
    have := prodMeasure_strictMono hH hp1_pos hlt hp2_lt1
    linarith [h1.2.2, h2.2.2]
  · exact heq
  · exfalso
    have := prodMeasure_strictMono hH hp2_pos hgt hp1_lt1
    linarith [h1.2.2, h2.2.2]

private theorem fracExpThreshold_unique {X : Type} [Fintype X] {H : Finset (Finset X)}
    {q₁ q₂ : ℝ} (h1 : Audit.A8808s2.IsFracExpThreshold H q₁)
    (h2 : Audit.A8808s2.IsFracExpThreshold H q₂) : q₁ = q₂ :=
  le_antisymm (h2.2.2.2 q₁ h1.1 h1.2.1 h1.2.2.1) (h1.2.2.2 q₂ h2.1 h2.2.1 h2.2.2.1)

theorem solution : Audit.A8808.claim_2 ↔ Audit.A8808s2.claim_1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K / Real.log 2, fun X _ _ F hF pc qf hpc hqf => ?_⟩
    obtain ⟨pc₀, qf₀, hpc₀, hqf₀, hlt⟩ := hK X F ((kkProperty_iff F).mpr hF)
    have heq_pc : pc = pc₀ := threshold_unique hF hpc ((kkThreshold_iff F pc₀).mp hpc₀)
    have heq_qf : qf = qf₀ := fracExpThreshold_unique hqf ((isGreatest_kkWeakSmall_iff F qf₀).mp hqf₀)
    rw [heq_pc, heq_qf]
    have hlogb : Real.logb 2 (Audit.A8808.kkEll F : ℝ) =
        Real.log (Audit.A8808s2.ellParam F : ℝ) / Real.log 2 := by
      rw [kkEll_eq_ellParam F, Real.logb]
    rw [hlogb] at hlt
    calc
      pc₀ < K * qf₀ * (Real.log (Audit.A8808s2.ellParam F : ℝ) / Real.log 2) := hlt
      _ = K / Real.log 2 * qf₀ * Real.log (Audit.A8808s2.ellParam F : ℝ) := by ring
  · rintro ⟨K, hK⟩
    refine ⟨K * Real.log 2, fun X _ _ H hH => ?_⟩
    have hH' := (kkProperty_iff H).mp hH
    obtain ⟨pc, hpc⟩ := exists_threshold hH'
    obtain ⟨qf, hqf⟩ := exists_fracExpThreshold hH'
    refine ⟨pc, qf, (kkThreshold_iff H pc).mpr hpc, (isGreatest_kkWeakSmall_iff H qf).mpr hqf, ?_⟩
    have hlt := hK X H hH' pc qf hpc hqf
    have hlogb : Real.logb 2 (Audit.A8808.kkEll H : ℝ) =
        Real.log (Audit.A8808s2.ellParam H : ℝ) / Real.log 2 := by
      rw [kkEll_eq_ellParam H, Real.logb]
    rw [hlogb]
    have heq :
        K * Real.log 2 * qf * (Real.log (Audit.A8808s2.ellParam H : ℝ) / Real.log 2) =
        K * qf * Real.log (Audit.A8808s2.ellParam H : ℝ) := by
      field_simp [hlog2]
    rw [heq]
    exact hlt

end Sub.S8882
