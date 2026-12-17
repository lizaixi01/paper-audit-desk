import Audit.A2546
import Mathlib.NumberTheory.LSeries.WeakPNT

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6421

private lemma a2546_card_edges (k : ℕ) :
    ((Finset.range (4 * k)).powersetCard 2).card = Nat.choose (4 * k) 2 := by
  rw [Finset.card_powersetCard, Finset.card_range]

private lemma a2546_exists_rep_pair (k : ℕ) (hk : IsPrimePow k) :
    ∃ A C : Audit.A2546.Block,
      Audit.A2546.rep k A ∧ Audit.A2546.rep k C ∧ (A ∩ C).card = k := by
  have hk2 : 2 ≤ k := hk.two_le
  let A : Audit.A2546.Block := insert (4 * k - 1) (Finset.range (2 * k - 1))
  let C : Audit.A2546.Block :=
    insert (4 * k - 1) (Finset.range (k - 1) ∪ Finset.Ico (2 * k - 1) (3 * k - 1))
  have hAnot : 4 * k - 1 ∉ Finset.range (2 * k - 1) := by
    simp only [Finset.mem_range]
    omega
  have hCnot : 4 * k - 1 ∉ Finset.range (k - 1) ∪ Finset.Ico (2 * k - 1) (3 * k - 1) := by
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico (2 * k - 1) (3 * k - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_Ico] at hy
    omega
  have hrepA : Audit.A2546.rep k A := by
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · intro x hx
      simp only [A, Finset.mem_insert, Finset.mem_range] at hx ⊢
      omega
    · rw [Finset.card_insert_of_notMem hAnot, Finset.card_range]
      omega
  have hrepC : Audit.A2546.rep k C := by
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx ⊢
      omega
    · rw [Finset.card_insert_of_notMem hCnot, Finset.card_union_of_disjoint hdisj,
        Finset.card_range, Nat.card_Ico]
      omega
  have hinter : A ∩ C = insert (4 * k - 1) (Finset.range (k - 1)) := by
    ext x
    simp only [A, C, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
      Finset.mem_range, Finset.mem_Ico]
    omega
  refine ⟨A, C, hrepA, hrepC, ?_⟩
  rw [hinter, Finset.card_insert_of_notMem (by simp only [Finset.mem_range]; omega),
    Finset.card_range]
  omega

private lemma a2546_dist_cuts_le (k : ℕ) (hk : IsPrimePow k)
    (A C : Audit.A2546.Block) (hA : Audit.A2546.side k A) (hC : Audit.A2546.side k C) :
    Audit.A2546.distCuts k A C ≤ (2 * k) ^ 2 ∧
      (Audit.A2546.distCuts k A C = (2 * k) ^ 2 ↔ (Audit.A2546.cut k A ∩ Audit.A2546.cut k C).card = 2 * k ^ 2) := by
  have heq := Audit.A2546.distCutsEq hk hA hC
  have hov := Audit.A2546.lowerOverlap k hk A C hA hC
  have h9 := Audit.A2546.prove_claim_9 k hk A C hA hC
  have hdiv : (4 * k) ^ 2 / 4 = 4 * k ^ 2 := by
    rw [show (4 * k) ^ 2 = (4 * k ^ 2) * 4 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [heq, Audit.A2546.sqDist, hdiv]
  have hov_le : Audit.A2546.overlap k A C ≤ 4 * k ^ 2 := by
    rw [← Audit.A2546.overlapCount hA hC]
    calc (Audit.A2546.cut k A ∩ Audit.A2546.cut k C).card
        ≤ (Audit.A2546.cut k A).card := Finset.card_le_card Finset.inter_subset_left
      _ = (4 * k) ^ 2 / 4 := (Audit.A2546.prove_claim_8 k hk A hA).2.1
      _ = 4 * k ^ 2 := hdiv
  constructor
  · have h1 := hov.1
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
    omega
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Audit.A2546.overlapCount hA hC]
    have h1 : 2 * k ^ 2 ≤ Audit.A2546.overlap k A C := hov.1
    have h2 : Audit.A2546.overlap k A C ≤ 4 * k ^ 2 := hov_le
    omega

private lemma a2546_enough_lower_bound (k d q : ℕ) (hk : IsPrimePow k)
    (hd : Nat.choose (4 * k) 2 ≤ d) (hq : Audit.A2546.Enough d q) :
    Nat.choose (4 * k) (4 * k / 2) ≤ 4 * Nat.choose (4 * k - 1) (4 * k / 4 - 1) * q := by
  classical
  have hkpos : 0 < k := hk.pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  let E2 : Finset Audit.A2546.Block := (Finset.range (4 * k)).powersetCard 2
  have hcardE2 : Fintype.card ↥E2 ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin, a2546_card_edges]
    exact hd
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardE2
  let c : ℝ := 1 / (2 * (k : ℝ))
  have hcpos : 0 < c := by positivity
  let vec : Audit.A2546.Block → Audit.A2546.E d := fun A =>
    WithLp.toLp 2 (fun i : Fin d =>
      if ∃ e : ↥E2, emb e = i ∧ e.val ∈ Audit.A2546.cut k A then c else 0)
  have hvec_emb : ∀ (A : Audit.A2546.Block) (e : ↥E2),
      vec A (emb e) = if e.val ∈ Audit.A2546.cut k A then c else 0 := by
    intro A e
    change (if ∃ e' : ↥E2, emb e' = emb e ∧ e'.val ∈ Audit.A2546.cut k A then c else 0) = _
    have hiff : (∃ e' : ↥E2, emb e' = emb e ∧ e'.val ∈ Audit.A2546.cut k A) ↔
        e.val ∈ Audit.A2546.cut k A := by
      constructor
      · rintro ⟨e', he', hm⟩
        have := emb.injective he'
        subst this
        exact hm
      · intro hm
        exact ⟨e, rfl, hm⟩
    simp only [hiff]
  have hvec_not_img : ∀ (A : Audit.A2546.Block) (i : Fin d),
      i ∉ Finset.univ.image emb → vec A i = 0 := by
    intro A i hi
    change (if ∃ e' : ↥E2, emb e' = i ∧ e'.val ∈ Audit.A2546.cut k A then c else 0) = 0
    rw [if_neg]
    rintro ⟨e', rfl, _⟩
    exact hi (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, rfl⟩)
  have hdist_eq : ∀ (A C : Audit.A2546.Block),
      Audit.A2546.side k A → Audit.A2546.side k C →
      dist (vec A) (vec C) = Real.sqrt (Audit.A2546.distCuts k A C : ℝ) * c := by
    intro A C hA hC
    have hsubA : Audit.A2546.cut k A ⊆ E2 := (Audit.A2546.prove_claim_8 k hk A hA).1
    have hsubC : Audit.A2546.cut k C ⊆ E2 := (Audit.A2546.prove_claim_8 k hk C hC).1
    rw [EuclideanSpace.dist_eq]
    have hsum :
        ∑ i : Fin d, dist (vec A i) (vec C i) ^ 2 =
          (Audit.A2546.distCuts k A C : ℝ) * c ^ 2 := by
      have h1 :
          ∑ i : Fin d, dist (vec A i) (vec C i) ^ 2 =
            ∑ i ∈ Finset.univ.image emb, dist (vec A i) (vec C i) ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [hvec_not_img A i hi, hvec_not_img C i hi]
        simp
      rw [h1, Finset.sum_image (fun x _ y _ hxy => emb.injective hxy)]
      have h2 :
          ∑ e : ↥E2, dist (vec A (emb e)) (vec C (emb e)) ^ 2 =
            ∑ e : ↥E2,
              ((if e.val ∈ Audit.A2546.cut k A \ Audit.A2546.cut k C then c ^ 2 else 0) +
               (if e.val ∈ Audit.A2546.cut k C \ Audit.A2546.cut k A then c ^ 2 else 0)) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [hvec_emb A e, hvec_emb C e, Real.dist_eq, sq_abs]
        by_cases ha : e.val ∈ Audit.A2546.cut k A <;> by_cases hc : e.val ∈ Audit.A2546.cut k C
        · simp [ha, hc]
        · simp [ha, hc]
        · simp [ha, hc]
        · simp [ha, hc]
      rw [h2, Finset.sum_add_distrib]
      have hcnt : ∀ T : Finset Audit.A2546.Block, T ⊆ E2 →
          (∑ e : ↥E2, if e.val ∈ T then c ^ 2 else 0) = (T.card : ℝ) * c ^ 2 := by
        intro T hT
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hbij : (Finset.univ.filter (fun e : ↥E2 => e.val ∈ T)).card = T.card := by
          apply Finset.card_bij (fun e _ => e.val)
          · intro e he
            exact (Finset.mem_filter.mp he).2
          · intro e₁ _ e₂ _ h
            exact Subtype.ext h
          · intro x hx
            exact ⟨⟨x, hT hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        exact_mod_cast hbij
      rw [hcnt _ (Finset.sdiff_subset.trans hsubA), hcnt _ (Finset.sdiff_subset.trans hsubC)]
      unfold Audit.A2546.distCuts
      push_cast
      ring
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hcpos.le]
  have hdist_le : ∀ (A C : Audit.A2546.Block),
      Audit.A2546.side k A → Audit.A2546.side k C → dist (vec A) (vec C) ≤ 1 := by
    intro A C hA hC
    rw [hdist_eq A C hA hC]
    have hle := (a2546_dist_cuts_le k hk A C hA hC).1
    have hleR : (Audit.A2546.distCuts k A C : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      have : ((Audit.A2546.distCuts k A C : ℕ) : ℝ) ≤ (((2 * k) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa [Nat.cast_pow, Nat.cast_mul] using this
    calc Real.sqrt (Audit.A2546.distCuts k A C : ℝ) * c
        ≤ Real.sqrt ((2 * (k : ℝ)) ^ 2) * c :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hleR) hcpos.le
      _ = (2 * (k : ℝ)) * (1 / (2 * (k : ℝ))) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = 1 := by field_simp
  have hdist_one : ∀ (A C : Audit.A2546.Block),
      Audit.A2546.side k A → Audit.A2546.side k C →
      (Audit.A2546.cut k A ∩ Audit.A2546.cut k C).card = 2 * k ^ 2 →
      dist (vec A) (vec C) = 1 := by
    intro A C hA hC hcard
    rw [hdist_eq A C hA hC]
    have heq := (a2546_dist_cuts_le k hk A C hA hC).2.mpr hcard
    rw [heq]
    have hcast : (((2 * k) ^ 2 : ℕ) : ℝ) = (2 * (k : ℝ)) ^ 2 := by push_cast; ring
    rw [hcast, Real.sqrt_sq (by positivity)]
    dsimp only [c]
    field_simp
  let Reps : Finset Audit.A2546.Block :=
    ((Finset.range (4 * k)).powersetCard (2 * k)).filter (fun A => 4 * k - 1 ∈ A)
  have hmemReps : ∀ A : Audit.A2546.Block, A ∈ Reps ↔ Audit.A2546.rep k A := by
    intro A
    simp only [Reps, Finset.mem_filter, Finset.mem_powersetCard, Audit.A2546.rep, Audit.A2546.side]
  let S : Set (Audit.A2546.E d) := (Reps.image vec : Set (Audit.A2546.E d))
  have hSfin : S.Finite := Finset.finite_toSet _
  have hSbdd : Bornology.IsBounded S := hSfin.isBounded
  have hdiamS : Metric.diam S = 1 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le zero_le_one
      intro x hx y hy
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
      exact hdist_le A C ((hmemReps A).mp hA).1 ((hmemReps C).mp hC).1
    · obtain ⟨A₀, C₀, hA₀, hC₀, hinter₀⟩ := a2546_exists_rep_pair k hk
      have hcut₀ : (Audit.A2546.cut k A₀ ∩ Audit.A2546.cut k C₀).card = 2 * k ^ 2 :=
        (Audit.A2546.prove_claim_9 k hk A₀ C₀ hA₀.1 hC₀.1).2.mpr hinter₀
      have h1 := hdist_one A₀ C₀ hA₀.1 hC₀.1 hcut₀
      have hx₀ : vec A₀ ∈ S :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A₀, (hmemReps A₀).mpr hA₀, rfl⟩)
      have hy₀ : vec C₀ ∈ S :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C₀, (hmemReps C₀).mpr hC₀, rfl⟩)
      rw [← h1]
      exact Metric.dist_le_diam_of_mem hSbdd hx₀ hy₀
  obtain ⟨P, hUnion, _, hPdiam⟩ := hq S hdiamS
  have hmemUnion : ∀ A : Audit.A2546.Block, Audit.A2546.rep k A → ∃ i : Fin q, vec A ∈ P i := by
    intro A hA
    have hAS : vec A ∈ S :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A, (hmemReps A).mpr hA, rfl⟩)
    rw [hUnion] at hAS
    exact Set.mem_iUnion.mp hAS
  obtain ⟨A₀, _, hA₀, _, _⟩ := a2546_exists_rep_pair k hk
  obtain ⟨i₀, _⟩ := hmemUnion A₀ hA₀
  let f : Audit.A2546.Block → Fin q := fun A =>
    if h : Audit.A2546.rep k A then Classical.choose (hmemUnion A h) else i₀
  apply Audit.A2546.prove_claim_11 k hk q f
  intro A C hA hC _ hf hcut
  have hmemA : vec A ∈ P (f A) := by
    simp only [f, dif_pos hA]
    exact Classical.choose_spec (hmemUnion A hA)
  have hmemC : vec C ∈ P (f A) := by
    rw [hf]
    simp only [f, dif_pos hC]
    exact Classical.choose_spec (hmemUnion C hC)
  have hPsub : P (f A) ⊆ S := by
    rw [hUnion]
    exact Set.subset_iUnion P (f A)
  have hPbdd : Bornology.IsBounded (P (f A)) := hSbdd.subset hPsub
  have hdle : dist (vec A) (vec C) ≤ Metric.diam (P (f A)) :=
    Metric.dist_le_diam_of_mem hPbdd hmemA hmemC
  have h1 := hdist_one A C hA.1 hC.1 hcut
  linarith [hPdiam (f A)]

private lemma a2546_rpow_base_step {x : ℝ} (hx : 0 ≤ x) :
    (1.2 : ℝ) ^ x ≤ (1.203 : ℝ) ^ ((99 / 100 : ℝ) * x) := by
  have hbase : (1.2 : ℝ) ^ (100 : ℕ) ≤ (1.203 : ℝ) ^ (99 : ℕ) := by norm_num
  have h1 : (1.2 : ℝ) ^ x = ((1.2 : ℝ) ^ (100 : ℕ)) ^ (x / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h2 : (1.203 : ℝ) ^ ((99 / 100 : ℝ) * x) = ((1.203 : ℝ) ^ (99 : ℕ)) ^ (x / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h1, h2]
  exact Real.rpow_le_rpow (by positivity) hbase (by positivity)

theorem solution : Audit.A2546.claim_3 := by
  obtain ⟨D₀, hD₀⟩ := Audit.A2546.prove_claim_12
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_exists_prime_mem_Ioc_sub (by norm_num : (0 : ℝ) < 1 / 200))
  let M : ℕ := max (max 300 (Nat.ceil X₀)) (2 * D₀ + 2)
  refine ⟨8 * (M + 1) ^ 2, ?_⟩
  intro d hd q hq
  have hdR : (8 * (M + 1 : ℝ) ^ 2) ≤ (d : ℝ) := by exact_mod_cast hd
  let x : ℝ := Real.sqrt ((d : ℝ) / 8)
  have hx_ge : (M + 1 : ℝ) ≤ x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hX₀_le : X₀ ≤ x := le_trans (Nat.le_ceil X₀) (by
    have : (Nat.ceil X₀ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_right 300 (Nat.ceil X₀)) (le_max_left _ _)
    linarith)
  obtain ⟨k, hkprime, hklo, hkhi⟩ := hX₀ x hX₀_le
  have hkpp : IsPrimePow k := hkprime.isPrimePow
  have hM300 : (300 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_trans (le_max_left 300 (Nat.ceil X₀)) (le_max_left _ _)
  have hk_ge_201 : (201 : ℝ) ≤ (k : ℝ) := by
    have : (1 - 1 / 200 : ℝ) * x < (k : ℝ) := hklo
    nlinarith
  have hk_nat_ge_201 : 201 ≤ k := by
    by_contra hlt
    have : (k : ℝ) < 201 := by exact_mod_cast Nat.lt_of_not_ge hlt
    linarith
  have hchoose_eq : Nat.choose (4 * k) 2 = 2 * k * (4 * k - 1) := by
    rw [Nat.choose_two_right, show 4 * k * (4 * k - 1) = (2 * k * (4 * k - 1)) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]
  have hchoose_le : Nat.choose (4 * k) 2 ≤ d := by
    have hsq : (k : ℝ) ^ 2 ≤ (d : ℝ) / 8 := by
      have hx0 : 0 ≤ x := by positivity
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hmul := mul_le_mul hkhi hkhi hk0 hx0
      rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at hmul
      exact hmul
    have h8k : 8 * k ^ 2 ≤ d := by
      have : (8 * k ^ 2 : ℝ) ≤ (d : ℝ) := by nlinarith
      exact_mod_cast this
    rw [hchoose_eq]
    have : 2 * k * (4 * k - 1) ≤ 8 * k ^ 2 := by
      have : 4 * k - 1 ≤ 4 * k := Nat.sub_le _ _
      nlinarith
    omega
  have hchoose_sub_cast :
      ((Nat.choose (4 * k) 2 - 1 : ℕ) : ℝ) = 8 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 1 := by
    rw [hchoose_eq]
    have h4k1 : 1 ≤ 4 * k - 1 := by omega
    have hpos1 : 1 ≤ 2 * k * (4 * k - 1) := by nlinarith
    rw [Nat.cast_sub hpos1, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ 4 * k)]
    push_cast
    ring
  have hD₀_le : D₀ ≤ Nat.choose (4 * k) 2 - 1 := by
    have hMD : 2 * D₀ + 2 ≤ M := le_max_right _ _
    have hk_ge_D : (D₀ + 1 : ℝ) ≤ (k : ℝ) := by
      have hM_le_x : (M + 1 : ℝ) ≤ x := hx_ge
      have hD_le_M : (2 * (D₀ : ℝ) + 2) ≤ (M : ℝ) := by exact_mod_cast hMD
      have : (1 - 1 / 200 : ℝ) * x < (k : ℝ) := hklo
      nlinarith
    have hk_nat_D : D₀ ≤ k := by
      by_contra hlt
      have : (k : ℝ) < (D₀ : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hlt
      linarith
    rw [hchoose_eq]
    have h4k2 : 2 ≤ 4 * k - 1 := by omega
    have hprod : 4 * k ≤ 2 * k * (4 * k - 1) := by nlinarith
    omega
  have hsqrt_le : (99 / 100 : ℝ) * Real.sqrt (d : ℝ) ≤
      Real.sqrt ((Nat.choose (4 * k) 2 - 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), hchoose_sub_cast]
    have hxsq : x ^ 2 = (d : ℝ) / 8 := Real.sq_sqrt (by positivity)
    have hksq : ((199 / 200 : ℝ) * x) ^ 2 < (k : ℝ) ^ 2 := by
      have hlo' : (199 / 200 : ℝ) * x < (k : ℝ) := by linarith [hklo]
      nlinarith [hk_ge_201]
    have h8ksq : (199 / 200 : ℝ) ^ 2 * (d : ℝ) < 8 * (k : ℝ) ^ 2 := by
      rw [mul_pow, hxsq] at hksq
      linarith
    nlinarith [hk_ge_201, h8ksq]
  have h12 := hD₀ k hkpp hD₀_le
  have h11 := a2546_enough_lower_bound k d q hkpp hchoose_le hq
  have h11R :
      ((1 : ℝ) / 2 * (Nat.choose (4 * k) (4 * k / 2) : ℝ)) /
        (2 * (Nat.choose (4 * k - 1) (4 * k / 4 - 1) : ℝ)) ≤ (q : ℝ) := by
    have hQpos : (0 : ℝ) < (Nat.choose (4 * k - 1) (4 * k / 4 - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 * k / 4 - 1 ≤ 4 * k - 1)
    rw [div_le_iff₀ (by positivity)]
    have hcast : (Nat.choose (4 * k) (4 * k / 2) : ℝ) ≤
        4 * (Nat.choose (4 * k - 1) (4 * k / 4 - 1) : ℝ) * (q : ℝ) := by
      exact_mod_cast h11
    linarith
  have hstep1 : (1.2 : ℝ) ^ Real.sqrt (d : ℝ) ≤
      (1.203 : ℝ) ^ ((99 / 100 : ℝ) * Real.sqrt (d : ℝ)) :=
    a2546_rpow_base_step (Real.sqrt_nonneg _)
  have hstep2 : (1.203 : ℝ) ^ ((99 / 100 : ℝ) * Real.sqrt (d : ℝ)) ≤
      (1.203 : ℝ) ^ Real.sqrt ((Nat.choose (4 * k) 2 - 1 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_le
  exact le_trans hstep1 (le_trans hstep2 (le_of_lt (lt_of_lt_of_le h12 h11R)))

end Sub.S6421
