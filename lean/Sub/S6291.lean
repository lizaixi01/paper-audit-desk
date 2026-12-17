import Audit.A3378

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6291

/-
  Proof of Audit.A3378.claim_1 (arXiv:1005.4471 Theorem 1.1, DeMarco-Kahn):
  Upper tail for triangles in G(m, p) for p > (log m) / m.
-/

/- Part 1: Finite product-space probability, MGF/Chernoff bounds, and elementary real inequalities -/

noncomputable def prodWeight {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ :=
  ∏ i : ι, μ i (ω i)

lemma prodWeight_nonneg {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (ω : ∀ i, Ω i) :
    0 ≤ prodWeight μ ω :=
  Finset.prod_nonneg (fun i _ => hμ i (ω i))

lemma sum_prodWeight_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) :
    ∑ ω : ∀ i, Ω i, prodWeight μ ω = ∏ i : ι, ∑ x : Ω i, μ i x := by
  unfold prodWeight
  exact (Fintype.prod_sum μ).symm

lemma sum_prodWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hsum : ∀ i, ∑ x : Ω i, μ i x = 1) :
    ∑ ω : ∀ i, Ω i, prodWeight μ ω = 1 := by
  rw [sum_prodWeight_eq_prod]
  simp [hsum]

lemma prodWeight_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (f : ∀ i, Ω i → ℝ) (θ : ℝ) :
    ∑ ω : ∀ i, Ω i, prodWeight μ ω * Real.exp (θ * ∑ i : ι, f i (ω i)) =
      ∏ i : ι, ∑ x : Ω i, μ i x * Real.exp (θ * f i x) := by
  have hterm : ∀ ω : ∀ i, Ω i,
      prodWeight μ ω * Real.exp (θ * ∑ i : ι, f i (ω i)) =
        ∏ i : ι, (μ i (ω i) * Real.exp (θ * f i (ω i))) := by
    intro ω
    unfold prodWeight
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum (fun i x => μ i x * Real.exp (θ * f i x))).symm

lemma prodWeight_markov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (f : ∀ i, Ω i → ℝ) (θ B : ℝ) (hθ : 0 ≤ θ) :
    (∑ ω : ∀ i, Ω i, if B ≤ ∑ i : ι, f i (ω i) then prodWeight μ ω else 0) ≤
      Real.exp (-θ * B) * ∏ i : ι, ∑ x : Ω i, μ i x * Real.exp (θ * f i x) := by
  rw [← prodWeight_mgf μ f θ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  have hw : 0 ≤ prodWeight μ ω := prodWeight_nonneg μ hμ ω
  by_cases hB : B ≤ ∑ i : ι, f i (ω i)
  · simp only [hB, ↓reduceIte]
    have hexp : 1 ≤ Real.exp (-θ * B) * Real.exp (θ * ∑ i : ι, f i (ω i)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc prodWeight μ ω = prodWeight μ ω * 1 := (mul_one _).symm
      _ ≤ prodWeight μ ω * (Real.exp (-θ * B) * Real.exp (θ * ∑ i : ι, f i (ω i))) :=
          mul_le_mul_of_nonneg_left hexp hw
      _ = Real.exp (-θ * B) * (prodWeight μ ω * Real.exp (θ * ∑ i : ι, f i (ω i))) := by ring
  · simp only [hB, ↓reduceIte]
    positivity

lemma prodWeight_markov_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (f : ∀ i, Ω i → ℝ) (θ B : ℝ) (hθ : 0 ≤ θ) :
    (∑ ω : ∀ i, Ω i, if B < ∑ i : ι, f i (ω i) then prodWeight μ ω else 0) ≤
      Real.exp (-θ * B) * ∏ i : ι, ∑ x : Ω i, μ i x * Real.exp (θ * f i x) := by
  calc (∑ ω : ∀ i, Ω i, if B < ∑ i : ι, f i (ω i) then prodWeight μ ω else 0)
      ≤ ∑ ω : ∀ i, Ω i, if B ≤ ∑ i : ι, f i (ω i) then prodWeight μ ω else 0 := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases hlt : B < ∑ i : ι, f i (ω i)
        · simp [hlt, hlt.le]
        · simp only [hlt, ↓reduceIte]
          split_ifs
          · exact prodWeight_nonneg μ hμ ω
          · exact le_rfl
    _ ≤ Real.exp (-θ * B) * ∏ i : ι, ∑ x : Ω i, μ i x * Real.exp (θ * f i x) :=
        prodWeight_markov μ hμ f θ B hθ

lemma prodWeight_union_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hsum : ∀ i, ∑ x : Ω i, μ i x = 1)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)] (q : ℝ)
    (hq : ∀ i, (∑ x : Ω i, if P i x then μ i x else 0) ≤ q) :
    (∑ ω : ∀ i, Ω i, if 1 ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) then prodWeight μ ω else 0) ≤
      (Fintype.card ι : ℝ) * q := by
  have hle : ∀ ω : ∀ i, Ω i,
      (if 1 ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) then prodWeight μ ω else 0) ≤
        prodWeight μ ω * ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) := by
    intro ω
    have hw := prodWeight_nonneg μ hμ ω
    by_cases h1 : 1 ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
    · simp only [h1, ↓reduceIte]
      calc prodWeight μ ω = prodWeight μ ω * 1 := (mul_one _).symm
        _ ≤ prodWeight μ ω * ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left h1 hw
    · simp only [h1, ↓reduceIte]
      apply mul_nonneg hw
      apply Finset.sum_nonneg
      intro i _; split_ifs <;> linarith
  calc (∑ ω : ∀ i, Ω i, if 1 ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) then prodWeight μ ω else 0)
      ≤ ∑ ω : ∀ i, Ω i, prodWeight μ ω * ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun ω _ => hle ω)
    _ = ∑ i : ι, ∑ ω : ∀ j, Ω j, prodWeight μ ω * (if P i (ω i) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _i : ι, q := by
        apply Finset.sum_le_sum
        intro i _
        have hfactor : ∑ ω : ∀ j, Ω j, prodWeight μ ω * (if P i (ω i) then (1 : ℝ) else 0) =
            ∑ x : Ω i, if P i x then μ i x else 0 := by
          let μ' : ∀ j, Ω j → ℝ := fun j x =>
            if h : j = i then (if P i (h ▸ x) then μ j x else 0) else μ j x
          have heq : ∀ ω : ∀ j, Ω j,
              prodWeight μ ω * (if P i (ω i) then (1 : ℝ) else 0) = prodWeight μ' ω := by
            intro ω
            unfold prodWeight
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have hrest : ∏ j ∈ Finset.univ.erase i, μ' j (ω j) =
                ∏ j ∈ Finset.univ.erase i, μ j (ω j) := by
              apply Finset.prod_congr rfl
              intro j hj
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              simp [μ', hne]
            rw [hrest]
            simp only [μ', ↓reduceDIte]
            split_ifs <;> ring
          simp_rw [heq]
          rw [sum_prodWeight_eq_prod μ', ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have h1 : ∏ j ∈ Finset.univ.erase i, ∑ x : Ω j, μ' j x = 1 := by
            apply Finset.prod_eq_one
            intro j hj
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [μ', hne, hsum j]
          rw [h1, mul_one]
          simp [μ']
        rw [hfactor]
        exact hq i
    _ = (Fintype.card ι : ℝ) * q := by simp

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma log_one_add_sub_ge (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 8 ≤ Real.log (1 + ε) - ε / (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  let x := ε / (1 + ε)
  have hx0 : 0 < x := div_pos hε0 h1
  have hx_lt1 : x < 1 := by
    dsimp only [x]; rw [div_lt_one h1]; linarith
  have h1mx : 1 - x = (1 + ε)⁻¹ := by
    dsimp only [x]; field_simp; ring
  have hlog_eq : Real.log (1 + ε) = -Real.log (1 - x) := by
    rw [h1mx, Real.log_inv, neg_neg]
  have hineq : x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
    let g : ℝ → ℝ := fun t => -Real.log (1 - t) - t - t ^ 2 / 2
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g (t ^ 2 / (1 - t)) t := by
      intro t ht
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2, hx_lt1]
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t :=
        hd1.log h1mt
      have hd3 : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-(-1 / (1 - t))) t := hd2.neg
      have hd4 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hd : HasDerivAt g (-(-1 / (1 - t)) - 1 - 2 * t ^ 1 / 2) t :=
        (hd3.sub (hasDerivAt_id' t)).sub hd4
      convert hd using 1
      field_simp [h1mt]
      ring
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' := Set.Ioo_subset_Icc_self ht
        rw [(hderiv t ht').deriv]
        have hpos : 0 < 1 - t := by linarith [ht'.2, hx_lt1]
        positivity
    have hg0 : g 0 ≤ g x := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    have hg0_eq : g 0 = 0 := by simp [g]
    rw [hg0_eq] at hg0
    dsimp only [g] at hg0
    linarith
  have hx_ge : ε / 2 ≤ x := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1]
    nlinarith
  have hx2 : ε ^ 2 / 8 ≤ x ^ 2 / 2 := by
    have : (ε / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hx_ge 2
    linarith
  rw [hlog_eq]
  linarith

lemma chernoff_rate_ge (ε K : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 + ε ≤ K) :
    (1 / 8) * ε ^ 2 * K ≤ K * Real.log K - K + 1 := by
  have hKpos : 0 < K := by linarith
  have h1e : 0 < 1 + ε := by linarith
  let g : ℝ → ℝ := fun t => Real.log t - 1 + t⁻¹
  have hderiv : ∀ t ∈ Set.Icc (1 + ε) K, HasDerivAt g ((t - 1) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht0
    have hd2 : HasDerivAt (fun s : ℝ => Real.log s - 1) t⁻¹ t := hd1.sub_const (1 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have hd : HasDerivAt g (t⁻¹ + -(t ^ 2)⁻¹) t := hd2.add hd3
    convert hd using 1
    field_simp [ht0]
    ring
  have hmono : MonotoneOn g (Set.Icc (1 + ε) K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (1 + ε) K)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Set.Ioo_subset_Icc_self ht
      rw [(hderiv t ht').deriv]
      have hnum : 0 ≤ t - 1 := by linarith [ht'.1]
      positivity
  have hge : g (1 + ε) ≤ g K := hmono ⟨le_rfl, hK⟩ ⟨hK, le_rfl⟩ hK
  have hg1 : g (1 + ε) = Real.log (1 + ε) - ε / (1 + ε) := by
    dsimp only [g]
    field_simp [ne_of_gt h1e]
    ring
  have hlow := log_one_add_sub_ge ε hε0 hε1
  have hgK : ε ^ 2 / 8 ≤ g K := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgK hKpos.le
  have hKe : K * g K = K * Real.log K - K + 1 := by
    dsimp only [g]
    field_simp [ne_of_gt hKpos]
  linarith

lemma prodWeight_ind_chernoff_raw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hsum : ∀ i, ∑ x : Ω i, μ i x = 1)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)]
    (q K : ℝ) (_hq0 : 0 ≤ q) (hK : 1 < K)
    (hq : ∀ i, (∑ x : Ω i, if P i x then μ i x else 0) ≤ q) :
    (∑ ω : ∀ i, Ω i,
      if K * (Fintype.card ι : ℝ) * q ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
      then prodWeight μ ω else 0) ≤
      Real.exp (-((Fintype.card ι : ℝ) * q * (K * Real.log K - K + 1))) := by
  have hθ : 0 ≤ Real.log K := (Real.log_pos hK).le
  have hM := prodWeight_markov μ hμ (fun i x => if P i x then (1 : ℝ) else 0) (Real.log K)
    (K * (Fintype.card ι : ℝ) * q) hθ
  have hfac : ∀ i : ι,
      ∑ x : Ω i, μ i x * Real.exp (Real.log K * (if P i x then (1 : ℝ) else 0)) ≤
        Real.exp (q * (K - 1)) := by
    intro i
    have hKpos : 0 < K := by linarith
    have heq : ∑ x : Ω i, μ i x * Real.exp (Real.log K * (if P i x then (1 : ℝ) else 0)) =
        (∑ x : Ω i, μ i x) + (K - 1) * (∑ x : Ω i, if P i x then μ i x else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P i x
      · simp only [hx, ↓reduceIte, mul_one, Real.exp_log hKpos]; ring
      · simp only [hx, ↓reduceIte, mul_zero, Real.exp_zero]; ring
    rw [heq, hsum i]
    have hle1 : 1 + (K - 1) * (∑ x : Ω i, if P i x then μ i x else 0) ≤ 1 + q * (K - 1) := by
      have := mul_le_mul_of_nonneg_left (hq i) (show (0 : ℝ) ≤ K - 1 by linarith)
      linarith
    exact le_trans hle1 (by linarith [Real.add_one_le_exp (q * (K - 1))])
  have hprod : ∏ i : ι, (∑ x : Ω i, μ i x * Real.exp (Real.log K * (if P i x then (1 : ℝ) else 0))) ≤
      Real.exp ((Fintype.card ι : ℝ) * (q * (K - 1))) := by
    calc ∏ i : ι, (∑ x : Ω i, μ i x * Real.exp (Real.log K * (if P i x then (1 : ℝ) else 0)))
        ≤ ∏ _i : ι, Real.exp (q * (K - 1)) := by
          apply prod_le_prod_nonneg
          · intro i _; apply Finset.sum_nonneg; intro x _; exact mul_nonneg (hμ i x) (Real.exp_pos _).le
          · intro i _; exact hfac i
      _ = Real.exp (q * (K - 1)) ^ (Fintype.card ι) := by simp
      _ = Real.exp ((Fintype.card ι : ℝ) * (q * (K - 1))) := by rw [← Real.exp_nat_mul]
  calc (∑ ω : ∀ i, Ω i,
        if K * (Fintype.card ι : ℝ) * q ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
        then prodWeight μ ω else 0)
      ≤ Real.exp (-Real.log K * (K * (Fintype.card ι : ℝ) * q)) *
          ∏ i : ι, ∑ x : Ω i, μ i x * Real.exp (Real.log K * (if P i x then (1 : ℝ) else 0)) := hM
    _ ≤ Real.exp (-Real.log K * (K * (Fintype.card ι : ℝ) * q)) *
          Real.exp ((Fintype.card ι : ℝ) * (q * (K - 1))) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-((Fintype.card ι : ℝ) * q * (K * Real.log K - K + 1))) := by
        rw [← Real.exp_add]; congr 1; ring

lemma prodWeight_ind_chernoff_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hsum : ∀ i, ∑ x : Ω i, μ i x = 1)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)]
    (q K : ℝ) (hq0 : 0 ≤ q) (hK : 1 < K)
    (hq : ∀ i, (∑ x : Ω i, if P i x then μ i x else 0) ≤ q) :
    (∑ ω : ∀ i, Ω i,
      if K * (Fintype.card ι : ℝ) * q ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
      then prodWeight μ ω else 0) ≤
      (Real.exp 1 / K) ^ (K * (Fintype.card ι : ℝ) * q) := by
  have hraw := prodWeight_ind_chernoff_raw μ hμ hsum P q K hq0 hK hq
  have hKpos : 0 < K := by linarith
  have hbase : 0 < Real.exp 1 / K := div_pos (Real.exp_pos 1) hKpos
  have hrpow : (Real.exp 1 / K) ^ (K * (Fintype.card ι : ℝ) * q) =
      Real.exp (K * (Fintype.card ι : ℝ) * q * (1 - Real.log K)) := by
    rw [Real.rpow_def_of_pos hbase, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hKpos),
      Real.log_exp]
    congr 1; ring
  rw [hrpow]
  refine le_trans hraw (Real.exp_le_exp.mpr ?_)
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * q := by positivity
  linarith

lemma prodWeight_ind_chernoff_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hsum : ∀ i, ∑ x : Ω i, μ i x = 1)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)]
    (ε q K : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq0 : 0 ≤ q) (hK : 1 + ε ≤ K)
    (hq : ∀ i, (∑ x : Ω i, if P i x then μ i x else 0) ≤ q) :
    (∑ ω : ∀ i, Ω i,
      if K * (Fintype.card ι : ℝ) * q ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
      then prodWeight μ ω else 0) ≤
      Real.exp (-(1 / 8) * ε ^ 2 * K * (Fintype.card ι : ℝ) * q) := by
  have hraw := prodWeight_ind_chernoff_raw μ hμ hsum P q K hq0 (by linarith) hq
  refine le_trans hraw (Real.exp_le_exp.mpr ?_)
  have hrate := chernoff_rate_ge ε K hε0 hε1 hK
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * q := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrate hnn
  linarith

lemma prodWeight_ind_chernoff_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hsum : ∀ i, ∑ x : Ω i, μ i x = 1)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)]
    (q r : ℝ) (hq0 : 0 < q) (hr : (Fintype.card ι : ℝ) * q < r)
    (hq : ∀ i, (∑ x : Ω i, if P i x then μ i x else 0) ≤ q) :
    (∑ ω : ∀ i, Ω i,
      if r ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)
      then prodWeight μ ω else 0) ≤
      (Real.exp 1 * (Fintype.card ι : ℝ) * q / r) ^ r := by
  by_cases hcard : Fintype.card ι = 0
  · have hrpos : 0 < r := by rw [hcard] at hr; simpa using hr
    have h0 : ∑ ω : ∀ i, Ω i,
        (if r ≤ ∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0) then prodWeight μ ω else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro ω _
      have : (∑ i : ι, (if P i (ω i) then (1 : ℝ) else 0)) = 0 := by
        rw [Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hcard)]
        simp
      rw [this]
      simp [not_le_of_gt hrpos]
    rw [h0]
    exact Real.rpow_nonneg (by positivity) r
  · have hpos_m : 0 < (Fintype.card ι : ℝ) * q :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)) hq0
    let K := r / ((Fintype.card ι : ℝ) * q)
    have hK1 : 1 < K := (one_lt_div hpos_m).mpr hr
    have hKr : K * (Fintype.card ι : ℝ) * q = r := by
      dsimp only [K]; field_simp [ne_of_gt hpos_m]
    have hpow := prodWeight_ind_chernoff_pow μ hμ hsum P q K hq0.le hK1 hq
    rw [hKr] at hpow
    have hbase : Real.exp 1 / K = Real.exp 1 * (Fintype.card ι : ℝ) * q / r := by
      dsimp only [K]; field_simp [ne_of_gt hpos_m, ne_of_gt (lt_trans hpos_m hr)]
    rwa [hbase] at hpow

lemma prodWeight_weighted_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q w : ι → ℝ) (z μ lam η : ℝ)
    (hz : 0 < z) (hη : 0 < η)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ z)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hμ_eq : μ = ∑ i : ι, q i * w i)
    (hlam : η * μ ≤ lam) :
    (∑ ω : ι → Bool,
      if μ + lam < ∑ i : ι, (if ω i then w i else 0)
      then prodWeight (fun i b => if b then q i else 1 - q i) ω else 0) ≤
      Real.exp (-(((1 + η) * Real.log (1 + η) - η) / η) * lam / z) := by
  let μB : ∀ _i : ι, Bool → ℝ := fun i b => if b then q i else 1 - q i
  have hμB_nn : ∀ i b, 0 ≤ μB i b := by
    intro i b; cases b <;> simp [μB, (hq i).1, (hq i).2]
  let a := Real.log (1 + η)
  have ha0 : 0 < a := Real.log_pos (by linarith)
  let θ := a / z
  have hθ0 : 0 ≤ θ := (div_pos ha0 hz).le
  have hM := prodWeight_markov_lt μB hμB_nn (fun i b => if b then w i else 0) θ (μ + lam) hθ0
  have hfac : ∀ i : ι,
      (∑ b : Bool, μB i b * Real.exp (θ * (if b then w i else 0))) ≤
        Real.exp (η * q i * w i / z) := by
    intro i
    have hsum2 : (∑ b : Bool, μB i b * Real.exp (θ * (if b then w i else 0))) =
        (1 - q i) + q i * Real.exp (θ * w i) := by
      simp [μB, add_comm]
    rw [hsum2]
    let t := w i / z
    have ht0 : 0 ≤ t := div_nonneg (hw i).1 hz.le
    have ht1 : t ≤ 1 := (div_le_one hz).mpr (hw i).2
    have hconv : Real.exp (θ * w i) ≤ 1 + η * t := by
      have heq : θ * w i = (1 - t) * 0 + t * a := by
        dsimp only [θ, t]; field_simp [ne_of_gt hz]; ring
      rw [heq]
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
        (show 0 ≤ 1 - t by linarith) ht0 (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul, Real.exp_zero, mul_one, a, Real.exp_log (by linarith : 0 < 1 + η)] at hc
      linarith
    have hle1 : (1 - q i) + q i * Real.exp (θ * w i) ≤ 1 + η * q i * w i / z := by
      have hmul := mul_le_mul_of_nonneg_left hconv (hq i).1
      dsimp only [t] at hmul
      have : q i * (1 + η * (w i / z)) = q i + η * q i * w i / z := by ring
      linarith
    exact le_trans hle1 (by linarith [Real.add_one_le_exp (η * q i * w i / z)])
  have hprod : (∏ i : ι, ∑ b : Bool, μB i b * Real.exp (θ * (if b then w i else 0))) ≤
      Real.exp (η * μ / z) := by
    calc (∏ i : ι, ∑ b : Bool, μB i b * Real.exp (θ * (if b then w i else 0)))
        ≤ ∏ i : ι, Real.exp (η * q i * w i / z) := by
          apply prod_le_prod_nonneg
          · intro i _; apply Finset.sum_nonneg; intro b _; exact mul_nonneg (hμB_nn i b) (Real.exp_pos _).le
          · intro i _; exact hfac i
      _ = Real.exp (∑ i : ι, η * q i * w i / z) := (Real.exp_sum _ _).symm
      _ = Real.exp (η * μ / z) := by
          congr 1; rw [hμ_eq, Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i _; ring
  calc (∑ ω : ι → Bool,
        if μ + lam < ∑ i : ι, (if ω i then w i else 0) then prodWeight μB ω else 0)
      ≤ Real.exp (-θ * (μ + lam)) *
          ∏ i : ι, ∑ b : Bool, μB i b * Real.exp (θ * (if b then w i else 0)) := hM
    _ ≤ Real.exp (-θ * (μ + lam)) * Real.exp (η * μ / z) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-((a * (μ + lam) - η * μ) / z)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [θ]; ring
    _ ≤ Real.exp (-(((1 + η) * Real.log (1 + η) - η) / η) * lam / z) := by
        apply Real.exp_le_exp.mpr
        have ha_le : a ≤ η := by
          dsimp only [a]
          linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + η)]
        have hdiff_nn : 0 ≤ η - a := by linarith
        have hmu_le : μ ≤ lam / η := (le_div_iff₀ hη).mpr (by linarith)
        have hstep : (η - a) * μ ≤ (η - a) * (lam / η) := mul_le_mul_of_nonneg_left hmu_le hdiff_nn
        have halg : (((1 + η) * a - η) / η) * lam ≤ a * (μ + lam) - η * μ := by
          have : (((1 + η) * a - η) / η) * lam = a * lam - (η - a) * (lam / η) := by
            field_simp [ne_of_gt hη]; ring
          linarith
        have hdiv := div_le_div_of_nonneg_right halg hz.le
        have : -(((1 + η) * Real.log (1 + η) - η) / η) * lam / z =
            -((((1 + η) * a - η) / η) * lam / z) := by dsimp only [a]; ring
        linarith

lemma log_rpow_bound {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    Real.log x ≤ x ^ β / β := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx β)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hβ]
  linarith

lemma exists_N0_poly_log (A : ℝ) :
    ∃ N0 : ℕ, 100 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → A * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
  let B : ℝ := max A 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right A 1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B * 6 ^ 3) ^ 2)
  refine ⟨max N 100, le_max_right N 100, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 100 ≤ n := le_trans (le_max_right N 100) hn
    positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 100 ≤ n := le_trans (le_max_right N 100) hn
    exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h := log_rpow_bound hn_pos (by norm_num : (0 : ℝ) < 1 / 6)
    linarith
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ 6 ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog 3
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) 3,
      ← Real.rpow_mul hn_pos.le] at h1
    have h16 : ((1 : ℝ) / 6) * (3 : ℕ) = 1 / 2 := by norm_num
    rw [h16] at h1
    exact h1
  have hsqrt : B * 6 ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hn_gt : (B * 6 ^ 3) ^ 2 ≤ (n : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 100) hn
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hn_gt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (B * 6 ^ 3) 2, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  calc A * (Real.log (n : ℝ)) ^ 3
      ≤ B * (Real.log (n : ℝ)) ^ 3 := mul_le_mul_of_nonneg_right (le_max_left A 1) (pow_nonneg hlog_nn 3)
    _ ≤ B * (6 ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hcube hB.le
    _ = (B * 6 ^ 3) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num

/- Part 2: Tripartite weight factorization and symmetry helpers -/

noncomputable def matWeight {n : ℕ} (p : ℝ) (ω : Fin n × Fin n → Bool) : ℝ :=
  ∏ a : Fin n, ∏ b : Fin n, if ω (a, b) then p else 1 - p

lemma matWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin n × Fin n → Bool) :
    0 ≤ matWeight p ω := by
  unfold matWeight
  apply Finset.prod_nonneg; intro a _
  apply Finset.prod_nonneg; intro b _
  split_ifs <;> linarith

lemma matWeight_eq_prodWeight {n : ℕ} (p : ℝ) (ω : Fin n × Fin n → Bool) :
    matWeight p ω = prodWeight (fun _ : Fin n × Fin n => fun b : Bool => if b then p else 1 - p) ω := by
  unfold matWeight prodWeight
  rw [Fintype.prod_prod_type]

lemma sum_matWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ω : Fin n × Fin n → Bool, matWeight p ω = 1 := by
  simp_rw [matWeight_eq_prodWeight]
  apply sum_prodWeight_eq_one
  intro _; simp

lemma triWeight_eq_mul {n : ℕ} (p : ℝ)
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :
    Audit.A3378.triWeight p ω = matWeight p ω.1 * matWeight p ω.2.1 * matWeight p ω.2.2 := rfl

lemma triWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :
    0 ≤ Audit.A3378.triWeight p ω :=
  mul_nonneg (mul_nonneg (matWeight_nonneg hp0 hp1 ω.1) (matWeight_nonneg hp0 hp1 ω.2.1))
    (matWeight_nonneg hp0 hp1 ω.2.2)

lemma sum_triWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      Audit.A3378.triWeight p ω = 1 := by
  simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_matWeight_eq_one, mul_one]
  simp_rw [← Finset.mul_sum, sum_matWeight_eq_one, mul_one]
  exact sum_matWeight_eq_one p

lemma triProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ ω, P ω → Q ω) :
    (∑ ω, if P ω then Audit.A3378.triWeight p ω else 0) ≤
      (∑ ω, if Q ω then Audit.A3378.triWeight p ω else 0) := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · simp [hP, hPQ ω hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact triWeight_nonneg hp0 hp1 ω
    · exact le_rfl

lemma triProb_union {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (∑ ω, if P ω ∨ Q ω then Audit.A3378.triWeight p ω else 0) ≤
      (∑ ω, if P ω then Audit.A3378.triWeight p ω else 0) +
      (∑ ω, if Q ω then Audit.A3378.triWeight p ω else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hw := triWeight_nonneg hp0 hp1 ω
  by_cases hP : P ω <;> by_cases hQ : Q ω
  · simp [hP, hQ]; linarith
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

lemma triProb_finset_union {n : ℕ} {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset α)
    (P : α → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop)
    [∀ a, DecidablePred (P a)] :
    (∑ ω, if ∃ a ∈ s, P a ω then Audit.A3378.triWeight p ω else 0) ≤
      ∑ a ∈ s, ∑ ω, if P a ω then Audit.A3378.triWeight p ω else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  have hw := triWeight_nonneg hp0 hp1 ω
  by_cases hex : ∃ a ∈ s, P a ω
  · simp only [hex, ↓reduceIte]
    obtain ⟨a0, ha0, hPa0⟩ := hex
    calc Audit.A3378.triWeight p ω
        = if P a0 ω then Audit.A3378.triWeight p ω else 0 := by simp [hPa0]
      _ ≤ ∑ a ∈ s, if P a ω then Audit.A3378.triWeight p ω else 0 :=
          Finset.single_le_sum (f := fun a => if P a ω then Audit.A3378.triWeight p ω else 0)
            (fun a _ => by split_ifs; exact hw; exact le_rfl) ha0
  · simp only [hex, ↓reduceIte]
    apply Finset.sum_nonneg
    intro a _; split_ifs; exact hw; exact le_rfl

lemma matWeight_transpose {n : ℕ} (p : ℝ) (ω : Fin n × Fin n → Bool) :
    matWeight p (fun x => ω (x.2, x.1)) = matWeight p ω := by
  unfold matWeight
  exact Finset.prod_comm

lemma sum_triWeight_swapAB {n : ℕ} (p : ℝ)
    (f : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → ℝ) :
    ∑ ω, f ((fun x => ω.1 (x.2, x.1)), ω.2.2, ω.2.1) * Audit.A3378.triWeight p ω =
      ∑ ω, f ω * Audit.A3378.triWeight p ω := by
  let e : ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) ≃
      ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :=
    { toFun := fun ω => ((fun x => ω.1 (x.2, x.1)), ω.2.2, ω.2.1)
      invFun := fun ω => ((fun x => ω.1 (x.2, x.1)), ω.2.2, ω.2.1)
      left_inv := fun ⟨a, b, c⟩ => by rfl
      right_inv := fun ⟨a, b, c⟩ => by rfl }
  have hw : ∀ ω, Audit.A3378.triWeight p (e ω) = Audit.A3378.triWeight p ω := by
    intro ω
    simp only [triWeight_eq_mul, e, Equiv.coe_fn_mk, matWeight_transpose]
    ring
  calc ∑ ω, f (e ω) * Audit.A3378.triWeight p ω
      = ∑ ω, f (e ω) * Audit.A3378.triWeight p (e ω) := by simp_rw [hw]
    _ = ∑ ω, f ω * Audit.A3378.triWeight p ω := Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma sum_triWeight_swapAC {n : ℕ} (p : ℝ)
    (f : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → ℝ) :
    ∑ ω, f ((fun x => ω.2.2 (x.2, x.1)), (fun x => ω.2.1 (x.2, x.1)), (fun x => ω.1 (x.2, x.1))) *
        Audit.A3378.triWeight p ω =
      ∑ ω, f ω * Audit.A3378.triWeight p ω := by
  let e : ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) ≃
      ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :=
    { toFun := fun ω => ((fun x => ω.2.2 (x.2, x.1)), (fun x => ω.2.1 (x.2, x.1)), (fun x => ω.1 (x.2, x.1)))
      invFun := fun ω => ((fun x => ω.2.2 (x.2, x.1)), (fun x => ω.2.1 (x.2, x.1)), (fun x => ω.1 (x.2, x.1)))
      left_inv := fun ⟨a, b, c⟩ => by rfl
      right_inv := fun ⟨a, b, c⟩ => by rfl }
  have hw : ∀ ω, Audit.A3378.triWeight p (e ω) = Audit.A3378.triWeight p ω := by
    intro ω
    simp only [triWeight_eq_mul, e, Equiv.coe_fn_mk, matWeight_transpose]
    ring
  calc ∑ ω, f (e ω) * Audit.A3378.triWeight p ω
      = ∑ ω, f (e ω) * Audit.A3378.triWeight p (e ω) := by simp_rw [hw]
    _ = ∑ ω, f ω * Audit.A3378.triWeight p ω := Fintype.sum_equiv e _ _ (fun _ => rfl)

noncomputable def rowWeight {n : ℕ} (p : ℝ) (v : Fin n → Bool) : ℝ :=
  ∏ b : Fin n, if v b then p else 1 - p

lemma rowWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin n → Bool) :
    0 ≤ rowWeight p v := by
  unfold rowWeight; apply Finset.prod_nonneg; intro b _; split_ifs <;> linarith

lemma sum_rowWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ v : Fin n → Bool, rowWeight p v = 1 := by
  change ∑ v : Fin n → Bool, prodWeight (fun _ : Fin n => fun b : Bool => if b then p else 1 - p) v = 1
  apply sum_prodWeight_eq_one
  intro _; simp

lemma row_deg_prob_bound {n : ℕ} {p ε K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 + ε ≤ K) :
    (∑ v : Fin n → Bool,
      if K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun b : Fin n => v b = true)).card : ℝ)
      then rowWeight p v else 0) ≤
      Audit.A3378.qKfun (1 / 8) ε K n p := by
  let μB : ∀ _b : Fin n, Bool → ℝ := fun _ b => if b then p else 1 - p
  have hμB_nn : ∀ b x, 0 ≤ μB b x := fun _ x => by cases x <;> simp [μB, hp0, hp1]
  have hμB_sum : ∀ b, ∑ x : Bool, μB b x = 1 := fun _ => by simp [μB]
  have hq : ∀ b : Fin n, (∑ x : Bool, if x = true then μB b x else 0) ≤ p := by
    intro _; simp [μB]
  have hcnt : ∀ v : Fin n → Bool,
      ((Finset.univ.filter (fun b : Fin n => v b = true)).card : ℝ) =
        ∑ b : Fin n, (if v b = true then (1 : ℝ) else 0) := by
    intro v; simp [Finset.sum_boole]
  simp_rw [hcnt]
  change (∑ v : Fin n → Bool,
      if K * (n : ℝ) * p ≤ ∑ b : Fin n, (if v b = true then (1 : ℝ) else 0)
      then prodWeight μB v else 0) ≤ Audit.A3378.qKfun (1 / 8) ε K n p
  have h1 := prodWeight_ind_chernoff_pow μB hμB_nn hμB_sum (fun _ x => x = true) p K hp0 (by linarith) hq
  have h2 := prodWeight_ind_chernoff_exp μB hμB_nn hμB_sum (fun _ x => x = true) ε p K hε0 hε1 hp0 hK hq
  simp only [Fintype.card_fin] at h1 h2
  unfold Audit.A3378.qKfun
  refine le_min h1 ?_
  have heq : -(1 / 8 : ℝ) * ε ^ 2 * K * (n : ℝ) * p = -((1 / 8 : ℝ) * ε ^ 2 * K * (n : ℝ) * p) := by ring
  simpa [heq] using h2

/- Part 3: Lemma 2.3 (Cor) — High-degree vertex counts in the tripartite random graph -/

lemma degFailProb_A_eq {n : ℕ} (p ε K : ℝ) :
    Audit.A3378.degFailProb n p ε (1 / 8) K 0 =
      ∑ f : Fin n → (Fin n → Bool) × (Fin n → Bool),
        if Audit.A3378.rKfun (1 / 8) ε K n p ≤
          ∑ a : Fin n,
            (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
              (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
            then (1 : ℝ) else 0)
        then prodWeight (fun _ : Fin n => fun x : (Fin n → Bool) × (Fin n → Bool) =>
          rowWeight p x.1 * rowWeight p x.2) f else 0 := by
  classical
  unfold Audit.A3378.degFailProb
  let rK := Audit.A3378.rKfun (1 / 8) ε K n p
  change (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
    if rK ≤ (Audit.A3378.badCount ω 0 K p : ℝ) then Audit.A3378.triWeight p ω else 0) = _
  simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
  have hm3 : ∀ (ω1 ω2 : Fin n × Fin n → Bool),
      (∑ ω3 : Fin n × Fin n → Bool,
        if rK ≤ (Audit.A3378.badCount (ω1, ω2, ω3) 0 K p : ℝ)
        then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
      if rK ≤ ((Finset.univ.filter (fun a : Fin n =>
          K * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ))).card : ℝ)
      then matWeight p ω1 * matWeight p ω2 else 0 := by
    intro ω1 ω2
    have hb : ∀ ω3, Audit.A3378.badCount (ω1, ω2, ω3) 0 K p =
        (Finset.univ.filter (fun a : Fin n =>
          K * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ))).card := by
      intro ω3; simp [Audit.A3378.badCount]
    simp_rw [hb]
    split_ifs
    · rw [← Finset.mul_sum, sum_matWeight_eq_one, mul_one]
    · simp
  simp_rw [hm3]
  let e : ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) ≃ (Fin n → (Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun ⟨ω1, ω2⟩ a => (fun b => ω1 (a, b), fun c => ω2 (a, c))
      invFun := fun f => (fun ab => (f ab.1).1 ab.2, fun ac => (f ac.1).2 ac.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type (f := fun xy : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) =>
    if rK ≤ ((Finset.univ.filter (fun a : Fin n =>
      K * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo xy.1 a) (Audit.A3378.degTo xy.2 a) : ℕ) : ℝ))).card : ℝ)
    then matWeight p xy.1 * matWeight p xy.2 else 0)]
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨ω1, ω2⟩
  have hcard : ((Finset.univ.filter (fun a : Fin n =>
      K * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ))).card : ℝ) =
      ∑ a : Fin n,
        (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (e (ω1, ω2) a).1 b = true)).card
          (Finset.univ.filter (fun c => (e (ω1, ω2) a).2 c = true)).card : ℕ) : ℝ)
        then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 1
  have hwt : matWeight p ω1 * matWeight p ω2 =
      prodWeight (fun _ : Fin n => fun x : (Fin n → Bool) × (Fin n → Bool) =>
        rowWeight p x.1 * rowWeight p x.2) (e (ω1, ω2)) := by
    unfold matWeight prodWeight rowWeight
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hcard, hwt]

lemma degFailProb_A_row_prob {n : ℕ} {p ε K : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 + ε ≤ K) :
    (∑ x : (Fin n → Bool) × (Fin n → Bool),
      if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
        (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ)
      then rowWeight p x.1 * rowWeight p x.2 else 0) ≤
      2 * Audit.A3378.qKfun (1 / 8) ε K n p := by
  classical
  let P1 : (Fin n → Bool) × (Fin n → Bool) → Prop :=
    fun x => K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun b => x.1 b = true)).card : ℝ)
  let P2 : (Fin n → Bool) × (Fin n → Bool) → Prop :=
    fun x => K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun c => x.2 c = true)).card : ℝ)
  have hsum_le :
      (∑ x : (Fin n → Bool) × (Fin n → Bool),
        if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
          (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ)
        then rowWeight p x.1 * rowWeight p x.2 else 0) ≤
      (∑ x : (Fin n → Bool) × (Fin n → Bool), if P1 x then rowWeight p x.1 * rowWeight p x.2 else 0) +
      (∑ x : (Fin n → Bool) × (Fin n → Bool), if P2 x then rowWeight p x.1 * rowWeight p x.2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hw : 0 ≤ rowWeight p x.1 * rowWeight p x.2 :=
      mul_nonneg (rowWeight_nonneg hp0 hp1 x.1) (rowWeight_nonneg hp0 hp1 x.2)
    by_cases h : K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
        (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ)
    · have h' : P1 x ∨ P2 x := by
        dsimp only [P1, P2]; rw [Nat.cast_max] at h; exact le_max_iff.mp h
      rcases h' with h1 | h2
      · simp only [h, h1, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h, h2, ↓reduceIte]; split_ifs <;> linarith
    · simp only [h, ↓reduceIte]; split_ifs <;> linarith
  have h1 : (∑ x : (Fin n → Bool) × (Fin n → Bool), if P1 x then rowWeight p x.1 * rowWeight p x.2 else 0) ≤
      Audit.A3378.qKfun (1 / 8) ε K n p := by
    dsimp only [P1]
    rw [Fintype.sum_prod_type]
    have hm : ∀ v1 : Fin n → Bool,
        (∑ v2 : Fin n → Bool,
          if K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun b => v1 b = true)).card : ℝ)
          then rowWeight p v1 * rowWeight p v2 else 0) =
        if K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun b => v1 b = true)).card : ℝ)
        then rowWeight p v1 else 0 := by
      intro v1; split_ifs
      · rw [← Finset.mul_sum, sum_rowWeight_eq_one, mul_one]
      · simp
    simp_rw [hm]
    exact row_deg_prob_bound hp0 hp1 hε0 hε1 hK
  have h2 : (∑ x : (Fin n → Bool) × (Fin n → Bool), if P2 x then rowWeight p x.1 * rowWeight p x.2 else 0) ≤
      Audit.A3378.qKfun (1 / 8) ε K n p := by
    dsimp only [P2]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hm : ∀ v2 : Fin n → Bool,
        (∑ v1 : Fin n → Bool,
          if K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun c => v2 c = true)).card : ℝ)
          then rowWeight p v1 * rowWeight p v2 else 0) =
        if K * (n : ℝ) * p ≤ ((Finset.univ.filter (fun c => v2 c = true)).card : ℝ)
        then rowWeight p v2 else 0 := by
      intro v2; split_ifs
      · rw [← Finset.sum_mul, sum_rowWeight_eq_one, one_mul]
      · simp
    simp_rw [hm]
    exact row_deg_prob_bound hp0 hp1 hε0 hε1 hK
  linarith

lemma degFailProb_A_regime1 {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hK : 1 + ε ≤ K)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4)
    (hcase : ((n : ℝ) ^ 2)⁻¹ < Audit.A3378.qKfun (1 / 8) ε K n p) :
    Audit.A3378.degFailProb n p ε (1 / 8) K 0 ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let qK : ℝ := Audit.A3378.qKfun (1 / 8) ε K n p
  have hKpos : 0 < K := by linarith
  have hqK_pos : 0 < qK := lt_min (Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) hKpos) _) (Real.exp_pos _)
  have hrK_eq : Audit.A3378.rKfun (1 / 8) ε K n p = 3 * (n : ℝ) * ε / K ^ 4 := by
    unfold Audit.A3378.rKfun
    simp only [hcase, ↓reduceIte]
  rw [degFailProb_A_eq, hrK_eq]
  have hq_exp : qK ≤ Real.exp (-(1 / 8) * ε ^ 2 * K * (n : ℝ) * p) := min_le_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_bd : (1 / 8) * ε ^ 2 * K * (n : ℝ) * p < 2 * Real.log (n : ℝ) := by
    have heq : ((n : ℝ) ^ 2)⁻¹ = Real.exp (-2 * Real.log (n : ℝ)) := by
      rw [neg_mul, Real.exp_neg, mul_comm 2, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
    have hlt : Real.exp (-2 * Real.log (n : ℝ)) < Real.exp (-(1 / 8) * ε ^ 2 * K * (n : ℝ) * p) := by
      linarith [hcase, hq_exp, heq]
    linarith [Real.exp_lt_exp.mp hlt]
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hK_ub : K ≤ 64 / ε ^ 2 := by
    have h1 : (1 / 32) * ε ^ 2 * K * Real.log (n : ℝ) ≤ (1 / 8) * ε ^ 2 * K * (n : ℝ) * p := by
      have hmul := mul_le_mul_of_nonneg_left hnp_log (show (0 : ℝ) ≤ (1 / 8) * ε ^ 2 * K by positivity)
      linarith
    have h2 : (1 / 32) * ε ^ 2 * K * Real.log (n : ℝ) < 2 * Real.log (n : ℝ) := lt_of_le_of_lt h1 hlog_bd
    have h3 : (1 / 32) * ε ^ 2 * K < 2 := by nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
    linarith
  have hnp_ub : (n : ℝ) * p ≤ 16 / ε ^ 2 * Real.log (n : ℝ) := by
    have h1 : (1 / 8) * ε ^ 2 * (n : ℝ) * p ≤ (1 / 8) * ε ^ 2 * K * (n : ℝ) * p := by
      nlinarith [show (0 : ℝ) ≤ (1 / 8) * ε ^ 2 * (n : ℝ) * p by positivity]
    have h2 : (1 / 8) * ε ^ 2 * (n : ℝ) * p < 2 * Real.log (n : ℝ) := lt_of_le_of_lt h1 hlog_bd
    have h3 : (n : ℝ) * p * ε ^ 2 ≤ 16 * Real.log (n : ℝ) := by linarith
    have h4 : (n : ℝ) * p ≤ 16 * Real.log (n : ℝ) / ε ^ 2 := (le_div_iff₀ (by positivity)).mpr h3
    rwa [mul_div_right_comm] at h4
  have ht_ub : t ≤ Real.log (n : ℝ) := by
    dsimp only [t]
    have hlog4 : 4 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he4 : Real.exp 4 ≤ 100 := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        norm_num at this; linarith
      have := Real.log_le_log (Real.exp_pos 4) (le_trans he4 h100)
      rwa [Real.log_exp] at this
    have hp_ge : (n : ℝ)⁻¹ ≤ p := by
      rw [inv_le_iff_one_le_mul₀ hn_pos]; linarith
    have h1 : 1 / p ≤ (n : ℝ) := by
      rw [one_div]; exact (inv_le_comm₀ hn_pos hp0).mp hp_ge
    exact Real.log_le_log (div_pos one_pos hp0) h1
  have hqK_small : qK ≤ (1 / 4) * ε / K ^ 4 := by
    have h1 : -(1 / 8) * ε ^ 2 * K * (n : ℝ) * p ≤ -(1 / 32) * ε ^ 2 * Real.log (n : ℝ) := by
      have hnp1 : (1 / 4) * Real.log (n : ℝ) ≤ K * ((n : ℝ) * p) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) * p by positivity]
      have hmul := mul_le_mul_of_nonneg_left hnp1 (show (0 : ℝ) ≤ (1 / 8) * ε ^ 2 by positivity)
      linarith
    have h2 : qK ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4 :=
      le_trans hq_exp (le_trans (Real.exp_le_exp.mpr h1) hSmallQ)
    have hdiv : (1 / 4) * ε / (64 / ε ^ 2) ^ 4 ≤ (1 / 4) * ε / K ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hKpos.le hK_ub 4)
    exact le_trans h2 hdiv
  let r1 : ℝ := 3 * (n : ℝ) * ε / K ^ 4
  have hr1_pos : 0 < r1 := by dsimp only [r1]; positivity
  have hr1_gt : (Fintype.card (Fin n) : ℝ) * (2 * qK) < r1 := by
    simp only [Fintype.card_fin]
    have h1 : (n : ℝ) * (2 * qK) ≤ (1 / 2) * ((n : ℝ) * ε / K ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hqK_small (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
      have e1 : 2 * (n : ℝ) * ((1 / 4) * ε / K ^ 4) = (1 / 2) * ((n : ℝ) * ε / K ^ 4) := by ring
      linarith
    have hr1_e : r1 = 3 * ((n : ℝ) * ε / K ^ 4) := by dsimp only [r1]; ring
    have hpos : 0 < (n : ℝ) * ε / K ^ 4 := by positivity
    linarith
  let μa : Fin n → ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
    fun _ x => rowWeight p x.1 * rowWeight p x.2
  have hμa_nn : ∀ a x, 0 ≤ μa a x :=
    fun _ x => mul_nonneg (rowWeight_nonneg hp0.le hp1 x.1) (rowWeight_nonneg hp0.le hp1 x.2)
  have hμa_sum : ∀ a, ∑ x, μa a x = 1 := by
    intro _; dsimp only [μa]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_rowWeight_eq_one, mul_one, sum_rowWeight_eq_one]
  have hch := prodWeight_ind_chernoff_abs μa hμa_nn hμa_sum
    (fun _ x => K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
      (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ))
    (2 * qK) r1 (by linarith) hr1_gt (fun _ => degFailProb_A_row_prob hp0.le hp1 hε0 (by linarith) hK)
  simp only [Fintype.card_fin] at hch
  have hbase_le : Real.exp 1 * (n : ℝ) * (2 * qK) / r1 ≤ Real.exp 1 / 6 := by
    have hnum : Real.exp 1 * (n : ℝ) * (2 * qK) ≤ Real.exp 1 * ((1 / 2) * (n : ℝ) * ε / K ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hqK_small (show (0 : ℝ) ≤ 2 * Real.exp 1 * (n : ℝ) by positivity)
      have e1 : 2 * Real.exp 1 * (n : ℝ) * ((1 / 4) * ε / K ^ 4) =
          Real.exp 1 * ((1 / 2) * (n : ℝ) * ε / K ^ 4) := by ring
      linarith
    calc Real.exp 1 * (n : ℝ) * (2 * qK) / r1
        ≤ Real.exp 1 * ((1 / 2) * (n : ℝ) * ε / K ^ 4) / r1 := div_le_div_of_nonneg_right hnum hr1_pos.le
      _ = Real.exp 1 / 6 := by
          dsimp only [r1]; field_simp [ne_of_gt hn_pos, ne_of_gt hε0, ne_of_gt hKpos]; ring
  have he6 : Real.exp 1 / 6 ≤ Real.exp (-(1 / 2)) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [pow_two, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    have hinv : (1 : ℝ) / 2 ≤ (Real.exp (1 / 2))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos _) (by simpa [one_div] using he_half)
    linarith
  have hpow_le : (Real.exp 1 * (n : ℝ) * (2 * qK) / r1) ^ r1 ≤ Real.exp (-(1 / 2) * r1) := by
    have h1 := Real.rpow_le_rpow (by positivity) (le_trans hbase_le he6) hr1_pos.le
    rw [← Real.exp_mul] at h1
    simpa [mul_comm] using h1
  refine le_trans (le_trans hch hpow_le) (Real.exp_le_exp.mpr ?_)
  have hn2p2t : (n : ℝ) ^ 2 * p ^ 2 * t ≤ (16 / ε ^ 2) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
    have hsq : ((n : ℝ) * p) ^ 2 ≤ (16 / ε ^ 2 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnp_ub 2
    have hmul := mul_le_mul hsq ht_ub ht0 (by positivity)
    have e1 : ((n : ℝ) * p) ^ 2 * t = (n : ℝ) ^ 2 * p ^ 2 * t := by ring
    have e2 : (16 / ε ^ 2 * Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) =
        (16 / ε ^ 2) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
    linarith
  have hr1_ge : 3 * (n : ℝ) * ε / (64 / ε ^ 2) ^ 4 ≤ r1 := by
    dsimp only [r1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hKpos.le hK_ub 4)
  have hmain : (1 / 64) * ε ^ 4 * ((16 / ε ^ 2) ^ 2 * (Real.log (n : ℝ)) ^ 3) ≤
      (1 / 2) * (3 * (n : ℝ) * ε / (64 / ε ^ 2) ^ 4) := by
    have h1 : (1 / 64) * ε ^ 4 * ((16 / ε ^ 2) ^ 2 * (Real.log (n : ℝ)) ^ 3) =
        4 * (Real.log (n : ℝ)) ^ 3 := by
      field_simp [ne_of_gt hε0]; ring
    rw [h1, show (1 / 2) * (3 * (n : ℝ) * ε / (64 / ε ^ 2) ^ 4) =
        (3 / 2) * (n : ℝ) * (ε / (64 / ε ^ 2) ^ 4) by ring]
    have hmul := mul_le_mul_of_nonneg_right hBigN (show (0 : ℝ) ≤ ε / (64 / ε ^ 2) ^ 4 by positivity)
    have hsimp : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 * (ε / (64 / ε ^ 2) ^ 4) =
        256 * (Real.log (n : ℝ)) ^ 3 := by
      field_simp [ne_of_gt hε0]
    linarith [pow_nonneg hlog_n_pos.le 3]
  have hmul4 : (1 / 64) * ε ^ 4 * ((n : ℝ) ^ 2 * p ^ 2 * t) ≤
      (1 / 64) * ε ^ 4 * ((16 / ε ^ 2) ^ 2 * (Real.log (n : ℝ)) ^ 3) :=
    mul_le_mul_of_nonneg_left hn2p2t (by positivity)
  linarith

lemma degFailProb_A_regime2_tail {n : ℕ} {p ε K r2 : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hK : 1 + ε ≤ K)
    (hr2_pos : 0 < r2)
    (hqK_le : Audit.A3378.qKfun (1 / 8) ε K n p ≤ ((n : ℝ) ^ 2)⁻¹) :
    (∑ f : Fin n → (Fin n → Bool) × (Fin n → Bool),
      if r2 ≤ ∑ a : Fin n,
          (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
            (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
          then (1 : ℝ) else 0)
      then prodWeight (fun _ : Fin n => fun x : (Fin n → Bool) × (Fin n → Bool) =>
        rowWeight p x.1 * rowWeight p x.2) f else 0) ≤
      (Audit.A3378.qKfun (1 / 8) ε K n p) ^ ((max 1 r2) / 4) := by
  classical
  let qK : ℝ := Audit.A3378.qKfun (1 / 8) ε K n p
  have hKpos : 0 < K := by linarith
  have hqK_pos : 0 < qK := lt_min (Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) hKpos) _) (Real.exp_pos _)
  let μa : Fin n → ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
    fun _ x => rowWeight p x.1 * rowWeight p x.2
  have hμa_nn : ∀ a x, 0 ≤ μa a x :=
    fun _ x => mul_nonneg (rowWeight_nonneg hp0.le hp1 x.1) (rowWeight_nonneg hp0.le hp1 x.2)
  have hμa_sum : ∀ a, ∑ x, μa a x = 1 := by
    intro _; dsimp only [μa]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_rowWeight_eq_one, mul_one, sum_rowWeight_eq_one]
  have h2enq : 2 * Real.exp 1 * (n : ℝ) * qK ≤ qK ^ ((1 : ℝ) / 4) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hq_inv : (n : ℝ) ^ 2 ≤ qK⁻¹ :=
      (le_inv_comm₀ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity) hqK_pos).mpr hqK_le
    have h2e_le : 2 * Real.exp 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hr := Real.rpow_le_rpow (by norm_num) (show (6 : ℝ) ^ 2 ≤ (n : ℝ) by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; linarith
    have h2en : 2 * Real.exp 1 * (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc 2 * Real.exp 1 * (n : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right h2e_le hn_pos.le
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ qK ^ (-(3 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hq_inv (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
        Real.inv_rpow hqK_pos.le, ← Real.rpow_neg hqK_pos.le] at h1
      norm_num at h1; rw [← neg_div] at h1; exact h1
    calc 2 * Real.exp 1 * (n : ℝ) * qK
        ≤ qK ^ (-(3 : ℝ) / 4) * qK := mul_le_mul_of_nonneg_right (le_trans h2en hn32) hqK_pos.le
      _ = qK ^ (-(3 : ℝ) / 4) * qK ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = qK ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hqK_pos]; norm_num
  have hPbad_prob : ∀ _a : Fin n,
      (∑ x : (Fin n → Bool) × (Fin n → Bool),
        if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
          (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ)
        then μa _a x else 0) ≤ 2 * qK :=
    fun _ => degFailProb_A_row_prob hp0.le hp1 hε0 (by linarith) hK
  by_cases hr1 : r2 < 1
  · rw [max_eq_left hr1.le]
    have hle_u : (∑ f : Fin n → (Fin n → Bool) × (Fin n → Bool),
        if r2 ≤ ∑ a : Fin n,
            (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
              (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
            then (1 : ℝ) else 0)
        then prodWeight μa f else 0) ≤
        (∑ f : Fin n → (Fin n → Bool) × (Fin n → Bool),
        if 1 ≤ ∑ a : Fin n,
            (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
              (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
            then (1 : ℝ) else 0)
        then prodWeight μa f else 0) := by
      apply Finset.sum_le_sum; intro f _
      by_cases hf : r2 ≤ ∑ a : Fin n,
          (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
            (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
          then (1 : ℝ) else 0)
      · have hge1 : 1 ≤ ∑ a : Fin n,
            (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
              (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
            then (1 : ℝ) else 0) := by
          have hk : (∑ a : Fin n,
              (if K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
                (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ)
              then (1 : ℝ) else 0)) =
              ((Finset.univ.filter (fun a : Fin n =>
                K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
                  (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ))).card : ℝ) := by
            simp [Finset.sum_boole]
          rw [hk] at hf ⊢
          have hpos : 0 < (Finset.univ.filter (fun a : Fin n =>
              K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => (f a).1 b = true)).card
                (Finset.univ.filter (fun c => (f a).2 c = true)).card : ℕ) : ℝ))).card := by
            by_contra h0; have h0' : _ = 0 := Nat.eq_zero_of_not_pos h0
            rw [h0'] at hf; simp at hf; linarith
          exact_mod_cast hpos
        simp only [hf, hge1, ↓reduceIte, le_rfl]
      · simp only [hf, ↓reduceIte]; split_ifs
        · exact prodWeight_nonneg μa hμa_nn f
        · exact le_rfl
    have hu := prodWeight_union_one μa hμa_nn hμa_sum
      (fun _ x => K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
        (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ))
      (2 * qK) hPbad_prob
    simp only [Fintype.card_fin] at hu
    have h1 : (n : ℝ) * (2 * qK) ≤ 2 * Real.exp 1 * (n : ℝ) * qK := by
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) hqK_pos.le]
    exact le_trans (le_trans hle_u hu) (le_trans h1 h2enq)
  · have hr_ge1 : 1 ≤ r2 := not_lt.mp hr1
    rw [max_eq_right hr_ge1]
    have hnq_lt : (Fintype.card (Fin n) : ℝ) * (2 * qK) < r2 := by
      simp only [Fintype.card_fin]
      have h1 : (n : ℝ) * (2 * qK) ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
        linarith [mul_le_mul_of_nonneg_left hqK_le (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)]
      have h2 : 2 * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = 2 / (n : ℝ) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (n : ℝ))]
      have h3 : 2 / (n : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))]
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    have hch := prodWeight_ind_chernoff_abs μa hμa_nn hμa_sum
      (fun _ x => K * (n : ℝ) * p ≤ ((max (Finset.univ.filter (fun b => x.1 b = true)).card
        (Finset.univ.filter (fun c => x.2 c = true)).card : ℕ) : ℝ))
      (2 * qK) r2 (by linarith) hnq_lt hPbad_prob
    simp only [Fintype.card_fin] at hch
    have hbase : Real.exp 1 * (n : ℝ) * (2 * qK) / r2 ≤ qK ^ ((1 : ℝ) / 4) := by
      calc Real.exp 1 * (n : ℝ) * (2 * qK) / r2
          ≤ Real.exp 1 * (n : ℝ) * (2 * qK) / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hr_ge1
        _ = 2 * Real.exp 1 * (n : ℝ) * qK := by ring
        _ ≤ qK ^ ((1 : ℝ) / 4) := h2enq
    have hpow := Real.rpow_le_rpow (by positivity) hbase hr2_pos.le
    rw [← Real.rpow_mul hqK_pos.le] at hpow
    have heq : (1 : ℝ) / 4 * r2 = r2 / 4 := by ring
    rw [heq] at hpow
    exact le_trans hch hpow

lemma degFailProb_A_regime2 {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hK : 1 + ε ≤ K)
    (hcase : ¬ ((n : ℝ) ^ 2)⁻¹ < Audit.A3378.qKfun (1 / 8) ε K n p) :
    Audit.A3378.degFailProb n p ε (1 / 8) K 0 ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let qK : ℝ := Audit.A3378.qKfun (1 / 8) ε K n p
  have hKpos : 0 < K := by linarith
  have hqK_pos : 0 < qK := lt_min (Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) hKpos) _) (Real.exp_pos _)
  have hqK_le : qK ≤ ((n : ℝ) ^ 2)⁻¹ := not_lt.mp hcase
  have hrK_eq : Audit.A3378.rKfun (1 / 8) ε K n p = ε ^ 2 * (n : ℝ) * p * t / (K * Real.log K) := by
    unfold Audit.A3378.rKfun
    simp only [hcase, ↓reduceIte, t]
  rw [degFailProb_A_eq, hrK_eq]
  by_cases ht_zero : t = 0
  · rw [ht_zero, mul_zero, zero_div]
    have hexp0 : Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) = 1 := by
      rw [ht_zero, mul_zero, Real.exp_zero]
    rw [show Real.log (1 / p) = t from rfl, hexp0]
    let μa : Fin n → ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
      fun _ x => rowWeight p x.1 * rowWeight p x.2
    have hμa_nn : ∀ a x, 0 ≤ μa a x :=
      fun _ x => mul_nonneg (rowWeight_nonneg hp0.le hp1 x.1) (rowWeight_nonneg hp0.le hp1 x.2)
    have hμa_sum : ∀ a, ∑ x, μa a x = 1 := by
      intro _; dsimp only [μa]; rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_rowWeight_eq_one, mul_one, sum_rowWeight_eq_one]
    calc _ ≤ ∑ f : Fin n → (Fin n → Bool) × (Fin n → Bool), prodWeight μa f := by
          apply Finset.sum_le_sum; intro f _; split_ifs
          · exact le_rfl
          · exact prodWeight_nonneg μa hμa_nn f
      _ = 1 := sum_prodWeight_eq_one μa hμa_sum
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
  let r2 : ℝ := ε ^ 2 * (n : ℝ) * p * t / (K * Real.log K)
  have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
  have htail_qK := degFailProb_A_regime2_tail hn hp0 hp1 hε0 hε1 hK hr2_pos hqK_le
  have hlog_qK1 : (1 / 8) * ε ^ 2 * K * (n : ℝ) * p ≤ Real.log (1 / qK) := by
    have hq_exp : qK ≤ Real.exp (-(1 / 8) * ε ^ 2 * K * (n : ℝ) * p) := min_le_right _ _
    have h1 := Real.log_le_log hqK_pos hq_exp
    rw [Real.log_exp] at h1
    rw [show Real.log (1 / qK) = -Real.log qK by rw [one_div, Real.log_inv]]; linarith
  have hlog_qK2 : Real.exp 2 ≤ K → (1 / 2) * K * Real.log K * (n : ℝ) * p ≤ Real.log (1 / qK) := by
    intro hKe2
    have hq_pow : qK ≤ (Real.exp 1 / K) ^ (K * (n : ℝ) * p) := min_le_left _ _
    have hbase : 0 < Real.exp 1 / K := div_pos (Real.exp_pos 1) hKpos
    have h1 := Real.log_le_log hqK_pos hq_pow
    rw [Real.log_rpow hbase, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hKpos), Real.log_exp] at h1
    have hlog2 : 2 ≤ Real.log K := by
      have := Real.log_le_log (Real.exp_pos 2) hKe2; rwa [Real.log_exp] at this
    rw [show Real.log (1 / qK) = -Real.log qK by rw [one_div, Real.log_inv]]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 / 2) * Real.log K ≤ Real.log K - 1 by linarith)
      (show (0 : ℝ) ≤ K * (n : ℝ) * p by positivity)]
  have hqK_exp : qK ^ ((max 1 r2) / 4) = Real.exp (-((max 1 r2) / 4 * Real.log (1 / qK))) := by
    rw [Real.rpow_def_of_pos hqK_pos, show Real.log (1 / qK) = -Real.log qK by rw [one_div, Real.log_inv]]; congr 1; ring
  refine le_trans htail_qK ?_
  rw [hqK_exp]
  apply Real.exp_le_exp.mpr
  have hlogq_nn : 0 ≤ Real.log (1 / qK) := by
    have hqle1 : qK ≤ 1 := le_trans hqK_le (inv_le_one_of_one_le₀ (by
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith))
    exact Audit.A3378.prove_claim_26 qK hqK_pos hqle1
  have hr2_le : r2 ≤ max 1 r2 := le_max_right 1 r2
  have hprod_ge : (1 / 16) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t ≤ max 1 r2 * Real.log (1 / qK) := by
    by_cases hKe2 : Real.exp 2 ≤ K
    · have hmul := mul_le_mul_of_nonneg_left (hlog_qK2 hKe2) hr2_pos.le
      have hsimp : r2 * ((1 / 2) * K * Real.log K * (n : ℝ) * p) =
          (1 / 2) * ε ^ 2 * (n : ℝ) ^ 2 * p ^ 2 * t := by
        dsimp only [r2]; field_simp [ne_of_gt hKpos, ne_of_gt hlogK_pos]
      have hε_le : (1 / 16) * ε ^ 4 ≤ (1 / 2) * ε ^ 2 := by
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ε]
      have hle1 : (1 / 16) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t ≤ r2 * Real.log (1 / qK) := by
        linarith [mul_le_mul_of_nonneg_right hε_le (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * p ^ 2 * t by positivity)]
      exact le_trans hle1 (mul_le_mul_of_nonneg_right hr2_le hlogq_nn)
    · have hlogK_le2 : Real.log K ≤ 2 := by
        have := Real.log_le_log hKpos (not_le.mp hKe2).le; rwa [Real.log_exp] at this
      have hmul := mul_le_mul_of_nonneg_left hlog_qK1 hr2_pos.le
      have hsimp : r2 * ((1 / 8) * ε ^ 2 * K * (n : ℝ) * p) =
          (1 / 8) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t / Real.log K := by
        dsimp only [r2]; field_simp [ne_of_gt hKpos, ne_of_gt hlogK_pos]
      have hdiv2 : (1 / 16) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t ≤
          (1 / 8) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t / Real.log K := by
        rw [le_div_iff₀ hlogK_pos]
        nlinarith [show (0 : ℝ) ≤ ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t by positivity]
      exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hr2_le hlogq_nn)
  linarith

lemma degFailProb_A_bound {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hK : 1 + ε ≤ K)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4) :
    Audit.A3378.degFailProb n p ε (1 / 8) K 0 ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  by_cases hcase : ((n : ℝ) ^ 2)⁻¹ < Audit.A3378.qKfun (1 / 8) ε K n p
  · exact degFailProb_A_regime1 hn hp0 hp1 hε0 hε1 hK hnp_log hBigN hSmallQ hcase
  · exact degFailProb_A_regime2 hn hp0 hp1 hε0 hε1 hK hcase

lemma degFailProb_eq_zero {n : ℕ} (p ε C K : ℝ) (X : Fin 3) :
    Audit.A3378.degFailProb n p ε C K X = Audit.A3378.degFailProb n p ε C K 0 := by
  fin_cases X
  · rfl
  · unfold Audit.A3378.degFailProb
    have h1 := sum_triWeight_swapAB (n := n) p (fun ω =>
      if Audit.A3378.rKfun C ε K n p ≤ (Audit.A3378.badCount ω 0 K p : ℝ) then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro ω _
    have hbc : Audit.A3378.badCount ((fun x => ω.1 (x.2, x.1)), ω.2.2, ω.2.1) 0 K p =
        Audit.A3378.badCount ω 1 K p := by
      unfold Audit.A3378.badCount Audit.A3378.degTo Audit.A3378.degFrom
      rfl
    rw [hbc]; rfl
  · unfold Audit.A3378.degFailProb
    have h1 := sum_triWeight_swapAC (n := n) p (fun ω =>
      if Audit.A3378.rKfun C ε K n p ≤ (Audit.A3378.badCount ω 0 K p : ℝ) then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro ω _
    have hbc : Audit.A3378.badCount ((fun x => ω.2.2 (x.2, x.1)), (fun x => ω.2.1 (x.2, x.1)),
        (fun x => ω.1 (x.2, x.1))) 0 K p =
        Audit.A3378.badCount ω 2 K p := by
      unfold Audit.A3378.badCount Audit.A3378.degTo Audit.A3378.degFrom
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [max_comm]
    rw [hbc]; rfl

lemma degFailProb_all_bound {n : ℕ} {p ε K : ℝ} (X : Fin 3)
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hK : 1 + ε ≤ K)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4) :
    Audit.A3378.degFailProb n p ε (1 / 8) K X ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  rw [degFailProb_eq_zero]
  exact degFailProb_A_bound hn hp0 hp1 hε0 hε1 hK hnp_log hBigN hSmallQ


/- Part 4: Tripartite upper tail (Cl1, Cl2, Cl3) -/

lemma geom_sum_half_le (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    ∑ i ∈ Finset.range m, a / (2 : ℝ) ^ i ≤ 2 * a := by
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have heq : ∑ i ∈ Finset.range m, a / (2 : ℝ) ^ i = a * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow, div_eq_mul_inv, one_div]
  rw [heq, h1 m]
  have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  nlinarith

lemma geom_sum_quarter_le (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    ∑ i ∈ Finset.range m, a / (4 : ℝ) ^ i ≤ (4 / 3) * a := by
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i = (4 / 3) * (1 - (1 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have heq : ∑ i ∈ Finset.range m, a / (4 : ℝ) ^ i = a * ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow, div_eq_mul_inv, one_div]
  rw [heq, h1 m]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
  nlinarith

lemma geom_sum_up_le (a B : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (m : ℕ) :
    ∑ i ∈ (Finset.range m).filter (fun i => a * (2 : ℝ) ^ i ≤ B), a * (2 : ℝ) ^ i ≤ 2 * B := by
  classical
  let s := (Finset.range m).filter (fun i => a * (2 : ℝ) ^ i ≤ B)
  change ∑ i ∈ s, a * (2 : ℝ) ^ i ≤ 2 * B
  by_cases hne : s.Nonempty
  · let k := s.max' hne
    have hk_mem : k ∈ s := Finset.max'_mem s hne
    have hk_le : a * (2 : ℝ) ^ k ≤ B := (Finset.mem_filter.mp hk_mem).2
    have hsub : s ⊆ Finset.range (k + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
    have hsum_range : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), a * (2 : ℝ) ^ i = a * ((2 : ℝ) ^ (r + 1) - 1) := by
      intro r
      induction r with
      | zero => simp; ring
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    calc ∑ i ∈ s, a * (2 : ℝ) ^ i
        ≤ ∑ i ∈ Finset.range (k + 1), a * (2 : ℝ) ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ = a * ((2 : ℝ) ^ (k + 1) - 1) := hsum_range k
      _ ≤ 2 * (a * (2 : ℝ) ^ k) := by rw [pow_succ]; linarith
      _ ≤ 2 * B := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp; linarith

lemma dyadic_cover {x a : ℝ} {n : ℕ} (_ha : 0 < a) (hx_lo : a ≤ x) (hx_hi : x < a * (2 : ℝ) ^ n) :
    ∃ i ∈ Finset.range n, a * (2 : ℝ) ^ i ≤ x ∧ x < 2 * (a * (2 : ℝ) ^ i) := by
  induction n with
  | zero => simp at hx_hi; linarith
  | succ k ih =>
    by_cases hlt : x < a * (2 : ℝ) ^ k
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), h1, h2⟩
    · refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), not_lt.mp hlt, ?_⟩
      rw [pow_succ] at hx_hi
      linarith

lemma two_pow_gt_sq {n : ℕ} (hn : 10 ≤ n) : (n : ℝ) ^ 2 < (2 : ℝ) ^ n := by
  have hnat : n ^ 2 < 2 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : 10 ≤ k
      · have h1 := ih hk
        have h2 : 2 * k + 1 < k ^ 2 := by nlinarith
        have h3 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        have h4 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      · have : k = 9 := by omega
        subst this
        norm_num
  exact_mod_cast hnat

lemma bernoulli_subset_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (S : Finset ι) (P : ({i : ι // i ∈ S} → Bool) → Prop) [DecidablePred P] :
    (∑ f : ι → Bool,
      if P (fun x : {i : ι // i ∈ S} => f x.1)
      then prodWeight (fun _ : ι => fun b : Bool => if b then p else 1 - p) f else 0) =
    (∑ g : {i : ι // i ∈ S} → Bool,
      if P g
      then prodWeight (fun _ : {i : ι // i ∈ S} => fun b : Bool => if b then p else 1 - p) g else 0) := by
  classical
  let e : (ι → Bool) ≃ (({i : ι // i ∈ S} → Bool) × ({i : ι // i ∉ S} → Bool)) :=
    { toFun := fun f => (fun x => f x.1, fun x => f x.1)
      invFun := fun gh i => if h : i ∈ S then gh.1 ⟨i, h⟩ else gh.2 ⟨i, h⟩
      left_inv := fun f => by ext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨g, h⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hw : ∀ f : ι → Bool,
      prodWeight (fun _ : ι => fun b : Bool => if b then p else 1 - p) f =
        prodWeight (fun _ : {i : ι // i ∈ S} => fun b : Bool => if b then p else 1 - p) (e f).1 *
        prodWeight (fun _ : {i : ι // i ∉ S} => fun b : Bool => if b then p else 1 - p) (e f).2 := by
    intro f
    unfold prodWeight
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset ι)) (p := fun i => i ∈ S)]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      · intro i _; rfl
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      · intro i _; rfl
  have heq : (∑ f : ι → Bool,
      if P (fun x : {i : ι // i ∈ S} => f x.1)
      then prodWeight (fun _ : ι => fun b : Bool => if b then p else 1 - p) f else 0) =
    ∑ gh : ({i : ι // i ∈ S} → Bool) × ({i : ι // i ∉ S} → Bool),
      if P gh.1
      then prodWeight (fun _ : {i : ι // i ∈ S} => fun b : Bool => if b then p else 1 - p) gh.1 *
           prodWeight (fun _ : {i : ι // i ∉ S} => fun b : Bool => if b then p else 1 - p) gh.2
      else 0 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro f
    simp only [e, Equiv.coe_fn_mk]
    rw [hw f]
    rfl
  rw [heq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs
  · dsimp only; rw [← Finset.mul_sum, sum_prodWeight_eq_one _ (fun _ => by simp), mul_one]
  · simp

lemma bernoulli_subset_chernoff_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ε K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 + ε ≤ K)
    (S : Finset ι) :
    (∑ f : ι → Bool,
      if K * (S.card : ℝ) * p ≤ ((S.filter (fun i => f i = true)).card : ℝ)
      then prodWeight (fun _ : ι => fun b : Bool => if b then p else 1 - p) f else 0) ≤
      Real.exp (-(1 / 8) * ε ^ 2 * K * (S.card : ℝ) * p) := by
  classical
  have hcnt : ∀ f : ι → Bool,
      ((S.filter (fun i => f i = true)).card : ℝ) =
        ∑ x : {i : ι // i ∈ S}, (if f x.1 = true then (1 : ℝ) else 0) := by
    intro f
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i1 _ i2 _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  simp_rw [hcnt]
  rw [bernoulli_subset_marginal p S (fun g => K * (S.card : ℝ) * p ≤ ∑ x : {i : ι // i ∈ S}, (if g x = true then (1 : ℝ) else 0))]
  have hcard : (Fintype.card {i : ι // i ∈ S} : ℝ) = (S.card : ℝ) := by
    rw [Fintype.card_coe]
  rw [← hcard]
  exact prodWeight_ind_chernoff_exp
    (fun _ : {i : ι // i ∈ S} => fun b : Bool => if b then p else 1 - p)
    (fun _ b => by cases b <;> simp [hp0, hp1])
    (fun _ => by simp)
    (fun _ b => b = true)
    ε p K hε0 hε1 hp0 hK
    (fun _ => by simp)

lemma bernoulli_subset_chernoff_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset ι)
    (hr : (S.card : ℝ) * p < r) :
    (∑ f : ι → Bool,
      if r ≤ ((S.filter (fun i => f i = true)).card : ℝ)
      then prodWeight (fun _ : ι => fun b : Bool => if b then p else 1 - p) f else 0) ≤
      (Real.exp 1 * (S.card : ℝ) * p / r) ^ r := by
  classical
  have hcnt : ∀ f : ι → Bool,
      ((S.filter (fun i => f i = true)).card : ℝ) =
        ∑ x : {i : ι // i ∈ S}, (if f x.1 = true then (1 : ℝ) else 0) := by
    intro f
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i1 _ i2 _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  simp_rw [hcnt]
  rw [bernoulli_subset_marginal p S (fun g => r ≤ ∑ x : {i : ι // i ∈ S}, (if g x = true then (1 : ℝ) else 0))]
  have hcard : (Fintype.card {i : ι // i ∈ S} : ℝ) = (S.card : ℝ) := by
    rw [Fintype.card_coe]
  rw [← hcard] at hr ⊢
  exact prodWeight_ind_chernoff_abs
    (fun _ : {i : ι // i ∈ S} => fun b : Bool => if b then p else 1 - p)
    (fun _ b => by cases b <;> simp [hp0.le, hp1])
    (fun _ => by simp)
    (fun _ b => b = true)
    p r hp0 hr
    (fun _ => by simp)

noncomputable def commonDeg {n : ℕ} (ω2 ω3 : Fin n × Fin n → Bool) (a b : Fin n) : ℕ :=
  (Finset.univ.filter fun c : Fin n => ω2 (a, c) = true ∧ ω3 (b, c) = true).card

noncomputable def triA {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun bc : Fin n × Fin n =>
    ω.1 (a, bc.1) = true ∧ ω.2.1 (a, bc.2) = true ∧ ω.2.2 (bc.1, bc.2) = true).card

noncomputable def triB {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun ac : Fin n × Fin n =>
    ω.1 (ac.1, b) = true ∧ ω.2.1 (ac.1, ac.2) = true ∧ ω.2.2 (b, ac.2) = true).card

lemma triA_eq_sum_b {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (a : Fin n) :
    (triA ω a : ℝ) = ∑ b : Fin n, if ω.1 (a, b) = true then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0 := by
  classical
  have hnat : triA ω a = ∑ b : Fin n, if ω.1 (a, b) = true then commonDeg ω.2.1 ω.2.2 a b else 0 := by
    unfold triA commonDeg
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : ω.1 (a, b) = true
    · simp only [h, true_and, ↓reduceIte, Finset.card_filter]
    · simp [h]
  rw [hnat, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _; split_ifs <;> simp

lemma triB_eq_sum_a {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (b : Fin n) :
    (triB ω b : ℝ) = ∑ a : Fin n, if ω.1 (a, b) = true then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0 := by
  classical
  have hnat : triB ω b = ∑ a : Fin n, if ω.1 (a, b) = true then commonDeg ω.2.1 ω.2.2 a b else 0 := by
    unfold triB commonDeg
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : ω.1 (a, b) = true
    · simp only [h, true_and, ↓reduceIte, Finset.card_filter]
    · simp [h]
  rw [hnat, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _; split_ifs <;> simp

lemma triCount3_eq_sum_ab {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :
    (Audit.A3378.triCount3 ω : ℝ) =
      ∑ a : Fin n, ∑ b : Fin n, if ω.1 (a, b) = true then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0 := by
  classical
  have hnat : Audit.A3378.triCount3 ω =
      ∑ a : Fin n, ∑ b : Fin n, if ω.1 (a, b) = true then commonDeg ω.2.1 ω.2.2 a b else 0 := by
    unfold Audit.A3378.triCount3 commonDeg
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    by_cases h : ω.1 (a, b) = true
    · simp only [h, true_and, ↓reduceIte, Finset.card_filter]
    · simp [h]
  rw [hnat, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

lemma sum_commonDeg_eq_sum_c {n : ℕ} (ω2 ω3 : Fin n × Fin n → Bool) :
    (∑ a : Fin n, ∑ b : Fin n, (commonDeg ω2 ω3 a b : ℝ)) =
      ∑ c : Fin n, (Audit.A3378.degFrom ω2 c : ℝ) * (Audit.A3378.degFrom ω3 c : ℝ) := by
  classical
  have hnat : (∑ a : Fin n, ∑ b : Fin n, commonDeg ω2 ω3 a b) =
      ∑ c : Fin n, Audit.A3378.degFrom ω2 c * Audit.A3378.degFrom ω3 c := by
    unfold commonDeg Audit.A3378.degFrom
    have h1 : ∀ a b : Fin n,
        (Finset.univ.filter fun c : Fin n => ω2 (a, c) = true ∧ ω3 (b, c) = true).card =
          ∑ c : Fin n, (if ω2 (a, c) = true then 1 else 0) * (if ω3 (b, c) = true then 1 else 0) := by
      intro a b
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro c _
      by_cases h2 : ω2 (a, c) = true <;> by_cases h3 : ω3 (b, c) = true <;> simp [h2, h3]
    simp_rw [h1]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if ω2 (a, c) = true then 1 else 0) * (if ω3 (b, c) = true then 1 else 0)
        = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, (if ω2 (a, c) = true then 1 else 0) * (if ω3 (b, c) = true then 1 else 0) := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, (if ω2 (a, c) = true then 1 else 0) * (if ω3 (b, c) = true then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ c : Fin n, (Finset.univ.filter fun a => ω2 (a, c) = true).card *
            (Finset.univ.filter fun b => ω3 (b, c) = true).card := by
          apply Finset.sum_congr rfl; intro c _
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.card_filter]
  have hcast : ((∑ a : Fin n, ∑ b : Fin n, commonDeg ω2 ω3 a b : ℕ) : ℝ) =
      ((∑ c : Fin n, Audit.A3378.degFrom ω2 c * Audit.A3378.degFrom ω3 c : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_sum, Nat.cast_mul] using hcast

noncomputable def T1A {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (M : ℝ) : ℝ :=
  ∑ a : Fin n, if M ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)
    then (triA ω a : ℝ) else 0

noncomputable def T1B {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (M : ℝ) : ℝ :=
  ∑ b : Fin n, if M ≤ ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ)
    then (triB ω b : ℝ) else 0

noncomputable def T2 {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (M D : ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < M ∧
       ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ) < M ∧
       D < (commonDeg ω.2.1 ω.2.2 a b : ℝ) ∧ ω.1 (a, b) = true
    then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0

noncomputable def T3 {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (D : ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if ω.1 (a, b) = true ∧ (commonDeg ω.2.1 ω.2.2 a b : ℝ) ≤ D
    then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0

lemma triCount3_le_decomp {n : ℕ}
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) (M D : ℝ) :
    (Audit.A3378.triCount3 ω : ℝ) ≤ T1A ω M + T1B ω M + T2 ω M D + T3 ω D := by
  classical
  rw [triCount3_eq_sum_ab]
  have h1A : T1A ω M = ∑ a : Fin n, ∑ b : Fin n,
      if M ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) ∧ ω.1 (a, b) = true
      then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0 := by
    unfold T1A
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : M ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)
    · simp only [ha, true_and, ↓reduceIte, triA_eq_sum_b]
    · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  have h1B : T1B ω M = ∑ a : Fin n, ∑ b : Fin n,
      if M ≤ ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ) ∧ ω.1 (a, b) = true
      then (commonDeg ω.2.1 ω.2.2 a b : ℝ) else 0 := by
    unfold T1B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : M ≤ ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ)
    · simp only [hb, true_and, ↓reduceIte, triB_eq_sum_a]
    · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [h1A, h1B]
  unfold T2 T3
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  have hnn : (0 : ℝ) ≤ (commonDeg ω.2.1 ω.2.2 a b : ℝ) := Nat.cast_nonneg _
  by_cases hab : ω.1 (a, b) = true
  · by_cases ha : M ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)
    · have hna : ¬ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < M := not_lt.mpr ha
      simp only [hab, ha, hna, true_and, false_and, ↓reduceIte]
      split_ifs <;> linarith
    · have ha' : ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < M := not_le.mp ha
      by_cases hb : M ≤ ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ)
      · have hnb : ¬ ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ) < M := not_lt.mpr hb
        simp only [hab, ha, ha', hb, hnb, true_and, false_and, and_true, ↓reduceIte]
        split_ifs <;> linarith
      · have hb' : ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ) < M := not_le.mp hb
        by_cases hd : (commonDeg ω.2.1 ω.2.2 a b : ℝ) ≤ D
        · have hnd : ¬ D < (commonDeg ω.2.1 ω.2.2 a b : ℝ) := not_lt.mpr hd
          simp only [hab, ha, ha', hb, hb', hd, hnd, true_and, and_true, ↓reduceIte]
          linarith
        · have hd' : D < (commonDeg ω.2.1 ω.2.2 a b : ℝ) := not_le.mp hd
          simp only [hab, ha, ha', hb, hb', hd, hd', true_and, and_true, ↓reduceIte]
          linarith
  · simp [hab]

lemma qKfun_le_inv_sq_of_rpow {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hK : p ^ (-(1 : ℝ) / 3) ≤ K)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hN_exp9 : (16 * Real.exp 9 / ε ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ)) :
    Audit.A3378.qKfun (1 / 8) ε K n p ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_ge1 : 1 ≤ K := le_trans (by
    have h1 : (1 : ℝ) ≤ (1 / p) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow ((one_le_div hp0).mpr hp1) (by norm_num)
    have heq : (1 / p) ^ ((1 : ℝ) / 3) = p ^ (-(1 : ℝ) / 3) := by
      rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]; congr 1; ring
    linarith) hK
  have hKpos : 0 < K := by linarith
  have hinv_eq : ((n : ℝ) ^ 2)⁻¹ = Real.exp (-2 * Real.log (n : ℝ)) := by
    rw [neg_mul, Real.exp_neg, mul_comm 2, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
  unfold Audit.A3378.qKfun
  by_cases hp_small : p ≤ Real.exp (-9)
  · refine le_trans (min_le_left _ _) ?_
    have hKe3 : Real.exp 3 ≤ K := by
      have h1 : (Real.exp (-9)) ^ (-(1 : ℝ) / 3) ≤ p ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos hp0 hp_small (by norm_num)
      have h2 : (Real.exp (-9)) ^ (-(1 : ℝ) / 3) = Real.exp 3 := by
        rw [← Real.exp_mul]; norm_num
      linarith
    have hbase : Real.exp 1 / K ≤ Real.exp (-2) := by
      rw [div_le_iff₀ hKpos]
      have h3 : Real.exp (-2) * Real.exp 3 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have := mul_le_mul_of_nonneg_left hKe3 (Real.exp_pos (-2)).le
      linarith
    have hKnp : Real.log (n : ℝ) ≤ K * (n : ℝ) * p := by
      have he3 : (4 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ); linarith
      have h1 : 4 * ((1 / 4) * Real.log (n : ℝ)) ≤ K * ((n : ℝ) * p) :=
        mul_le_mul (le_trans he3 hKe3) hnp_log (by positivity) (by positivity)
      linarith
    have hpow : (Real.exp 1 / K) ^ (K * (n : ℝ) * p) ≤ Real.exp (-2 * (K * (n : ℝ) * p)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ K * (n : ℝ) * p by positivity)
      rw [← Real.exp_mul] at h1
      exact h1
    rw [hinv_eq]
    exact le_trans hpow (Real.exp_le_exp.mpr (by linarith))
  · refine le_trans (min_le_right _ _) ?_
    rw [hinv_eq]
    apply Real.exp_le_exp.mpr
    have hp_gt : Real.exp (-9) < p := not_le.mp hp_small
    have h1 : 2 * Real.log (n : ℝ) ≤ (1 / 8) * ε ^ 2 * (n : ℝ) * Real.exp (-9) := by
      have hmul := mul_le_mul_of_nonneg_left hN_exp9 (show (0 : ℝ) ≤ (1 / 8) * ε ^ 2 * Real.exp (-9) by positivity)
      have hsimp : (1 / 8) * ε ^ 2 * Real.exp (-9) * ((16 * Real.exp 9 / ε ^ 2) * Real.log (n : ℝ)) =
          2 * Real.log (n : ℝ) := by
        have he0 : Real.exp (-9) * Real.exp 9 = 1 := by rw [← Real.exp_add]; norm_num
        field_simp [ne_of_gt hε0]
        rw [show Real.exp (-9) * 16 * Real.exp 9 * Real.log (n : ℝ) =
          16 * (Real.exp (-9) * Real.exp 9) * Real.log (n : ℝ) by ring, he0]
        ring
      linarith
    have h2 : (1 / 8) * ε ^ 2 * (n : ℝ) * Real.exp (-9) ≤ (1 / 8) * ε ^ 2 * K * (n : ℝ) * p := by
      have hnp1 : (n : ℝ) * Real.exp (-9) ≤ (n : ℝ) * p :=
        mul_le_mul_of_nonneg_left hp_gt.le hn_pos.le
      have hnp2 : (n : ℝ) * p ≤ K * ((n : ℝ) * p) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) * p by positivity]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hnp1 hnp2) (show (0 : ℝ) ≤ (1 / 8) * ε ^ 2 by positivity)
      linarith
    linarith

lemma cl1_edge_cond_bound {n : ℕ} {p K : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hK : 0 < K)
    (ω1 ω2 : Fin n × Fin n → Bool) (a : Fin n)
    (hdeg : ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * K * (n : ℝ) * p) :
    (∑ ω3 : Fin n × Fin n → Bool,
      if max (8 * K ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ≤
          (triA (ω1, ω2, ω3) a : ℝ)
      then matWeight p ω3 else 0) ≤
      Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let β : ℝ := max (8 * K ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t)
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun bc : Fin n × Fin n => ω1 (a, bc.1) = true ∧ ω2 (a, bc.2) = true)
  have htri : ∀ ω3, triA (ω1, ω2, ω3) a = (S.filter (fun bc => ω3 bc = true)).card := by
    intro ω3; unfold triA
    congr 1; ext bc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp_rw [htri, matWeight_eq_prodWeight]
  have hScard : (S.card : ℝ) ≤ 4 * K ^ 2 * (n : ℝ) ^ 2 * p ^ 2 := by
    have hsub : S = (Finset.univ.filter (fun b : Fin n => ω1 (a, b) = true)) ×ˢ
        (Finset.univ.filter (fun c : Fin n => ω2 (a, c) = true)) := by
      ext ⟨b, c⟩; simp [S]
    have hcard_eq : S.card = Audit.A3378.degTo ω1 a * Audit.A3378.degTo ω2 a := by
      rw [hsub, Finset.card_product]; rfl
    have hd1 : (Audit.A3378.degTo ω1 a : ℝ) ≤ 2 * K * (n : ℝ) * p := by
      have : (Audit.A3378.degTo ω1 a : ℝ) ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      linarith
    have hd2 : (Audit.A3378.degTo ω2 a : ℝ) ≤ 2 * K * (n : ℝ) * p := by
      have : (Audit.A3378.degTo ω2 a : ℝ) ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    rw [hcard_eq, Nat.cast_mul]
    have hmul := mul_le_mul hd1 hd2 (Nat.cast_nonneg _) (by positivity)
    linarith
  by_cases hS0 : S.card = 0
  · by_cases hβ0 : β ≤ 0
    · have ht_eq : (n : ℝ) ^ 2 * p ^ 2 * t = 0 := by
        have h1 : (n : ℝ) ^ 2 * p ^ 2 * t ≤ β := le_max_right _ _
        have h2 : 0 ≤ (n : ℝ) ^ 2 * p ^ 2 * t := by positivity
        linarith
      have hexp : Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) = 1 := by
        rw [show -(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t = -(1 / 8) * ((n : ℝ) ^ 2 * p ^ 2 * t) by ring,
          ht_eq, mul_zero, Real.exp_zero]
      change (∑ ω3 : Fin n × Fin n → Bool,
          if β ≤ ((S.filter (fun bc => ω3 bc = true)).card : ℝ)
          then prodWeight (fun _ : Fin n × Fin n => fun b : Bool => if b then p else 1 - p) ω3 else 0) ≤
        Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t)
      rw [hexp]
      calc _ ≤ ∑ ω3 : Fin n × Fin n → Bool,
            prodWeight (fun _ : Fin n × Fin n => fun b : Bool => if b then p else 1 - p) ω3 := by
            apply Finset.sum_le_sum; intro ω3 _; split_ifs
            · exact le_rfl
            · exact prodWeight_nonneg _ (fun _ b => by cases b <;> simp [hp0.le, hp1]) ω3
        _ = 1 := sum_prodWeight_eq_one _ (fun _ => by simp)
    · have hβpos : 0 < β := not_le.mp hβ0
      have hzero : (∑ ω3 : Fin n × Fin n → Bool,
          if β ≤ ((S.filter (fun bc => ω3 bc = true)).card : ℝ)
          then prodWeight (fun _ : Fin n × Fin n => fun b : Bool => if b then p else 1 - p) ω3 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ω3 _
        have hc : (S.filter (fun bc => ω3 bc = true)).card = 0 := by
          rw [Finset.card_eq_zero.mp hS0]; simp
        rw [hc]; simp [not_le.mpr hβpos]
      change (∑ ω3 : Fin n × Fin n → Bool,
          if β ≤ ((S.filter (fun bc => ω3 bc = true)).card : ℝ)
          then prodWeight (fun _ : Fin n × Fin n => fun b : Bool => if b then p else 1 - p) ω3 else 0) ≤ _
      rw [hzero]
      exact (Real.exp_pos _).le
  · have hSpos : (0 : ℝ) < (S.card : ℝ) * p :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)) hp0
    let K' : ℝ := β / ((S.card : ℝ) * p)
    have hK'2 : 2 ≤ K' := by
      dsimp only [K']
      rw [le_div_iff₀ hSpos]
      have h1 : 8 * K ^ 2 * (n : ℝ) ^ 2 * p ^ 3 ≤ β := le_max_left _ _
      have h2 : 2 * ((S.card : ℝ) * p) ≤ 8 * K ^ 2 * (n : ℝ) ^ 2 * p ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hScard (show (0 : ℝ) ≤ 2 * p by positivity)
        linarith
      linarith
    have hK'eq : K' * (S.card : ℝ) * p = β := by
      dsimp only [K']; field_simp [ne_of_gt hSpos]
    have hch := bernoulli_subset_chernoff_exp (p := p) (ε := 1) (K := K')
      hp0.le hp1 one_pos le_rfl (by linarith) S
    rw [hK'eq] at hch
    refine le_trans hch (Real.exp_le_exp.mpr ?_)
    have hβ_ge : (n : ℝ) ^ 2 * p ^ 2 * t ≤ β := le_max_right _ _
    dsimp only [t] at hβ_ge ⊢
    linarith

lemma cl1A_det {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hK0_gt : 1 + ε < p ^ (-(1 : ℝ) / 3))
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hN_exp9 : (16 * Real.exp 9 / ε ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ))
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool))
    (hDeg : ∀ i ∈ Finset.range n,
      (Audit.A3378.badCount ω 0 (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) p : ℝ) <
        Audit.A3378.rKfun (1 / 8) ε (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) n p)
    (hTri : ∀ a : Fin n, ∀ i ∈ Finset.range n,
      p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i * (n : ℝ) * p ≤
        ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) →
      ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) <
        2 * (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) * (n : ℝ) * p →
      (triA ω a : ℝ) <
        max (8 * (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3)
          ((n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p))) :
    T1A ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) ≤ (α / 2) * (n : ℝ) ^ 3 * p ^ 3 := by
  classical
  have hε0 : 0 < ε := by linarith
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let K0 : ℝ := p ^ (-(1 : ℝ) / 3)
  have hK0_gt' : 1 + ε < K0 := hK0_gt
  let Kseq : ℕ → ℝ := fun i => K0 * (2 : ℝ) ^ i
  have hKseq_ge : ∀ i : ℕ, K0 ≤ Kseq i := fun i => by
    dsimp only [Kseq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith [show (0 : ℝ) < K0 by linarith]
  have hKn_gt : (n : ℝ) < Kseq n * (n : ℝ) * p := by
    have hlog4 : 4 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he4 : Real.exp 4 ≤ 100 := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        norm_num at this; linarith
      have := Real.log_le_log (Real.exp_pos 4) (le_trans he4 h100)
      rwa [Real.log_exp] at this
    have hnp1 : 1 ≤ (n : ℝ) * p := by linarith
    have h2n : (n : ℝ) ^ 2 < (2 : ℝ) ^ n := two_pow_gt_sq (by omega)
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      linarith
    have h2 : (n : ℝ) < K0 * (2 : ℝ) ^ n := by nlinarith
    have h3 : K0 * (2 : ℝ) ^ n ≤ K0 * (2 : ℝ) ^ n * ((n : ℝ) * p) := by
      nlinarith [show (0 : ℝ) < K0 * (2 : ℝ) ^ n by positivity]
    dsimp only [Kseq]; linarith
  let S_shell : ℕ → Finset (Fin n) := fun i =>
    Finset.univ.filter fun a : Fin n =>
      Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) ∧
      ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p
  have hT_le_shells : T1A ω (K0 * (n : ℝ) * p) ≤
      ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p),
        ∑ a ∈ S_shell i, (triA ω a : ℝ) := by
    unfold T1A
    have hstep1 : (∑ a : Fin n,
        if K0 * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)
        then (triA ω a : ℝ) else 0) ≤
        ∑ a : Fin n, ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p),
          if a ∈ S_shell i then (triA ω a : ℝ) else 0 := by
      apply Finset.sum_le_sum; intro a _
      by_cases ha : K0 * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)
      · simp only [ha, ↓reduceIte]
        have hd_le_n : ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) ≤ (n : ℝ) := by
          have h1 : Audit.A3378.degTo ω.1 a ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
          have h2 : Audit.A3378.degTo ω.2.1 a ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast max_le h1 h2
        have hd_lt : ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) <
            (K0 * (n : ℝ) * p) * (2 : ℝ) ^ n := by
          have : (K0 * (n : ℝ) * p) * (2 : ℝ) ^ n = Kseq n * (n : ℝ) * p := by dsimp only [Kseq]; ring
          linarith
        obtain ⟨i0, hi0_mem, hi0_lo, hi0_hi⟩ :=
          dyadic_cover (by positivity : (0 : ℝ) < K0 * (n : ℝ) * p) ha hd_lt
        have hi0_lo' : Kseq i0 * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) := by
          dsimp only [Kseq]; linarith
        have hi0_hi' : ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < 2 * Kseq i0 * (n : ℝ) * p := by
          dsimp only [Kseq]; linarith
        have hKi0_le : Kseq i0 ≤ 1 / p := by
          rw [le_div_iff₀ hp0]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          nlinarith
        have ha_mem : a ∈ S_shell i0 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi0_lo', hi0_hi'⟩
        have hi0_flt : i0 ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p) :=
          Finset.mem_filter.mpr ⟨hi0_mem, hKi0_le⟩
        calc (triA ω a : ℝ) = if a ∈ S_shell i0 then (triA ω a : ℝ) else 0 := by simp [ha_mem]
          _ ≤ ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p),
                if a ∈ S_shell i then (triA ω a : ℝ) else 0 :=
              Finset.single_le_sum (f := fun i => if a ∈ S_shell i then (triA ω a : ℝ) else 0)
                (fun i _ => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl) hi0_flt
      · simp only [ha, ↓reduceIte]
        apply Finset.sum_nonneg; intro i _; split_ifs; exact Nat.cast_nonneg _; exact le_rfl
    refine le_trans hstep1 ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by simpa using ha) (fun _ _ _ => Nat.cast_nonneg _)
  have hshell_bd : ∀ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p),
      ∑ a ∈ S_shell i, (triA ω a : ℝ) ≤
        24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 * Kseq i + 3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * (t / Kseq i) := by
    intro i hi
    have hi_mem : i ∈ Finset.range n := (Finset.mem_filter.mp hi).1
    have hKi_pos : 0 < Kseq i := lt_of_lt_of_le (by linarith) (hKseq_ge i)
    have hScard_le : ((S_shell i).card : ℝ) ≤ 3 * ε ^ 2 * (n : ℝ) * p / Kseq i := by
      have hsub : S_shell i ⊆ Finset.univ.filter (fun a : Fin n =>
          Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ)) :=
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩
      have hc1 : ((S_shell i).card : ℝ) ≤ (Audit.A3378.badCount ω 0 (Kseq i) p : ℝ) := by
        have : (S_shell i).card ≤ Audit.A3378.badCount ω 0 (Kseq i) p := by
          unfold Audit.A3378.badCount; simpa using Finset.card_le_card hsub
        exact_mod_cast this
      have hc2 : (Audit.A3378.badCount ω 0 (Kseq i) p : ℝ) < Audit.A3378.rKfun (1 / 8) ε (Kseq i) n p :=
        hDeg i hi_mem
      have hqle : Audit.A3378.qKfun (1 / 8) ε (Kseq i) n p ≤ ((n : ℝ) ^ 2)⁻¹ :=
        qKfun_le_inv_sq_of_rpow hn hp0 hp1 hε0 (hKseq_ge i) hnp_log hN_exp9
      have hr_eq : Audit.A3378.rKfun (1 / 8) ε (Kseq i) n p =
          ε ^ 2 * (n : ℝ) * p * t / (Kseq i * Real.log (Kseq i)) := by
        unfold Audit.A3378.rKfun
        simp only [not_lt.mpr hqle, ↓reduceIte, t]
      have hlogKi : (1 / 3) * t ≤ Real.log (Kseq i) := by
        have h1 : Real.log K0 ≤ Real.log (Kseq i) := Real.log_le_log (by linarith) (hKseq_ge i)
        have h2 : Real.log K0 = (1 / 3) * t := by
          dsimp only [K0, t]
          rw [Real.log_rpow hp0, show Real.log (1 / p) = -Real.log p by rw [one_div, Real.log_inv]]; ring
        linarith
      have hlogKi_pos : 0 < Real.log (Kseq i) := Real.log_pos (by linarith [hKseq_ge i])
      have hr_le : ε ^ 2 * (n : ℝ) * p * t / (Kseq i * Real.log (Kseq i)) ≤
          3 * ε ^ 2 * (n : ℝ) * p / Kseq i := by
        rw [div_le_div_iff₀ (mul_pos hKi_pos hlogKi_pos) hKi_pos]
        have hmul := mul_le_mul_of_nonneg_left hlogKi (show (0 : ℝ) ≤ 3 * ε ^ 2 * (n : ℝ) * p * Kseq i by positivity)
        linarith
      linarith
    have hterm_le : ∀ a ∈ S_shell i, (triA ω a : ℝ) ≤
        8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 + (n : ℝ) ^ 2 * p ^ 2 * t := by
      intro a ha
      have hmem := (Finset.mem_filter.mp ha).2
      have hlt := hTri a i hi_mem hmem.1 hmem.2
      have hmax_le : max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤
          8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 + (n : ℝ) ^ 2 * p ^ 2 * t :=
        max_le (by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * p ^ 2 * t by positivity])
          (by linarith [show (0 : ℝ) ≤ 8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 by positivity])
      dsimp only [Kseq, K0, t] at hmax_le ⊢
      linarith
    calc ∑ a ∈ S_shell i, (triA ω a : ℝ)
        ≤ ∑ _a ∈ S_shell i, (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 + (n : ℝ) ^ 2 * p ^ 2 * t) :=
          Finset.sum_le_sum hterm_le
      _ = ((S_shell i).card : ℝ) * (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 + (n : ℝ) ^ 2 * p ^ 2 * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * ε ^ 2 * (n : ℝ) * p / Kseq i) * (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3 + (n : ℝ) ^ 2 * p ^ 2 * t) :=
          mul_le_mul_of_nonneg_right hScard_le (by positivity)
      _ = 24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 * Kseq i + 3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * (t / Kseq i) := by
          field_simp [ne_of_gt hKi_pos]; ring
  have hsum_le : T1A ω (K0 * (n : ℝ) * p) ≤ 60 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
    refine le_trans hT_le_shells ?_
    refine le_trans (Finset.sum_le_sum hshell_bd) ?_
    rw [Finset.sum_add_distrib,
      show (∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), 24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 * Kseq i) =
        24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 * ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), Kseq i from
        (Finset.mul_sum _ _ _).symm,
      show (∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), 3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * (t / Kseq i)) =
        3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), t / Kseq i from
        (Finset.mul_sum _ _ _).symm]
    have hsum1 : ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), Kseq i ≤ 2 / p := by
      have h := geom_sum_up_le K0 (1 / p) (by linarith) (by positivity) n
      rw [mul_one_div] at h; exact h
    have hsum2 : ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), t / Kseq i ≤ 4 := by
      have hsub_le : ∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), t / Kseq i ≤
          ∑ i ∈ Finset.range n, (t / K0) / (2 : ℝ) ^ i := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by
          have : 0 < Kseq i := lt_of_lt_of_le (by linarith) (hKseq_ge i); positivity)) ?_
        apply Finset.sum_le_sum; intro i _
        dsimp only [Kseq]; rw [div_div]
      have hg := geom_sum_half_le (t / K0) (by positivity) n
      have h14 := Audit.A3378.prove_claim_14 (1 / 3) p (by norm_num) hp0 hp1
      have hdivK0 : t / K0 = p ^ ((1 : ℝ) / 3) * t := by
        dsimp only [K0]
        rw [div_eq_mul_inv, neg_div, Real.rpow_neg hp0.le, inv_inv, mul_comm]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv_le : (Real.exp 1 * (1 / 3))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      have h2t : 2 * (t / K0) ≤ 4 := by
        rw [hdivK0]; linarith
      linarith
    have hpart1 : 24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 *
        (∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), Kseq i) ≤
        48 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hsum1 (show (0 : ℝ) ≤ 24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 by positivity)
      have hsimp : 24 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 4 * (2 / p) = 48 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
        field_simp [ne_of_gt hp0]; ring
      linarith
    have hpart2 : 3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 *
        (∑ i ∈ (Finset.range n).filter (fun i => Kseq i ≤ 1 / p), t / Kseq i) ≤
        12 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hsum2 (show (0 : ℝ) ≤ 3 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 by positivity)
      linarith
    linarith
  have h60 : 60 * ε ^ 2 ≤ α / 2 := by rw [hε_eq]; nlinarith
  have hbound : 60 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 ≤ (α / 2) * (n : ℝ) ^ 3 * p ^ 3 := by
    have := mul_le_mul_of_nonneg_right h60 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 3 by positivity)
    linarith
  exact le_trans hsum_le hbound

lemma cl1A_badTri_prob {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (a : Fin n) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if ∃ i ∈ Finset.range n,
          p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i * (n : ℝ) * p ≤
            ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) ∧
          ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) <
            2 * (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) * (n : ℝ) * p ∧
          max (8 * (p ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3)
            ((n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ≤ (triA ω a : ℝ)
      then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let K0 : ℝ := p ^ (-(1 : ℝ) / 3)
  have hK0_pos : 0 < K0 := Real.rpow_pos_of_pos hp0 _
  let Kseq : ℕ → ℝ := fun i => K0 * (2 : ℝ) ^ i
  let t : ℝ := Real.log (1 / p)
  simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
  have hcond : ∀ ω1 ω2 : Fin n × Fin n → Bool,
      (∑ ω3 : Fin n × Fin n → Bool,
        if ∃ i ∈ Finset.range n,
            Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) ∧
            ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p ∧
            max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)
        then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) ≤
      matWeight p ω1 * matWeight p ω2 * Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    intro ω1 ω2
    by_cases hex : ∃ i ∈ Finset.range n,
        Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) ∧
        ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p
    · obtain ⟨i0, hi0_mem, hi0_lo, hi0_hi⟩ := hex
      have huniq : ∀ ω3,
          (∃ i ∈ Finset.range n,
            Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) ∧
            ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p ∧
            max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)) ↔
          max (8 * (Kseq i0) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ) := by
        intro ω3; constructor
        · rintro ⟨j, _, hj_lo, hj_hi, htri⟩
          have hj_eq : j = i0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h2le : 2 * Kseq j ≤ Kseq i0 := by
                dsimp only [Kseq]
                have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i0 :=
                  pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
                rw [pow_succ] at hpow; nlinarith
              have : 2 * Kseq j * (n : ℝ) * p ≤ Kseq i0 * (n : ℝ) * p :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg n)) hp0.le
              linarith
            · have h2le : 2 * Kseq i0 ≤ Kseq j := by
                dsimp only [Kseq]
                have hpow : (2 : ℝ) ^ (i0 + 1) ≤ (2 : ℝ) ^ j :=
                  pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
                rw [pow_succ] at hpow; nlinarith
              have : 2 * Kseq i0 * (n : ℝ) * p ≤ Kseq j * (n : ℝ) * p :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg n)) hp0.le
              linarith
          subst hj_eq; exact htri
        · intro htri; exact ⟨i0, hi0_mem, hi0_lo, hi0_hi, htri⟩
      simp_rw [huniq]
      have hpull : (∑ ω3 : Fin n × Fin n → Bool,
          if max (8 * (Kseq i0) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)
          then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
        matWeight p ω1 * matWeight p ω2 *
          ∑ ω3 : Fin n × Fin n → Bool,
            if max (8 * (Kseq i0) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)
            then matWeight p ω3 else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω3 _; split_ifs <;> ring
      rw [hpull]
      exact mul_le_mul_of_nonneg_left
        (cl1_edge_cond_bound hp0 hp1 (by dsimp only [Kseq]; positivity) ω1 ω2 a hi0_hi)
        (mul_nonneg (matWeight_nonneg hp0.le hp1 ω1) (matWeight_nonneg hp0.le hp1 ω2))
    · have hnone : ∀ ω3, ¬ (∃ i ∈ Finset.range n,
          Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) ∧
          ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p ∧
          max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)) := by
        intro ω3 ⟨i, hi, hlo, hhi, _⟩; exact hex ⟨i, hi, hlo, hhi⟩
      simp_rw [hnone]
      simp only [↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (matWeight_nonneg hp0.le hp1 ω1) (matWeight_nonneg hp0.le hp1 ω2))
        (Real.exp_pos _).le
  calc (∑ ω1, ∑ ω2, ∑ ω3,
        if ∃ i ∈ Finset.range n,
            Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) ∧
            ((max (Audit.A3378.degTo ω1 a) (Audit.A3378.degTo ω2 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p ∧
            max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA (ω1, ω2, ω3) a : ℝ)
        then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0)
      ≤ ∑ ω1, ∑ ω2, matWeight p ω1 * matWeight p ω2 * Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) :=
        Finset.sum_le_sum (fun ω1 _ => Finset.sum_le_sum (fun ω2 _ => hcond ω1 ω2))
    _ = Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_matWeight_eq_one, mul_one, sum_matWeight_eq_one, one_mul]

lemma cl1A_bound {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hp_small : (1 + 3 * α) * p ^ 3 < 1)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4)
    (hN_exp9 : (16 * Real.exp 9 / ε ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ)) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) ≤
      2 * (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 / 100 := by linarith
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let K0 : ℝ := p ^ (-(1 : ℝ) / 3)
  have hK0_gt : 1 + ε < K0 := by
    have hpow9 : (1 + ε) ^ 9 < 1 + 3 * α := by
      have h3 : (1 + ε) ^ 3 ≤ 1 + 4 * ε := by
        have : ε ^ 2 ≤ ε := by nlinarith
        have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
        nlinarith
      have h9 : ((1 + ε) ^ 3) ^ 3 ≤ (1 + 4 * ε) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
      have h4 : (1 + 4 * ε) ^ 3 ≤ 1 + 16 * ε := by
        have : ε ^ 2 ≤ ε := by nlinarith
        have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
        have : 100 * ε ≤ 1 := by rw [hε_eq]; linarith
        nlinarith
      have h9_eq : (1 + ε) ^ 9 = ((1 + ε) ^ 3) ^ 3 := by ring
      rw [h9_eq, hε_eq] at *
      linarith
    have hlt_inv : (1 + ε) ^ 3 < p⁻¹ := by
      have hmul1 : (1 + ε) ^ 3 * p < 1 := by
        by_contra hge
        have h1 : 1 ≤ ((1 + ε) ^ 3 * p) ^ 3 := one_le_pow₀ (not_lt.mp hge)
        have h2 : ((1 + ε) ^ 3 * p) ^ 3 = (1 + ε) ^ 9 * p ^ 3 := by ring
        have h3 : (1 + ε) ^ 9 * p ^ 3 < (1 + 3 * α) * p ^ 3 :=
          mul_lt_mul_of_pos_right hpow9 (pow_pos hp0 3)
        linarith
      rw [← one_div, lt_div_iff₀ hp0]; exact hmul1
    have hpow := Real.rpow_lt_rpow (by positivity) hlt_inv (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (1 + ε) 3, ← Real.rpow_mul (by positivity),
      Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le] at hpow
    norm_num at hpow
    simpa [K0, neg_div] using hpow
  let Kseq : ℕ → ℝ := fun i => K0 * (2 : ℝ) ^ i
  have hKseq_ge : ∀ i : ℕ, K0 ≤ Kseq i := fun i => by
    dsimp only [Kseq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith [show (0 : ℝ) < K0 by linarith]
  let BadDeg : ℕ → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun i ω => Audit.A3378.rKfun (1 / 8) ε (Kseq i) n p ≤ (Audit.A3378.badCount ω 0 (Kseq i) p : ℝ)
  let BadTri : Fin n → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun a ω => ∃ i ∈ Finset.range n,
      Kseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) ∧
      ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) < 2 * Kseq i * (n : ℝ) * p ∧
      max (8 * (Kseq i) ^ 2 * (n : ℝ) ^ 2 * p ^ 3) ((n : ℝ) ^ 2 * p ^ 2 * t) ≤ (triA ω a : ℝ)
  have hdet : ∀ ω,
      (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω (K0 * (n : ℝ) * p) →
      (∃ i ∈ Finset.range n, BadDeg i ω) ∨ (∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω) := by
    intro ω hT
    by_contra hgood
    dsimp only [BadDeg, BadTri] at hgood
    push Not at hgood
    rcases hgood with ⟨hDeg, hTri⟩
    have hle := cl1A_det hn hp0 hp1 hα0 hα1 hε_eq hK0_gt hnp_log hN_exp9 ω
      (fun i hi => hDeg i hi)
      (fun a i hi h1 h2 => hTri a (Finset.mem_univ a) i hi h1 h2)
    dsimp only [K0] at hT
    linarith
  have hmono := triProb_mono hp0.le hp1 _ _ hdet
  have hunion := triProb_union hp0.le hp1
    (fun ω => ∃ i ∈ Finset.range n, BadDeg i ω)
    (fun ω => ∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω)
  have hP1 : (∑ ω, if ∃ i ∈ Finset.range n, BadDeg i ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    refine le_trans (triProb_finset_union hp0.le hp1 (Finset.range n) BadDeg) ?_
    calc (∑ i ∈ Finset.range n, ∑ ω, if BadDeg i ω then Audit.A3378.triWeight p ω else 0)
        ≤ ∑ _i ∈ Finset.range n, Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
          apply Finset.sum_le_sum; intro i _
          exact degFailProb_all_bound 0 hn hp0 hp1 hε0 hε1 (by linarith [hKseq_ge i]) hnp_log hBigN hSmallQ
      _ = (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by simp
  have hP2 : (∑ ω, if ∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    have hfu := triProb_finset_union hp0.le hp1 (Finset.univ : Finset (Fin n)) BadTri
    refine le_trans (by convert hfu) ?_
    calc (∑ a ∈ (Finset.univ : Finset (Fin n)), ∑ ω, if BadTri a ω then Audit.A3378.triWeight p ω else 0)
        ≤ ∑ _a ∈ (Finset.univ : Finset (Fin n)), Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) :=
          Finset.sum_le_sum (fun a _ => cl1A_badTri_prob hp0 hp1 a)
      _ = (n : ℝ) * Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) := by simp
  have hexp_cmp : Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    apply Real.exp_le_exp.mpr
    have hε4 : ε ^ 4 ≤ 1 := by
      have h1 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * p ^ 2 * t := by positivity
    nlinarith
  have hP2' : (n : ℝ) * Real.exp (-(1 / 8) * (n : ℝ) ^ 2 * p ^ 2 * t) ≤
      (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) :=
    mul_le_mul_of_nonneg_left hexp_cmp (Nat.cast_nonneg n)
  have hP2_eq : (∑ ω, if ∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) :=
    le_trans hP2 hP2'
  dsimp only [K0, t] at hmono hunion hP1 hP2_eq ⊢
  calc (∑ ω, if α / 2 * (n : ℝ) ^ 3 * p ^ 3 < T1A ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p)
        then Audit.A3378.triWeight p ω else 0)
      ≤ (∑ ω, if (∃ i ∈ Finset.range n, BadDeg i ω) ∨ (∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω)
        then Audit.A3378.triWeight p ω else 0) := hmono
    _ ≤ (∑ ω, if ∃ i ∈ Finset.range n, BadDeg i ω then Audit.A3378.triWeight p ω else 0) +
        (∑ ω, if ∃ a ∈ (Finset.univ : Finset (Fin n)), BadTri a ω then Audit.A3378.triWeight p ω else 0) := hunion
    _ ≤ (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) +
        (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
        refine add_le_add hP1 ?_
        convert hP2_eq using 1
    _ = 2 * (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by ring

lemma cl1B_bound {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hp_small : (1 + 3 * α) * p ^ 3 < 1)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4)
    (hN_exp9 : (16 * Real.exp 9 / ε ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ)) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1B ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) ≤
      2 * (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  have hswap := sum_triWeight_swapAB (n := n) p (fun ω =>
    if (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul] at hswap
  have heq : (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1B ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) =
      (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) := by
    rw [← hswap]
    apply Finset.sum_congr rfl; intro ω _
    have hT : T1A ((fun x => ω.1 (x.2, x.1)), ω.2.2, ω.2.1) (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) =
        T1B ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) := by
      unfold T1A T1B triA triB Audit.A3378.degTo Audit.A3378.degFrom
      apply Finset.sum_congr rfl; intro b _
      have htri_eq : (Finset.univ.filter fun bc : Fin n × Fin n =>
            ω.1 (bc.1, b) = true ∧ ω.2.2 (b, bc.2) = true ∧ ω.2.1 (bc.1, bc.2) = true).card =
          (Finset.univ.filter fun ac : Fin n × Fin n =>
            ω.1 (ac.1, b) = true ∧ ω.2.1 (ac.1, ac.2) = true ∧ ω.2.2 (b, ac.2) = true).card := by
        congr 1; ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      simpa using congrArg (fun k : ℕ => if p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ≤
        ((max (Finset.univ.filter fun a => ω.1 (a, b) = true).card
          (Finset.univ.filter fun c => ω.2.2 (b, c) = true).card : ℕ) : ℝ)
        then (k : ℝ) else 0) htri_eq
    rw [hT]
  rw [heq]
  exact cl1A_bound hn hp0 hp1 hα0 hα1 hε_eq hp_small hnp_log hBigN hSmallQ hN_exp9

/- Part 4B: Claim 2 (Pairs with large common neighborhood) -/

noncomputable def setAK {n : ℕ} (ω2 ω3 : Fin n × Fin n → Bool) (p K : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n =>
    ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
      K * (n : ℝ) * p ≤ (commonDeg ω2 ω3 a b : ℝ)

noncomputable def setBK {n : ℕ} (ω2 ω3 : Fin n × Fin n → Bool) (p K : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n =>
    ∃ a : Fin n, (Audit.A3378.degTo ω2 a : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
      K * (n : ℝ) * p ≤ (commonDeg ω2 ω3 a b : ℝ)

lemma cl2_AK_row_prob {n : ℕ} {p K : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hK_ge : 40 / Real.log (1 / p) ≤ K)
    (ω3 : Fin n × Fin n → Bool) :
    (∑ v : Fin n → Bool,
      if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
          K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
      then rowWeight p v else 0) ≤
      (n : ℝ) * p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos (by norm_num) ht_pos) hK_ge
  have he_p23_K : Real.exp 1 * p ^ ((2 : ℝ) / 3) / K ≤ (3 / 20 : ℝ) * p ^ ((1 : ℝ) / 2) := by
    have h14 := Audit.A3378.prove_claim_14 (1 / 6) p (by norm_num) hp0 hp1.le
    have h1 : Real.exp 1 * p ^ ((2 : ℝ) / 3) / K ≤ Real.exp 1 * p ^ ((2 : ℝ) / 3) / (40 / t) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos (by norm_num) ht_pos) hK_ge
    have h2 : Real.exp 1 * p ^ ((2 : ℝ) / 3) / (40 / t) =
        (Real.exp 1 / 40) * p ^ ((1 : ℝ) / 2) * (p ^ ((1 : ℝ) / 6) * t) := by
      have hp_split : p ^ ((2 : ℝ) / 3) = p ^ ((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hp0]; norm_num
      rw [hp_split]; field_simp [ne_of_gt ht_pos]
    have h3 : (Real.exp 1 / 40) * p ^ ((1 : ℝ) / 2) * (p ^ ((1 : ℝ) / 6) * t) ≤
        (Real.exp 1 / 40) * p ^ ((1 : ℝ) / 2) * (Real.exp 1 * (1 / 6))⁻¹ :=
      mul_le_mul_of_nonneg_left h14 (by positivity)
    have h4 : (Real.exp 1 / 40) * p ^ ((1 : ℝ) / 2) * (Real.exp 1 * (1 / 6))⁻¹ =
        (3 / 20 : ℝ) * p ^ ((1 : ℝ) / 2) := by
      field_simp [ne_of_gt (Real.exp_pos 1)]; ring
    linarith
  have hunion : (∑ v : Fin n → Bool,
      if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
          K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
      then rowWeight p v else 0) ≤
      ∑ b : Fin n, ∑ v : Fin n → Bool,
        if (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
            K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
        then rowWeight p v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro v _
    have hw := rowWeight_nonneg hp0.le hp1.le v
    by_cases hex : ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
        K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
    · simp only [hex, ↓reduceIte]
      obtain ⟨b0, hb0⟩ := hex
      calc rowWeight p v = if (Audit.A3378.degTo ω3 b0 : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
              K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b0, c) = true).card : ℝ)
            then rowWeight p v else 0 := by simp [hb0]
        _ ≤ ∑ b : Fin n, if (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
              K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
            then rowWeight p v else 0 :=
            Finset.single_le_sum (f := fun b : Fin n =>
              if (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
              then rowWeight p v else 0)
              (fun _ _ => by split_ifs; exact hw; exact le_rfl) (Finset.mem_univ b0)
    · simp only [hex, ↓reduceIte]
      apply Finset.sum_nonneg; intro b _; split_ifs; exact hw; exact le_rfl
  refine le_trans hunion ?_
  calc (∑ b : Fin n, ∑ v : Fin n → Bool,
        if (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
            K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
        then rowWeight p v else 0)
      ≤ ∑ _b : Fin n, p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p) := by
        apply Finset.sum_le_sum; intro b _
        by_cases hb : (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p
        · simp only [hb, true_and]
          by_cases hn0 : n = 0
          · subst hn0; exact Fin.elim0 b
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          let Sb : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => ω3 (b, c) = true)
          have hSb_eq : ∀ v : Fin n → Bool,
              (Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card =
                (Sb.filter fun c : Fin n => v c = true).card := by
            intro v; congr 1; ext c; simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          simp_rw [hSb_eq]
          have hSb_le : (Sb.card : ℝ) * p ≤ p ^ ((2 : ℝ) / 3) * (n : ℝ) * p := by
            have h1 : (Sb.card : ℝ) ≤ p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p := hb.le
            have h2 : (Sb.card : ℝ) * p ≤ (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) * p :=
              mul_le_mul_of_nonneg_right h1 hp0.le
            have h3 : (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) * p = p ^ ((2 : ℝ) / 3) * (n : ℝ) * p := by
              have hp_add : p ^ (-(1 : ℝ) / 3) * p = p ^ ((2 : ℝ) / 3) := by
                calc p ^ (-(1 : ℝ) / 3) * p = p ^ (-(1 : ℝ) / 3) * p ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = p ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hp0]; norm_num
              calc (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) * p = (p ^ (-(1 : ℝ) / 3) * p) * (n : ℝ) * p := by ring
                _ = p ^ ((2 : ℝ) / 3) * (n : ℝ) * p := by rw [hp_add]
            linarith
          have hbase_le : Real.exp 1 * (Sb.card : ℝ) * p / (K * (n : ℝ) * p) ≤ p ^ ((1 : ℝ) / 2) := by
            calc Real.exp 1 * (Sb.card : ℝ) * p / (K * (n : ℝ) * p)
                ≤ Real.exp 1 * (p ^ ((2 : ℝ) / 3) * (n : ℝ) * p) / (K * (n : ℝ) * p) := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have := mul_le_mul_of_nonneg_left hSb_le (Real.exp_pos 1).le
                  linarith
              _ = Real.exp 1 * p ^ ((2 : ℝ) / 3) / K := by
                  field_simp [ne_of_gt hK_pos, ne_of_gt hn_pos, ne_of_gt hp0]
              _ ≤ (3 / 20 : ℝ) * p ^ ((1 : ℝ) / 2) := he_p23_K
              _ ≤ p ^ ((1 : ℝ) / 2) := by linarith [Real.rpow_nonneg hp0.le ((1 : ℝ) / 2)]
          have hSb_lt : (Sb.card : ℝ) * p < K * (n : ℝ) * p := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hp_half : p ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by norm_num)
            have hdiv : Real.exp 1 * (Sb.card : ℝ) * p / (K * (n : ℝ) * p) ≤ 1 := le_trans hbase_le hp_half
            have hmul := (div_le_one (by positivity : (0 : ℝ) < K * (n : ℝ) * p)).mp hdiv
            have hKnp_pos : 0 < K * (n : ℝ) * p := by positivity
            nlinarith [show (0 : ℝ) ≤ (Sb.card : ℝ) * p by positivity]
          have hch := bernoulli_subset_chernoff_abs hp0 hp1.le Sb hSb_lt
          change (∑ v : Fin n → Bool,
            if K * (n : ℝ) * p ≤ ((Sb.filter fun c : Fin n => v c = true).card : ℝ)
            then prodWeight (fun _ : Fin n => fun b : Bool => if b then p else 1 - p) v else 0) ≤ _
          refine le_trans hch ?_
          have hpow := Real.rpow_le_rpow (by positivity) hbase_le (show (0 : ℝ) ≤ K * (n : ℝ) * p by positivity)
          rw [← Real.rpow_mul hp0.le] at hpow
          have heq : ((1 : ℝ) / 2) * (K * (n : ℝ) * p) = (1 / 2 : ℝ) * K * (n : ℝ) * p := by ring
          rwa [heq] at hpow
        · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
          exact Real.rpow_nonneg hp0.le _
    _ = (n : ℝ) * p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p) := by simp

lemma cl2_AK_bound {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hK_ge : 40 / min (Real.log (1 / p)) ((n : ℝ) * p) ≤ K) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if ε * (n : ℝ) * p / K ≤ ((setAK ω.2.1 ω.2.2 p K).card : ℝ)
      then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs_pos : 0 < min t ((n : ℝ) * p) := lt_min ht_pos (by positivity)
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos (by norm_num) hs_pos) hK_ge
  have hK_ge_t : 40 / t ≤ K :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) hs_pos (min_le_left _ _)) hK_ge
  have hKnpt_ge : 10 * Real.log (n : ℝ) ≤ K * (n : ℝ) * p * t := by
    by_cases hts : t ≤ (n : ℝ) * p
    · have hmin : min t ((n : ℝ) * p) = t := min_eq_left hts
      rw [hmin] at hK_ge
      have h1 : 40 * (n : ℝ) * p ≤ K * (n : ℝ) * p * t := by
        have hmul := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (n : ℝ) * p * t by positivity)
        have hsimp : 40 / t * ((n : ℝ) * p * t) = 40 * (n : ℝ) * p := by field_simp [ne_of_gt ht_pos]
        linarith
      linarith
    · have hmin : min t ((n : ℝ) * p) = (n : ℝ) * p := min_eq_right (le_of_not_ge hts)
      rw [hmin] at hK_ge
      have h1 : 40 * t ≤ K * (n : ℝ) * p * t := by
        have hmul := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (n : ℝ) * p * t by positivity)
        have hsimp : 40 / ((n : ℝ) * p) * ((n : ℝ) * p * t) = 40 * t := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < (n : ℝ) * p)]
        linarith
      linarith
  let q : ℝ := (n : ℝ) * p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p)
  have hq_pos : 0 < q := mul_pos hn_pos (Real.rpow_pos_of_pos hp0 _)
  have henq_le : Real.exp 1 * (n : ℝ) * q ≤ Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) := by
    have he_le : Real.exp 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hr := Real.rpow_le_rpow (by norm_num) (show (3 : ℝ) ^ 2 ≤ (n : ℝ) by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; linarith
    have hen2 : Real.exp 1 * (n : ℝ) ^ 2 ≤ Real.exp ((5 / 2 : ℝ) * Real.log (n : ℝ)) := by
      have h1 : Real.exp 1 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
        calc Real.exp 1 * (n : ℝ) ^ 2
            ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right he_le (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : (n : ℝ) ^ ((5 : ℝ) / 2) = Real.exp ((5 / 2 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      linarith
    have hprpow : p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p) = Real.exp (-(1 / 2) * K * (n : ℝ) * p * t) := by
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      have hlog : Real.log p = -t := by dsimp only [t]; rw [one_div, Real.log_inv, neg_neg]
      rw [hlog]; ring
    calc Real.exp 1 * (n : ℝ) * q
        = (Real.exp 1 * (n : ℝ) ^ 2) * p ^ ((1 / 2 : ℝ) * K * (n : ℝ) * p) := by dsimp only [q]; ring
      _ ≤ Real.exp ((5 / 2 : ℝ) * Real.log (n : ℝ)) * Real.exp (-(1 / 2) * K * (n : ℝ) * p * t) := by
          rw [hprpow]; exact mul_le_mul_of_nonneg_right hen2 (Real.exp_pos _).le
      _ = Real.exp ((5 / 2 : ℝ) * Real.log (n : ℝ) - (1 / 2) * K * (n : ℝ) * p * t) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) := Real.exp_le_exp.mpr (by linarith)
  simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
  have hcond : ∀ ω3 : Fin n × Fin n → Bool,
      (∑ ω2 : Fin n × Fin n → Bool,
        if ε * (n : ℝ) * p / K ≤ ((setAK ω2 ω3 p K).card : ℝ)
        then matWeight p ω2 else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    intro ω3
    let e : (Fin n × Fin n → Bool) ≃ (Fin n → Fin n → Bool) :=
      { toFun := fun ω2 a c => ω2 (a, c)
        invFun := fun f ac => f ac.1 ac.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hre : (∑ ω2 : Fin n × Fin n → Bool,
        if ε * (n : ℝ) * p / K ≤ ((setAK ω2 ω3 p K).card : ℝ)
        then matWeight p ω2 else 0) =
      ∑ f : Fin n → Fin n → Bool,
        if ε * (n : ℝ) * p / K ≤ ∑ a : Fin n,
            (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)
             then (1 : ℝ) else 0)
        then prodWeight (fun _ : Fin n => rowWeight p) f else 0 := by
      refine Fintype.sum_equiv e _ _ ?_
      intro ω2
      have hc : ((setAK ω2 ω3 p K).card : ℝ) = ∑ a : Fin n,
          (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
              K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => e ω2 a c = true ∧ ω3 (b, c) = true).card : ℝ)
           then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]; congr 1
      have hw : matWeight p ω2 = prodWeight (fun _ : Fin n => rowWeight p) (e ω2) := rfl
      rw [hc, hw]
    rw [hre]
    let r : ℝ := ε * (n : ℝ) * p / K
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hμ_nn : ∀ (_a : Fin n) (v : Fin n → Bool), 0 ≤ rowWeight p v :=
      fun _ v => rowWeight_nonneg hp0.le hp1.le v
    have hμ_sum : ∀ (_a : Fin n), ∑ v : Fin n → Bool, rowWeight p v = 1 :=
      fun _ => sum_rowWeight_eq_one p
    have hrow : ∀ (_a : Fin n),
        (∑ v : Fin n → Bool,
          if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
              K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ)
          then rowWeight p v else 0) ≤ q :=
      fun _ => cl2_AK_row_prob hp0 hp1 hK_ge_t ω3
    by_cases hr1 : r < 1
    · have hle_u : (∑ f : Fin n → Fin n → Bool,
          if r ≤ ∑ a : Fin n,
              (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                  K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)
               then (1 : ℝ) else 0)
          then prodWeight (fun _ : Fin n => rowWeight p) f else 0) ≤
          (∑ f : Fin n → Fin n → Bool,
          if 1 ≤ ∑ a : Fin n,
              (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                  K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)
               then (1 : ℝ) else 0)
          then prodWeight (fun _ : Fin n => rowWeight p) f else 0) := by
        apply Finset.sum_le_sum; intro f _
        by_cases hf : r ≤ ∑ a : Fin n,
            (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)
             then (1 : ℝ) else 0)
        · have hge1 : 1 ≤ ∑ a : Fin n,
              (if ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                  K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)
               then (1 : ℝ) else 0) := by
            rw [Finset.sum_boole] at hf ⊢
            have hpos : 0 < (Finset.univ.filter fun a : Fin n =>
                ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
                  K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => f a c = true ∧ ω3 (b, c) = true).card : ℝ)).card := by
              by_contra h0; have h0' := Nat.eq_zero_of_not_pos h0; rw [h0'] at hf; simp at hf; linarith
            exact_mod_cast hpos
          simp only [hf, hge1, ↓reduceIte, le_rfl]
        · simp only [hf, ↓reduceIte]; split_ifs
          · exact prodWeight_nonneg _ hμ_nn f
          · exact le_rfl
      have hu := prodWeight_union_one (fun _ : Fin n => rowWeight p) hμ_nn hμ_sum
        (fun _ v => ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
          K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ))
        q hrow
      simp only [Fintype.card_fin] at hu
      have hnq_le : (n : ℝ) * q ≤ Real.exp 1 * (n : ℝ) * q := by
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        nlinarith [mul_nonneg hn_pos.le hq_pos.le]
      refine le_trans (le_trans hle_u hu) (le_trans (le_trans hnq_le henq_le) (Real.exp_le_exp.mpr ?_))
      have h1 : r * (K * (n : ℝ) * p * t) = ε * (n : ℝ) ^ 2 * p ^ 2 * t := by
        dsimp only [r]; field_simp [ne_of_gt hK_pos]
      have h2 : r * (K * (n : ℝ) * p * t) ≤ 1 * (K * (n : ℝ) * p * t) :=
        mul_le_mul_of_nonneg_right hr1.le (by positivity)
      linarith
    · have hr_ge1 : 1 ≤ r := not_lt.mp hr1
      have hnq_lt : (Fintype.card (Fin n) : ℝ) * q < r := by
        simp only [Fintype.card_fin]
        have h1 : (n : ℝ) * q ≤ Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) := by
          have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          have : (n : ℝ) * q ≤ Real.exp 1 * (n : ℝ) * q := by nlinarith [mul_nonneg hn_pos.le hq_pos.le]
          exact le_trans this henq_le
        have h2 : Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) < 1 := by
          rw [Real.exp_lt_one_iff]; nlinarith
        linarith
      have hch := prodWeight_ind_chernoff_abs (fun _ : Fin n => rowWeight p) hμ_nn hμ_sum
        (fun _ v => ∃ b : Fin n, (Audit.A3378.degTo ω3 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
          K * (n : ℝ) * p ≤ ((Finset.univ.filter fun c : Fin n => v c = true ∧ ω3 (b, c) = true).card : ℝ))
        q r hq_pos hnq_lt hrow
      simp only [Fintype.card_fin] at hch
      have hbase : Real.exp 1 * (n : ℝ) * q / r ≤ Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) := by
        calc Real.exp 1 * (n : ℝ) * q / r
            ≤ Real.exp 1 * (n : ℝ) * q / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hr_ge1
          _ = Real.exp 1 * (n : ℝ) * q := by ring
          _ ≤ Real.exp (-(1 / 4) * K * (n : ℝ) * p * t) := henq_le
      have hpow := Real.rpow_le_rpow (by positivity) hbase hr_pos.le
      rw [← Real.exp_mul] at hpow
      have hexp_eq : -(1 / 4) * K * (n : ℝ) * p * t * r = -(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t := by
        dsimp only [r]; field_simp [ne_of_gt hK_pos]
      rw [hexp_eq] at hpow
      exact le_trans hch hpow
  calc (∑ ω1, ∑ ω2, ∑ ω3,
        if ε * (n : ℝ) * p / K ≤ ((setAK ω2 ω3 p K).card : ℝ)
        then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0)
      = (∑ ω1, matWeight p ω1) * ∑ ω3, matWeight p ω3 *
          ∑ ω2, (if ε * (n : ℝ) * p / K ≤ ((setAK ω2 ω3 p K).card : ℝ) then matWeight p ω2 else 0) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ω1 _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω3 _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω2 _
        split_ifs <;> ring
    _ = ∑ ω3, matWeight p ω3 *
          ∑ ω2, (if ε * (n : ℝ) * p / K ≤ ((setAK ω2 ω3 p K).card : ℝ) then matWeight p ω2 else 0) := by
        rw [sum_matWeight_eq_one, one_mul]
    _ ≤ ∑ ω3, matWeight p ω3 * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
        Finset.sum_le_sum (fun ω3 _ => mul_le_mul_of_nonneg_left (hcond ω3) (matWeight_nonneg hp0.le hp1.le ω3))
    _ = Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
        rw [← Finset.sum_mul, sum_matWeight_eq_one, one_mul]

lemma cl2_BK_bound {n : ℕ} {p ε K : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hK_ge : 40 / min (Real.log (1 / p)) ((n : ℝ) * p) ≤ K) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if ε * (n : ℝ) * p / K ≤ ((setBK ω.2.1 ω.2.2 p K).card : ℝ)
      then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  have hswap := sum_triWeight_swapAB (n := n) p (fun ω =>
    if ε * (n : ℝ) * p / K ≤ ((setAK ω.2.1 ω.2.2 p K).card : ℝ) then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul] at hswap
  have heq : (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if ε * (n : ℝ) * p / K ≤ ((setBK ω.2.1 ω.2.2 p K).card : ℝ)
      then Audit.A3378.triWeight p ω else 0) =
      (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if ε * (n : ℝ) * p / K ≤ ((setAK ω.2.1 ω.2.2 p K).card : ℝ)
      then Audit.A3378.triWeight p ω else 0) := by
    rw [← hswap]
    apply Finset.sum_congr rfl; intro ω _
    have hs : setAK ω.2.2 ω.2.1 p K = setBK ω.2.1 ω.2.2 p K := by
      unfold setAK setBK commonDeg
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply exists_congr; intro a
      have hc : (Finset.univ.filter fun c : Fin n => ω.2.2 (b, c) = true ∧ ω.2.1 (a, c) = true) =
          (Finset.univ.filter fun c : Fin n => ω.2.1 (a, c) = true ∧ ω.2.2 (b, c) = true) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hc]
    rw [hs]
  rw [heq]
  exact cl2_AK_bound hn hp0 hp1 hε0 hnp_log hK_ge

lemma cl2_edges_AJ_BJ_bound {n : ℕ} {p ε J : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hJ_ge : 40 / Real.log (1 / p) ≤ J)
    (ω2 ω3 : Fin n × Fin n → Bool)
    (hA : ((setAK ω2 ω3 p J).card : ℝ) ≤ ε * (n : ℝ) * p / J)
    (hB : ((setBK ω2 ω3 p J).card : ℝ) ≤ ε * (n : ℝ) * p / J) :
    (∑ ω1 : Fin n × Fin n → Bool,
      if ε * (n : ℝ) ^ 2 * p ^ 2 ≤
          (((setAK ω2 ω3 p J ×ˢ setBK ω2 ω3 p J).filter fun ab => ω1 ab = true).card : ℝ)
      then matWeight p ω1 else 0) ≤
      Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hJ_pos : 0 < J := lt_of_lt_of_le (div_pos (by norm_num) ht_pos) hJ_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let S : Finset (Fin n × Fin n) := setAK ω2 ω3 p J ×ˢ setBK ω2 ω3 p J
  have hS_le : (S.card : ℝ) ≤ (ε * (n : ℝ) * p / J) ^ 2 := by
    dsimp only [S]
    rw [Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
  have hr_pos : 0 < ε * (n : ℝ) ^ 2 * p ^ 2 := by positivity
  have hbase_le : Real.exp 1 * (S.card : ℝ) * p / (ε * (n : ℝ) ^ 2 * p ^ 2) ≤ (ε / 100) * p ^ ((1 : ℝ) / 2) := by
    have h15 := Audit.A3378.prove_claim_15 (1 / 2) p (by norm_num) hp0 hp1.le
    have hJ2 : 1600 / t ^ 2 ≤ J ^ 2 := by
      have := pow_le_pow_left₀ (div_pos (by norm_num) ht_pos).le hJ_ge 2
      rw [div_pow] at this; norm_num at this; exact this
    have hinvJ2 : 1 / J ^ 2 ≤ t ^ 2 / 1600 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1600)]
      have := mul_le_mul_of_nonneg_left hJ2 (show (0 : ℝ) ≤ t ^ 2 by positivity)
      have hsimp : t ^ 2 * (1600 / t ^ 2) = 1600 := by field_simp [ne_of_gt ht_pos]
      linarith
    have hstep1 : Real.exp 1 * (S.card : ℝ) * p / (ε * (n : ℝ) ^ 2 * p ^ 2) ≤
        Real.exp 1 * ε * p / J ^ 2 := by
      calc Real.exp 1 * (S.card : ℝ) * p / (ε * (n : ℝ) ^ 2 * p ^ 2)
          ≤ Real.exp 1 * ((ε * (n : ℝ) * p / J) ^ 2) * p / (ε * (n : ℝ) ^ 2 * p ^ 2) := by
            apply div_le_div_of_nonneg_right _ hr_pos.le
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le (Real.exp_pos 1).le) hp0.le
            linarith
        _ = Real.exp 1 * ε * p / J ^ 2 := by
            field_simp [ne_of_gt hε0, ne_of_gt hn_pos, ne_of_gt hp0, ne_of_gt hJ_pos]
    have hstep2 : Real.exp 1 * ε * p / J ^ 2 ≤
        (Real.exp 1 * ε / 1600) * p ^ ((1 : ℝ) / 2) * (p ^ ((1 : ℝ) / 2) * t ^ 2) := by
      have hp_eq : p = p ^ ((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hp0]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hinvJ2 (show (0 : ℝ) ≤ Real.exp 1 * ε * p by positivity)
      have hl : Real.exp 1 * ε * p * (1 / J ^ 2) = Real.exp 1 * ε * p / J ^ 2 := by ring
      have hr : Real.exp 1 * ε * p * (t ^ 2 / 1600) =
          (Real.exp 1 * ε / 1600) * p ^ ((1 : ℝ) / 2) * (p ^ ((1 : ℝ) / 2) * t ^ 2) := by
        conv_lhs => rw [hp_eq]
        ring
      linarith
    have hstep3 : (Real.exp 1 * ε / 1600) * p ^ ((1 : ℝ) / 2) * (p ^ ((1 : ℝ) / 2) * t ^ 2) ≤
        (Real.exp 1 * ε / 1600) * p ^ ((1 : ℝ) / 2) * (4 * ((Real.exp 1 * (1 / 2)) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left h15 (by positivity)
    have hstep4 : (Real.exp 1 * ε / 1600) * p ^ ((1 : ℝ) / 2) * (4 * ((Real.exp 1 * (1 / 2)) ^ 2)⁻¹) =
        (ε / (100 * Real.exp 1)) * p ^ ((1 : ℝ) / 2) := by
      field_simp [ne_of_gt (Real.exp_pos 1)]; ring
    have hstep5 : (ε / (100 * Real.exp 1)) * p ^ ((1 : ℝ) / 2) ≤ (ε / 100) * p ^ ((1 : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp0.le _)
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
    linarith
  have hS_lt : (S.card : ℝ) * p < ε * (n : ℝ) ^ 2 * p ^ 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp_half : p ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by norm_num)
    have hdiv : Real.exp 1 * (S.card : ℝ) * p / (ε * (n : ℝ) ^ 2 * p ^ 2) ≤ 1 := by
      have : (ε / 100) * p ^ ((1 : ℝ) / 2) ≤ 1 := by nlinarith [Real.rpow_nonneg hp0.le ((1 : ℝ) / 2)]
      linarith
    have hmul := (div_le_one hr_pos).mp hdiv
    nlinarith [show (0 : ℝ) ≤ (S.card : ℝ) * p by positivity]
  simp_rw [matWeight_eq_prodWeight]
  have hch := bernoulli_subset_chernoff_abs hp0 hp1.le S hS_lt
  have hbase_p : Real.exp 1 * (S.card : ℝ) * p / (ε * (n : ℝ) ^ 2 * p ^ 2) ≤ p ^ ((1 : ℝ) / 2) :=
    le_trans hbase_le (by nlinarith [Real.rpow_nonneg hp0.le ((1 : ℝ) / 2)])
  have hpow := Real.rpow_le_rpow (by positivity) hbase_p hr_pos.le
  rw [← Real.rpow_mul hp0.le] at hpow
  have hexp : p ^ ((1 : ℝ) / 2 * (ε * (n : ℝ) ^ 2 * p ^ 2)) =
      Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    have hlog : Real.log p = -t := by dsimp only [t]; rw [one_div, Real.log_inv, neg_neg]
    rw [hlog]; ring
  rw [hexp] at hpow
  exact le_trans hch hpow

lemma cl2_det {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool))
    (hA : ∀ i ∈ Finset.range n,
      ((setAK ω.2.1 ω.2.2 p (max 1 (40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (2 : ℝ) ^ i)).card : ℝ) <
        ε * (n : ℝ) * p / (max 1 (40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (2 : ℝ) ^ i))
    (hB : ∀ i ∈ Finset.range n,
      ((setBK ω.2.1 ω.2.2 p (max 1 (40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (2 : ℝ) ^ i)).card : ℝ) <
        ε * (n : ℝ) * p / (max 1 (40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (2 : ℝ) ^ i))
    (hEdge_lt : (((setAK ω.2.1 ω.2.2 p (40 / min (Real.log (1 / p)) ((n : ℝ) * p)) ×ˢ
        setBK ω.2.1 ω.2.2 p (40 / min (Real.log (1 / p)) ((n : ℝ) * p))).filter fun ab => ω.1 ab = true).card : ℝ) <
        ε * (n : ℝ) ^ 2 * p ^ 2) :
    T2 ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) ((40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (n : ℝ) * p) ≤
      α * (n : ℝ) ^ 3 * p ^ 3 := by
  classical
  have hε0 : 0 < ε := by linarith
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s : ℝ := min t ((n : ℝ) * p)
  have hs_pos : 0 < s := lt_min ht_pos (by positivity)
  let J : ℝ := 40 / s
  let Kstart : ℝ := max 1 J
  have hKs_ge1 : 1 ≤ Kstart := le_max_left 1 J
  let Lseq : ℕ → ℝ := fun i => Kstart * (2 : ℝ) ^ i
  have hLseq_ge1 : ∀ i : ℕ, 1 ≤ Lseq i := fun i => by
    dsimp only [Lseq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hLn_gt : (n : ℝ) < Lseq n * (n : ℝ) * p := by
    have hlog4 : 4 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he4 : Real.exp 4 ≤ 100 := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        norm_num at this; linarith
      have := Real.log_le_log (Real.exp_pos 4) (le_trans he4 h100)
      rwa [Real.log_exp] at this
    have hnp1 : 1 ≤ (n : ℝ) * p := by linarith
    have h2n : (n : ℝ) ^ 2 < (2 : ℝ) ^ n := two_pow_gt_sq (by omega)
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by nlinarith
    have h2 : (n : ℝ) < Kstart * (2 : ℝ) ^ n := by nlinarith
    dsimp only [Lseq]
    nlinarith [show (0 : ℝ) < Kstart * (2 : ℝ) ^ n by positivity]
  let T2_lo : ℝ := ∑ a : Fin n, ∑ b : Fin n,
    if a ∈ setAK ω.2.1 ω.2.2 p J ∧ b ∈ setBK ω.2.1 ω.2.2 p J ∧ ω.1 (a, b) = true
    then (n : ℝ) * p else 0
  let T2_hi : ℝ := ∑ i ∈ Finset.range n, ∑ a ∈ setAK ω.2.1 ω.2.2 p (Lseq i),
    ∑ _b ∈ setBK ω.2.1 ω.2.2 p (Lseq i), 2 * Lseq i * (n : ℝ) * p
  have hpw : T2 ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) (J * (n : ℝ) * p) ≤ T2_lo + T2_hi := by
    have hhi_eq : T2_hi = ∑ a : Fin n, ∑ b : Fin n, ∑ i ∈ Finset.range n,
        if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
        then 2 * Lseq i * (n : ℝ) * p else 0 := by
      dsimp only [T2_hi]
      have h1 : ∀ i ∈ Finset.range n,
          ∑ a ∈ setAK ω.2.1 ω.2.2 p (Lseq i), ∑ _b ∈ setBK ω.2.1 ω.2.2 p (Lseq i), 2 * Lseq i * (n : ℝ) * p =
          ∑ a : Fin n, ∑ b : Fin n,
            if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
            then 2 * Lseq i * (n : ℝ) * p else 0 := by
        intro i _
        symm
        have hf1 : ∀ a : Fin n,
            (∑ b : Fin n, if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
              then 2 * Lseq i * (n : ℝ) * p else 0) =
            if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) then
              ∑ _b ∈ setBK ω.2.1 ω.2.2 p (Lseq i), 2 * Lseq i * (n : ℝ) * p else 0 := by
          intro a
          by_cases ha : a ∈ setAK ω.2.1 ω.2.2 p (Lseq i)
          · simp only [ha, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext b; simp
          · simp [ha]
        simp_rw [hf1]
        rw [← Finset.sum_filter]
        congr 1; ext a; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    rw [hhi_eq]
    unfold T2
    dsimp only [T2_lo]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    by_cases hcond : ((max (Audit.A3378.degTo ω.1 a) (Audit.A3378.degTo ω.2.1 a) : ℕ) : ℝ) <
          p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
        ((max (Audit.A3378.degFrom ω.1 b) (Audit.A3378.degTo ω.2.2 b) : ℕ) : ℝ) <
          p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p ∧
        J * (n : ℝ) * p < (commonDeg ω.2.1 ω.2.2 a b : ℝ) ∧ ω.1 (a, b) = true
    · simp only [hcond]
      rcases hcond with ⟨ha_deg, hb_deg, hd_gt, hab⟩
      have ha_c : (Audit.A3378.degTo ω.2.1 a : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) ha_deg
      have hb_c : (Audit.A3378.degTo ω.2.2 b : ℝ) < p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hb_deg
      by_cases hlow : (commonDeg ω.2.1 ω.2.2 a b : ℝ) < Kstart * (n : ℝ) * p
      · have hK_eq1 : Kstart = 1 := by
          by_cases hJ1 : J ≤ 1
          · exact max_eq_left hJ1
          · have hmax : Kstart = J := max_eq_right (le_of_not_ge hJ1)
            rw [hmax] at hlow; linarith
        have haJ : a ∈ setAK ω.2.1 ω.2.2 p J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨b, hb_c, hd_gt.le⟩⟩
        have hbJ : b ∈ setBK ω.2.1 ω.2.2 p J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨a, ha_c, hd_gt.le⟩⟩
        have h2 : 0 ≤ ∑ i ∈ Finset.range n,
            if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
            then 2 * Lseq i * (n : ℝ) * p else 0 := by
          apply Finset.sum_nonneg; intro i _; split_ifs
          · have : 0 < Lseq i := lt_of_lt_of_le one_pos (hLseq_ge1 i); positivity
          · exact le_rfl
        rw [hK_eq1, one_mul] at hlow
        simp only [haJ, hbJ, and_self, ↓reduceIte]
        linarith
      · have hd_ge : Kstart * (n : ℝ) * p ≤ (commonDeg ω.2.1 ω.2.2 a b : ℝ) := not_lt.mp hlow
        have hd_le_n : (commonDeg ω.2.1 ω.2.2 a b : ℝ) ≤ (n : ℝ) := by
          have : commonDeg ω.2.1 ω.2.2 a b ≤ n := by
            unfold commonDeg; exact le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast this
        have hd_lt : (commonDeg ω.2.1 ω.2.2 a b : ℝ) < (Kstart * (n : ℝ) * p) * (2 : ℝ) ^ n := by
          have : (Kstart * (n : ℝ) * p) * (2 : ℝ) ^ n = Lseq n * (n : ℝ) * p := by dsimp only [Lseq]; ring
          linarith
        obtain ⟨i0, hi0_mem, hi0_lo, hi0_hi⟩ :=
          dyadic_cover (by positivity : (0 : ℝ) < Kstart * (n : ℝ) * p) hd_ge hd_lt
        have hi0_lo' : Lseq i0 * (n : ℝ) * p ≤ (commonDeg ω.2.1 ω.2.2 a b : ℝ) := by
          dsimp only [Lseq]; linarith
        have hi0_hi' : (commonDeg ω.2.1 ω.2.2 a b : ℝ) < 2 * Lseq i0 * (n : ℝ) * p := by
          dsimp only [Lseq]; linarith
        have haL : a ∈ setAK ω.2.1 ω.2.2 p (Lseq i0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨b, hb_c, hi0_lo'⟩⟩
        have hbL : b ∈ setBK ω.2.1 ω.2.2 p (Lseq i0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨a, ha_c, hi0_lo'⟩⟩
        have h1 : 0 ≤ (if a ∈ setAK ω.2.1 ω.2.2 p J ∧ b ∈ setBK ω.2.1 ω.2.2 p J ∧ True
            then (n : ℝ) * p else 0) := by split_ifs <;> positivity
        have h2 : 2 * Lseq i0 * (n : ℝ) * p ≤ ∑ i ∈ Finset.range n,
            if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
            then 2 * Lseq i * (n : ℝ) * p else 0 := by
          calc 2 * Lseq i0 * (n : ℝ) * p
              = if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i0) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i0)
                then 2 * Lseq i0 * (n : ℝ) * p else 0 := by simp [haL, hbL]
            _ ≤ ∑ i ∈ Finset.range n,
                if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
                then 2 * Lseq i * (n : ℝ) * p else 0 :=
                Finset.single_le_sum (f := fun i =>
                  if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
                  then 2 * Lseq i * (n : ℝ) * p else 0)
                  (fun i _ => by
                    split_ifs
                    · have : 0 < Lseq i := lt_of_lt_of_le one_pos (hLseq_ge1 i); positivity
                    · exact le_rfl) hi0_mem
        simp only [and_self, ↓reduceIte]
        calc (commonDeg ω.2.1 ω.2.2 a b : ℝ)
            ≤ 2 * Lseq i0 * (n : ℝ) * p := hi0_hi'.le
          _ ≤ 0 + ∑ i ∈ Finset.range n,
                if a ∈ setAK ω.2.1 ω.2.2 p (Lseq i) ∧ b ∈ setBK ω.2.1 ω.2.2 p (Lseq i)
                then 2 * Lseq i * (n : ℝ) * p else 0 := by linarith
          _ ≤ _ := add_le_add h1 le_rfl
    · simp only [hcond, ↓reduceIte]
      apply add_nonneg
      · split_ifs <;> positivity
      · apply Finset.sum_nonneg; intro i _; split_ifs
        · have : 0 < Lseq i := lt_of_lt_of_le one_pos (hLseq_ge1 i); positivity
        · exact le_rfl
  have hlo_le : T2_lo ≤ ε * (n : ℝ) ^ 3 * p ^ 3 := by
    have heq_lo : T2_lo = (((setAK ω.2.1 ω.2.2 p J ×ˢ setBK ω.2.1 ω.2.2 p J).filter fun ab => ω.1 ab = true).card : ℝ) * ((n : ℝ) * p) := by
      dsimp only [T2_lo]
      rw [← Fintype.sum_prod_type (f := fun ab : Fin n × Fin n =>
        if ab.1 ∈ setAK ω.2.1 ω.2.2 p J ∧ ab.2 ∈ setBK ω.2.1 ω.2.2 p J ∧ ω.1 ab = true then (n : ℝ) * p else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun ab : Fin n × Fin n =>
          ab.1 ∈ setAK ω.2.1 ω.2.2 p J ∧ ab.2 ∈ setBK ω.2.1 ω.2.2 p J ∧ ω.1 ab = true) =
          ((setAK ω.2.1 ω.2.2 p J ×ˢ setBK ω.2.1 ω.2.2 p J).filter fun ab => ω.1 ab = true) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        tauto
      rw [hset]
    rw [heq_lo]
    have hmul := mul_le_mul_of_nonneg_right hEdge_lt.le (by positivity : (0 : ℝ) ≤ (n : ℝ) * p)
    linarith
  have hhi_le : T2_hi ≤ 4 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
    dsimp only [T2_hi]
    have hterm : ∀ i ∈ Finset.range n,
        (∑ _a ∈ setAK ω.2.1 ω.2.2 p (Lseq i), ∑ _b ∈ setBK ω.2.1 ω.2.2 p (Lseq i), 2 * Lseq i * (n : ℝ) * p) ≤
          (2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 / Kstart) / (2 : ℝ) ^ i := by
      intro i hi
      have hLi_pos : 0 < Lseq i := lt_of_lt_of_le one_pos (hLseq_ge1 i)
      have hAi : ((setAK ω.2.1 ω.2.2 p (Lseq i)).card : ℝ) ≤ ε * (n : ℝ) * p / Lseq i := (hA i hi).le
      have hBi : ((setBK ω.2.1 ω.2.2 p (Lseq i)).card : ℝ) ≤ ε * (n : ℝ) * p / Lseq i := (hB i hi).le
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul hAi hBi (Nat.cast_nonneg _) (by positivity))
        (show (0 : ℝ) ≤ 2 * Lseq i * (n : ℝ) * p by positivity)
      have hsimp : (ε * (n : ℝ) * p / Lseq i) * (ε * (n : ℝ) * p / Lseq i) * (2 * Lseq i * (n : ℝ) * p) =
          (2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 / Kstart) / (2 : ℝ) ^ i := by
        dsimp only [Lseq]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < Kstart)]
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have hg := geom_sum_half_le (2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 / Kstart) (by positivity) n
    have hdiv1 : 2 * (2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 / Kstart) ≤ 4 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 := by
      have : 2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 / Kstart ≤ 2 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 :=
        div_le_self (by positivity) hKs_ge1
      linarith
    linarith
  have hcoeff : ε + 4 * ε ^ 2 ≤ α := by rw [hε_eq]; nlinarith
  have hbd : (ε + 4 * ε ^ 2) * (n : ℝ) ^ 3 * p ^ 3 ≤ α * (n : ℝ) ^ 3 * p ^ 3 := by
    have := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 3 by positivity)
    linarith
  linarith

lemma cl2_bound {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if α * (n : ℝ) ^ 3 * p ^ 3 <
          T2 ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) ((40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) ≤
      (2 * (n : ℝ) + 3) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 / 100 := by linarith
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  let s : ℝ := min t ((n : ℝ) * p)
  have hs_pos : 0 < s := lt_min ht_pos (by positivity)
  let J : ℝ := 40 / s
  have hJ_pos : 0 < J := div_pos (by norm_num) hs_pos
  have hJ_ge_t : 40 / t ≤ J := div_le_div_of_nonneg_left (by norm_num) hs_pos (min_le_left _ _)
  let Kstart : ℝ := max 1 J
  have hKs_geJ : J ≤ Kstart := le_max_right 1 J
  let Lseq : ℕ → ℝ := fun i => Kstart * (2 : ℝ) ^ i
  have hLseq_geJ : ∀ i : ℕ, J ≤ Lseq i := fun i => by
    dsimp only [Lseq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  let BadA : ℕ → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun i ω => ε * (n : ℝ) * p / Lseq i ≤ ((setAK ω.2.1 ω.2.2 p (Lseq i)).card : ℝ)
  let BadB : ℕ → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun i ω => ε * (n : ℝ) * p / Lseq i ≤ ((setBK ω.2.1 ω.2.2 p (Lseq i)).card : ℝ)
  let BadAJ : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun ω => ε * (n : ℝ) * p / J ≤ ((setAK ω.2.1 ω.2.2 p J).card : ℝ)
  let BadBJ : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun ω => ε * (n : ℝ) * p / J ≤ ((setBK ω.2.1 ω.2.2 p J).card : ℝ)
  let BadEdge : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun ω => ¬ BadAJ ω ∧ ¬ BadBJ ω ∧
      ε * (n : ℝ) ^ 2 * p ^ 2 ≤
        (((setAK ω.2.1 ω.2.2 p J ×ˢ setBK ω.2.1 ω.2.2 p J).filter fun ab => ω.1 ab = true).card : ℝ)
  have hdet : ∀ ω,
      α * (n : ℝ) ^ 3 * p ^ 3 < T2 ω (p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p) (J * (n : ℝ) * p) →
      (∃ i ∈ Finset.range n, BadA i ω) ∨ (∃ i ∈ Finset.range n, BadB i ω) ∨
      BadAJ ω ∨ BadBJ ω ∨ BadEdge ω := by
    intro ω hT
    by_contra hgood
    dsimp only [BadA, BadB, BadAJ, BadBJ, BadEdge] at hgood
    push Not at hgood
    rcases hgood with ⟨hA, hB, hAJ, hBJ, hE⟩
    have hle := cl2_det hn hp0 hp1 hα0 hα1 hε_eq hnp_log ω hA hB (hE hAJ hBJ)
    linarith
  have hmono := triProb_mono hp0.le hp1.le _ _ hdet
  have hu1 := triProb_union hp0.le hp1.le (fun ω => ∃ i ∈ Finset.range n, BadA i ω)
    (fun ω => (∃ i ∈ Finset.range n, BadB i ω) ∨ BadAJ ω ∨ BadBJ ω ∨ BadEdge ω)
  have hu2 := triProb_union hp0.le hp1.le (fun ω => ∃ i ∈ Finset.range n, BadB i ω)
    (fun ω => BadAJ ω ∨ BadBJ ω ∨ BadEdge ω)
  have hu3 := triProb_union hp0.le hp1.le BadAJ (fun ω => BadBJ ω ∨ BadEdge ω)
  have hu4 := triProb_union hp0.le hp1.le BadBJ BadEdge
  have hPA : (∑ ω, if ∃ i ∈ Finset.range n, BadA i ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    refine le_trans (triProb_finset_union hp0.le hp1.le (Finset.range n) BadA) ?_
    calc (∑ i ∈ Finset.range n, ∑ ω, if BadA i ω then Audit.A3378.triWeight p ω else 0)
        ≤ ∑ _i ∈ Finset.range n, Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
          Finset.sum_le_sum (fun i _ => cl2_AK_bound hn hp0 hp1 hε0 hnp_log (hLseq_geJ i))
      _ = (n : ℝ) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by simp
  have hPB : (∑ ω, if ∃ i ∈ Finset.range n, BadB i ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    refine le_trans (triProb_finset_union hp0.le hp1.le (Finset.range n) BadB) ?_
    calc (∑ i ∈ Finset.range n, ∑ ω, if BadB i ω then Audit.A3378.triWeight p ω else 0)
        ≤ ∑ _i ∈ Finset.range n, Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
          Finset.sum_le_sum (fun i _ => cl2_BK_bound hn hp0 hp1 hε0 hnp_log (hLseq_geJ i))
      _ = (n : ℝ) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by simp
  have hPAJ : (∑ ω, if BadAJ ω then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
    cl2_AK_bound hn hp0 hp1 hε0 hnp_log le_rfl
  have hPBJ : (∑ ω, if BadBJ ω then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
    cl2_BK_bound hn hp0 hp1 hε0 hnp_log le_rfl
  have hPE : (∑ ω, if BadEdge ω then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
    have hcond : ∀ ω2 ω3 : Fin n × Fin n → Bool,
        (∑ ω1 : Fin n × Fin n → Bool,
          if BadEdge (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) ≤
        matWeight p ω2 * matWeight p ω3 * Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
      intro ω2 ω3
      by_cases hAB : ((setAK ω2 ω3 p J).card : ℝ) < ε * (n : ℝ) * p / J ∧
          ((setBK ω2 ω3 p J).card : ℝ) < ε * (n : ℝ) * p / J
      · have heq : ∀ ω1, BadEdge (ω1, ω2, ω3) ↔
            ε * (n : ℝ) ^ 2 * p ^ 2 ≤
              (((setAK ω2 ω3 p J ×ˢ setBK ω2 ω3 p J).filter fun ab => ω1 ab = true).card : ℝ) := by
          intro ω1; dsimp only [BadEdge, BadAJ, BadBJ]
          simp [not_le.mpr hAB.1, not_le.mpr hAB.2]
        simp_rw [heq]
        have hpull : (∑ ω1 : Fin n × Fin n → Bool,
            if ε * (n : ℝ) ^ 2 * p ^ 2 ≤
                (((setAK ω2 ω3 p J ×ˢ setBK ω2 ω3 p J).filter fun ab => ω1 ab = true).card : ℝ)
            then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
          matWeight p ω2 * matWeight p ω3 *
            ∑ ω1 : Fin n × Fin n → Bool,
              if ε * (n : ℝ) ^ 2 * p ^ 2 ≤
                  (((setAK ω2 ω3 p J ×ˢ setBK ω2 ω3 p J).filter fun ab => ω1 ab = true).card : ℝ)
              then matWeight p ω1 else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω1 _; split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left
          (cl2_edges_AJ_BJ_bound hn hp0 hp1 hε0 hε1 hJ_ge_t ω2 ω3 hAB.1.le hAB.2.le)
          (mul_nonneg (matWeight_nonneg hp0.le hp1.le ω2) (matWeight_nonneg hp0.le hp1.le ω3))
      · have hnone : ∀ ω1, ¬ BadEdge (ω1, ω2, ω3) := by
          intro ω1 ⟨h1, h2, _⟩
          exact hAB ⟨not_le.mp h1, not_le.mp h2⟩
        simp_rw [hnone]
        simp only [↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (matWeight_nonneg hp0.le hp1.le ω2) (matWeight_nonneg hp0.le hp1.le ω3))
          (Real.exp_pos _).le
    have hreord : (∑ ω1, ∑ ω2, ∑ ω3,
        if BadEdge (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
        ∑ ω2, ∑ ω3, ∑ ω1,
        if BadEdge (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω2 _
      exact Finset.sum_comm
    rw [hreord]
    have hbound1 : (∑ ω2, ∑ ω3, ∑ ω1,
        if BadEdge (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) ≤
        Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
      calc _ ≤ ∑ ω2, ∑ ω3, matWeight p ω2 * matWeight p ω3 *
                Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) :=
            Finset.sum_le_sum (fun ω2 _ => Finset.sum_le_sum (fun ω3 _ => hcond ω2 ω3))
        _ = Real.exp (-(1 / 2) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_matWeight_eq_one, mul_one, sum_matWeight_eq_one, one_mul]
    exact le_trans hbound1 (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 * p ^ 2 * t by positivity]))
  linarith

/- Part 4C: Claim 3 (Low common-degree pairs via weighted Bernoulli tail) -/

lemma cl3_sum_d2c_det {n : ℕ} {p ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool))
    (hDeg : ∀ i ∈ Finset.range n,
      (Audit.A3378.badCount ω 2 ((1 + ε) * (2 : ℝ) ^ i) p : ℝ) <
        Audit.A3378.rKfun (1 / 8) ε ((1 + ε) * (2 : ℝ) ^ i) n p) :
    (∑ c : Fin n, ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ^ 2) ≤
      (1 + 51 * ε) * (n : ℝ) ^ 3 * p ^ 2 := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1
  let Lseq : ℕ → ℝ := fun i => (1 + ε) * (2 : ℝ) ^ i
  have hLn_gt : (n : ℝ) < Lseq n * (n : ℝ) * p := by
    have hlog4 : 4 ≤ Real.log (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have he4 : Real.exp 4 ≤ 100 := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        norm_num at this; linarith
      have := Real.log_le_log (Real.exp_pos 4) (le_trans he4 h100)
      rwa [Real.log_exp] at this
    have hnp1 : 1 ≤ (n : ℝ) * p := by linarith
    have h2n : (n : ℝ) ^ 2 < (2 : ℝ) ^ n := two_pow_gt_sq (by omega)
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by nlinarith
    have h2 : (n : ℝ) < (1 + ε) * (2 : ℝ) ^ n := by nlinarith
    dsimp only [Lseq]
    nlinarith [show (0 : ℝ) < (1 + ε) * (2 : ℝ) ^ n by positivity]
  let C_shell : ℕ → Finset (Fin n) := fun i =>
    Finset.univ.filter fun c : Fin n =>
      Lseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ∧
      ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) < 2 * Lseq i * (n : ℝ) * p
  have hsplit : (∑ c : Fin n, ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ^ 2) ≤
      (1 + ε) ^ 2 * (n : ℝ) ^ 3 * p ^ 2 +
      ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
        ((C_shell i).card : ℝ) * (2 * Lseq i * (n : ℝ) * p) ^ 2 := by
    have hstep1 : (∑ c : Fin n, ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ^ 2) ≤
        (∑ _c : Fin n, ((1 + ε) * (n : ℝ) * p) ^ 2) +
        ∑ c : Fin n, ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
          if c ∈ C_shell i then (2 * Lseq i * (n : ℝ) * p) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro c _
      by_cases hc : (1 + ε) * (n : ℝ) * p ≤ ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ)
      · have hd_le_n : ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ≤ (n : ℝ) := by
          have h1 : Audit.A3378.degFrom ω.2.1 c ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
          have h2 : Audit.A3378.degFrom ω.2.2 c ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast max_le h1 h2
        have hd_lt : ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) <
            ((1 + ε) * (n : ℝ) * p) * (2 : ℝ) ^ n := by
          have : ((1 + ε) * (n : ℝ) * p) * (2 : ℝ) ^ n = Lseq n * (n : ℝ) * p := by dsimp only [Lseq]; ring
          linarith
        obtain ⟨i0, hi0_mem, hi0_lo, hi0_hi⟩ :=
          dyadic_cover (by positivity : (0 : ℝ) < (1 + ε) * (n : ℝ) * p) hc hd_lt
        have hi0_lo' : Lseq i0 * (n : ℝ) * p ≤ ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) := by
          dsimp only [Lseq]; linarith
        have hi0_hi' : ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) < 2 * Lseq i0 * (n : ℝ) * p := by
          dsimp only [Lseq]; linarith
        have hLi0_le : Lseq i0 ≤ 1 / p := by
          rw [le_div_iff₀ hp0]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          nlinarith
        have hc_mem : c ∈ C_shell i0 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hi0_lo', hi0_hi'⟩
        have hi0_flt : i0 ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p) :=
          Finset.mem_filter.mpr ⟨hi0_mem, hLi0_le⟩
        have hsq : ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ^ 2 ≤
            (2 * Lseq i0 * (n : ℝ) * p) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hi0_hi'.le 2
        have hsingle : (2 * Lseq i0 * (n : ℝ) * p) ^ 2 ≤
            ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
              if c ∈ C_shell i then (2 * Lseq i * (n : ℝ) * p) ^ 2 else 0 := by
          calc (2 * Lseq i0 * (n : ℝ) * p) ^ 2
              = if c ∈ C_shell i0 then (2 * Lseq i0 * (n : ℝ) * p) ^ 2 else 0 := by simp [hc_mem]
            _ ≤ _ := Finset.single_le_sum (f := fun i =>
                if c ∈ C_shell i then (2 * Lseq i * (n : ℝ) * p) ^ 2 else 0)
                (fun _ _ => by split_ifs <;> positivity) hi0_flt
        linarith [sq_nonneg ((1 + ε) * (n : ℝ) * p)]
      · have hsq : ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ) ^ 2 ≤
            ((1 + ε) * (n : ℝ) * p) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (not_le.mp hc).le 2
        have hnn : 0 ≤ ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
            if c ∈ C_shell i then (2 * Lseq i * (n : ℝ) * p) ^ 2 else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
        linarith
    refine le_trans hstep1 ?_
    have h1 : (∑ _c : Fin n, ((1 + ε) * (n : ℝ) * p) ^ 2) = (1 + ε) ^ 2 * (n : ℝ) ^ 3 * p ^ 2 := by
      simp; ring
    have h2 : (∑ c : Fin n, ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
        if c ∈ C_shell i then (2 * Lseq i * (n : ℝ) * p) ^ 2 else 0) =
        ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
          ((C_shell i).card : ℝ) * (2 * Lseq i * (n : ℝ) * p) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : Finset.univ.filter (fun c : Fin n => c ∈ C_shell i) = C_shell i := by ext c; simp
      rw [hset]
    rw [h1, h2]
  have hshell : ∀ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
      ((C_shell i).card : ℝ) * (2 * Lseq i * (n : ℝ) * p) ^ 2 ≤
        (12 * ε * (n : ℝ) ^ 3 * p ^ 2) / (4 : ℝ) ^ i +
        (if Lseq i ≤ p ^ (-(1 : ℝ) / 2) then 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * Lseq i else 0) +
        8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * Lseq i := by
    intro i hi
    have hi_mem : i ∈ Finset.range n := (Finset.mem_filter.mp hi).1
    have hLi_ge : 1 + ε ≤ Lseq i := by
      dsimp only [Lseq]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hLi_pos : 0 < Lseq i := by linarith
    have hC_le : ((C_shell i).card : ℝ) ≤ Audit.A3378.rKfun (1 / 8) ε (Lseq i) n p := by
      have hsub : C_shell i ⊆ Finset.univ.filter (fun c : Fin n =>
          Lseq i * (n : ℝ) * p ≤ ((max (Audit.A3378.degFrom ω.2.1 c) (Audit.A3378.degFrom ω.2.2 c) : ℕ) : ℝ)) :=
        fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2.1⟩
      have hc1 : ((C_shell i).card : ℝ) ≤ (Audit.A3378.badCount ω 2 (Lseq i) p : ℝ) := by
        have : (C_shell i).card ≤ Audit.A3378.badCount ω 2 (Lseq i) p := by
          unfold Audit.A3378.badCount; simpa using Finset.card_le_card hsub
        exact_mod_cast this
      linarith [hDeg i hi_mem]
    have hmul_C := mul_le_mul_of_nonneg_right hC_le (sq_nonneg (2 * Lseq i * (n : ℝ) * p))
    unfold Audit.A3378.rKfun at hmul_C
    by_cases hq : ((n : ℝ) ^ 2)⁻¹ < Audit.A3378.qKfun (1 / 8) ε (Lseq i) n p
    · simp only [hq, ↓reduceIte] at hmul_C
      have h1 : (3 * (n : ℝ) * ε / (Lseq i) ^ 4) * (2 * Lseq i * (n : ℝ) * p) ^ 2 =
          (12 * ε * (n : ℝ) ^ 3 * p ^ 2 / (1 + ε) ^ 2) / (4 : ℝ) ^ i := by
        dsimp only [Lseq]
        have h4 : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + ε)]
        rw [← h4]; ring
      have h2 : (12 * ε * (n : ℝ) ^ 3 * p ^ 2 / (1 + ε) ^ 2) / (4 : ℝ) ^ i ≤
          (12 * ε * (n : ℝ) ^ 3 * p ^ 2) / (4 : ℝ) ^ i := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact div_le_self (by positivity) (by nlinarith)
      have hnn1 : 0 ≤ (if Lseq i ≤ p ^ (-(1 : ℝ) / 2) then 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * Lseq i else 0) := by
        split_ifs <;> positivity
      have hnn2 : 0 ≤ 8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * Lseq i := by positivity
      linarith
    · simp only [hq, ↓reduceIte] at hmul_C
      have hnn0 : 0 ≤ (12 * ε * (n : ℝ) ^ 3 * p ^ 2) / (4 : ℝ) ^ i := by positivity
      by_cases hLhalf : Lseq i ≤ p ^ (-(1 : ℝ) / 2)
      · simp only [hLhalf, ↓reduceIte]
        have h16' : ε ^ 2 * (n : ℝ) * p * t / (Lseq i * Real.log (Lseq i)) ≤
            2 * ε * (n : ℝ) * p * t / Lseq i := by
          have hlog_ge : ε / 2 ≤ Real.log (Lseq i) := by
            have h1 : Real.log (1 + ε) ≤ Real.log (Lseq i) := Real.log_le_log (by linarith) hLi_ge
            have h2 : ε / (1 + ε) ≤ Real.log (1 + ε) := by
              have hx : (0 : ℝ) < (1 + ε)⁻¹ := by positivity
              have h := Real.log_le_sub_one_of_pos hx
              rw [Real.log_inv] at h
              have heq : ε / (1 + ε) = 1 - (1 + ε)⁻¹ := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + ε)]; ring
              linarith
            have h3 : ε / 2 ≤ ε / (1 + ε) := by
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < 1 + ε)]
              nlinarith
            linarith
          have hlog_pos : 0 < Real.log (Lseq i) := by linarith
          rw [div_le_div_iff₀ (mul_pos hLi_pos hlog_pos) hLi_pos]
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 * ε * (n : ℝ) * p * t * Lseq i by positivity)
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right h16' (sq_nonneg (2 * Lseq i * (n : ℝ) * p))
        have hsimp : (2 * ε * (n : ℝ) * p * t / Lseq i) * (2 * Lseq i * (n : ℝ) * p) ^ 2 =
            8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * Lseq i := by
          field_simp [ne_of_gt hLi_pos]; ring
        have hnn2 : 0 ≤ 8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * Lseq i := by positivity
        linarith
      · simp only [hLhalf, ↓reduceIte]
        have hLgt : p ^ (-(1 : ℝ) / 2) < Lseq i := not_le.mp hLhalf
        have hlog_gt : (1 / 2) * t < Real.log (Lseq i) := by
          have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hp0 _) hLgt
          have h2 : Real.log (p ^ (-(1 : ℝ) / 2)) = (1 / 2) * t := by
            dsimp only [t]
            rw [Real.log_rpow hp0, show Real.log (1 / p) = -Real.log p by rw [one_div, Real.log_inv]]; ring
          linarith
        have hlog_pos : 0 < Real.log (Lseq i) := Real.log_pos (by linarith)
        have hr_le : ε ^ 2 * (n : ℝ) * p * t / (Lseq i * Real.log (Lseq i)) ≤
            2 * ε ^ 2 * (n : ℝ) * p / Lseq i := by
          rw [div_le_div_iff₀ (mul_pos hLi_pos hlog_pos) hLi_pos]
          have hmul := mul_le_mul_of_nonneg_left hlog_gt.le (show (0 : ℝ) ≤ 2 * ε ^ 2 * (n : ℝ) * p * Lseq i by positivity)
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hr_le (sq_nonneg (2 * Lseq i * (n : ℝ) * p))
        have hsimp : (2 * ε ^ 2 * (n : ℝ) * p / Lseq i) * (2 * Lseq i * (n : ℝ) * p) ^ 2 =
            8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * Lseq i := by
          field_simp [ne_of_gt hLi_pos]; ring
        linarith
  refine le_trans hsplit ?_
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum hshell)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS1 : (∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
      (12 * ε * (n : ℝ) ^ 3 * p ^ 2) / (4 : ℝ) ^ i) ≤ 16 * ε * (n : ℝ) ^ 3 * p ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)) ?_
    have hg := geom_sum_quarter_le (12 * ε * (n : ℝ) ^ 3 * p ^ 2) (by positivity) n
    linarith
  have hS2 : (∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
      if Lseq i ≤ p ^ (-(1 : ℝ) / 2) then 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * Lseq i else 0) ≤
      16 * ε * (n : ℝ) ^ 3 * p ^ 2 := by
    have hsub : (∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
        if Lseq i ≤ p ^ (-(1 : ℝ) / 2) then 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * Lseq i else 0) ≤
        8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t *
          ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ p ^ (-(1 : ℝ) / 2)), Lseq i := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1.1, hi.2⟩
      · intro _ _ _; positivity
    have hgeom : ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ p ^ (-(1 : ℝ) / 2)), Lseq i ≤
        2 * p ^ (-(1 : ℝ) / 2) :=
      geom_sum_up_le (1 + ε) (p ^ (-(1 : ℝ) / 2)) (by linarith) (Real.rpow_nonneg hp0.le _) n
    have h14 := Audit.A3378.prove_claim_14 (1 / 2) p (by norm_num) hp0 hp1
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv1 : (Real.exp 1 * (1 / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpt1 : p ^ ((1 : ℝ) / 2) * t ≤ 1 := le_trans h14 hinv1
    have hmul := mul_le_mul_of_nonneg_left hgeom (show (0 : ℝ) ≤ 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t by positivity)
    have hsimp : 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * (2 * p ^ (-(1 : ℝ) / 2)) =
        16 * ε * (n : ℝ) ^ 3 * p ^ 2 * (p ^ ((1 : ℝ) / 2) * t) := by
      have hp_eq : p * p ^ (-(1 : ℝ) / 2) = p ^ ((1 : ℝ) / 2) := by
        calc p * p ^ (-(1 : ℝ) / 2) = p ^ (1 : ℝ) * p ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = p ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hp0]; norm_num
      calc 8 * ε * (n : ℝ) ^ 3 * p ^ 3 * t * (2 * p ^ (-(1 : ℝ) / 2))
          = 16 * ε * (n : ℝ) ^ 3 * p ^ 2 * ((p * p ^ (-(1 : ℝ) / 2)) * t) := by ring
        _ = 16 * ε * (n : ℝ) ^ 3 * p ^ 2 * (p ^ ((1 : ℝ) / 2) * t) := by rw [hp_eq]
    have hlast : 16 * ε * (n : ℝ) ^ 3 * p ^ 2 * (p ^ ((1 : ℝ) / 2) * t) ≤ 16 * ε * (n : ℝ) ^ 3 * p ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 16 * ε * (n : ℝ) ^ 3 * p ^ 2 by positivity]
    linarith
  have hS3 : (∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p),
      8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * Lseq i) ≤ 16 * ε * (n : ℝ) ^ 3 * p ^ 2 := by
    rw [← Finset.mul_sum]
    have hgeom : ∑ i ∈ (Finset.range n).filter (fun i => Lseq i ≤ 1 / p), Lseq i ≤ 2 / p := by
      have h := geom_sum_up_le (1 + ε) (1 / p) (by linarith) (by positivity) n
      rw [mul_one_div] at h; exact h
    have hmul := mul_le_mul_of_nonneg_left hgeom (show (0 : ℝ) ≤ 8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 by positivity)
    have hsimp : 8 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 3 * (2 / p) = 16 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 2 := by
      field_simp [ne_of_gt hp0]; ring
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hlast : 16 * ε ^ 2 * (n : ℝ) ^ 3 * p ^ 2 ≤ 16 * ε * (n : ℝ) ^ 3 * p ^ 2 := by
      have h1 : 16 * ε ^ 2 ≤ 16 * ε := by linarith
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 2 by positivity)
      linarith
    linarith
  have h1e : (1 + ε) ^ 2 + 48 * ε ≤ 1 + 51 * ε := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right h1e (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 2 by positivity)
  linarith

lemma cl3_cond_bound {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (ω2 ω3 : Fin n × Fin n → Bool)
    (hsum_c : (∑ c : Fin n, ((max (Audit.A3378.degFrom ω2 c) (Audit.A3378.degFrom ω3 c) : ℕ) : ℝ) ^ 2) ≤
      (1 + 51 * ε) * (n : ℝ) ^ 3 * p ^ 2) :
    (∑ ω1 : Fin n × Fin n → Bool,
      if (1 + α) * (n : ℝ) ^ 3 * p ^ 3 <
          T3 (ω1, ω2, ω3) ((40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (n : ℝ) * p)
      then matWeight p ω1 else 0) ≤
      Real.exp (-(α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let t : ℝ := Real.log (1 / p)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s : ℝ := min t ((n : ℝ) * p)
  have hs_pos : 0 < s := lt_min ht_pos (by positivity)
  have hs_ge : (1 / 4) * t ≤ s := by
    have ht_le_logn : t ≤ Real.log (n : ℝ) := by
      have hlog4 : 4 ≤ Real.log (n : ℝ) := by
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have he4 : Real.exp 4 ≤ 100 := by
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
          norm_num at this; linarith
        have := Real.log_le_log (Real.exp_pos 4) (le_trans he4 h100)
        rwa [Real.log_exp] at this
      have hp_ge : (n : ℝ)⁻¹ ≤ p := by rw [inv_le_iff_one_le_mul₀ hn_pos]; linarith
      have h1 : 1 / p ≤ (n : ℝ) := by rw [one_div]; exact (inv_le_comm₀ hn_pos hp0).mp hp_ge
      exact Real.log_le_log (div_pos one_pos hp0) h1
    exact le_min (by linarith) (by linarith)
  let D : ℝ := (40 / s) * (n : ℝ) * p
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let w : Fin n × Fin n → ℝ := fun ab =>
    if (commonDeg ω2 ω3 ab.1 ab.2 : ℝ) ≤ D then (commonDeg ω2 ω3 ab.1 ab.2 : ℝ) else 0
  have hw_bd : ∀ ab, 0 ≤ w ab ∧ w ab ≤ D := by
    intro ab; dsimp only [w]; split_ifs with h
    · exact ⟨Nat.cast_nonneg _, h⟩
    · exact ⟨le_rfl, hD_pos.le⟩
  let μ : ℝ := ∑ ab : Fin n × Fin n, p * w ab
  have hμ_le : μ ≤ (1 + (3 / 5) * α) * (n : ℝ) ^ 3 * p ^ 3 := by
    have hsum_w : ∑ ab : Fin n × Fin n, w ab ≤ (1 + 51 * ε) * (n : ℝ) ^ 3 * p ^ 2 := by
      calc ∑ ab : Fin n × Fin n, w ab
          ≤ ∑ ab : Fin n × Fin n, (commonDeg ω2 ω3 ab.1 ab.2 : ℝ) := by
            apply Finset.sum_le_sum; intro ab _; dsimp only [w]; split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
        _ = ∑ a : Fin n, ∑ b : Fin n, (commonDeg ω2 ω3 a b : ℝ) := Fintype.sum_prod_type _
        _ = ∑ c : Fin n, (Audit.A3378.degFrom ω2 c : ℝ) * (Audit.A3378.degFrom ω3 c : ℝ) :=
            sum_commonDeg_eq_sum_c ω2 ω3
        _ ≤ ∑ c : Fin n, ((max (Audit.A3378.degFrom ω2 c) (Audit.A3378.degFrom ω3 c) : ℕ) : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro c _
            have h1 : (Audit.A3378.degFrom ω2 c : ℝ) ≤ ((max (Audit.A3378.degFrom ω2 c) (Audit.A3378.degFrom ω3 c) : ℕ) : ℝ) := by
              exact_mod_cast le_max_left _ _
            have h2 : (Audit.A3378.degFrom ω3 c : ℝ) ≤ ((max (Audit.A3378.degFrom ω2 c) (Audit.A3378.degFrom ω3 c) : ℕ) : ℝ) := by
              exact_mod_cast le_max_right _ _
            rw [pow_two]
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (1 + 51 * ε) * (n : ℝ) ^ 3 * p ^ 2 := hsum_c
    have hμ_eq : μ = p * ∑ ab : Fin n × Fin n, w ab := by dsimp only [μ]; rw [Finset.mul_sum]
    rw [hμ_eq]
    have hmul := mul_le_mul_of_nonneg_left hsum_w hp0.le
    have h51 : 1 + 51 * ε ≤ 1 + (3 / 5) * α := by linarith
    have hmul2 := mul_le_mul_of_nonneg_right h51 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 3 by positivity)
    linarith
  let lam : ℝ := (1 + α) * (n : ℝ) ^ 3 * p ^ 3 - μ
  have hlam_ge : (2 / 5) * α * (n : ℝ) ^ 3 * p ^ 3 ≤ lam := by dsimp only [lam]; linarith
  have hη_lam : (α / 5) * μ ≤ lam := by
    have h1 : (α / 5) * μ ≤ (α / 5) * ((1 + (3 / 5) * α) * (n : ℝ) ^ 3 * p ^ 3) :=
      mul_le_mul_of_nonneg_left hμ_le (by positivity)
    have h2 : (α / 5) * (1 + (3 / 5) * α) ≤ (2 / 5) * α := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 * p ^ 3 by positivity)
    linarith
  have hT3_eq : ∀ ω1 : Fin n × Fin n → Bool,
      T3 (ω1, ω2, ω3) ((40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (n : ℝ) * p) =
        ∑ ab : Fin n × Fin n, if ω1 ab then w ab else 0 := by
    intro ω1; unfold T3
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    dsimp only [w, D, s, t]
    by_cases h1 : ω1 (a, b) = true
    · by_cases h2 : (commonDeg ω2 ω3 a b : ℝ) ≤
          40 / min (Real.log (1 / p)) ((n : ℝ) * p) * (n : ℝ) * p <;>
        simp [h1, h2]
    · simp [h1]
  simp_rw [hT3_eq, matWeight_eq_prodWeight]
  have hmulam : μ + lam = (1 + α) * (n : ℝ) ^ 3 * p ^ 3 := by dsimp only [lam]; ring
  rw [← hmulam]
  have htail := prodWeight_weighted_tail (fun _ : Fin n × Fin n => p) w D μ lam (α / 5)
    hD_pos (by positivity) hw_bd (fun _ => ⟨hp0.le, hp1.le⟩) rfl hη_lam
  refine le_trans htail (Real.exp_le_exp.mpr ?_)
  have hrate : α / 40 ≤ ((1 + α / 5) * Real.log (1 + α / 5) - α / 5) / (α / 5) := by
    have hc := chernoff_rate_ge (α / 5) (1 + α / 5) (by positivity) (by linarith) le_rfl
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < α / 5)]
    nlinarith [sq_nonneg α]
  have hlam_div_D : (α / 400) * (n : ℝ) ^ 2 * p ^ 2 * t ≤ lam / D := by
    have h1 : ((2 / 5) * α * (n : ℝ) ^ 3 * p ^ 3) / D ≤ lam / D :=
      div_le_div_of_nonneg_right hlam_ge hD_pos.le
    have h2 : ((2 / 5) * α * (n : ℝ) ^ 3 * p ^ 3) / D = (α / 100) * (n : ℝ) ^ 2 * p ^ 2 * s := by
      dsimp only [D]
      field_simp [ne_of_gt hs_pos, ne_of_gt hn_pos, ne_of_gt hp0]; ring
    have h3 : (α / 400) * (n : ℝ) ^ 2 * p ^ 2 * t ≤ (α / 100) * (n : ℝ) ^ 2 * p ^ 2 * s := by
      have hmul := mul_le_mul_of_nonneg_left hs_ge (show (0 : ℝ) ≤ (α / 100) * (n : ℝ) ^ 2 * p ^ 2 by positivity)
      linarith
    linarith
  have hprod := mul_le_mul hrate hlam_div_D (by positivity) (by linarith)
  have hrew1 : -(((1 + α / 5) * Real.log (1 + α / 5) - α / 5) / (α / 5)) * lam / D =
      -((((1 + α / 5) * Real.log (1 + α / 5) - α / 5) / (α / 5)) * (lam / D)) := by ring
  have hrew2 : α / 40 * ((α / 400) * (n : ℝ) ^ 2 * p ^ 2 * t) = (α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * t := by ring
  rw [hrew1]; dsimp only [t] at hrew2 hprod ⊢; linarith

lemma cl3_bound {n : ℕ} {p α ε : ℝ}
    (hn : 100 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 15) (hε_eq : ε = α / 100)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hBigN : (256 * (64 / ε ^ 2) ^ 4 / ε) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ))
    (hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4) :
    (∑ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      if (1 + α) * (n : ℝ) ^ 3 * p ^ 3 <
          T3 ω ((40 / min (Real.log (1 / p)) ((n : ℝ) * p)) * (n : ℝ) * p)
      then Audit.A3378.triWeight p ω else 0) ≤
      ((n : ℝ) + 1) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 / 100 := by linarith
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1.le
  let D : ℝ := (40 / min t ((n : ℝ) * p)) * (n : ℝ) * p
  let Lseq : ℕ → ℝ := fun i => (1 + ε) * (2 : ℝ) ^ i
  let BadC : ℕ → (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun i ω => Audit.A3378.rKfun (1 / 8) ε (Lseq i) n p ≤ (Audit.A3378.badCount ω 2 (Lseq i) p : ℝ)
  let GoodCAndT3 : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) → Prop :=
    fun ω => (∀ i ∈ Finset.range n, ¬ BadC i ω) ∧ (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D
  have hdet : ∀ ω, (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D →
      (∃ i ∈ Finset.range n, BadC i ω) ∨ GoodCAndT3 ω := by
    intro ω hT
    by_cases h : ∃ i ∈ Finset.range n, BadC i ω
    · exact Or.inl h
    · push Not at h; exact Or.inr ⟨h, hT⟩
  have hmono := triProb_mono hp0.le hp1.le _ _ hdet
  have hunion := triProb_union hp0.le hp1.le (fun ω => ∃ i ∈ Finset.range n, BadC i ω) GoodCAndT3
  have hP1 : (∑ ω, if ∃ i ∈ Finset.range n, BadC i ω then Audit.A3378.triWeight p ω else 0) ≤
      (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    refine le_trans (triProb_finset_union hp0.le hp1.le (Finset.range n) BadC) ?_
    calc (∑ i ∈ Finset.range n, ∑ ω, if BadC i ω then Audit.A3378.triWeight p ω else 0)
        ≤ ∑ _i ∈ Finset.range n, Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
          apply Finset.sum_le_sum; intro i _
          have hLi : 1 + ε ≤ Lseq i := by
            dsimp only [Lseq]; have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num); nlinarith
          exact degFailProb_all_bound 2 hn hp0 hp1.le hε0 hε1 hLi hnp_log hBigN hSmallQ
      _ = (n : ℝ) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by simp
  have hP2 : (∑ ω, if GoodCAndT3 ω then Audit.A3378.triWeight p ω else 0) ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    simp_rw [triWeight_eq_mul, Fintype.sum_prod_type]
    have hreord : (∑ ω1, ∑ ω2, ∑ ω3,
        if GoodCAndT3 (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
        ∑ ω2, ∑ ω3, ∑ ω1,
        if GoodCAndT3 (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω2 _
      exact Finset.sum_comm
    rw [hreord]
    have hcond : ∀ ω2 ω3 : Fin n × Fin n → Bool,
        (∑ ω1 : Fin n × Fin n → Bool,
          if GoodCAndT3 (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) ≤
        matWeight p ω2 * matWeight p ω3 * Real.exp (-(α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
      intro ω2 ω3
      by_cases hG : ∀ i ∈ Finset.range n,
          (Audit.A3378.badCount ((fun _ => false), ω2, ω3) 2 (Lseq i) p : ℝ) <
            Audit.A3378.rKfun (1 / 8) ε (Lseq i) n p
      · have hbc_indep : ∀ (ω1 : Fin n × Fin n → Bool) (i : ℕ),
            Audit.A3378.badCount (ω1, ω2, ω3) 2 (Lseq i) p =
              Audit.A3378.badCount ((fun _ => false), ω2, ω3) 2 (Lseq i) p := by
          intro ω1 i; unfold Audit.A3378.badCount; rfl
        have hsum_c := cl3_sum_d2c_det hn hp0 hp1.le hε0 hε1 hnp_log ((fun _ => false), ω2, ω3) hG
        have heq : ∀ ω1, GoodCAndT3 (ω1, ω2, ω3) ↔ (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 (ω1, ω2, ω3) D := by
          intro ω1; dsimp only [GoodCAndT3, BadC]
          constructor
          · exact fun h => h.2
          · intro hT; refine ⟨fun i hi => ?_, hT⟩
            rw [hbc_indep ω1 i]; exact not_le.mpr (hG i hi)
        simp_rw [heq]
        have hpull : (∑ ω1 : Fin n × Fin n → Bool,
            if (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 (ω1, ω2, ω3) D
            then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) =
          matWeight p ω2 * matWeight p ω3 *
            ∑ ω1 : Fin n × Fin n → Bool,
              if (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 (ω1, ω2, ω3) D then matWeight p ω1 else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω1 _; split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left
          (cl3_cond_bound hn hp0 hp1 hα0 hα1 hε_eq hnp_log ω2 ω3 hsum_c)
          (mul_nonneg (matWeight_nonneg hp0.le hp1.le ω2) (matWeight_nonneg hp0.le hp1.le ω3))
      · have hnone : ∀ ω1, ¬ GoodCAndT3 (ω1, ω2, ω3) := by
          intro ω1 ⟨h1, _⟩
          apply hG; intro i hi
          have hbc : Audit.A3378.badCount ((fun _ => false), ω2, ω3) 2 (Lseq i) p =
              Audit.A3378.badCount (ω1, ω2, ω3) 2 (Lseq i) p := by
            unfold Audit.A3378.badCount; rfl
          rw [hbc]; exact not_le.mp (h1 i hi)
        simp_rw [hnone]
        simp only [↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (matWeight_nonneg hp0.le hp1.le ω2) (matWeight_nonneg hp0.le hp1.le ω3))
          (Real.exp_pos _).le
    have hbd1 : (∑ ω2, ∑ ω3, ∑ ω1,
        if GoodCAndT3 (ω1, ω2, ω3) then matWeight p ω1 * matWeight p ω2 * matWeight p ω3 else 0) ≤
        Real.exp (-(α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
      calc _ ≤ ∑ ω2, ∑ ω3, matWeight p ω2 * matWeight p ω3 *
                Real.exp (-(α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * t) :=
            Finset.sum_le_sum (fun ω2 _ => Finset.sum_le_sum (fun ω3 _ => hcond ω2 ω3))
        _ = Real.exp (-(α ^ 2 / 16000) * (n : ℝ) ^ 2 * p ^ 2 * t) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_matWeight_eq_one, mul_one, sum_matWeight_eq_one, one_mul]
    refine le_trans hbd1 (Real.exp_le_exp.mpr ?_)
    have hcoeff : (1 / 64 : ℝ) * ε ^ 4 ≤ α ^ 2 / 16000 := by
      rw [hε_eq]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg α]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * p ^ 2 * t := by positivity
    nlinarith
  linarith

/- Part 4D: Combining Cl1, Cl2, Cl3 into the tripartite upper tail theorem -/

lemma tripartite_absorb_factor {n : ℕ} {p δ ε : ℝ}
    (hn100 : 100 ≤ n) (hp0 : 0 < p) (hp_small : (1 + δ) * p ^ 3 < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 5) (hε0 : 0 < ε) (hε_eq : ε = δ / 300)
    (hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p)
    (hlogn_ge4 : 4 ≤ Real.log (n : ℝ))
    (hL_abs : (128 * 96 / (ε ^ 4 * δ)) * (2 + Real.log (160 / δ)) ≤ Real.log (n : ℝ)) :
    (8 * (n : ℝ)) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ≤
      (δ / 20) * Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let t : ℝ := Real.log (1 / p)
  have ht_ge : δ / 6 ≤ t := by
    have hinv : 1 + δ < (1 / p) ^ 3 := by
      rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
      linarith
    have hlog1 : Real.log (1 + δ) ≤ 3 * t := by
      have h := Real.log_le_log (by linarith) hinv.le
      rw [Real.log_pow] at h
      simpa [t] using h
    have hlog2 : δ / 2 ≤ Real.log (1 + δ) := by
      have hx : (0 : ℝ) < (1 + δ)⁻¹ := by positivity
      have h := Real.log_le_sub_one_of_pos hx
      rw [Real.log_inv] at h
      have heq : δ / (1 + δ) = 1 - (1 + δ)⁻¹ := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + δ)]; ring
      have hdiv : δ / 2 ≤ δ / (1 + δ) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < 1 + δ)]
        nlinarith
      linarith
    linarith
  have hn2p2t_ge : (δ / 96) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 * p ^ 2 * t := by
    have hsq : ((1 / 4) * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) * p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnp_log 2
    have hmul := mul_le_mul hsq ht_ge (by positivity) (by positivity)
    linarith
  have habsorb : 8 * (n : ℝ) ≤ (δ / 20) * Real.exp ((1 / 128) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    rw [← div_le_iff₀' (by positivity : (0 : ℝ) < δ / 20)]
    have hrew : 8 * (n : ℝ) / (δ / 20) = (160 / δ) * (n : ℝ) := by field_simp [ne_of_gt hδ0]; ring
    rw [hrew]
    have hlog_lhs : Real.log ((160 / δ) * (n : ℝ)) ≤ (2 + Real.log (160 / δ)) * Real.log (n : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hn_pos)]
      have hlog160 : 0 ≤ Real.log (160 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      nlinarith
    have hexp_le : (2 + Real.log (160 / δ)) * Real.log (n : ℝ) ≤
        (1 / 128) * ε ^ 4 * ((δ / 96) * (Real.log (n : ℝ)) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hL_abs
        (show (0 : ℝ) ≤ (1 / 128) * ε ^ 4 * (δ / 96) * Real.log (n : ℝ) by positivity)
      have hsimp : (1 / 128) * ε ^ 4 * (δ / 96) * Real.log (n : ℝ) *
          ((128 * 96 / (ε ^ 4 * δ)) * (2 + Real.log (160 / δ))) =
          (2 + Real.log (160 / δ)) * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hε0, ne_of_gt hδ0]
      linarith
    have h3 : Real.log ((160 / δ) * (n : ℝ)) ≤ (1 / 128) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t := by
      have hmul := mul_le_mul_of_nonneg_left hn2p2t_ge (show (0 : ℝ) ≤ (1 / 128) * ε ^ 4 by positivity)
      linarith
    have hexp := Real.exp_le_exp.mpr h3
    rwa [Real.exp_log (by positivity)] at hexp
  have hmul := mul_le_mul_of_nonneg_right habsorb (Real.exp_pos (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t)).le
  rw [mul_assoc (δ / 20), ← Real.exp_add] at hmul
  have heq : (1 / 128) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t + -(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t =
      -(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t := by
    rw [hε_eq]; ring
  rwa [heq] at hmul

lemma tripartite_upper_tail {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 5) :
    ∃ N0 : ℕ, 100 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → ∀ p : ℝ, 0 < p → (1 + δ) * p ^ 3 < 1 →
      (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p →
      Audit.A3378.triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3) ≤
        (δ / 20) * Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
  classical
  let α : ℝ := δ / 3
  let ε : ℝ := α / 100
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 / 15 := by dsimp only [α]; linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_eq : ε = δ / 300 := by dsimp only [ε, α]; ring
  let A1 : ℝ := 256 * (64 / ε ^ 2) ^ 4 / ε
  let A2 : ℝ := 16 * Real.exp 9 / ε ^ 2
  obtain ⟨N1, hN1_100, hN1⟩ := exists_N0_poly_log (max A1 A2)
  have hS_pos : 0 < (1 / 4) * ε / (64 / ε ^ 2) ^ 4 := by positivity
  let L_Q : ℝ := (32 / ε ^ 2) * Real.log (1 / ((1 / 4) * ε / (64 / ε ^ 2) ^ 4))
  let L_abs : ℝ := (128 * 96 / (ε ^ 4 * δ)) * (2 + Real.log (160 / δ))
  let L_max : ℝ := max (max L_Q L_abs) 4
  obtain ⟨N2, hN2⟩ := exists_nat_gt (Real.exp L_max)
  refine ⟨max N1 N2, le_trans hN1_100 (le_max_left N1 N2), ?_⟩
  intro n hn p hp0 hp_small hnp_log
  have hn100 : 100 ≤ n := le_trans (le_trans hN1_100 (le_max_left N1 N2)) hn
  have hp1 : p < 1 := by
    by_contra h
    have hge1 : 1 ≤ p := not_lt.mp h
    have h1 : 1 ≤ p ^ 3 := one_le_pow₀ hge1
    nlinarith
  have hlogn_ge : L_max ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp L_max ≤ (n : ℝ) := by
      have : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N1 N2) hn
      linarith
    have h2 := Real.log_le_log (Real.exp_pos L_max) h1
    rwa [Real.log_exp] at h2
  have hlogn_ge4 : 4 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hBigN_max := hN1 n (le_trans (le_max_left N1 N2) hn)
  have hBigN : A1 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left A1 A2) (pow_nonneg hlogn_pos.le 3)) hBigN_max
  have hN_exp9 : A2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have h2 : A2 * Real.log (n : ℝ) ≤ max A1 A2 * (Real.log (n : ℝ)) ^ 3 :=
      mul_le_mul (le_max_right A1 A2) h1 hlogn_pos.le (by positivity)
    linarith
  have hSmallQ : Real.exp (-(1 / 32) * ε ^ 2 * Real.log (n : ℝ)) ≤ (1 / 4) * ε / (64 / ε ^ 2) ^ 4 := by
    have hLQ : L_Q ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left L_Q L_abs) (le_max_left _ _)) hlogn_ge
    have hmul := mul_le_mul_of_nonneg_left hLQ (show (0 : ℝ) ≤ (1 / 32) * ε ^ 2 by positivity)
    have hsimp : (1 / 32) * ε ^ 2 * L_Q = Real.log (1 / ((1 / 4) * ε / (64 / ε ^ 2) ^ 4)) := by
      dsimp only [L_Q]; field_simp [ne_of_gt hε0]
    have h1 : -(1 / 32) * ε ^ 2 * Real.log (n : ℝ) ≤ Real.log ((1 / 4) * ε / (64 / ε ^ 2) ^ 4) := by
      rw [show Real.log (1 / ((1 / 4) * ε / (64 / ε ^ 2) ^ 4)) = -Real.log ((1 / 4) * ε / (64 / ε ^ 2) ^ 4) by
        rw [one_div, Real.log_inv]] at hsimp
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hS_pos] at h2
  let t : ℝ := Real.log (1 / p)
  have ht0 : 0 ≤ t := Audit.A3378.prove_claim_26 p hp0 hp1.le
  let M : ℝ := p ^ (-(1 : ℝ) / 3) * (n : ℝ) * p
  let D : ℝ := (40 / min t ((n : ℝ) * p)) * (n : ℝ) * p
  have hdet : ∀ ω : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
      (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 ω : ℝ) →
      ((α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω M) ∨
      ((α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1B ω M) ∨
      (α * (n : ℝ) ^ 3 * p ^ 3 < T2 ω M D) ∨
      ((1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D) := by
    intro ω htri
    by_contra h
    push Not at h
    have hdec := triCount3_le_decomp ω M D
    have hδ3 : δ = 3 * α := by dsimp only [α]; ring
    rw [hδ3] at htri
    linarith
  have hmono := triProb_mono hp0.le hp1.le _ _ hdet
  have hu1 := triProb_union (n := n) hp0.le hp1.le
    (fun ω => (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1A ω M)
    (fun ω => ((α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1B ω M) ∨
      (α * (n : ℝ) ^ 3 * p ^ 3 < T2 ω M D) ∨ ((1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D))
  have hu2 := triProb_union (n := n) hp0.le hp1.le
    (fun ω => (α / 2) * (n : ℝ) ^ 3 * p ^ 3 < T1B ω M)
    (fun ω => (α * (n : ℝ) ^ 3 * p ^ 3 < T2 ω M D) ∨ ((1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D))
  have hu3 := triProb_union (n := n) hp0.le hp1.le
    (fun ω => α * (n : ℝ) ^ 3 * p ^ 3 < T2 ω M D)
    (fun ω => (1 + α) * (n : ℝ) ^ 3 * p ^ 3 < T3 ω D)
  have hhp_small : (1 + 3 * α) * p ^ 3 < 1 := by
    have : 3 * α = δ := by dsimp only [α]; ring
    rwa [this]
  have h1A := cl1A_bound hn100 hp0 hp1.le hα0 hα1 rfl hhp_small hnp_log hBigN hSmallQ hN_exp9
  have h1B := cl1B_bound hn100 hp0 hp1.le hα0 hα1 rfl hhp_small hnp_log hBigN hSmallQ hN_exp9
  have h2 := cl2_bound hn100 hp0 hp1 hα0 hα1 rfl hnp_log
  have h3 := cl3_bound hn100 hp0 hp1 hα0 hα1 rfl hnp_log hBigN hSmallQ
  have h2_cmp : Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) ≤
      Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) := by
    apply Real.exp_le_exp.mpr
    have hε3 : ε ^ 3 ≤ 1 := by
      have h1 : ε ≤ 1 := by dsimp only [ε, α]; linarith
      nlinarith [sq_nonneg ε]
    have hnn : 0 ≤ ε * (n : ℝ) ^ 2 * p ^ 2 * t := by positivity
    nlinarith
  have h2' : (2 * (n : ℝ) + 3) * Real.exp (-(1 / 4) * ε * (n : ℝ) ^ 2 * p ^ 2 * t) ≤
      (2 * (n : ℝ) + 3) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * t) :=
    mul_le_mul_of_nonneg_left h2_cmp (by positivity)
  have htot : Audit.A3378.triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3) ≤
      (8 * (n : ℝ)) * Real.exp (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
    have hn100_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have hcoeff : (2 * (n : ℝ) + 2 * (n : ℝ) + (2 * (n : ℝ) + 3) + ((n : ℝ) + 1)) ≤ 8 * (n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (Real.exp_pos (-(1 / 64) * ε ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p))).le
    unfold Audit.A3378.triProbGT3
    dsimp only [M, D, t] at hmono hu1 hu2 hu3 h2'
    linarith
  have hL_abs : L_abs ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_right L_Q L_abs) (le_max_left _ _)) hlogn_ge
  exact le_trans htot (tripartite_absorb_factor hn100 hp0 hp_small hδ0 hδ1 hε0 hε_eq hnp_log hlogn_ge4 hL_abs)

/- Part 5: Tripartite-to-unipartite reduction via uniform Equiv.Perm (Fin m) -/

noncomputable def mkEdge {m : ℕ} (i j : Fin m) (hne : i ≠ j) : {e : Fin m × Fin m // e.1 < e.2} :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

lemma epresent_eq_mkEdge {m : ℕ} (ω : {e : Fin m × Fin m // e.1 < e.2} → Bool)
    (i j : Fin m) (hne : i ≠ j) :
    Audit.A3378.epresent ω i j = ω (mkEdge i j hne) := by
  unfold Audit.A3378.epresent mkEdge
  by_cases h : i < j
  · simp [h]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp [h, hji]

lemma mkEdge_eq_iff {m : ℕ} {i1 j1 i2 j2 : Fin m} (h1 : i1 ≠ j1) (h2 : i2 ≠ j2)
    (heq : mkEdge i1 j1 h1 = mkEdge i2 j2 h2) :
    (i1 = i2 ∧ j1 = j2) ∨ (i1 = j2 ∧ j1 = i2) := by
  unfold mkEdge at heq
  split_ifs at heq with ha hb
  · have hpair : (i1, j1) = (i2, j2) := congrArg Subtype.val heq
    exact Or.inl ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · have hpair : (i1, j1) = (j2, i2) := congrArg Subtype.val heq
    exact Or.inr ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · have hpair : (j1, i1) = (i2, j2) := congrArg Subtype.val heq
    exact Or.inr ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩
  · have hpair : (j1, i1) = (j2, i2) := congrArg Subtype.val heq
    exact Or.inl ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩

lemma gWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : {e : Fin m × Fin m // e.1 < e.2} → Bool) :
    0 ≤ Audit.A3378.gWeight p ω := by
  unfold Audit.A3378.gWeight
  apply Finset.prod_nonneg; intro e _; split_ifs <;> linarith

lemma sum_gWeight_eq_one {m : ℕ} (p : ℝ) :
    ∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool, Audit.A3378.gWeight p ω = 1 := by
  change ∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
    prodWeight (fun _ : {e : Fin m × Fin m // e.1 < e.2} => fun b : Bool => if b then p else 1 - p) ω = 1
  exact sum_prodWeight_eq_one _ (fun _ => by simp)

def vA {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (a : Fin n) : Fin m :=
  π ⟨a.val, by omega⟩

def vB {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (b : Fin n) : Fin m :=
  π ⟨n + b.val, by omega⟩

def vC {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (c : Fin n) : Fin m :=
  π ⟨2 * n + c.val, by omega⟩

lemma vA_ne_vB {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (a b : Fin n) :
    vA π hn a ≠ vB π hn b := by
  intro h
  have h1 := congrArg Fin.val (π.injective h)
  dsimp only at h1; omega

lemma vA_ne_vC {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (a c : Fin n) :
    vA π hn a ≠ vC π hn c := by
  intro h
  have h1 := congrArg Fin.val (π.injective h)
  dsimp only at h1; omega

lemma vB_ne_vC {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (b c : Fin n) :
    vB π hn b ≠ vC π hn c := by
  intro h
  have h1 := congrArg Fin.val (π.injective h)
  dsimp only at h1; omega

noncomputable def inducedTri {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m)
    (ω : {e : Fin m × Fin m // e.1 < e.2} → Bool) :
    (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) :=
  (fun ab => Audit.A3378.epresent ω (vA π hn ab.1) (vB π hn ab.2),
   fun ac => Audit.A3378.epresent ω (vA π hn ac.1) (vC π hn ac.2),
   fun bc => Audit.A3378.epresent ω (vB π hn bc.1) (vC π hn bc.2))

noncomputable def embedEdge {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)) ↪ {e : Fin m × Fin m // e.1 < e.2} :=
  ⟨fun x => match x with
    | Sum.inl ab => mkEdge (vA π hn ab.1) (vB π hn ab.2) (vA_ne_vB π hn ab.1 ab.2)
    | Sum.inr (Sum.inl ac) => mkEdge (vA π hn ac.1) (vC π hn ac.2) (vA_ne_vC π hn ac.1 ac.2)
    | Sum.inr (Sum.inr bc) => mkEdge (vB π hn bc.1) (vC π hn bc.2) (vB_ne_vC π hn bc.1 bc.2),
   by
    rintro (⟨a1, b1⟩ | ⟨a1, c1⟩ | ⟨b1, c1⟩) (⟨a2, b2⟩ | ⟨a2, c2⟩ | ⟨b2, c2⟩) h <;>
      dsimp only at h <;> rcases mkEdge_eq_iff _ _ h with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have ha := congrArg Fin.val (π.injective hL)
      have hb := congrArg Fin.val (π.injective hR)
      dsimp only at ha hb
      have ha' : a1 = a2 := Fin.ext ha
      have hb' : b1 = b2 := Fin.ext (by omega)
      subst ha'; subst hb'; rfl
    · exact absurd hL (vA_ne_vB π hn a1 b2)
    · exact absurd hR (vB_ne_vC π hn b1 c2)
    · exact absurd hL (vA_ne_vC π hn a1 c2)
    · exact absurd hL (vA_ne_vB π hn a1 b2)
    · exact absurd hL (vA_ne_vC π hn a1 c2)
    · exact absurd hR (vB_ne_vC π hn b2 c1).symm
    · exact absurd hR (vA_ne_vC π hn a2 c1).symm
    · have ha := congrArg Fin.val (π.injective hL)
      have hc := congrArg Fin.val (π.injective hR)
      dsimp only at ha hc
      have ha' : a1 = a2 := Fin.ext ha
      have hc' : c1 = c2 := Fin.ext (by omega)
      subst ha'; subst hc'; rfl
    · exact absurd hL (vA_ne_vC π hn a1 c2)
    · exact absurd hL (vA_ne_vB π hn a1 b2)
    · exact absurd hR (vB_ne_vC π hn b2 c1).symm
    · exact absurd hL (vA_ne_vB π hn a2 b1).symm
    · exact absurd hR (vA_ne_vC π hn a2 c1).symm
    · exact absurd hL (vA_ne_vB π hn a2 b1).symm
    · exact absurd hL (vB_ne_vC π hn b1 c2)
    · have hb := congrArg Fin.val (π.injective hL)
      have hc := congrArg Fin.val (π.injective hR)
      dsimp only at hb hc
      have hb' : b1 = b2 := Fin.ext (by omega)
      have hc' : c1 = c2 := Fin.ext (by omega)
      subst hb'; subst hc'; rfl
    · exact absurd hL (vB_ne_vC π hn b1 c2)⟩

lemma sum_gWeight_inducedTri {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m) (p : ℝ)
    (F : ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) → ℝ) :
    (∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool, F (inducedTri π hn ω) * Audit.A3378.gWeight p ω) =
      ∑ τ : (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool),
        F τ * Audit.A3378.triWeight p τ := by
  classical
  let emb := embedEdge π hn
  let SE : Finset {e : Fin m × Fin m // e.1 < e.2} := Finset.univ.map emb
  let e1 : ({e : Fin m × Fin m // e.1 < e.2} → Bool) ≃
      (({e // e ∈ SE} → Bool) × ({e // e ∉ SE} → Bool)) :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun fg e => if h : e ∈ SE then fg.1 ⟨e, h⟩ else fg.2 ⟨e, h⟩
      left_inv := fun ω => by ext e; by_cases h : e ∈ SE <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by ext x; simp [x.2]; simp [x.2] }
  let e2 : ({e // e ∈ SE} → Bool) ≃
      ((Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)) :=
    { toFun := fun f =>
        (fun ab => f ⟨emb (Sum.inl ab), Finset.mem_map.mpr ⟨Sum.inl ab, Finset.mem_univ _, rfl⟩⟩,
         fun ac => f ⟨emb (Sum.inr (Sum.inl ac)), Finset.mem_map.mpr ⟨Sum.inr (Sum.inl ac), Finset.mem_univ _, rfl⟩⟩,
         fun bc => f ⟨emb (Sum.inr (Sum.inr bc)), Finset.mem_map.mpr ⟨Sum.inr (Sum.inr bc), Finset.mem_univ _, rfl⟩⟩)
      invFun := fun τ x =>
        let src := Classical.choose (Finset.mem_map.mp x.2)
        match src with
        | Sum.inl ab => τ.1 ab
        | Sum.inr (Sum.inl ac) => τ.2.1 ac
        | Sum.inr (Sum.inr bc) => τ.2.2 bc
      left_inv := fun f => by
        ext x
        have hspec := Classical.choose_spec (Finset.mem_map.mp x.2)
        dsimp only
        rcases hsrc : Classical.choose (Finset.mem_map.mp x.2) with ab | ac | bc <;>
          (rw [hsrc] at hspec; exact congrArg f (Subtype.ext hspec.2))
      right_inv := fun ⟨τ1, τ2, τ3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext ab
          have hspec := Classical.choose_spec (Finset.mem_map.mp
            (Finset.mem_map.mpr ⟨Sum.inl ab, Finset.mem_univ _, rfl⟩ : emb (Sum.inl ab) ∈ SE))
          have heq : Classical.choose (Finset.mem_map.mp
              (Finset.mem_map.mpr ⟨Sum.inl ab, Finset.mem_univ _, rfl⟩ : emb (Sum.inl ab) ∈ SE)) = Sum.inl ab :=
            emb.injective hspec.2
          dsimp only
          rw [heq]
        · ext ac
          have hspec := Classical.choose_spec (Finset.mem_map.mp
            (Finset.mem_map.mpr ⟨Sum.inr (Sum.inl ac), Finset.mem_univ _, rfl⟩ : emb (Sum.inr (Sum.inl ac)) ∈ SE))
          have heq : Classical.choose (Finset.mem_map.mp
              (Finset.mem_map.mpr ⟨Sum.inr (Sum.inl ac), Finset.mem_univ _, rfl⟩ : emb (Sum.inr (Sum.inl ac)) ∈ SE)) =
              Sum.inr (Sum.inl ac) := emb.injective hspec.2
          dsimp only
          rw [heq]
        · ext bc
          have hspec := Classical.choose_spec (Finset.mem_map.mp
            (Finset.mem_map.mpr ⟨Sum.inr (Sum.inr bc), Finset.mem_univ _, rfl⟩ : emb (Sum.inr (Sum.inr bc)) ∈ SE))
          have heq : Classical.choose (Finset.mem_map.mp
              (Finset.mem_map.mpr ⟨Sum.inr (Sum.inr bc), Finset.mem_univ _, rfl⟩ : emb (Sum.inr (Sum.inr bc)) ∈ SE)) =
              Sum.inr (Sum.inr bc) := emb.injective hspec.2
          dsimp only
          rw [heq] }
  have hind : ∀ ω, inducedTri π hn ω = e2 (e1 ω).1 := by
    intro ω
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨a, b⟩; exact epresent_eq_mkEdge ω (vA π hn a) (vB π hn b) (vA_ne_vB π hn a b)
    · ext ⟨a, c⟩; exact epresent_eq_mkEdge ω (vA π hn a) (vC π hn c) (vA_ne_vC π hn a c)
    · ext ⟨b, c⟩; exact epresent_eq_mkEdge ω (vB π hn b) (vC π hn c) (vB_ne_vC π hn b c)
  have hwt : ∀ ω, Audit.A3378.gWeight p ω =
      Audit.A3378.triWeight p (e2 (e1 ω).1) *
      prodWeight (fun _ : {e // e ∉ SE} => fun b : Bool => if b then p else 1 - p) (e1 ω).2 := by
    intro ω
    unfold Audit.A3378.gWeight
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun e => e ∈ SE)]
    congr 1
    · have hfilt : Finset.univ.filter (fun e => e ∈ SE) = SE := by ext e; simp
      rw [hfilt]
      dsimp only [SE]
      rw [Finset.prod_map]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [triWeight_eq_mul, matWeight, Fintype.prod_prod_type]
      rw [mul_assoc]
      rfl
    · unfold prodWeight
      refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩
      · intro _ _; rfl
  have hsum1 : (∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool, F (inducedTri π hn ω) * Audit.A3378.gWeight p ω) =
      ∑ fg : ({e // e ∈ SE} → Bool) × ({e // e ∉ SE} → Bool),
        (F (e2 fg.1) * Audit.A3378.triWeight p (e2 fg.1)) *
        prodWeight (fun _ : {e // e ∉ SE} => fun b : Bool => if b then p else 1 - p) fg.2 := by
    refine Fintype.sum_equiv e1 _ _ ?_
    intro ω
    rw [hind ω, hwt ω]; ring
  rw [hsum1, Fintype.sum_prod_type]
  have hmarg : ∀ f : {e // e ∈ SE} → Bool,
      (∑ g : {e // e ∉ SE} → Bool,
        (F (e2 f) * Audit.A3378.triWeight p (e2 f)) *
        prodWeight (fun _ : {e // e ∉ SE} => fun b : Bool => if b then p else 1 - p) g) =
      F (e2 f) * Audit.A3378.triWeight p (e2 f) := by
    intro f
    rw [← Finset.mul_sum, sum_prodWeight_eq_one _ (fun _ => by simp), mul_one]
  simp_rw [hmarg]
  exact Fintype.sum_equiv e2 _ _ (fun _ => rfl)

lemma triCount3_inducedTri_le_triCount {m n : ℕ} (π : Equiv.Perm (Fin m)) (hn : 3 * n ≤ m)
    (ω : {e : Fin m × Fin m // e.1 < e.2} → Bool) :
    Audit.A3378.triCount3 (inducedTri π hn ω) ≤ Audit.A3378.triCount ω := by
  classical
  unfold Audit.A3378.triCount3 Audit.A3378.triCount
  refine Finset.card_le_card_of_injOn
    (fun t : Fin n × Fin n × Fin n => ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m))) ?_ ?_
  · intro ⟨a, b, c⟩ ht
    have hmem := (Finset.mem_filter.mp ht).2
    dsimp only [inducedTri] at hmem
    rcases hmem with ⟨hab, hac, hbc⟩
    unfold Audit.A3378.triSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have h1 : vA π hn a ≠ vB π hn b := vA_ne_vB π hn a b
      have h2 : vA π hn a ≠ vC π hn c := vA_ne_vC π hn a c
      have h3 : vB π hn b ≠ vC π hn c := vB_ne_vC π hn b c
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    · intro i hi j hj hij
      have hesymm : ∀ x y : Fin m, Audit.A3378.epresent ω x y = Audit.A3378.epresent ω y x := by
        intro x y; unfold Audit.A3378.epresent
        by_cases hxy : x < y
        · have hyx : ¬ y < x := not_lt.mpr hxy.le
          simp [hxy, hyx]
        · by_cases hyx : y < x
          · simp [hxy, hyx]
          · simp [hxy, hyx]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact hab
      · exact hac
      · rw [hesymm]; exact hab
      · exact absurd hij (lt_irrefl _)
      · exact hbc
      · rw [hesymm]; exact hac
      · rw [hesymm]; exact hbc
      · exact absurd hij (lt_irrefl _)
  · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
    dsimp only at heq
    have ha1_mem : vA π hn a1 ∈ ({vA π hn a2, vB π hn b2, vC π hn c2} : Finset (Fin m)) := by
      rw [← heq]; simp
    have hb1_mem : vB π hn b1 ∈ ({vA π hn a2, vB π hn b2, vC π hn c2} : Finset (Fin m)) := by
      rw [← heq]; simp
    have hc1_mem : vC π hn c1 ∈ ({vA π hn a2, vB π hn b2, vC π hn c2} : Finset (Fin m)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_mem hb1_mem hc1_mem
    have ha : a1 = a2 := by
      rcases ha1_mem with h | h | h
      · have := congrArg Fin.val (π.injective h); dsimp only at this; exact Fin.ext this
      · exact absurd h (vA_ne_vB π hn a1 b2)
      · exact absurd h (vA_ne_vC π hn a1 c2)
    have hb : b1 = b2 := by
      rcases hb1_mem with h | h | h
      · exact absurd h (vA_ne_vB π hn a2 b1).symm
      · have := congrArg Fin.val (π.injective h); dsimp only at this; exact Fin.ext (by omega)
      · exact absurd h (vB_ne_vC π hn b1 c2)
    have hc : c1 = c2 := by
      rcases hc1_mem with h | h | h
      · exact absurd h (vA_ne_vC π hn a2 c1).symm
      · exact absurd h (vB_ne_vC π hn b2 c1).symm
      · have := congrArg Fin.val (π.injective h); dsimp only at this; exact Fin.ext (by omega)
    subst ha; subst hb; subst hc; rfl

lemma exists_perm_map_finset {m : ℕ} (s1 s2 : Finset (Fin m)) (hcard : s1.card = s2.card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ x : Fin m, σ x ∈ s2 ↔ x ∈ s1 := by
  classical
  have hc1 : Fintype.card {x : Fin m // x ∈ s1} = Fintype.card {x : Fin m // x ∈ s2} := by
    simp [hcard]
  have hc2 : Fintype.card {x : Fin m // x ∉ s1} = Fintype.card {x : Fin m // x ∉ s2} := by
    have h1 : Fintype.card {x : Fin m // x ∉ s1} = (s1ᶜ).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Finset.card_compl, Fintype.card_fin, Fintype.card_coe]
    have h2 : Fintype.card {x : Fin m // x ∉ s2} = (s2ᶜ).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Finset.card_compl, Fintype.card_fin, Fintype.card_coe]
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hcard]
  let e1 : {x : Fin m // x ∈ s1} ≃ {x : Fin m // x ∈ s2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin m // x ∉ s1} ≃ {x : Fin m // x ∉ s2} := Fintype.equivOfCardEq hc2
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun x => if h : x ∈ s1 then (e1 ⟨x, h⟩).1 else (e2 ⟨x, h⟩).1
      invFun := fun y => if h : y ∈ s2 then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, h⟩).1
      left_inv := fun x => by
        by_cases h : x ∈ s1
        · simp only [h, ↓reduceDIte, (e1 ⟨x, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte, (e2 ⟨x, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases h : y ∈ s2
        · simp only [h, ↓reduceDIte, (e1.symm ⟨y, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte, (e2.symm ⟨y, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, fun x => ?_⟩
  by_cases h : x ∈ s1
  · simp [σ, h, (e1 ⟨x, h⟩).2]
  · simp [σ, h, (e2 ⟨x, h⟩).2]

lemma hitCount_mul_choose {m : ℕ} (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s0 : Finset (Fin m)) (hs0 : s0.card = 3) :
    m.choose 3 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
      ({π i, π j, π k} : Finset (Fin m)) = s0).card = Nat.factorial m := by
  classical
  let hit : Finset (Fin m) → ℕ := fun s =>
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ({π i, π j, π k} : Finset (Fin m)) = s).card
  have hconst : ∀ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)), hit s = hit s0 := by
    intro s hs
    have hcs : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨σ, hσ⟩ := exists_perm_map_finset s s0 (by omega)
    dsimp only [hit]
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      have hpeq : ({π i, π j, π k} : Finset (Fin m)) = s := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      simp only [Equiv.Perm.mul_apply, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact (hσ (π i)).mpr (by rw [← hpeq]; simp)
        · exact (hσ (π j)).mpr (by rw [← hpeq]; simp)
        · exact (hσ (π k)).mpr (by rw [← hpeq]; simp)
      · intro hy
        have hy' : σ.symm y ∈ s := (hσ (σ.symm y)).mp (by simpa using hy)
        rw [← hpeq] at hy'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with h1 | h2 | h3
        · left; simpa [h1] using (Equiv.apply_symm_apply σ y).symm
        · right; left; simpa [h2] using (Equiv.apply_symm_apply σ y).symm
        · right; right; simpa [h3] using (Equiv.apply_symm_apply σ y).symm
    · intro π1 _ π2 _ h; exact mul_left_cancel h
    · intro π hπ
      have hpeq : ({π i, π j, π k} : Finset (Fin m)) = s0 := (Finset.mem_filter.mp hπ).2
      refine ⟨σ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      ext x
      simp only [Equiv.Perm.mul_apply, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact (hσ _).mp (by simpa using (by rw [← hpeq]; simp : π i ∈ s0))
        · exact (hσ _).mp (by simpa using (by rw [← hpeq]; simp : π j ∈ s0))
        · exact (hσ _).mp (by simpa using (by rw [← hpeq]; simp : π k ∈ s0))
      · intro hx
        have hx' : σ x ∈ s0 := (hσ x).mpr hx
        rw [← hpeq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with h1 | h2 | h3
        · left; have := congrArg σ.symm h1; simpa using this
        · right; left; have := congrArg σ.symm h2; simpa using this
        · right; right; have := congrArg σ.symm h3; simpa using this
  have hsum : ∑ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)), hit s = Nat.factorial m := by
    have h1 : ∀ π : Equiv.Perm (Fin m),
        ({π i, π j, π k} : Finset (Fin m)) ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)) := by
      intro π
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have h1 : π i ≠ π j := fun h => hij (π.injective h)
      have h2 : π i ≠ π k := fun h => hik (π.injective h)
      have h3 : π j ≠ π k := fun h => hjk (π.injective h)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    have h2 : ∑ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)), hit s =
        ∑ π : Equiv.Perm (Fin m), ∑ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)),
          if ({π i, π j, π k} : Finset (Fin m)) = s then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      dsimp only [hit]; rw [Finset.card_filter]
    rw [h2]
    have h3 : ∀ π : Equiv.Perm (Fin m),
        (∑ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)),
          if ({π i, π j, π k} : Finset (Fin m)) = s then 1 else 0) = 1 := by
      intro π
      rw [Finset.sum_ite_eq]
      simp [h1 π]
    simp_rw [h3]
    simp [Fintype.card_perm]
  have h4 : ∑ s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin m)), hit s = m.choose 3 * hit s0 := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    simp
  linarith

lemma sum_perm_triCount3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 * n ≤ m)
    (ω : {e : Fin m × Fin m // e.1 < e.2} → Bool) :
    (∑ π : Equiv.Perm (Fin m), (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)) =
      (Nat.factorial m : ℝ) * ((n : ℝ) ^ 3 / (m.choose 3 : ℝ)) * (Audit.A3378.triCount ω : ℝ) := by
  classical
  have hchoose_pos : 0 < m.choose 3 := Nat.choose_pos hm
  have hnat : m.choose 3 * (∑ π : Equiv.Perm (Fin m), Audit.A3378.triCount3 (inducedTri π hn ω)) =
      n ^ 3 * (Audit.A3378.triCount ω * Nat.factorial m) := by
    have hexpand : (∑ π : Equiv.Perm (Fin m), Audit.A3378.triCount3 (inducedTri π hn ω)) =
        ∑ t : Fin n × Fin n × Fin n, ∑ s ∈ Audit.A3378.triSet ω,
          (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m)) = s).card := by
      have h1 : ∀ π : Equiv.Perm (Fin m),
          Audit.A3378.triCount3 (inducedTri π hn ω) =
            ∑ t : Fin n × Fin n × Fin n,
              if ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m)) ∈ Audit.A3378.triSet ω
              then 1 else 0 := by
        intro π
        unfold Audit.A3378.triCount3
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
        have hiff : ((inducedTri π hn ω).1 (a, b) = true ∧ (inducedTri π hn ω).2.1 (a, c) = true ∧
              (inducedTri π hn ω).2.2 (b, c) = true) ↔
            ({vA π hn a, vB π hn b, vC π hn c} : Finset (Fin m)) ∈ Audit.A3378.triSet ω := by
          dsimp only [inducedTri]
          have hesymm : ∀ x y : Fin m, Audit.A3378.epresent ω x y = Audit.A3378.epresent ω y x := by
            intro x y; unfold Audit.A3378.epresent
            by_cases hxy : x < y
            · simp [hxy, not_lt.mpr hxy.le]
            · by_cases hyx : y < x <;> simp [hxy, hyx]
          constructor
          · rintro ⟨hab, hac, hbc⟩
            unfold Audit.A3378.triSet
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem (by simp [vA_ne_vB π hn a b, vA_ne_vC π hn a c]),
                Finset.card_insert_of_notMem (by simp [vB_ne_vC π hn b c]), Finset.card_singleton]
            · intro x hx y hy hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact absurd hxy (lt_irrefl _)
              · exact hab
              · exact hac
              · rw [hesymm]; exact hab
              · exact absurd hxy (lt_irrefl _)
              · exact hbc
              · rw [hesymm]; exact hac
              · rw [hesymm]; exact hbc
              · exact absurd hxy (lt_irrefl _)
          · intro hmem
            have hall := (Finset.mem_filter.mp hmem).2
            have he : ∀ x y : Fin m, x ∈ ({vA π hn a, vB π hn b, vC π hn c} : Finset (Fin m)) →
                y ∈ ({vA π hn a, vB π hn b, vC π hn c} : Finset (Fin m)) → x ≠ y →
                Audit.A3378.epresent ω x y = true := by
              intro x y hx hy hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hall x hx y hy hlt
              · rw [hesymm]; exact hall y hy x hx hgt
            exact ⟨he _ _ (by simp) (by simp) (vA_ne_vB π hn a b),
              he _ _ (by simp) (by simp) (vA_ne_vC π hn a c),
              he _ _ (by simp) (by simp) (vB_ne_vC π hn b c)⟩
        simp only [hiff]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      have hmem_sum : ∀ π : Equiv.Perm (Fin m),
          (if ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m)) ∈ Audit.A3378.triSet ω then 1 else 0) =
            ∑ s ∈ Audit.A3378.triSet ω,
              if ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m)) = s then 1 else 0 := by
        intro π
        rw [Finset.sum_ite_eq]
      simp_rw [hmem_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.card_filter]
    rw [hexpand, Finset.mul_sum]
    have hinner : ∀ t : Fin n × Fin n × Fin n,
        m.choose 3 * (∑ s ∈ Audit.A3378.triSet ω,
          (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ({vA π hn t.1, vB π hn t.2.1, vC π hn t.2.2} : Finset (Fin m)) = s).card) =
        Audit.A3378.triCount ω * Nat.factorial m := by
      rintro ⟨a, b, c⟩
      rw [Finset.mul_sum]
      have hterm : ∀ s ∈ Audit.A3378.triSet ω,
          m.choose 3 * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ({vA π hn a, vB π hn b, vC π hn c} : Finset (Fin m)) = s).card = Nat.factorial m := by
        intro s hs
        have hcs : s.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
        let ia : Fin m := ⟨a.val, by omega⟩
        let ib : Fin m := ⟨n + b.val, by omega⟩
        let ic : Fin m := ⟨2 * n + c.val, by omega⟩
        have hab : ia ≠ ib := by intro h; have := congrArg Fin.val h; dsimp only [ia, ib] at this; omega
        have hac : ia ≠ ic := by intro h; have := congrArg Fin.val h; dsimp only [ia, ic] at this; omega
        have hbc : ib ≠ ic := by intro h; have := congrArg Fin.val h; dsimp only [ib, ic] at this; omega
        exact hitCount_mul_choose ia ib ic hab hac hbc s hcs
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      rfl
    rw [Finset.sum_congr rfl (fun t _ => hinner t), Finset.sum_const, smul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hcast : ((m.choose 3 : ℕ) : ℝ) *
      (∑ π : Equiv.Perm (Fin m), (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)) =
      ((n : ℝ) ^ 3) * ((Audit.A3378.triCount ω : ℝ) * (Nat.factorial m : ℝ)) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hnat
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h
  have hch_ne : (m.choose 3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hchoose_pos)
  field_simp [hch_ne]
  linarith

lemma triProbGT_le_triProbGT3 {m : ℕ} {p η' : ℝ}
    (hm : 30 ≤ m) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hη0 : 0 < η') (hη1 : η' ≤ 1 / 2) :
    Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) ≤
      (10 / (η' / (2 + η'))) *
        Audit.A3378.triProbGT3 (m / 3) p ((1 + η' / (2 + η')) * ((m / 3 : ℕ) : ℝ) ^ 3 * p ^ 3) := by
  classical
  let n : ℕ := m / 3
  have hn : 3 * n ≤ m := Nat.mul_div_le m 3
  have hn10 : 10 ≤ n := by dsimp only [n]; omega
  have hm_le : m ≤ 3 * n + 2 := by dsimp only [n]; omega
  let δ : ℝ := η' / (2 + η')
  have hδ := Audit.A3378.prove_claim_10 η' hη0
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2
  have hratio := Audit.A3378.prove_claim_9 η' hη0
  have hchoose_pos : (0 : ℝ) < (m.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let ρ : ℝ := (n : ℝ) ^ 3 / (m.choose 3 : ℝ)
  have hρ0 : 0 < ρ := div_pos (by positivity) hchoose_pos
  have hchoose_eq : 6 * (m.choose 3) = m * (m - 1) * (m - 2) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ m by omega)
    have h2 : Nat.factorial m = m * (m - 1) * (m - 2) * Nat.factorial (m - 3) := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      subst hk
      simp [Nat.factorial_succ]
      ring
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h2, h3] at h1
    have hne : Nat.factorial (m - 3) ≠ 0 := Nat.factorial_ne_zero _
    have hmul : (m.choose 3 * 6) * Nat.factorial (m - 3) = (m * (m - 1) * (m - 2)) * Nat.factorial (m - 3) := by
      linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) hmul
    linarith
  have hρ_le1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one hchoose_pos]
    have hnat : n ^ 3 ≤ m.choose 3 := by
      have h1 : 6 * n ^ 3 ≤ m * (m - 1) * (m - 2) := by
        have hm2 : 2 * n ≤ m - 2 := by omega
        have hm3 : 2 * n ≤ m - 1 := by omega
        have hm4 : 2 * n ≤ m := by omega
        have hmul1 : (2 * n) * (2 * n) ≤ m * (m - 1) := Nat.mul_le_mul hm4 hm3
        have hmul2 : (2 * n) * (2 * n) * (2 * n) ≤ m * (m - 1) * (m - 2) := Nat.mul_le_mul hmul1 hm2
        have h8 : (2 * n) * (2 * n) * (2 * n) = 8 * n ^ 3 := by ring
        omega
      omega
    exact_mod_cast hnat
  have hρ_ge : (1 / 10 : ℝ) ≤ ρ := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) hchoose_pos]
    have hnat : m.choose 3 ≤ 10 * n ^ 3 := by
      have h1 : m * (m - 1) * (m - 2) ≤ m ^ 3 := by
        have hmul1 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
        have hmul2 : m * (m - 1) * (m - 2) ≤ m * m * m := Nat.mul_le_mul hmul1 (by omega)
        have hpow : m * m * m = m ^ 3 := by ring
        omega
      have h2 : m ^ 3 ≤ 60 * n ^ 3 := by
        have h32 : 10 * m ≤ 32 * n := by omega
        have h32p : (10 * m) ^ 3 ≤ (32 * n) ^ 3 := Nat.pow_le_pow_left h32 3
        have e1 : (10 * m) ^ 3 = 1000 * m ^ 3 := by ring
        have e2 : (32 * n) ^ 3 = 32768 * n ^ 3 := by ring
        omega
      omega
    have hcast : (m.choose 3 : ℝ) ≤ 10 * (n : ℝ) ^ 3 := by exact_mod_cast hnat
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpt : ∀ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
      (1 + η') * (m.choose 3 : ℝ) * p ^ 3 < (Audit.A3378.triCount ω : ℝ) →
      δ / 10 ≤ (∑ π : Equiv.Perm (Fin m),
        if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
        then (1 : ℝ) else 0) / (Nat.factorial m : ℝ) := by
    intro ω hω
    let ξ : ℝ := (Audit.A3378.triCount ω : ℝ)
    have hξ0 : 0 < ξ := lt_of_le_of_lt (by positivity) hω
    let α_ω : ℝ := (∑ π : Equiv.Perm (Fin m),
      if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
      then (1 : ℝ) else 0) / (Nat.factorial m : ℝ)
    have hcomp : 1 - α_ω = (∑ π : Equiv.Perm (Fin m),
        if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
        then (1 : ℝ) else 0) / (Nat.factorial m : ℝ) := by
      dsimp only [α_ω]
      have hsum1 : (∑ π : Equiv.Perm (Fin m),
          if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 then (1 : ℝ) else 0) +
        (∑ π : Equiv.Perm (Fin m),
          if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) then (1 : ℝ) else 0) =
        (Nat.factorial m : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ π : Equiv.Perm (Fin m),
            (if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 then (1 : ℝ) else 0) +
            (if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) then (1 : ℝ) else 0) = 1 := by
          intro π
          by_cases h : (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
          · simp [h, not_lt.mpr h]
          · simp [h, not_le.mp h]
        simp_rw [h1]; simp [Fintype.card_perm]
      field_simp [ne_of_gt hfac_pos]; linarith
    have h1d_eq : (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 ≤ (1 - δ) * ρ * ξ := by
      have h1 : 1 + δ = (1 - δ) * (1 + η') := by
        have h1d : 1 - δ ≠ 0 := ne_of_gt (by linarith)
        have := (div_eq_iff h1d).mp hratio
        linarith
      have h2 : (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 = (1 - δ) * ρ * ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) := by
        rw [h1]; dsimp only [ρ]; field_simp [ne_of_gt hchoose_pos]
      rw [h2]
      exact mul_le_mul_of_nonneg_left hω.le (by nlinarith)
    have hexp_le : ρ * ξ ≤ α_ω * (1 - δ) * ρ * ξ + (1 - α_ω) * ξ := by
      have havg := sum_perm_triCount3 (by omega : 3 ≤ m) hn ω
      have hsum_bd : (∑ π : Equiv.Perm (Fin m), (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)) ≤
          (∑ π : Equiv.Perm (Fin m),
            if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
            then (1 - δ) * ρ * ξ else ξ) := by
        apply Finset.sum_le_sum; intro π _
        by_cases hle : (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
        · simp only [hle, ↓reduceIte]; exact le_trans hle h1d_eq
        · simp only [hle, ↓reduceIte]
          dsimp only [ξ]; exact_mod_cast triCount3_inducedTri_le_triCount π hn ω
      have hrhs_eq : (∑ π : Equiv.Perm (Fin m),
            if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
            then (1 - δ) * ρ * ξ else ξ) =
          (Nat.factorial m : ℝ) * (α_ω * (1 - δ) * ρ * ξ + (1 - α_ω) * ξ) := by
        have hsplit : ∀ π : Equiv.Perm (Fin m),
            (if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
             then (1 - δ) * ρ * ξ else ξ) =
            (if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
             then (1 : ℝ) else 0) * ((1 - δ) * ρ * ξ) +
            (if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
             then (1 : ℝ) else 0) * ξ := by
          intro π
          by_cases h : (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
          · simp [h, not_lt.mpr h]
          · simp [h, not_le.mp h]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hα_mul : (∑ π : Equiv.Perm (Fin m),
            if (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ) ≤ (1 + δ) * (n : ℝ) ^ 3 * p ^ 3
            then (1 : ℝ) else 0) = (Nat.factorial m : ℝ) * α_ω := by
          dsimp only [α_ω]; field_simp [ne_of_gt hfac_pos]
        have h1α_mul : (∑ π : Equiv.Perm (Fin m),
            if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
            then (1 : ℝ) else 0) = (Nat.factorial m : ℝ) * (1 - α_ω) := by
          rw [hcomp]; field_simp [ne_of_gt hfac_pos]
        rw [hα_mul, h1α_mul]; ring
      rw [havg, hrhs_eq] at hsum_bd
      have hle' : (Nat.factorial m : ℝ) * (ρ * ξ) ≤ (Nat.factorial m : ℝ) * (α_ω * (1 - δ) * ρ * ξ + (1 - α_ω) * ξ) := by
        have : (Nat.factorial m : ℝ) * ρ * ξ = (Nat.factorial m : ℝ) * (ρ * ξ) := by ring
        linarith
      exact le_of_mul_le_mul_left hle' hfac_pos
    have h11 := Audit.A3378.prove_claim_11 ρ δ ξ α_ω hδ0 hδ1 hρ0 hρ_le1 hξ0 hexp_le
    have hden_le1 : 1 - ρ + ρ * δ ≤ 1 := by nlinarith
    have hden_pos : 0 < 1 - ρ + ρ * δ := Audit.A3378.prove_claim_25 ρ δ hδ0 hδ1 hρ0.le hρ_le1
    have hfrac : δ / 10 ≤ ρ * δ / (1 - ρ + ρ * δ) := by
      have h1 : ρ * δ ≤ ρ * δ / (1 - ρ + ρ * δ) := by
        rw [le_div_iff₀ hden_pos]; nlinarith [mul_pos hρ0 hδ0]
      have h2 : δ / 10 ≤ ρ * δ := by nlinarith
      linarith
    rw [← hcomp]; linarith
  have hstep : (δ / 10) * Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) ≤
      Audit.A3378.triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3) := by
    unfold Audit.A3378.triProbGT
    rw [Finset.mul_sum]
    calc (∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
          (δ / 10) * (if (1 + η') * (m.choose 3 : ℝ) * p ^ 3 < (Audit.A3378.triCount ω : ℝ)
            then Audit.A3378.gWeight p ω else 0))
        ≤ ∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
            ((∑ π : Equiv.Perm (Fin m),
              if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
              then (1 : ℝ) else 0) / (Nat.factorial m : ℝ)) * Audit.A3378.gWeight p ω := by
          apply Finset.sum_le_sum; intro ω _
          have hw := gWeight_nonneg hp0.le hp1 ω
          by_cases hω : (1 + η') * (m.choose 3 : ℝ) * p ^ 3 < (Audit.A3378.triCount ω : ℝ)
          · simp only [hω, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hpt ω hω) hw
          · simp only [hω, ↓reduceIte, mul_zero]
            apply mul_nonneg _ hw
            apply div_nonneg _ hfac_pos.le
            apply Finset.sum_nonneg; intro _ _; split_ifs <;> norm_num
      _ = (∑ π : Equiv.Perm (Fin m),
            ∑ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
              (if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
               then (1 : ℝ) else 0) * Audit.A3378.gWeight p ω) / (Nat.factorial m : ℝ) := by
          have hrew : ∀ ω : {e : Fin m × Fin m // e.1 < e.2} → Bool,
              ((∑ π : Equiv.Perm (Fin m),
                if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
                then (1 : ℝ) else 0) / (Nat.factorial m : ℝ)) * Audit.A3378.gWeight p ω =
              (∑ π : Equiv.Perm (Fin m),
                (if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 (inducedTri π hn ω) : ℝ)
                 then (1 : ℝ) else 0) * Audit.A3378.gWeight p ω) / (Nat.factorial m : ℝ) := by
            intro ω; rw [div_mul_eq_mul_div, Finset.sum_mul]
          simp_rw [hrew, ← Finset.sum_div]
          congr 1; exact Finset.sum_comm
      _ = (∑ _π : Equiv.Perm (Fin m), Audit.A3378.triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3)) /
            (Nat.factorial m : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl; intro π _
          rw [sum_gWeight_inducedTri π hn p (fun τ =>
            if (1 + δ) * (n : ℝ) ^ 3 * p ^ 3 < (Audit.A3378.triCount3 τ : ℝ) then (1 : ℝ) else 0)]
          unfold Audit.A3378.triProbGT3
          apply Finset.sum_congr rfl; intro τ _; split_ifs <;> simp
      _ = Audit.A3378.triProbGT3 n p ((1 + δ) * (n : ℝ) ^ 3 * p ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [Fintype.card_perm]
          field_simp [ne_of_gt hfac_pos]
  have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 10 / δ by positivity)
  have hsimp : (10 / δ) * ((δ / 10) * Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3)) =
      Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) := by
    field_simp [ne_of_gt hδ0]
  dsimp only [n, δ] at hmul hsimp
  linarith

/- Part 6: Boundary cases, small m, and main theorem Audit.A3378.claim_1 -/

lemma triProbGT_mono_thr {m : ℕ} {p thr1 thr2 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : thr1 ≤ thr2) :
    Audit.A3378.triProbGT m p thr2 ≤ Audit.A3378.triProbGT m p thr1 := by
  unfold Audit.A3378.triProbGT
  apply Finset.sum_le_sum; intro ω _
  by_cases h2 : thr2 < (Audit.A3378.triCount ω : ℝ)
  · simp [h2, lt_of_le_of_lt h h2]
  · simp only [h2, ↓reduceIte]; split_ifs
    · exact gWeight_nonneg hp0 hp1 ω
    · exact le_rfl

lemma triProbGT_small_m_le {m : ℕ} {p thr : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hthr : 0 ≤ thr) :
    Audit.A3378.triProbGT m p thr ≤ 1 - (1 - p) ^ (m ^ 2) := by
  classical
  let ω0 : {e : Fin m × Fin m // e.1 < e.2} → Bool := fun _ => false
  have hcnt0 : Audit.A3378.triCount ω0 = 0 := by
    unfold Audit.A3378.triCount Audit.A3378.triSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hall
    have hcs : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    have hne : 1 < s.card := by omega
    obtain ⟨i, hi, j, hj, hne_ij⟩ := Finset.one_lt_card.mp hne
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · have h := hall i hi j hj hlt
      simp [Audit.A3378.epresent, ω0, hlt] at h
    · have h := hall j hj i hi hgt
      simp [Audit.A3378.epresent, ω0, hgt] at h
  have hle_compl : Audit.A3378.triProbGT m p thr + Audit.A3378.gWeight p ω0 ≤ 1 := by
    rw [← sum_gWeight_eq_one (m := m) p]
    unfold Audit.A3378.triProbGT
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω0),
      ← Finset.add_sum_erase Finset.univ (fun ω => Audit.A3378.gWeight p ω) (Finset.mem_univ ω0)]
    have h0 : ¬ thr < (Audit.A3378.triCount ω0 : ℝ) := by rw [hcnt0]; simp; linarith
    simp only [h0, ↓reduceIte, zero_add]
    rw [add_comm]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum; intro ω _
    split_ifs
    · exact le_rfl
    · exact gWeight_nonneg hp0 hp1 ω
  have hwt0 : (1 - p) ^ (m ^ 2) ≤ Audit.A3378.gWeight p ω0 := by
    unfold Audit.A3378.gWeight
    simp only [ω0, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ]
    have hcard_le : Fintype.card {e : Fin m × Fin m // e.1 < e.2} ≤ m ^ 2 := by
      calc Fintype.card {e : Fin m × Fin m // e.1 < e.2}
          ≤ Fintype.card (Fin m × Fin m) := Fintype.card_subtype_le _
        _ = m ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, pow_two]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard_le
  linarith

theorem solution : Audit.A3378.claim_1 := by
  intro η hη
  let η' : ℝ := min η (1 / 2)
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 2 := min_le_right η (1 / 2)
  have hη'_le : η' ≤ η := min_le_left η (1 / 2)
  let δ : ℝ := η' / (2 + η')
  have hδ0 : 0 < δ := (Audit.A3378.prove_claim_10 η' hη'0).1
  have hδ1 : δ ≤ 1 / 5 := by
    dsimp only [δ]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 + η')]
    linarith
  obtain ⟨N0, hN0_100, htri⟩ := tripartite_upper_tail hδ0 hδ1
  let M0 : ℕ := 3 * N0
  have hM0_ge : 300 ≤ M0 := by dsimp only [M0]; omega
  let q0 : ℝ := 1 - (1 + η') ^ (-(1 : ℝ) / 3)
  have hq0_pos : 0 < q0 := by
    dsimp only [q0]
    have h1 : (1 + η') ^ (-(1 : ℝ) / 3) < 1 := by
      rw [neg_div, Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    linarith
  have hlogM0_pos : 0 < Real.log (M0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M0))
  let c1 : ℝ := (1 / 2048) * (δ / 300) ^ 4
  let c2 : ℝ := (1 / 2) * q0 ^ (M0 ^ 2) / ((M0 : ℝ) ^ 2 * Real.log (M0 : ℝ))
  let c : ℝ := min c1 c2
  have hc1_pos : 0 < c1 := by dsimp only [c1]; positivity
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hc_pos : 0 < c := lt_min hc1_pos hc2_pos
  refine ⟨c, hc_pos, ?_⟩
  intro m hm p hp0 hp1 hplog
  have hmono_η : Audit.A3378.triProbGT m p ((1 + η) * (m.choose 3 : ℝ) * p ^ 3) ≤
      Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) := by
    apply triProbGT_mono_thr hp0.le hp1
    have h1 : 1 + η' ≤ 1 + η := by linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (m.choose 3 : ℝ) * p ^ 3 by positivity)
    linarith
  by_cases htriv : m ≤ 2 ∨ 1 ≤ (1 + η') * p ^ 3
  · have hzero : Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) = 0 := by
      unfold Audit.A3378.triProbGT
      apply Finset.sum_eq_zero; intro ω _
      have hle : (Audit.A3378.triCount ω : ℝ) ≤ (1 + η') * (m.choose 3 : ℝ) * p ^ 3 := by
        have hch := Audit.A3378.triCount_le_choose ω
        rcases htriv with hm2 | hp3
        · have hc0 : m.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hc0] at hch ⊢; simp at hch ⊢; exact hch
        · have hmul := mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg (m.choose 3))
          linarith
      simp [not_lt.mpr hle]
    have hrhs_pos : 0 < p ^ (c * (m : ℝ) ^ 2 * p ^ 2) := Real.rpow_pos_of_pos hp0 _
    linarith
  · push Not at htriv
    rcases htriv with ⟨hm3, hp_small_η⟩
    have hp_lt1 : p < 1 := by
      by_contra h
      have h1 : 1 ≤ p ^ 3 := one_le_pow₀ (not_lt.mp h)
      nlinarith
    have hrpow_eq : p ^ (c * (m : ℝ) ^ 2 * p ^ 2) =
        Real.exp (-c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
      have h13 := Audit.A3378.prove_claim_13 p c ((m : ℝ) ^ 2 * p ^ 2) hp0 hp_lt1
      have hl : c * ((m : ℝ) ^ 2 * p ^ 2) = c * (m : ℝ) ^ 2 * p ^ 2 := by ring
      have hr : -(c * ((m : ℝ) ^ 2 * p ^ 2)) * Real.log (1 / p) = -c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p) := by ring
      rw [← hl, h13, hr]
    by_cases hm_small : m < M0
    · have hp_lt_inv : p < (1 + η') ^ (-(1 : ℝ) / 3) := by
        have h1 : p ^ 3 < (1 + η')⁻¹ := by
          rw [← one_div, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + η')]; linarith
        have hpow := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_natCast p 3, ← Real.rpow_mul hp0.le,
          Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)] at hpow
        norm_num at hpow
        simpa [neg_div] using hpow
      have h1mp : q0 ≤ 1 - p := by dsimp only [q0]; linarith
      have hprob_le : Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) ≤ 1 - q0 ^ (M0 ^ 2) := by
        have h1 := triProbGT_small_m_le (m := m) (p := p)
          (thr := (1 + η') * (m.choose 3 : ℝ) * p ^ 3) hp0.le hp1 (by positivity)
        have h2 : q0 ^ (M0 ^ 2) ≤ (1 - p) ^ (m ^ 2) := by
          have hq1 : q0 ≤ 1 := by
            dsimp only [q0]; linarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + η') (-(1 : ℝ) / 3)]
          have h3 : q0 ^ (M0 ^ 2) ≤ q0 ^ (m ^ 2) :=
            pow_le_pow_of_le_one hq0_pos.le hq1 (Nat.pow_le_pow_left hm_small.le 2)
          have h4 : q0 ^ (m ^ 2) ≤ (1 - p) ^ (m ^ 2) :=
            pow_le_pow_left₀ hq0_pos.le h1mp (m ^ 2)
          exact le_trans h3 h4
        linarith
      have hlogp_le : Real.log (1 / p) ≤ Real.log (M0 : ℝ) := by
        have hlog3 : 1 ≤ Real.log (m : ℝ) := by
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          have := Real.log_le_log (Real.exp_pos 1) (le_trans he1 hm3r)
          rwa [Real.log_exp] at this
        have hp_ge_invM : (M0 : ℝ)⁻¹ ≤ p := by
          have h1 : (M0 : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast hm_small.le)
          have h2 : (m : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ * Real.log (m : ℝ) := by
            nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ))]
          linarith
        have hdiv : 1 / p ≤ (M0 : ℝ) := by
          rw [one_div]; exact (inv_le_comm₀ (by positivity) hp0).mp hp_ge_invM
        exact Real.log_le_log (div_pos one_pos hp0) hdiv
      have hx_le : c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p) ≤ (1 / 2) * q0 ^ (M0 ^ 2) := by
        have hm2p2 : (m : ℝ) ^ 2 * p ^ 2 ≤ (M0 : ℝ) ^ 2 := by
          have h1 : (m : ℝ) ^ 2 ≤ (M0 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm_small.le) 2
          have h2 : p ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (m : ℝ)]
        have hlognn : 0 ≤ Real.log (1 / p) := Audit.A3378.prove_claim_26 p hp0 hp1
        have hprod : (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p) ≤ (M0 : ℝ) ^ 2 * Real.log (M0 : ℝ) :=
          mul_le_mul hm2p2 hlogp_le hlognn (by positivity)
        have hc_le : c ≤ c2 := min_le_right c1 c2
        have h1 : c * ((m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ≤ c2 * ((M0 : ℝ) ^ 2 * Real.log (M0 : ℝ)) :=
          mul_le_mul hc_le hprod (by positivity) hc2_pos.le
        have h2 : c2 * ((M0 : ℝ) ^ 2 * Real.log (M0 : ℝ)) = (1 / 2) * q0 ^ (M0 ^ 2) := by
          dsimp only [c2]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < (M0 : ℝ) ^ 2 * Real.log (M0 : ℝ))]
        linarith
      have hexp_ge : 1 - (1 / 2) * q0 ^ (M0 ^ 2) ≤ Real.exp (-c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
        have h1 := Real.add_one_le_exp (-c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p))
        linarith
      have hqpow_pos : 0 < q0 ^ (M0 ^ 2) := pow_pos hq0_pos _
      rw [hrpow_eq]
      linarith
    · have hm_ge : M0 ≤ m := not_lt.mp hm_small
      let n : ℕ := m / 3
      have hn_ge : N0 ≤ n := by dsimp only [n, M0] at *; omega
      have hδ_lt_η' : δ < η' := by
        dsimp only [δ]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 + η')]; nlinarith
      have hp_small_δ : (1 + δ) * p ^ 3 < 1 := by nlinarith [pow_pos hp0 3]
      have hnp_log : (1 / 4) * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
        have hmp : Real.log (m : ℝ) < (m : ℝ) * p := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hmul := mul_lt_mul_of_pos_left hplog hm_pos
          have hcancel : (m : ℝ) * ((m : ℝ)⁻¹ * Real.log (m : ℝ)) = Real.log (m : ℝ) := by
            field_simp [ne_of_gt hm_pos]
          linarith
        have hm_le_4n : (m : ℝ) ≤ 4 * (n : ℝ) := by
          have : m ≤ 4 * n := by dsimp only [n]; omega
          exact_mod_cast this
        have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
          have : n ≤ m := Nat.div_le_self m 3
          exact_mod_cast this
        have hlog_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_m
        have hmp_le : (m : ℝ) * p ≤ 4 * (n : ℝ) * p := by nlinarith
        linarith
      have hred := triProbGT_le_triProbGT3 (by omega : 30 ≤ m) hp0 hp1 hη'0 hη'1
      have h3 := htri n hn_ge p hp0 hp_small_δ hnp_log
      have hcomb : Audit.A3378.triProbGT m p ((1 + η') * (m.choose 3 : ℝ) * p ^ 3) ≤
          (1 / 2) * Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
        have hmul := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 10 / δ by positivity)
        have hsimp : (10 / δ) * ((δ / 20) *
            Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p))) =
            (1 / 2) * Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
          field_simp [ne_of_gt hδ0]; ring
        dsimp only [n, δ] at h3 hmul hsimp ⊢
        linarith
      have hexp_le : Real.exp (-(1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) ≤
          Real.exp (-c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := by
        apply Real.exp_le_exp.mpr
        have hm2_le : (m : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by
          have h4n : (m : ℝ) ≤ 4 * (n : ℝ) := by
            have : m ≤ 4 * n := by dsimp only [n]; omega
            exact_mod_cast this
          have := pow_le_pow_left₀ (Nat.cast_nonneg m) h4n 2
          linarith
        have hc_le : c ≤ c1 := min_le_left c1 c2
        have hlognn : 0 ≤ Real.log (1 / p) := Audit.A3378.prove_claim_26 p hp0 hp1
        have h1 : c * (m : ℝ) ^ 2 ≤ c1 * (16 * (n : ℝ) ^ 2) :=
          mul_le_mul hc_le hm2_le (sq_nonneg _) hc1_pos.le
        have h2 : c1 * (16 * (n : ℝ) ^ 2) = (1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2 := by
          dsimp only [c1]; ring
        have h3' := mul_le_mul_of_nonneg_right (by linarith : c * (m : ℝ) ^ 2 ≤ (1 / 128) * (δ / 300) ^ 4 * (n : ℝ) ^ 2)
          (show (0 : ℝ) ≤ p ^ 2 * Real.log (1 / p) by positivity)
        linarith
      rw [hrpow_eq]
      have hexp_pos : 0 < Real.exp (-c * (m : ℝ) ^ 2 * p ^ 2 * Real.log (1 / p)) := Real.exp_pos _
      linarith

end Sub.S6291
