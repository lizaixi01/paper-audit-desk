import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2454

private lemma prod_X_pow_univ {n : ℕ} (K : Type) [Field K] (u : Fin n →₀ ℕ) :
    ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (u i) =
      MvPolynomial.monomial u (1 : K) := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ u.support) ?_
  intro i _ hi
  have h0 : u i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h0, pow_zero]

private lemma mem_monomPrime_iff {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n))
    (f : MvPolynomial (Fin n) K) :
    f ∈ Audit.A1673.monomPrime K A ↔
      ∀ v ∈ f.support, ∃ i ∈ A, 0 < v i := by
  letI : DecidableEq K := Classical.decEq K
  let J : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {g | ∀ v ∈ g.support, ∃ i ∈ A, 0 < v i}
      add_mem' := fun {g h} hg hh v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
        · exact hg v hv1
        · exact hh v hv2
      zero_mem' := fun v hv => by simp at hv
      smul_mem' := fun g h hh w hw => by
        have hm := MvPolynomial.support_mul g h hw
        rcases Finset.mem_add.mp hm with ⟨u, _, v, hv, rfl⟩
        obtain ⟨i, hiA, hiv⟩ := hh v hv
        exact ⟨i, hiA, Nat.add_pos_right (u i) hiv⟩ }
  constructor
  · intro hf
    have hle : Audit.A1673.monomPrime K A ≤ J := by
      unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hiA, rfl⟩ v hv
      change v ∈ (MvPolynomial.X i : MvPolynomial (Fin n) K).support at hv
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hv
      subst hv
      exact ⟨i, hiA, by simp⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨i, hiA, hiv⟩ := hf v hv
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        MvPolynomial.C (f.coeff v) *
          MvPolynomial.monomial (v - Finsupp.single i 1) (1 : K) *
          MvPolynomial.X i := by
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one,
        Finsupp.sub_add_single_one_cancel (Nat.pos_iff_ne_zero.mp hiv)]
    rw [hmul]
    refine Ideal.mul_mem_left _ _ ?_
    unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    exact Ideal.subset_span ⟨i, hiA, rfl⟩

private lemma monomPrime_isPrime {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    (Audit.A1673.monomPrime K A).IsPrime := by
  letI : DecidableEq K := Classical.decEq K
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K A := htop.symm ▸ Submodule.mem_top
    rw [mem_monomPrime_iff] at h1
    have h0_supp : (0 : Fin n →₀ ℕ) ∈ (1 : MvPolynomial (Fin n) K).support := by
      rw [MvPolynomial.support_one]
      exact Finset.mem_singleton_self _
    obtain ⟨i, _, hi⟩ := h1 0 h0_supp
    simp at hi
  · intro a b hab
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨ha, hb⟩ := hneither
    rw [mem_monomPrime_iff] at ha hb
    push Not at ha hb
    let S := a.support ∪ b.support
    let B : ℕ := S.sup (fun w => Finset.univ.sup (fun i : Fin n => w i)) + 1
    let wt (w : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, w i * B ^ i.1
    have hwt_add : ∀ w₁ w₂ : Fin n →₀ ℕ, wt (w₁ + w₂) = wt w₁ + wt w₂ := fun w₁ w₂ => by
      dsimp [wt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (w₁ i + w₂ i) * B ^ i.1 = w₁ i * B ^ i.1 + w₂ i * B ^ i.1
      rw [add_mul]
    have hB : 0 < B := Nat.succ_pos _
    have hB_lt : ∀ w ∈ S, ∀ i : Fin n, w i < B := fun w hw i => by
      have h1 : w i ≤ Finset.univ.sup (fun j : Fin n => w j) :=
        Finset.le_sup (f := fun j : Fin n => w j) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j : Fin n => w j) ≤
          S.sup (fun w => Finset.univ.sup (fun j : Fin n => w j)) :=
        Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin n => w j)) hw
      omega
    have sum_pow_lt : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i : Fin n, i.1 < m → w i < B) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i * B ^ i.1 < B ^ m := by
      intro m
      induction m with
      | zero =>
        intro w _
        have h0 : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ => by omega
        rw [h0, Finset.sum_empty, pow_zero]
        exact Nat.zero_lt_one
      | succ m ih =>
        intro w hw
        by_cases hm : m < n
        · let im : Fin n := ⟨m, hm⟩
          have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
              insert im (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [im]
            omega
          have him_not : im ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by simp [im]
          have ih' := ih w fun i hi => hw i (Nat.lt_succ_of_lt hi)
          have hwm : w im + 1 ≤ B := hw im (Nat.lt_succ_self m)
          rw [hsplit, Finset.sum_insert him_not]
          have hmul : w im * B ^ m + B ^ m ≤ B * B ^ m := by
            calc w im * B ^ m + B ^ m = (w im + 1) * B ^ m := by ring
              _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hwm
          rw [pow_succ']
          dsimp only [im] at hmul ⊢
          omega
        · have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
              Finset.univ.filter (fun i : Fin n => i.1 < m) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hi := i.isLt
            omega
          have ih' := ih w fun i hi => hw i (Nat.lt_succ_of_lt hi)
          have hpow : B ^ m ≤ B ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.le_mul_of_pos_left _ hB
          rw [hfilt]
          omega
    have weight_inj : ∀ w₁ w₂ : Fin n →₀ ℕ,
        (∀ i : Fin n, w₁ i < B) → (∀ i : Fin n, w₂ i < B) → wt w₁ = wt w₂ → w₁ = w₂ := by
      intro w₁ w₂ hw₁ hw₂ heq
      by_contra hne
      let diff := Finset.univ.filter (fun i : Fin n => w₁ i ≠ w₂ i)
      have hne_diff : diff.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hne
        ext i
        by_contra hi
        have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [h0] at hmem
        exact Finset.notMem_empty i hmem
      let im := diff.max' hne_diff
      have him_ne : w₁ im ≠ w₂ im := (Finset.mem_filter.mp (Finset.max'_mem diff hne_diff)).2
      have hgt_eq : ∀ i : Fin n, im < i → w₁ i = w₂ i := fun i hi => by
        by_contra hni
        exact absurd hi (not_lt_of_ge (Finset.le_max' diff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)))
      have hsplit : ∀ w : Fin n →₀ ℕ,
          ∑ i : Fin n, w i * B ^ i.1 =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < im.1), w i * B ^ i.1) +
            w im * B ^ im.1 +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w i * B ^ i.1) := by
        intro w
        have h1 : (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun i => i.1 < im.1) ∪ ({im} ∪ Finset.univ.filter (fun i => im < i)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, Fin.lt_def, true_iff]
          omega
        have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < im.1))
            ({im} ∪ Finset.univ.filter (fun i : Fin n => im < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_filter] at hi1
          rcases Finset.mem_union.mp hi2 with hi2' | hi2'
          · rw [Finset.mem_singleton] at hi2'; subst hi2'; omega
          · rw [Finset.mem_filter] at hi2'; exact absurd hi2'.2 (not_lt_of_gt hi1.2)
        have hdisj2 : Disjoint ({im} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => im < i)) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          exact fun h => absurd h.2 (lt_irrefl _)
        conv_lhs =>
          rw [h1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, ← add_assoc]
      dsimp [wt] at heq
      rw [hsplit w₁, hsplit w₂] at heq
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₁ i * B ^ i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₂ i * B ^ i.1 :=
        Finset.sum_congr rfl fun i hi => by rw [hgt_eq i (Finset.mem_filter.mp hi).2]
      rw [htail] at heq
      have hlow1 := sum_pow_lt im.1 w₁ fun i _ => hw₁ i
      have hlow2 := sum_pow_lt im.1 w₂ fun i _ => hw₂ i
      rcases lt_or_gt_of_ne him_ne with hlt | hlt
      · have hmul : w₁ im * B ^ im.1 + B ^ im.1 ≤ w₂ im * B ^ im.1 := by
          calc w₁ im * B ^ im.1 + B ^ im.1 = (w₁ im + 1) * B ^ im.1 := by ring
            _ ≤ w₂ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
        omega
      · have hmul : w₂ im * B ^ im.1 + B ^ im.1 ≤ w₁ im * B ^ im.1 := by
          calc w₂ im * B ^ im.1 + B ^ im.1 = (w₂ im + 1) * B ^ im.1 := by ring
            _ ≤ w₁ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
        omega
    let Sa := a.support.filter (fun v => ∀ i ∈ A, v i ≤ 0)
    let Sb := b.support.filter (fun w => ∀ i ∈ A, w i ≤ 0)
    have ha_ne : Sa.Nonempty := by
      obtain ⟨v, hv, hva⟩ := ha
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hva⟩⟩
    have hb_ne : Sb.Nonempty := by
      obtain ⟨w, hw, hwb⟩ := hb
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwb⟩⟩
    obtain ⟨u_max, hu_max_mem, hu_max_wt⟩ := Finset.exists_mem_eq_sup Sa ha_ne wt
    obtain ⟨v_max, hv_max_mem, hv_max_wt⟩ := Finset.exists_mem_eq_sup Sb hb_ne wt
    have hu_supp := (Finset.mem_filter.mp hu_max_mem).1
    have hv_supp := (Finset.mem_filter.mp hv_max_mem).1
    have hprod_coeff : (a * b).coeff (u_max + v_max) = a.coeff u_max * b.coeff v_max := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_single (u_max, v_max) ?_ ?_
      · rintro ⟨w₁, w₂⟩ hw hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
        by_cases hw1 : a.coeff w₁ = 0
        · rw [hw1, zero_mul]
        · by_cases hw2 : b.coeff w₂ = 0
          · rw [hw2, mul_zero]
          · have hmem1 : w₁ ∈ a.support := MvPolynomial.mem_support_iff.mpr hw1
            have hmem2 : w₂ ∈ b.support := MvPolynomial.mem_support_iff.mpr hw2
            by_cases h1A : ∀ i ∈ A, w₁ i ≤ 0
            · have h2A : ∀ i ∈ A, w₂ i ≤ 0 := fun i hiA => by
                have hle : (u_max + v_max) i = 0 := by
                  have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
                  have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
                  change u_max i + v_max i = 0; omega
                have hw_i : (w₁ + w₂) i = (u_max + v_max) i := by rw [hw]
                change w₁ i + w₂ i = (u_max + v_max) i at hw_i
                omega
              have hw1S : w₁ ∈ Sa := Finset.mem_filter.mpr ⟨hmem1, h1A⟩
              have hw2S : w₂ ∈ Sb := Finset.mem_filter.mpr ⟨hmem2, h2A⟩
              have hle1 : wt w₁ ≤ wt u_max := by rw [← hu_max_wt]; exact Finset.le_sup hw1S
              have hle2 : wt w₂ ≤ wt v_max := by rw [← hv_max_wt]; exact Finset.le_sup hw2S
              have hsum_wt : wt w₁ + wt w₂ = wt u_max + wt v_max := by
                rw [← hwt_add, ← hwt_add, hw]
              have hw1_wt : wt w₁ = wt u_max := by omega
              have hw2_wt : wt w₂ = wt v_max := by omega
              have hw1_eq := weight_inj w₁ u_max
                (hB_lt w₁ (Finset.mem_union_left _ hmem1))
                (hB_lt u_max (Finset.mem_union_left _ hu_supp)) hw1_wt
              have hw2_eq := weight_inj w₂ v_max
                (hB_lt w₂ (Finset.mem_union_right _ hmem2))
                (hB_lt v_max (Finset.mem_union_right _ hv_supp)) hw2_wt
              exact absurd (Prod.ext hw1_eq hw2_eq) hne
            · push Not at h1A
              obtain ⟨i, hiA, hi_pos⟩ := h1A
              have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
              have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
              have hw_i : (w₁ + w₂) i = (u_max + v_max) i := by rw [hw]
              change w₁ i + w₂ i = u_max i + v_max i at hw_i
              omega
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    have hprod_supp : u_max + v_max ∈ (a * b).support := by
      rw [MvPolynomial.mem_support_iff, hprod_coeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu_supp)
        (MvPolynomial.mem_support_iff.mp hv_supp)
    obtain ⟨i, hiA, hi_pos⟩ := ((mem_monomPrime_iff K A (a * b)).mp hab) (u_max + v_max) hprod_supp
    have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
    have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
    change 0 < u_max i + v_max i at hi_pos
    omega

private lemma monomPrime_eq_iff {n : ℕ} (K : Type) [Field K] {A B : Finset (Fin n)} :
    Audit.A1673.monomPrime K A = Audit.A1673.monomPrime K B ↔ A = B := by
  constructor
  · intro heq
    ext i
    have hX : ∀ C : Finset (Fin n),
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K C ↔ i ∈ C := by
      intro C
      rw [mem_monomPrime_iff]
      constructor
      · intro h
        have hsupp : Finsupp.single i 1 ∈ (MvPolynomial.X i : MvPolynomial (Fin n) K).support := by
          rw [MvPolynomial.support_X]
          exact Finset.mem_singleton_self _
        obtain ⟨j, hjC, hj_pos⟩ := h _ hsupp
        by_cases hji : j = i
        · subst hji; exact hjC
        · rw [Finsupp.single_eq_of_ne hji] at hj_pos; omega
      · intro hiC v hv
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hv
        subst hv
        exact ⟨i, hiC, by simp⟩
    rw [← hX A, ← hX B, heq]
  · intro h; subst h; rfl

private lemma prod_X_eq_monomial {ι : Type*} [DecidableEq ι] {n : ℕ} (K : Type) [Field K]
    (S : Finset ι) (c : ι → Fin n) :
    (∏ i ∈ S, (MvPolynomial.X (c i) : MvPolynomial (Fin n) K)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) := by
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma prod_monomPrime_eq_span {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n)) :
    (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) =
      Ideal.span {f : MvPolynomial (Fin n) K |
        ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
          f = MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)} := by
  apply le_antisymm
  · induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top]
      have h1 : (1 : MvPolynomial (Fin n) K) ∈
          Ideal.span {f : MvPolynomial (Fin n) K |
            ∃ c : ι → Fin n, (∀ i ∈ (∅ : Finset ι), c i ∈ F i) ∧
              f = MvPolynomial.monomial (∑ i ∈ (∅ : Finset ι), Finsupp.single (c i) 1) (1 : K)} := by
        refine Ideal.subset_span ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        rw [Finset.sum_empty]
        simp
      rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hmul : Audit.A1673.monomPrime K (F a) * (∏ i ∈ s, Audit.A1673.monomPrime K (F i)) ≤
          Audit.A1673.monomPrime K (F a) *
            Ideal.span {f : MvPolynomial (Fin n) K |
              ∃ c : ι → Fin n, (∀ i ∈ s, c i ∈ F i) ∧
                f = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) 1) (1 : K)} :=
        Ideal.mul_mono_right ih
      refine hmul.trans ?_
      rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      rw [Finset.mem_coe] at hj
      refine Ideal.subset_span ⟨fun i => if i = a then j else c i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hj]
        · have hne : i ≠ a := fun h => ha (h ▸ his)
          simp [hne, hc i his]
      · change (MvPolynomial.X j : MvPolynomial (Fin n) K) *
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) 1) (1 : K) =
          MvPolynomial.monomial (∑ i ∈ insert a s, Finsupp.single (if i = a then j else c i) 1) (1 : K)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun t => MvPolynomial.monomial t (1 : K)) ?_
        rw [Finset.sum_insert ha]
        simp only [ite_true]
        exact congrArg (Finsupp.single j 1 + ·)
          (Finset.sum_congr rfl fun i his => by
            have hne : i ≠ a := fun h => ha (h ▸ his)
            simp only [hne, ↓reduceIte])
  · rw [Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, ← prod_X_eq_monomial K S c]
    exact Ideal.prod_mem_prod fun i hi => by
      rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn]
      exact Ideal.subset_span ⟨c i, hc i hi, rfl⟩

private lemma prod_monomPrime_mem_iff {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n))
    (f : MvPolynomial (Fin n) K) :
    f ∈ (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) ↔
      ∀ v ∈ f.support, ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
        ∑ i ∈ S, Finsupp.single (c i) 1 ≤ v := by
  letI : DecidableEq K := Classical.decEq K
  rw [prod_monomPrime_eq_span hn]
  let T : Set (Fin n →₀ ℕ) :=
    {w | ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧ w = ∑ i ∈ S, Finsupp.single (c i) 1}
  let J : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {g | ∀ v ∈ g.support, ∃ w ∈ T, w ≤ v}
      add_mem' := fun {g h} hg hh v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
        · exact hg v hv1
        · exact hh v hv2
      zero_mem' := fun v hv => by simp at hv
      smul_mem' := fun g h hh w hw => by
        rcases Finset.mem_add.mp (MvPolynomial.support_mul g h hw) with ⟨u, _, v, hv, rfl⟩
        obtain ⟨w0, hw0T, hw0v⟩ := hh v hv
        exact ⟨w0, hw0T, hw0v.trans (le_add_self)⟩ }
  constructor
  · intro hf
    have hle : Ideal.span {f : MvPolynomial (Fin n) K |
        ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
          f = MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)} ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨c, hc, rfl⟩ v hv
      change v ∈ (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)).support at hv
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
        Finset.mem_singleton] at hv
      subst hv
      exact ⟨∑ i ∈ S, Finsupp.single (c i) 1, ⟨c, hc, rfl⟩, le_rfl⟩
    intro v hv
    obtain ⟨w, ⟨c, hc, rfl⟩, hle'⟩ := hle hf v hv
    exact ⟨c, hc, hle'⟩
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨c, hc, hle⟩ := hf v hv
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        MvPolynomial.C (f.coeff v) *
          MvPolynomial.monomial (v - ∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) *
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) := by
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le hle]
    rw [hmul]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, hc, rfl⟩)

private lemma prod_monomPrime_is_monomial {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n)) :
    ∀ f ∈ (∏ i ∈ S, Audit.A1673.monomPrime K (F i)),
      ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈
        (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) := by
  letI : DecidableEq K := Classical.decEq K
  intro f hf v hv
  rw [prod_monomPrime_mem_iff hn] at hf ⊢
  intro w hw
  simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
  rw [hw]
  exact hf v hv

private lemma assSet_monomial_witness {n : ℕ} (K : Type) [Field K]
    (J : Ideal (MvPolynomial (Fin n) K))
    (hJ_mon : ∀ f ∈ J, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ J)
    (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P ∈ Audit.A1673.assSet J) :
    ∃ (A : Finset (Fin n)) (v : Fin n →₀ ℕ),
      P = Audit.A1673.monomPrime K A ∧
      MvPolynomial.monomial v (1 : K) ∉ J ∧
      (∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v (1 : K) ∈ J) ∧
      (∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) → MvPolynomial.monomial (v + u) (1 : K) ∉ J) := by
  letI : DecidableEq K := Classical.decEq K
  let R := MvPolynomial (Fin n) K
  letI : DecidablePred (fun v : Fin n →₀ ℕ => MvPolynomial.monomial v (1 : K) ∈ J) :=
    Classical.decPred _
  letI : DecidablePred (fun w : Fin n →₀ ℕ => MvPolynomial.monomial w (1 : K) ∈ P) :=
    Classical.decPred _
  letI : DecidablePred (fun i : Fin n => (MvPolynomial.X i : R) ∈ P) :=
    Classical.decPred _
  rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff] at hP
  obtain ⟨hPrime, x, hcol⟩ := hP
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hP_mon : ∀ k : ℕ, ∀ f0 : R,
      P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f0} →
      (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card = k →
      ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f0 hf0_col hf0_card g hgP u hu
      let f_out : R := ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∉ J,
        MvPolynomial.monomial v (f0.coeff v)
      have hf_diff : f0 - f_out ∈ J := by
        have hdecomp : f0 = ∑ v ∈ f0.support, MvPolynomial.monomial v (f0.coeff v) :=
          (MvPolynomial.support_sum_monomial_coeff f0).symm
        have hsub : f0 - f_out = ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∈ J,
            MvPolynomial.monomial v (f0.coeff v) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not f0.support
            (fun v => MvPolynomial.monomial v (1 : K) ∈ J)]
        rw [hsub]
        refine Ideal.sum_mem _ fun v hv => ?_
        have hvJ : MvPolynomial.monomial v (1 : K) ∈ J := (Finset.mem_filter.mp hv).2
        rw [show MvPolynomial.monomial v (f0.coeff v) =
            MvPolynomial.C (f0.coeff v) * MvPolynomial.monomial v (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact J.mul_mem_left _ hvJ
      have hmk_eq : Ideal.Quotient.mk J f0 = Ideal.Quotient.mk J f_out :=
        Ideal.Quotient.eq.mpr hf_diff
      rw [hmk_eq] at hf0_col
      have hf_out_not_J : f_out ∉ J := by
        intro hmem
        have hx0 : Ideal.Quotient.mk J f_out = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have h1 : (1 : R) ∈ P := by
          rw [hf0_col, Submodule.mem_colon_singleton, one_smul, hx0]
          exact Submodule.zero_mem _
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      have hf_out_ne : f_out.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hf_out_not_J
        rw [MvPolynomial.support_eq_empty.mp h0]
        exact J.zero_mem
      have hf_out_supp : f_out.support ⊆ f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J) := by
        intro v hv
        by_contra hnot
        have h0 : f_out.coeff v = 0 := by
          dsimp [f_out]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hne : w ≠ v := fun h => hnot (h ▸ hw)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hv h0
      by_contra hu_not
      let g_bad : R := ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∉ P,
        MvPolynomial.monomial w (g.coeff w)
      have hg_diff : g - g_bad ∈ P := by
        have hdecomp : g = ∑ w ∈ g.support, MvPolynomial.monomial w (g.coeff w) :=
          (MvPolynomial.support_sum_monomial_coeff g).symm
        have hsub : g - g_bad = ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∈ P,
            MvPolynomial.monomial w (g.coeff w) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not g.support
            (fun w => MvPolynomial.monomial w (1 : K) ∈ P)]
        rw [hsub]
        refine Ideal.sum_mem _ fun w hw => ?_
        have hwP : MvPolynomial.monomial w (1 : K) ∈ P := (Finset.mem_filter.mp hw).2
        rw [show MvPolynomial.monomial w (g.coeff w) =
            MvPolynomial.C (g.coeff w) * MvPolynomial.monomial w (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact P.mul_mem_left _ hwP
      have hg_bad_P : g_bad ∈ P := by
        have h := P.sub_mem hgP hg_diff
        simpa using h
      have hu_in_gbad : u ∈ g_bad.support := by
        rw [MvPolynomial.mem_support_iff]
        dsimp [g_bad]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial]; simp
          exact MvPolynomial.mem_support_iff.mp hu
        · intro w _ hwu
          rw [MvPolynomial.coeff_monomial]; simp [hwu]
        · intro hu'
          exact absurd (Finset.mem_filter.mpr ⟨hu, hu_not⟩) hu'
      have hg_bad_ne : g_bad.support.Nonempty := ⟨u, hu_in_gbad⟩
      have hg_bad_supp : ∀ w ∈ g_bad.support, MvPolynomial.monomial w (1 : K) ∉ P := by
        intro w hw
        by_contra hP_mem
        have h0 : g_bad.coeff w = 0 := by
          dsimp [g_bad]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y ≠ w := fun h => (Finset.mem_filter.mp hy).2 (h ▸ hP_mem)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hw h0
      let S := g_bad.support ∪ f_out.support
      let B : ℕ := S.sup (fun w => Finset.univ.sup (fun i : Fin n => w i)) + 1
      have hB : 0 < B := Nat.succ_pos _
      let wt (w : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, w i * B ^ i.1
      have hB_lt : ∀ w ∈ S, ∀ i : Fin n, w i < B := fun w hw i => by
        have h1 : w i ≤ Finset.univ.sup (fun j : Fin n => w j) :=
          Finset.le_sup (f := fun j : Fin n => w j) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin n => w j) ≤
            S.sup (fun w => Finset.univ.sup (fun j : Fin n => w j)) :=
          Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin n => w j)) hw
        omega
      have sum_pow_lt : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i : Fin n, i.1 < m → w i < B) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i * B ^ i.1 < B ^ m := by
        intro m
        induction m with
        | zero =>
          intro w _
          have h0 : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ => by omega
          rw [h0, Finset.sum_empty, pow_zero]
          exact Nat.zero_lt_one
        | succ m ih_m =>
          intro w hw
          by_cases hm : m < n
          · let im : Fin n := ⟨m, hm⟩
            have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
                insert im (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              dsimp only [im]
              omega
            have him_not : im ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by simp [im]
            have ih' := ih_m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
            have hwm : w im + 1 ≤ B := hw im (Nat.lt_succ_self m)
            rw [hsplit, Finset.sum_insert him_not]
            have hmul : w im * B ^ m + B ^ m ≤ B * B ^ m := by
              calc w im * B ^ m + B ^ m = (w im + 1) * B ^ m := by ring
                _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hwm
            rw [pow_succ']
            dsimp only [im] at hmul ⊢
            omega
          · have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
                Finset.univ.filter (fun i : Fin n => i.1 < m) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hi := i.isLt
              omega
            have ih' := ih_m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
            have hpow : B ^ m ≤ B ^ (m + 1) := by
              rw [pow_succ']
              exact Nat.le_mul_of_pos_left _ hB
            rw [hfilt]
            omega
      have weight_inj : ∀ w₁ w₂ : Fin n →₀ ℕ,
          (∀ i : Fin n, w₁ i < B) → (∀ i : Fin n, w₂ i < B) → wt w₁ = wt w₂ → w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        by_contra hne
        let diff := Finset.univ.filter (fun i : Fin n => w₁ i ≠ w₂ i)
        have hne_diff : diff.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          apply hne
          ext i
          by_contra hi
          have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [h0] at hmem
          exact Finset.notMem_empty i hmem
        let im := diff.max' hne_diff
        have him_ne : w₁ im ≠ w₂ im := (Finset.mem_filter.mp (Finset.max'_mem diff hne_diff)).2
        have hgt_eq : ∀ i : Fin n, im < i → w₁ i = w₂ i := fun i hi => by
          by_contra hni
          exact absurd hi (not_lt_of_ge (Finset.le_max' diff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)))
        have hsplit : ∀ w : Fin n →₀ ℕ,
            ∑ i : Fin n, w i * B ^ i.1 =
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < im.1), w i * B ^ i.1) +
              w im * B ^ im.1 +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w i * B ^ i.1) := by
          intro w
          have h1 : (Finset.univ : Finset (Fin n)) =
              Finset.univ.filter (fun i => i.1 < im.1) ∪ ({im} ∪ Finset.univ.filter (fun i => im < i)) := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              true_and, Fin.lt_def, true_iff]
            omega
          have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < im.1))
              ({im} ∪ Finset.univ.filter (fun i : Fin n => im < i)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            rw [Finset.mem_filter] at hi1
            rcases Finset.mem_union.mp hi2 with hi2' | hi2'
            · rw [Finset.mem_singleton] at hi2'; subst hi2'; omega
            · rw [Finset.mem_filter] at hi2'; exact absurd hi2'.2 (not_lt_of_gt hi1.2)
          have hdisj2 : Disjoint ({im} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => im < i)) := by
            rw [Finset.disjoint_singleton_left, Finset.mem_filter]
            exact fun h => absurd h.2 (lt_irrefl _)
          conv_lhs =>
            rw [h1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, ← add_assoc]
        dsimp [wt] at heq
        rw [hsplit w₁, hsplit w₂] at heq
        have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₁ i * B ^ i.1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₂ i * B ^ i.1 :=
          Finset.sum_congr rfl fun i hi => by rw [hgt_eq i (Finset.mem_filter.mp hi).2]
        rw [htail] at heq
        have hlow1 := sum_pow_lt im.1 w₁ fun i _ => hw₁ i
        have hlow2 := sum_pow_lt im.1 w₂ fun i _ => hw₂ i
        rcases lt_or_gt_of_ne him_ne with hlt | hlt
        · have hmul : w₁ im * B ^ im.1 + B ^ im.1 ≤ w₂ im * B ^ im.1 := by
            calc w₁ im * B ^ im.1 + B ^ im.1 = (w₁ im + 1) * B ^ im.1 := by ring
              _ ≤ w₂ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
          omega
        · have hmul : w₂ im * B ^ im.1 + B ^ im.1 ≤ w₁ im * B ^ im.1 := by
            calc w₂ im * B ^ im.1 + B ^ im.1 = (w₂ im + 1) * B ^ im.1 := by ring
              _ ≤ w₁ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
          omega
      have hwt_add : ∀ w₁ w₂ : Fin n →₀ ℕ, wt (w₁ + w₂) = wt w₁ + wt w₂ := fun w₁ w₂ => by
        dsimp [wt]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (w₁ i + w₂ i) * B ^ i.1 = w₁ i * B ^ i.1 + w₂ i * B ^ i.1
        rw [add_mul]
      obtain ⟨u_max, hu_max_mem, hu_max_wt⟩ := Finset.exists_mem_eq_sup g_bad.support hg_bad_ne wt
      obtain ⟨v_max, hv_max_mem, hv_max_wt⟩ := Finset.exists_mem_eq_sup f_out.support hf_out_ne wt
      have hprod_coeff : (g_bad * f_out).coeff (u_max + v_max) = g_bad.coeff u_max * f_out.coeff v_max := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_single (u_max, v_max) ?_ ?_
        · rintro ⟨w₁, w₂⟩ hw hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
          by_cases hw1 : g_bad.coeff w₁ = 0
          · rw [hw1, zero_mul]
          · by_cases hw2 : f_out.coeff w₂ = 0
            · rw [hw2, mul_zero]
            · exfalso
              have hmem1 : w₁ ∈ g_bad.support := MvPolynomial.mem_support_iff.mpr hw1
              have hmem2 : w₂ ∈ f_out.support := MvPolynomial.mem_support_iff.mpr hw2
              have hle1 : wt w₁ ≤ wt u_max := by rw [← hu_max_wt]; exact Finset.le_sup hmem1
              have hle2 : wt w₂ ≤ wt v_max := by rw [← hv_max_wt]; exact Finset.le_sup hmem2
              have hsum_wt : wt w₁ + wt w₂ = wt u_max + wt v_max := by
                rw [← hwt_add, ← hwt_add, hw]
              have hw1_wt : wt w₁ = wt u_max := by omega
              have hw2_wt : wt w₂ = wt v_max := by omega
              have hw1_eq := weight_inj w₁ u_max
                (hB_lt w₁ (Finset.mem_union_left _ hmem1))
                (hB_lt u_max (Finset.mem_union_left _ hu_max_mem)) hw1_wt
              have hw2_eq := weight_inj w₂ v_max
                (hB_lt w₂ (Finset.mem_union_right _ hmem2))
                (hB_lt v_max (Finset.mem_union_right _ hv_max_mem)) hw2_wt
              exact hne (Prod.ext hw1_eq hw2_eq)
        · intro hnot
          exfalso
          exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      have hprod_in_supp : u_max + v_max ∈ (g_bad * f_out).support := by
        rw [MvPolynomial.mem_support_iff, hprod_coeff]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu_max_mem)
          (MvPolynomial.mem_support_iff.mp hv_max_mem)
      have hprod_in_J : g_bad * f_out ∈ J := by
        have hx0 : g_bad • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
          rw [← Submodule.mem_colon_singleton, ← hf0_col]
          exact hg_bad_P
        rw [Submodule.mem_bot] at hx0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
      have huv_in_J : MvPolynomial.monomial (u_max + v_max) (1 : K) ∈ J :=
        hJ_mon (g_bad * f_out) hprod_in_J (u_max + v_max) hprod_in_supp
      let m : R := MvPolynomial.monomial u_max (1 : K)
      have hm_not_P : m ∉ P := hg_bad_supp u_max hu_max_mem
      let f_next : R := m * f_out
      have hfnext_col : P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f_next} := by
        apply le_antisymm
        · intro q hqP
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
          change Ideal.Quotient.mk J (q * f_next) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hqf : q * f_out ∈ J := by
            have hx0 : q • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
              rw [← Submodule.mem_colon_singleton, ← hf0_col]
              exact hqP
            rw [Submodule.mem_bot] at hx0
            exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
          rw [show q * f_next = m * (q * f_out) by dsimp [f_next]; ring]
          exact J.mul_mem_left m hqf
        · intro q hq
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hq
          change Ideal.Quotient.mk J (q * f_next) = 0 at hq
          rw [Ideal.Quotient.eq_zero_iff_mem] at hq
          have hqm_P : q * m ∈ P := by
            rw [hf0_col, Submodule.mem_colon_singleton, Submodule.mem_bot]
            change Ideal.Quotient.mk J ((q * m) * f_out) = 0
            rw [mul_assoc]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
          rcases hPrime.mem_or_mem hqm_P with hqP | hmP
          · exact hqP
          · exact absurd hmP hm_not_P
      have hcard_lt : (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card < k := by
        have hsub : f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J) ⊆
            (f_out.support.erase v_max).image (fun v => u_max + v) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hw_supp, hw_not_J⟩ := hw
          have hm_add := MvPolynomial.support_mul m f_out hw_supp
          rcases Finset.mem_add.mp hm_add with ⟨u1, hu1, v1, hv1, rfl⟩
          have hu1_eq : u1 = u_max := by
            dsimp [m] at hu1
            simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
              Finset.mem_singleton] at hu1
            exact hu1
          subst hu1_eq
          have hv1_ne : v1 ≠ v_max := by
            intro h
            subst h
            exact hw_not_J huv_in_J
          exact Finset.mem_image.mpr ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩, rfl⟩
        calc (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card
            ≤ ((f_out.support.erase v_max).image (fun v => u_max + v)).card := Finset.card_le_card hsub
          _ ≤ (f_out.support.erase v_max).card := Finset.card_image_le
          _ < f_out.support.card := Finset.card_erase_lt_of_mem hv_max_mem
          _ ≤ (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card :=
            Finset.card_le_card hf_out_supp
          _ = k := hf0_card
      exact hu_not (ih _ hcard_lt f_next hfnext_col rfl g hgP u hu)
  have hP_is_mon : ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P :=
    hP_mon _ f hcol rfl
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => MvPolynomial.X i ∈ P)
  have hPA : P = Audit.A1673.monomPrime K A := by
    refine le_antisymm ?_ ?_
    · intro g hgP
      rw [mem_monomPrime_iff]
      intro u hu
      have hmonP : MvPolynomial.monomial u (1 : K) ∈ P := hP_is_mon g hgP u hu
      rw [← prod_X_pow_univ K u] at hmonP
      by_contra hnone
      push Not at hnone
      have hex : ∃ i : Fin n, u i ≠ 0 ∧ (MvPolynomial.X i : R) ∈ P := by
        have hp := hPrime.prod_mem_iff.mp hmonP
        obtain ⟨i, _, hi⟩ := hp
        by_cases hui : u i = 0
        · exfalso
          rw [hui, pow_zero] at hi
          exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hi isUnit_one)
        · exact ⟨i, hui, hPrime.mem_of_pow_mem _ hi⟩
      obtain ⟨i, hui_ne, hiP⟩ := hex
      have hle0 := hnone i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP⟩)
      omega
    · unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hiA, rfl⟩
      rw [Finset.mem_coe] at hiA
      exact (Finset.mem_filter.mp hiA).2
  have hwit : ∀ k : ℕ, ∀ f0 : R,
      P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f0} →
      (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card = k →
      ∃ v : Fin n →₀ ℕ,
        MvPolynomial.monomial v (1 : K) ∉ J ∧
        (∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v (1 : K) ∈ J) ∧
        (∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) → MvPolynomial.monomial (v + u) (1 : K) ∉ J) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f0 hf0_col hf0_card
      let f_out : R := ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∉ J,
        MvPolynomial.monomial v (f0.coeff v)
      have hf_diff : f0 - f_out ∈ J := by
        have hdecomp : f0 = ∑ v ∈ f0.support, MvPolynomial.monomial v (f0.coeff v) :=
          (MvPolynomial.support_sum_monomial_coeff f0).symm
        have hsub : f0 - f_out = ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∈ J,
            MvPolynomial.monomial v (f0.coeff v) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not f0.support
            (fun v => MvPolynomial.monomial v (1 : K) ∈ J)]
        rw [hsub]
        refine Ideal.sum_mem _ fun v hv => ?_
        have hvJ : MvPolynomial.monomial v (1 : K) ∈ J := (Finset.mem_filter.mp hv).2
        rw [show MvPolynomial.monomial v (f0.coeff v) =
            MvPolynomial.C (f0.coeff v) * MvPolynomial.monomial v (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact J.mul_mem_left _ hvJ
      rw [Ideal.Quotient.eq.mpr hf_diff] at hf0_col
      have hf_out_not_J : f_out ∉ J := by
        intro hmem
        have hx0 : Ideal.Quotient.mk J f_out = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have h1 : (1 : R) ∈ P := by
          rw [hf0_col, Submodule.mem_colon_singleton, one_smul, hx0]
          exact Submodule.zero_mem _
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      have hf_out_ne : f_out.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hf_out_not_J
        rw [MvPolynomial.support_eq_empty.mp h0]
        exact J.zero_mem
      have hf_out_supp : f_out.support ⊆ f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J) := by
        intro v hv
        by_contra hnot
        have h0 : f_out.coeff v = 0 := by
          dsimp [f_out]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hne : w ≠ v := fun h => hnot (h ▸ hw)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hv h0
      by_cases hex : ∃ v0 ∈ f_out.support, ∃ u_bad : Fin n →₀ ℕ,
          (∀ i ∈ A, u_bad i = 0) ∧ MvPolynomial.monomial (v0 + u_bad) (1 : K) ∈ J
      · obtain ⟨v0, hv0_mem, u_bad, hu_bad_A, huv_J⟩ := hex
        let m : R := MvPolynomial.monomial u_bad (1 : K)
        have hm_not_P : m ∉ P := by
          rw [hPA, mem_monomPrime_iff]
          intro h
          have hsupp : u_bad ∈ m.support := by
            dsimp [m]
            simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
              Finset.mem_singleton_self]
          obtain ⟨i, hiA, hi_pos⟩ := h u_bad hsupp
          have := hu_bad_A i hiA
          omega
        let f_next : R := m * f_out
        have hfnext_col : P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f_next} := by
          apply le_antisymm
          · intro q hqP
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
            change Ideal.Quotient.mk J (q * f_next) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have hqf : q * f_out ∈ J := by
              have hx0 : q • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
                rw [← Submodule.mem_colon_singleton, ← hf0_col]
                exact hqP
              rw [Submodule.mem_bot] at hx0
              exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
            rw [show q * f_next = m * (q * f_out) by dsimp [f_next]; ring]
            exact J.mul_mem_left m hqf
          · intro q hq
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hq
            change Ideal.Quotient.mk J (q * f_next) = 0 at hq
            rw [Ideal.Quotient.eq_zero_iff_mem] at hq
            have hqm_P : q * m ∈ P := by
              rw [hf0_col, Submodule.mem_colon_singleton, Submodule.mem_bot]
              change Ideal.Quotient.mk J ((q * m) * f_out) = 0
              rw [mul_assoc]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
            rcases hPrime.mem_or_mem hqm_P with hqP | hmP
            · exact hqP
            · exact absurd hmP hm_not_P
        have hcard_lt : (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card < k := by
          have hsub : f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J) ⊆
              (f_out.support.erase v0).image (fun v => u_bad + v) := by
            intro w hw
            rw [Finset.mem_filter] at hw
            obtain ⟨hw_supp, hw_not_J⟩ := hw
            have hm_add := MvPolynomial.support_mul m f_out hw_supp
            rcases Finset.mem_add.mp hm_add with ⟨u1, hu1, v1, hv1, rfl⟩
            have hu1_eq : u1 = u_bad := by
              dsimp [m] at hu1
              simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
                Finset.mem_singleton] at hu1
              exact hu1
            subst hu1_eq
            have hv1_ne : v1 ≠ v0 := by
              intro h
              subst h
              rw [add_comm] at hw_not_J
              exact hw_not_J huv_J
            exact Finset.mem_image.mpr ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩, rfl⟩
          calc (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card
              ≤ ((f_out.support.erase v0).image (fun v => u_bad + v)).card := Finset.card_le_card hsub
            _ ≤ (f_out.support.erase v0).card := Finset.card_image_le
            _ < f_out.support.card := Finset.card_erase_lt_of_mem hv0_mem
            _ ≤ (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card :=
              Finset.card_le_card hf_out_supp
            _ = k := hf0_card
        exact ih _ hcard_lt f_next hfnext_col rfl
      · push Not at hex
        obtain ⟨v, hv⟩ := hf_out_ne
        refine ⟨v, (Finset.mem_filter.mp (hf_out_supp hv)).2, ?_, hex v hv⟩
        intro i hiA
        have hiP : (MvPolynomial.X i : R) ∈ P := by
          rw [hPA]
          unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
          exact Ideal.subset_span ⟨i, hiA, rfl⟩
        have hmulJ : MvPolynomial.X i * f_out ∈ J := by
          have hx0 : (MvPolynomial.X i : R) • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
            rw [← Submodule.mem_colon_singleton, ← hf0_col]
            exact hiP
          rw [Submodule.mem_bot] at hx0
          exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
        have hsupp_in : v + Finsupp.single i 1 ∈ (MvPolynomial.X i * f_out).support := by
          rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X]
          exact MvPolynomial.mem_support_iff.mp hv
        have hmon_J := hJ_mon _ hmulJ _ hsupp_in
        rwa [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  obtain ⟨v, hv_not, hv_A, hv_out⟩ := hwit _ f hcol rfl
  exact ⟨A, v, hPA, hv_not, hv_A, hv_out⟩

private lemma prove_claim_8 : Audit.A1673.claim_8 := by
  intro n r hn hr K _ F hF_ne
  letI : DecidableEq K := Classical.decEq K
  let I : Ideal (MvPolynomial (Fin n) K) := ∏ i : Fin r, Audit.A1673.monomPrime K (F i)
  have hI_mon : ∀ f ∈ I, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ I :=
    prod_monomPrime_is_monomial hn K Finset.univ F
  ext P
  constructor
  · intro hP
    obtain ⟨A, v, hPA, _, hv_A, hv_out⟩ := assSet_monomial_witness K I hI_mon P hP
    let V : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => F i ⊆ A)
    let u0 : Fin n →₀ ℕ := v + ∑ x ∈ Finset.univ \ A, Finsupp.single x r
    have hu0_not_I : MvPolynomial.monomial u0 (1 : K) ∉ I := by
      apply hv_out
      intro i hiA
      change (∑ x ∈ Finset.univ \ A, Finsupp.single x r) i = 0
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ i := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hiA)
      exact Finsupp.single_eq_of_ne hne.symm
    have hu0_A : ∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial u0 (1 : K) ∈ I := by
      intro i hiA
      rw [show MvPolynomial.X i * MvPolynomial.monomial u0 (1 : K) =
          MvPolynomial.monomial (∑ x ∈ Finset.univ \ A, Finsupp.single x r) (1 : K) *
            (MvPolynomial.X i * MvPolynomial.monomial v (1 : K)) by
        dsimp [u0]
        rw [mul_left_comm, MvPolynomial.monomial_mul, mul_one, add_comm]]
      exact I.mul_mem_left _ (hv_A i hiA)
    let vA : Fin n →₀ ℕ := ∑ x ∈ A, Finsupp.single x (v x)
    have hvA_le_u0 : ∀ x ∈ A, vA x = u0 x := fun x hxA => by
      dsimp [vA, u0]
      have hs1 : (∑ y ∈ A, Finsupp.single y (v y)) x = v x := by
        rw [Finset.sum_apply', Finset.sum_eq_single x]
        · exact Finsupp.single_eq_same
        · intro y _ hyx; exact Finsupp.single_eq_of_ne hyx.symm
        · intro hx; exact absurd hxA hx
      have hs2 : (∑ y ∈ Finset.univ \ A, Finsupp.single y r) x = 0 := by
        rw [Finset.sum_apply']
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : y ≠ x := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hxA)
        exact Finsupp.single_eq_of_ne hne.symm
      change (∑ y ∈ A, Finsupp.single y (v y)) x = v x + (∑ y ∈ Finset.univ \ A, Finsupp.single y r) x
      rw [hs1, hs2, add_zero]
    have hvA_not_V : MvPolynomial.monomial vA (1 : K) ∉
        ∏ i ∈ V, Audit.A1673.monomPrime K (F i) := by
      intro hmem
      rw [prod_monomPrime_mem_iff hn] at hmem
      have hsupp : vA ∈ (MvPolynomial.monomial vA (1 : K)).support := by
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
      obtain ⟨cV, hcV, hleV⟩ := hmem vA hsupp
      have hout_ex : ∀ i : Fin r, i ∉ V → ∃ z : Fin n, z ∈ F i ∧ z ∉ A := fun i hiV => by
        rw [Finset.mem_filter] at hiV
        exact Finset.not_subset.mp (fun h => hiV ⟨Finset.mem_univ i, h⟩)
      choose z hzF hzA using hout_ex
      let c : Fin r → Fin n := fun i => if hi : i ∈ V then cV i else z i hi
      have hc : ∀ i : Fin r, c i ∈ F i := fun i => by
        by_cases hi : i ∈ V
        · simp [c, hi, hcV i hi]
        · simp [c, hi, hzF i hi]
      have hle_u0 : ∑ i : Fin r, Finsupp.single (c i) 1 ≤ u0 := by
        intro x
        change (∑ i : Fin r, Finsupp.single (c i) 1) x ≤ u0 x
        rw [Finset.sum_apply']
        by_cases hxA : x ∈ A
        · rw [← hvA_le_u0 x hxA]
          have hsplit : ∑ i : Fin r, (Finsupp.single (c i) 1) x =
              ∑ i ∈ V, (Finsupp.single (cV i) 1) x := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ V)]
            have h1 : Finset.univ.filter (fun i : Fin r => i ∈ V) = V := by ext; simp
            have h2 : ∑ i ∈ Finset.univ with i ∉ V, (Finsupp.single (c i) 1) x = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hiV : i ∉ V := (Finset.mem_filter.mp hi).2
              dsimp [c]
              rw [dif_neg hiV]
              have hne : z i hiV ≠ x := fun h => hzA i hiV (h ▸ hxA)
              exact Finsupp.single_eq_of_ne hne.symm
            have h3 : ∑ i ∈ V, (Finsupp.single (c i) 1) x = ∑ i ∈ V, (Finsupp.single (cV i) 1) x :=
              Finset.sum_congr rfl fun i hi => by simp [c, hi]
            rw [h1, h2, add_zero, h3]
          rw [hsplit]
          have hle_x := hleV x
          rwa [Finset.sum_apply'] at hle_x
        · have hx_sdiff : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
          have hu0_ge : r ≤ u0 x := by
            dsimp [u0]
            have hsum_r : (∑ y ∈ Finset.univ \ A, Finsupp.single y r) x = r := by
              rw [Finset.sum_apply', Finset.sum_eq_single x]
              · exact Finsupp.single_eq_same
              · intro y _ hyx; exact Finsupp.single_eq_of_ne hyx.symm
              · intro hx; exact absurd hx_sdiff hx
            change v x + (∑ y ∈ Finset.univ \ A, Finsupp.single y r) x ≥ r
            omega
          have hsum_le_r : ∑ i : Fin r, (Finsupp.single (c i) 1) x ≤ r := by
            calc ∑ i : Fin r, (Finsupp.single (c i) 1) x
                ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ => by
                  by_cases hci : c i = x
                  · subst hci; simp
                  · rw [Finsupp.single_eq_of_ne (Ne.symm hci)]; simp
              _ = r := by simp
          omega
      apply hu0_not_I
      rw [prod_monomPrime_mem_iff hn]
      intro w hw
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
      subst hw
      exact ⟨c, fun i _ => hc i, hle_u0⟩
    have hV_ne : V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hvA_not_V
      rw [h0, Finset.prod_empty, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hvA_step : ∀ x ∈ A,
        MvPolynomial.monomial (vA + Finsupp.single x 1) (1 : K) ∈
          ∏ i ∈ V, Audit.A1673.monomPrime K (F i) := by
      intro x hxA
      have hmem := hu0_A x hxA
      rw [prod_monomPrime_mem_iff hn] at hmem ⊢
      have hsupp_in : u0 + Finsupp.single x 1 ∈
          (MvPolynomial.X x * MvPolynomial.monomial u0 (1 : K)).support := by
        rw [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
      obtain ⟨c, hc, hle⟩ := hmem (u0 + Finsupp.single x 1) hsupp_in
      intro w hw
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
      subst hw
      refine ⟨c, fun i hi => hc i (Finset.mem_univ i), ?_⟩
      intro y
      rw [Finset.sum_apply', Finsupp.add_apply]
      by_cases hyA : y ∈ A
      · have h1 : ∑ i ∈ V, (Finsupp.single (c i) 1) y ≤ ∑ i : Fin r, (Finsupp.single (c i) 1) y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun _ _ _ => Nat.zero_le _
        have h2 : ∑ i : Fin r, (Finsupp.single (c i) 1) y ≤ u0 y + (Finsupp.single x (1 : ℕ)) y := by
          have := hle y
          rwa [Finset.sum_apply', Finsupp.add_apply] at this
        rw [← hvA_le_u0 y hyA] at h2
        exact h1.trans h2
      · have h0 : ∑ i ∈ V, (Finsupp.single (c i) 1) y = 0 := by
          refine Finset.sum_eq_zero fun i hiV => ?_
          have hiA : F i ⊆ A := (Finset.mem_filter.mp hiV).2
          have hciA : c i ∈ A := hiA (hc i (Finset.mem_univ i))
          have hne : c i ≠ y := fun h => hyA (h ▸ hciA)
          exact Finsupp.single_eq_of_ne hne.symm
        rw [h0]
        exact Nat.zero_le _
    have hA_eq : A = V.biUnion F := by
      apply le_antisymm
      · intro x hxA
        by_contra hxV
        have hmem := hvA_step x hxA
        rw [prod_monomPrime_mem_iff hn] at hmem
        have hsupp : vA + Finsupp.single x 1 ∈
            (MvPolynomial.monomial (vA + Finsupp.single x 1) (1 : K)).support := by
          simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
        obtain ⟨c, hc, hle⟩ := hmem _ hsupp
        apply hvA_not_V
        rw [prod_monomPrime_mem_iff hn]
        intro w hw
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
        subst hw
        refine ⟨c, hc, fun y => ?_⟩
        by_cases hyx : y = x
        · subst hyx
          rw [Finset.sum_apply']
          have h0 : ∑ i ∈ V, (Finsupp.single (c i) 1) y = 0 := by
            refine Finset.sum_eq_zero fun i hiV => ?_
            have hne : c i ≠ y := fun h => hxV (Finset.mem_biUnion.mpr ⟨i, hiV, h ▸ hc i hiV⟩)
            exact Finsupp.single_eq_of_ne hne.symm
          rw [h0]
          exact Nat.zero_le _
        · have hle_y := hle y
          rw [Finset.sum_apply', Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, add_zero] at hle_y
          rw [Finset.sum_apply']
          exact hle_y
      · intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, hiV, hiF⟩ := hx
        exact (Finset.mem_filter.mp hiV).2 hiF
    let G_V : SimpleGraph V := (Audit.A1673.interGraph F).induce (V : Set (Fin r))
    have hG_conn : G_V.Connected := by
      haveI : Nonempty V := hV_ne.to_subtype
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      obtain ⟨v0, hv0⟩ := hV_ne
      refine ⟨⟨v0, hv0⟩, fun w => ?_⟩
      by_contra hnot
      letI : DecidablePred (fun u : Fin r =>
          ∃ hu : u ∈ V, G_V.Reachable ⟨v0, hv0⟩ ⟨u, hu⟩) := Classical.decPred _
      let C1 : Finset (Fin r) := V.filter (fun u =>
        ∃ hu : u ∈ V, G_V.Reachable ⟨v0, hv0⟩ ⟨u, hu⟩)
      let C2 : Finset (Fin r) := V \ C1
      have hwC2 : w.val ∈ C2 := by
        rw [Finset.mem_sdiff]
        refine ⟨w.prop, fun h => ?_⟩
        rw [Finset.mem_filter] at h
        obtain ⟨_, _, hreach⟩ := h
        exact hnot hreach
      have hv0C1 : v0 ∈ C1 := by
        rw [Finset.mem_filter]
        exact ⟨hv0, hv0, SimpleGraph.Reachable.refl _⟩
      have hdisj_FC : ∀ i ∈ C1, ∀ j ∈ C2, Disjoint (F i) (F j) := by
        intro i hiC1 j hjC2
        by_contra hnd
        rw [Finset.mem_filter] at hiC1
        obtain ⟨hiV, _, hreach⟩ := hiC1
        have hjV : j ∈ V := (Finset.mem_sdiff.mp hjC2).1
        have hij_ne : i ≠ j := fun h => (Finset.mem_sdiff.mp hjC2).2 (h ▸ (Finset.mem_filter.mpr ⟨hiV, hiV, hreach⟩))
        have hadj : G_V.Adj ⟨i, hiV⟩ ⟨j, hjV⟩ := by
          change (Audit.A1673.interGraph F).Adj i j
          rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj]
          exact ⟨hij_ne, Or.inl hnd⟩
        have hreach_j : G_V.Reachable ⟨v0, hv0⟩ ⟨j, hjV⟩ := hreach.trans hadj.reachable
        exact (Finset.mem_sdiff.mp hjC2).2 (Finset.mem_filter.mpr ⟨hjV, hjV, hreach_j⟩)
      obtain ⟨x1, hx1F⟩ := hF_ne v0
      obtain ⟨x2, hx2F⟩ := hF_ne w.val
      have hx1A : x1 ∈ A := by
        rw [hA_eq]; exact Finset.mem_biUnion.mpr ⟨v0, hv0, hx1F⟩
      have hx2A : x2 ∈ A := by
        rw [hA_eq]; exact Finset.mem_biUnion.mpr ⟨w.val, w.prop, hx2F⟩
      have hstep1 := hvA_step x1 hx1A
      have hstep2 := hvA_step x2 hx2A
      rw [prod_monomPrime_mem_iff hn] at hstep1 hstep2
      have hsupp1 : vA + Finsupp.single x1 1 ∈
          (MvPolynomial.monomial (vA + Finsupp.single x1 1) (1 : K)).support := by
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
      have hsupp2 : vA + Finsupp.single x2 1 ∈
          (MvPolynomial.monomial (vA + Finsupp.single x2 1) (1 : K)).support := by
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
      obtain ⟨c2, hc2, hle2⟩ := hstep1 _ hsupp1
      obtain ⟨c1, hc1, hle1⟩ := hstep2 _ hsupp2
      let c : Fin r → Fin n := fun i => if i ∈ C1 then c1 i else c2 i
      have hc : ∀ i ∈ V, c i ∈ F i := fun i hiV => by
        by_cases hi : i ∈ C1
        · simp [c, hi, hc1 i hiV]
        · simp [c, hi, hc2 i hiV]
      apply hvA_not_V
      rw [prod_monomPrime_mem_iff hn]
      intro z hz
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hz
      subst hz
      refine ⟨c, hc, fun y => ?_⟩
      change (∑ i ∈ V, Finsupp.single (c i) 1) y ≤ vA y
      by_cases hy1 : ∃ i ∈ C1, y ∈ F i
      · have hy_not2 : ∀ j ∈ C2, y ∉ F j := by
          obtain ⟨i, hiC1, hyi⟩ := hy1
          intro j hjC2 hyj
          exact Finset.disjoint_left.mp (hdisj_FC i hiC1 j hjC2) hyi hyj
        have hsum_eq : (∑ i ∈ V, Finsupp.single (c i) 1) y =
            (∑ i ∈ C1, Finsupp.single (c1 i) 1) y := by
          rw [Finset.sum_apply', Finset.sum_apply']
          have hV_split : V = C1 ∪ C2 := by
            ext i; simp only [C2, Finset.mem_union, Finset.mem_sdiff, C1, Finset.mem_filter]; tauto
          have hdisj12 : Disjoint C1 C2 := disjoint_sdiff_self_right
          rw [hV_split, Finset.sum_union hdisj12]
          have h0 : ∑ j ∈ C2, (Finsupp.single (c j) 1) y = 0 := by
            refine Finset.sum_eq_zero fun j hjC2 => ?_
            have hj_not1 : j ∉ C1 := fun h => Finset.disjoint_left.mp hdisj12 h hjC2
            dsimp [c]; rw [if_neg hj_not1]
            have hne : c2 j ≠ y := fun h => hy_not2 j hjC2 (h ▸ hc2 j (Finset.mem_sdiff.mp hjC2).1)
            exact Finsupp.single_eq_of_ne hne.symm
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun i hiC1 => by simp [c, hiC1]
        rw [hsum_eq]
        have hy_ne_x2 : y ≠ x2 := fun h => hy_not2 w.val hwC2 (h ▸ hx2F)
        have h1 : (∑ i ∈ C1, Finsupp.single (c1 i) 1) y ≤ (∑ i ∈ V, Finsupp.single (c1 i) 1) y := by
          rw [Finset.sum_apply', Finset.sum_apply']
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
        have h2 : (∑ i ∈ V, Finsupp.single (c1 i) 1) y ≤ vA y := by
          have hle_y := hle1 y
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy_ne_x2, add_zero] at hle_y
          exact hle_y
        exact h1.trans h2
      · have hsum_eq : (∑ i ∈ V, Finsupp.single (c i) 1) y =
            (∑ j ∈ C2, Finsupp.single (c2 j) 1) y := by
          rw [Finset.sum_apply', Finset.sum_apply']
          have hV_split : V = C1 ∪ C2 := by
            ext i; simp only [C2, Finset.mem_union, Finset.mem_sdiff, C1, Finset.mem_filter]; tauto
          have hdisj12 : Disjoint C1 C2 := disjoint_sdiff_self_right
          rw [hV_split, Finset.sum_union hdisj12]
          have h0 : ∑ i ∈ C1, (Finsupp.single (c i) 1) y = 0 := by
            refine Finset.sum_eq_zero fun i hiC1 => ?_
            dsimp [c]; rw [if_pos hiC1]
            have hiV : i ∈ V := (Finset.mem_filter.mp hiC1).1
            have hne : c1 i ≠ y := fun h => hy1 ⟨i, hiC1, h ▸ hc1 i hiV⟩
            exact Finsupp.single_eq_of_ne hne.symm
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hjC2 => by
            have hj_not1 : j ∉ C1 := fun h => Finset.disjoint_left.mp hdisj12 h hjC2
            simp [c, hj_not1]
        rw [hsum_eq]
        have hy_ne_x1 : y ≠ x1 := fun h => hy1 ⟨v0, hv0C1, h ▸ hx1F⟩
        have h1 : (∑ j ∈ C2, Finsupp.single (c2 j) 1) y ≤ (∑ i ∈ V, Finsupp.single (c2 i) 1) y := by
          rw [Finset.sum_apply', Finset.sum_apply']
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.zero_le _
        have h2 : (∑ i ∈ V, Finsupp.single (c2 i) 1) y ≤ vA y := by
          have hle_y := hle2 y
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy_ne_x1, add_zero] at hle_y
          exact hle_y
        exact h1.trans h2
    obtain ⟨T, hT_le, hT_tree⟩ := hG_conn.exists_isTree_le
    refine ⟨V, T, ⟨hV_ne, fun u v huv => hT_le huv, hT_tree⟩, ?_⟩
    rw [hPA, Audit.A1673.treePrime, hA_eq]
  · rintro ⟨V, T, ⟨hV_ne, hT_adj, hT_tree⟩, rfl⟩
    letI : DecidableRel T.Adj := Classical.decRel _
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff]
    refine ⟨monomPrime_isPrime K (V.biUnion F), ?_⟩
    have hedge_ex : ∀ e ∈ T.edgeFinset, ∃ y : Fin n, y ∈ F e.out.1.val ∧ y ∈ F e.out.2.val := by
      intro e he
      have hadj : T.Adj e.out.1 e.out.2 := by
        rw [← T.mem_edgeSet]
        have he' : e ∈ T.edgeSet := T.mem_edgeFinset.mp he
        have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
        rwa [hout]
      have hadjF := hT_adj _ _ hadj
      rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj] at hadjF
      rcases hadjF.2 with hnd | hnd
      · exact Finset.not_disjoint_iff.mp hnd
      · obtain ⟨y, hy2, hy1⟩ := Finset.not_disjoint_iff.mp hnd
        exact ⟨y, hy1, hy2⟩
    let y : Sym2 V → Fin n := fun e =>
      if he : e ∈ T.edgeFinset then (hedge_ex e he).choose else ⟨0, hn⟩
    have hy_mem : ∀ e ∈ T.edgeFinset, y e ∈ F e.out.1.val ∧ y e ∈ F e.out.2.val := fun e he => by
      dsimp [y]; rw [dif_pos he]; exact (hedge_ex e he).choose_spec
    have hy_in : ∀ (v : V) (e : Sym2 V), e ∈ T.edgeFinset → v ∈ e → y e ∈ F v.val :=
      fun v e he hve => by
      have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
      rw [← hout, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact (hy_mem e he).1
      · exact (hy_mem e he).2
    let Vplus : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => F i ⊆ V.biUnion F)
    have hV_sub_Vplus : V ⊆ Vplus := fun i hiV =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.subset_biUnion_of_mem F hiV⟩
    have hz_ex : ∀ j : Fin r, j ∉ V → ∃ z : Fin n,
        z ∈ F j ∧ (j ∉ Vplus → z ∉ V.biUnion F) := fun j hjV => by
      by_cases hj : j ∈ Vplus
      · obtain ⟨z, hz⟩ := hF_ne j
        exact ⟨z, hz, fun h => absurd hj h⟩
      · have hns : ¬ F j ⊆ V.biUnion F := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        obtain ⟨z, hzF, hz_not⟩ := Finset.not_subset.mp hns
        exact ⟨z, hzF, fun _ => hz_not⟩
    let z : Fin r → Fin n := fun j =>
      if hj : j ∉ V then (hz_ex j hj).choose else ⟨0, hn⟩
    have hz_F : ∀ j ∉ V, z j ∈ F j := fun j hj => by
      dsimp [z]; rw [dif_pos hj]; exact (hz_ex j hj).choose_spec.1
    have hz_out : ∀ j ∉ Vplus, z j ∉ V.biUnion F := fun j hjVp => by
      have hjV : j ∉ V := fun h => hjVp (hV_sub_Vplus h)
      dsimp [z]; rw [dif_pos hjV]; exact (hz_ex j hjV).choose_spec.2 hjVp
    let w : Fin n →₀ ℕ :=
      (∑ e ∈ T.edgeFinset, Finsupp.single (y e) 1) +
      (∑ j ∈ Finset.univ \ V, Finsupp.single (z j) 1)
    let m : MvPolynomial (Fin n) K := MvPolynomial.monomial w (1 : K)
    refine ⟨Ideal.Quotient.mk I m, le_antisymm ?_ ?_⟩
    · rw [Audit.A1673.treePrime, Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk I (MvPolynomial.X x * m) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, prod_monomPrime_mem_iff hn]
      intro u hu
      have hu_eq : u = w + Finsupp.single x 1 := by
        dsimp [m] at hu
        rw [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hu
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
          Finset.mem_singleton] at hu
        exact hu
      subst hu_eq
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨v0_r, hv0V, hxF⟩ := hx
      let v0 : V := ⟨v0_r, hv0V⟩
      have hp_ex : ∀ v : V, ∃! q : T.Walk v v0, q.IsPath := fun v => hT_tree.existsUnique_path v v0
      choose p hp hp' using hp_ex
      let S : Finset V := Finset.univ.erase v0
      let φ : V → Sym2 V := fun v =>
        if hv : v ∈ S then
          ((p v).firstDart (SimpleGraph.Walk.not_nil_of_ne (Finset.ne_of_mem_erase hv))).edge
        else Sym2.diag v0
      have hφ_mem : ∀ v ∈ S, φ v ∈ T.edgeFinset := fun v hv => by
        dsimp [φ]; rw [dif_pos hv]; simp
      have hφ_inj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b := by
        intro a ha b hb h
        wlog hlen : (p a).length ≤ (p b).length generalizing a b
        · exact (this b hb a ha h.symm (le_of_not_ge hlen)).symm
        dsimp [φ] at h
        rw [dif_pos ha, dif_pos hb, SimpleGraph.dart_edge_eq_iff] at h
        rcases h with h | h
        · exact congrArg (·.fst) h
        · have h1 : ((p a).firstDart
              (SimpleGraph.Walk.not_nil_of_ne (Finset.ne_of_mem_erase ha))).toProd.2 = b :=
            congrArg (·.snd) h
          have h1' : (p a).snd = b := by simpa using h1
          have h3 := congrArg SimpleGraph.Walk.length (hp' _ ((p a).tail.copy h1' rfl) (by
            dsimp only
            rw [SimpleGraph.Walk.isPath_copy]
            exact (hp a).tail))
          rw [SimpleGraph.Walk.length_copy, ← add_left_inj 1,
            SimpleGraph.Walk.length_tail_add_one
              (SimpleGraph.Walk.not_nil_of_ne (Finset.ne_of_mem_erase ha))] at h3
          omega
      let im : Finset (Sym2 V) := S.image φ
      have him_sub : im ⊆ T.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
        exact hφ_mem v hv
      have him_eq : im = T.edgeFinset := by
        apply Finset.eq_of_subset_of_card_le him_sub
        rw [Finset.card_image_of_injOn (fun a ha b hb hab => hφ_inj a ha b hb hab)]
        have hT_card := hT_tree.card_edgeFinset
        have hS_card : S.card + 1 = Fintype.card V := by
          rw [Finset.card_erase_add_one (Finset.mem_univ v0), Finset.card_univ]
        omega
      have hsum_edge : ∑ e ∈ T.edgeFinset, Finsupp.single (y e) 1 =
          ∑ v ∈ S, Finsupp.single (y (φ v)) 1 := by
        rw [← him_eq]
        exact Finset.sum_image (f := fun e => Finsupp.single (y e) 1)
          (fun a ha b hb hab => hφ_inj a ha b hb hab)
      let c : Fin r → Fin n := fun i =>
        if hi : i ∈ V then
          if i = v0_r then x else y (φ ⟨i, hi⟩)
        else z i
      refine ⟨c, fun i _ => ?_, ?_⟩
      · by_cases hi : i ∈ V
        · by_cases hi0 : i = v0_r
          · subst hi0; simp [c, hi, hxF]
          · have hiS : (⟨i, hi⟩ : V) ∈ S := Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Subtype.val h), Finset.mem_univ _⟩
            have hmem_e : (⟨i, hi⟩ : V) ∈ φ ⟨i, hi⟩ := by
              dsimp [φ]
              rw [dif_pos hiS, SimpleGraph.Dart.edge, Sym2.mem_iff]
              exact Or.inl rfl
            have hy_mem_F := hy_in ⟨i, hi⟩ (φ ⟨i, hi⟩) (hφ_mem _ hiS) hmem_e
            simpa [c, hi, hi0] using hy_mem_F
        · simpa [c, hi] using hz_F i hi
      · rw [← Finset.sum_sdiff (Finset.subset_univ V)]
        have hpart1 : ∑ i ∈ Finset.univ \ V, Finsupp.single (c i) 1 =
            ∑ j ∈ Finset.univ \ V, Finsupp.single (z j) 1 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjV : j ∉ V := (Finset.mem_sdiff.mp hj).2
          simp [c, hjV]
        have hpart2 : ∑ i ∈ V, Finsupp.single (c i) 1 =
            Finsupp.single x 1 + ∑ e ∈ T.edgeFinset, Finsupp.single (y e) 1 := by
          rw [← Finset.add_sum_erase V (fun i => Finsupp.single (c i) 1) hv0V]
          have hv0_term : Finsupp.single (c v0_r) 1 = Finsupp.single x 1 := by
            simp [c, hv0V]
          have hV_rest : ∑ i ∈ V.erase v0_r, Finsupp.single (c i) 1 =
              ∑ v ∈ S, Finsupp.single (y (φ v)) 1 := by
            refine Finset.sum_bij
              (fun i hi => (⟨i, (Finset.mem_erase.mp hi).2⟩ : V))
              (fun i hi => Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
              (fun a _ b _ hab => congrArg Subtype.val hab)
              (fun v hv => ⟨v.val, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.prop⟩, rfl⟩)
              (fun i hi => by
                have hiV : i ∈ V := (Finset.mem_erase.mp hi).2
                have hi0 : i ≠ v0_r := (Finset.mem_erase.mp hi).1
                simp [c, hiV, hi0])
          rw [hv0_term, hV_rest, ← hsum_edge]
        rw [hpart1, hpart2]
        dsimp [w]
        abel_nf
        exact le_rfl
    · intro g hg
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hg
      change Ideal.Quotient.mk I (g * m) = 0 at hg
      rw [Ideal.Quotient.eq_zero_iff_mem] at hg
      rw [Audit.A1673.treePrime, mem_monomPrime_iff]
      intro u hu
      by_contra hnone
      push Not at hnone
      have hu_out : ∀ x ∈ V.biUnion F, u x = 0 := fun x hx => by
        have := hnone x hx; omega
      have hm_supp : u + w ∈ (g * m).support := by
        rw [MvPolynomial.mem_support_iff]
        dsimp [m]
        rw [MvPolynomial.coeff_mul_monomial, mul_one]
        exact MvPolynomial.mem_support_iff.mp hu
      have hmem := hI_mon (g * m) hg (u + w) hm_supp
      rw [prod_monomPrime_mem_iff hn] at hmem
      have hsupp : u + w ∈ (MvPolynomial.monomial (u + w) (1 : K)).support := by
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
      obtain ⟨c, hc, hle⟩ := hmem _ hsupp
      let Bset := V.biUnion F
      have hsum_lhs : Vplus.card ≤ ∑ x ∈ Bset, (∑ i : Fin r, Finsupp.single (c i) 1) x := by
        calc Vplus.card = ∑ _ ∈ Vplus, 1 := by simp
          _ ≤ ∑ i ∈ Vplus, ∑ x ∈ Bset, (Finsupp.single (c i) 1) x := by
            refine Finset.sum_le_sum fun i hiVp => ?_
            have hci_mem : c i ∈ Bset := (Finset.mem_filter.mp hiVp).2 (hc i (Finset.mem_univ i))
            rw [Finset.sum_eq_single (c i)]
            · simp
            · intro x _ hxc; exact Finsupp.single_eq_of_ne hxc
            · intro hx; exact absurd hci_mem hx
          _ ≤ ∑ i : Fin r, ∑ x ∈ Bset, (Finsupp.single (c i) 1) x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = ∑ x ∈ Bset, ∑ i : Fin r, (Finsupp.single (c i) 1) x := Finset.sum_comm
          _ = ∑ x ∈ Bset, (∑ i : Fin r, Finsupp.single (c i) 1) x :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.sum_apply']
      have hsum_rhs : ∑ x ∈ Bset, (u + w) x = Vplus.card - 1 := by
        have hu0 : ∀ x ∈ Bset, (u + w) x = w x := fun x hx => by
          change u x + w x = w x; rw [hu_out x hx, zero_add]
        rw [Finset.sum_congr rfl hu0]
        have hw_sum : ∑ x ∈ Bset, w x =
            (∑ e ∈ T.edgeFinset, ∑ x ∈ Bset, (Finsupp.single (y e) 1) x) +
            (∑ j ∈ Finset.univ \ V, ∑ x ∈ Bset, (Finsupp.single (z j) 1) x) := by
          dsimp [w]
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finset.sum_apply']
          rw [Finset.sum_comm (s := Bset) (t := T.edgeFinset),
            Finset.sum_comm (s := Bset) (t := Finset.univ \ V)]
        rw [hw_sum]
        have h1 : ∑ e ∈ T.edgeFinset, ∑ x ∈ Bset, (Finsupp.single (y e) 1) x = T.edgeFinset.card := by
          calc ∑ e ∈ T.edgeFinset, ∑ x ∈ Bset, (Finsupp.single (y e) 1) x
              = ∑ _ ∈ T.edgeFinset, 1 := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hy_mem_B : y e ∈ Bset :=
                  Finset.mem_biUnion.mpr ⟨e.out.1.val, e.out.1.prop, (hy_mem e he).1⟩
                rw [Finset.sum_eq_single (y e)]
                · exact Finsupp.single_eq_same
                · intro x _ hx; exact Finsupp.single_eq_of_ne hx
                · intro hx; exact absurd hy_mem_B hx
            _ = T.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have h2 : ∑ j ∈ Finset.univ \ V, ∑ x ∈ Bset, (Finsupp.single (z j) 1) x =
            (Vplus \ V).card := by
          have hsplit : Finset.univ \ V = (Vplus \ V) ∪ (Finset.univ \ Vplus) := by
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · intro hj; by_cases hjp : j ∈ Vplus <;> [exact Or.inl ⟨hjp, hj⟩; exact Or.inr hjp]
            · rintro (⟨_, hj⟩ | hjp); exact hj; exact fun h => hjp (hV_sub_Vplus h)
          have hdisj : Disjoint (Vplus \ V) (Finset.univ \ Vplus) := by
            rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          rw [hsplit, Finset.sum_union hdisj]
          have ha : ∑ j ∈ Vplus \ V, ∑ x ∈ Bset, (Finsupp.single (z j) 1) x = (Vplus \ V).card := by
            calc ∑ j ∈ Vplus \ V, ∑ x ∈ Bset, (Finsupp.single (z j) 1) x
                = ∑ _ ∈ Vplus \ V, 1 := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hj_sdiff := Finset.mem_sdiff.mp hj
                  have hz_B : z j ∈ Bset :=
                    (Finset.mem_filter.mp hj_sdiff.1).2 (hz_F j hj_sdiff.2)
                  rw [Finset.sum_eq_single (z j)]
                  · exact Finsupp.single_eq_same
                  · intro x _ hx; exact Finsupp.single_eq_of_ne hx
                  · intro hx; exact absurd hz_B hx
              _ = (Vplus \ V).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hb : ∑ j ∈ Finset.univ \ Vplus, ∑ x ∈ Bset, (Finsupp.single (z j) 1) x = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun x hx => ?_
            have hne : z j ≠ x := fun h => hz_out j (Finset.mem_sdiff.mp hj).2 (h ▸ hx)
            exact Finsupp.single_eq_of_ne hne.symm
          rw [ha, hb, add_zero]
        have hT_card : T.edgeFinset.card + 1 = V.card := by
          simpa using hT_tree.card_edgeFinset
        have hV_pos : 1 ≤ V.card := Finset.card_pos.mpr hV_ne
        have hVp_card : V.card + (Vplus \ V).card = Vplus.card := by
          rw [add_comm, Finset.card_sdiff_add_card_eq_card hV_sub_Vplus]
        omega
      have hle_sum : ∑ x ∈ Bset, (∑ i : Fin r, Finsupp.single (c i) 1) x ≤ ∑ x ∈ Bset, (u + w) x :=
        Finset.sum_le_sum fun x _ => hle x
      have hVp_pos : 1 ≤ Vplus.card := Finset.card_pos.mpr (hV_ne.mono hV_sub_Vplus)
      omega



private lemma monomOf_add {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (u v : ι → ℕ) :
    Audit.A1673.monomOf K (fun i => u i + v i) =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
  unfold Audit.A1673.monomOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_add]

private noncomputable def substHomOn {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (L : Finset ι) : MvPolynomial ι K →+* MvPolynomial {j : ι // j ∉ L} K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if h : j ∈ L then 1 else MvPolynomial.X ⟨j, h⟩)

private noncomputable def substSetOn {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (L : Finset ι) (I : Ideal (MvPolynomial ι K)) : Ideal (MvPolynomial {j : ι // j ∉ L} K) :=
  Ideal.map (substHomOn K L) I

private lemma isPolymatroidalOn_rename {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (K : Type) [Field K] (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) (hI : Audit.A1673.isPolymatroidalOn I) :
    Audit.A1673.isPolymatroidalOn (Ideal.map (MvPolynomial.rename e) I) := by
  rcases hI with ⟨d, B, hBne, hdeg, hexch, rfl⟩
  let B₂ : Set (ι₂ → ℕ) := (fun (u : ι₁ → ℕ) (y : ι₂) => u (e.symm y)) '' B
  have hren : ∀ u : ι₁ → ℕ,
      MvPolynomial.rename e (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K (fun y : ι₂ => u (e.symm y)) := by
    intro u
    unfold Audit.A1673.monomOf
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simp [MvPolynomial.rename_X]
  refine ⟨d, B₂, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨fun y => u₀ (e.symm y), u₀, hu₀, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [← hdeg u hu]
    exact Fintype.sum_equiv e.symm _ _ fun y => rfl
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ i₂ hi₂
    have hlt : v (e.symm i₂) < u (e.symm i₂) := hi₂
    obtain ⟨j₁, hujv, hnext⟩ := hexch u hu v hv (e.symm i₂) hlt
    refine ⟨e j₁, ?_, ?_⟩
    · simpa using hujv
    · refine ⟨fun t => u t + (if t = j₁ then 1 else 0) - (if t = e.symm i₂ then 1 else 0), hnext, ?_⟩
      ext y
      simp [Equiv.symm_apply_eq]
  · rw [Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, B₂]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨fun y => u (e.symm y), ⟨u, hu, rfl⟩, (hren u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨Audit.A1673.monomOf K u, ⟨u, hu, rfl⟩, hren u⟩

private lemma substSetOn_single {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (I : Ideal (MvPolynomial ι K)) (i : ι) (hI : Audit.A1673.isPolymatroidalOn I) :
    Audit.A1673.isPolymatroidalOn (substSetOn K ({i} : Finset ι) I) := by
  classical
  rcases hI with ⟨d, B, hBne, hdeg, hexch, rfl⟩
  let ι' := {j : ι // j ∉ ({i} : Finset ι)}
  let e_erase : ι' ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j => ⟨j.1, Finset.mem_erase.mpr ⟨by simpa using j.2, Finset.mem_univ _⟩⟩,
     fun j => ⟨j.1, by simp [Finset.ne_of_mem_erase j.2]⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hfin : {m : ℕ | ∃ u ∈ B, u i = m}.Finite :=
    (Set.finite_le_nat d).subset fun m ⟨u, hu, hm⟩ => by
      rw [← hm, ← hdeg u hu]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let S_bi : Finset ℕ := hfin.toFinset
  have hSne : S_bi.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨u₀ i, hfin.mem_toFinset.mpr ⟨u₀, hu₀, rfl⟩⟩
  let b_i : ℕ := S_bi.max' hSne
  have hb_mem : b_i ∈ S_bi := Finset.max'_mem S_bi hSne
  obtain ⟨w₀, hw₀, hw₀_i⟩ := hfin.mem_toFinset.mp hb_mem
  have hbi_max : ∀ u ∈ B, u i ≤ b_i := fun u hu =>
    Finset.le_max' S_bi (u i) (hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩)
  let B' : Set (ι' → ℕ) :=
    {u' : ι' → ℕ | ∃ u ∈ B, u i = b_i ∧ u' = fun k : ι' => u k.val}
  have hsubst_monom : ∀ u : ι → ℕ,
      substHomOn K ({i} : Finset ι) (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K (fun j : ι' => u j.val) := by
    intro u
    unfold substHomOn Audit.A1673.monomOf
    rw [map_prod]
    have hsplit : ∀ f : ι → MvPolynomial ι' K,
        ∏ j : ι, f j = f i * ∏ j : ι', f j.val := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      congr 1
      symm
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      exact Fintype.prod_equiv e_erase _ _ fun j => rfl
    rw [hsplit]
    have hi_val : (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j ∈ ({i} : Finset ι) then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨j, h⟩))
        ((MvPolynomial.X i : MvPolynomial ι K) ^ u i) = 1 := by
      simp
    rw [hi_val, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 ≠ i := by simpa using j.2
    simp [hj]
  refine ⟨d - b_i, B', ?_, ?_, ?_, ?_⟩
  · exact ⟨fun k => w₀ k.val, w₀, hw₀, hw₀_i, rfl⟩
  · rintro _ ⟨u, hu, hui, rfl⟩
    dsimp only
    have htot : u i + ∑ k : ι', u k.val = d := by
      rw [← hdeg u hu, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      exact Fintype.sum_equiv e_erase _ _ fun j => rfl
    rw [hui] at htot
    dsimp only [ι'] at htot
    exact Nat.eq_sub_of_add_eq' htot
  · rintro _ ⟨u, hu, hui, rfl⟩ _ ⟨v, hv, hvi, rfl⟩ k' hk'
    have hlt : v k'.val < u k'.val := hk'
    obtain ⟨j, hujv, hnext⟩ := hexch u hu v hv k'.val hlt
    have hji : j ≠ i := by
      intro h
      subst h
      omega
    have hk'i : k'.val ≠ i := by simpa using k'.2
    let j' : ι' := ⟨j, by simp [hji]⟩
    refine ⟨j', hujv, ?_⟩
    refine ⟨fun t => u t + (if t = j then 1 else 0) - (if t = k'.val then 1 else 0), hnext, ?_, ?_⟩
    · simp [hji.symm, hk'i.symm, hui]
    · ext t
      simp [j', Subtype.ext_iff]
  · apply le_antisymm
    · unfold substSetOn
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, hsubst_monom]
      have hdom : ∀ s : ℕ, ∀ w ∈ B, w i = b_i →
          (∑ k : ι', (w k.val - u k.val)) = s →
          ∃ w' ∈ B, w' i = b_i ∧ ∀ k : ι', w' k.val ≤ u k.val := by
        intro s
        induction s with
        | zero =>
          intro w hw hwi hs
          refine ⟨w, hw, hwi, fun k => ?_⟩
          have h0 : w k.val - u k.val = 0 :=
            Finset.sum_eq_zero_iff.mp hs k (Finset.mem_univ k)
          omega
        | succ s ih =>
          intro w hw hwi hs
          by_cases hle : ∀ k : ι', w k.val ≤ u k.val
          · exact ⟨w, hw, hwi, hle⟩
          · push Not at hle
            obtain ⟨r, hr⟩ := hle
            obtain ⟨j, hwju, hw₁⟩ := hexch w hw u hu r.val hr
            have hji : j ≠ i := by
              intro h
              subst h
              have := hbi_max u hu
              omega
            have hri : r.val ≠ i := by simpa using r.2
            have hrj : r.val ≠ j := by
              intro h
              subst h
              omega
            let w₁ : ι → ℕ := fun t => w t + (if t = j then 1 else 0) - (if t = r.val then 1 else 0)
            have hw₁_i : w₁ i = b_i := by simp [w₁, hji.symm, hri.symm, hwi]
            let j' : ι' := ⟨j, by simp [hji]⟩
            have hdiff_sum : ∑ k : ι', (w₁ k.val - u k.val) = s := by
              have hterm : ∀ k : ι',
                  (w₁ k.val - u k.val) + (if k = r then 1 else 0) = w k.val - u k.val := by
                intro k
                by_cases hkr : k = r
                · subst hkr
                  have : k.val ≠ j := hrj
                  simp [w₁, this]
                  omega
                · by_cases hkj : k = j'
                  · subst hkj
                    have : j' ≠ r := fun h => hrj (congrArg Subtype.val h).symm
                    simp [w₁, j', this]
                    omega
                  · have h1 : k.val ≠ j := fun h => hkj (Subtype.ext h)
                    have h2 : k.val ≠ r.val := fun h => hkr (Subtype.ext h)
                    simp [w₁, h1, h2, hkr]
              have hsum_eq := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hterm k
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_eq
              simp only [Finset.mem_univ, ↓reduceIte] at hsum_eq
              omega
            exact ih w₁ hw₁ hw₁_i hdiff_sum
      obtain ⟨w', hw', hw'_i, hw'_le⟩ := hdom _ w₀ hw₀ hw₀_i rfl
      let q : ι' → ℕ := fun k => u k.val - w' k.val
      have hu_eq : (fun k : ι' => u k.val) = fun k => w' k.val + q k := by
        ext k
        have := hw'_le k
        dsimp [q]
        omega
      rw [hu_eq, monomOf_add]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
      exact ⟨fun k => w' k.val, ⟨w', hw', hw'_i, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, _, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← hsubst_monom]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨u, hu, rfl⟩)

private lemma substSetOn_finset (K : Type) [Field K] :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (I : Ideal (MvPolynomial ι K)) (L : Finset ι),
      L.card = k → Audit.A1673.isPolymatroidalOn I →
      Audit.A1673.isPolymatroidalOn (substSetOn K L I)
  | 0, ι, _, _, I, L, hcard, hI => by
    have hL : L = ∅ := Finset.card_eq_zero.mp hcard
    subst hL
    let e_empty : ι ≃ {j : ι // j ∉ (∅ : Finset ι)} :=
      ⟨fun j => ⟨j, Finset.notMem_empty j⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
    have hhom : substHomOn K (∅ : Finset ι) = (MvPolynomial.rename e_empty : MvPolynomial ι K →ₐ[K] _).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substHomOn]
      · intro j; simp [substHomOn, MvPolynomial.rename_X, e_empty]
    unfold substSetOn
    rw [hhom]
    exact isPolymatroidalOn_rename K e_empty I hI
  | k + 1, ι, _, _, I, L, hcard, hI => by
    have hne : L.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hiL⟩ := hne
    let L' := L.erase i
    have hcard' : L'.card = k := by
      rw [Finset.card_erase_of_mem hiL, hcard]
      omega
    have hI' : Audit.A1673.isPolymatroidalOn (substSetOn K L' I) :=
      substSetOn_finset K k I L' hcard' hI
    have hi_not_L' : i ∉ L' := Finset.notMem_erase i L
    let i' : {j : ι // j ∉ L'} := ⟨i, hi_not_L'⟩
    have hI'' : Audit.A1673.isPolymatroidalOn (substSetOn K ({i'} : Finset _) (substSetOn K L' I)) :=
      substSetOn_single K (substSetOn K L' I) i' hI'
    let e_iso : {x : {j : ι // j ∉ L'} // x ∉ ({i'} : Finset _)} ≃ {j : ι // j ∉ L} :=
      ⟨fun x => ⟨x.1.1, by
        intro hxL
        by_cases hxi : x.1.1 = i
        · exact x.2 (Finset.mem_singleton.mpr (Subtype.ext hxi))
        · exact x.1.2 (Finset.mem_erase.mpr ⟨hxi, hxL⟩)⟩,
       fun x => ⟨⟨x.1, fun hx => x.2 (Finset.erase_subset i L hx)⟩, by
         intro hmem
         rw [Finset.mem_singleton] at hmem
         exact x.2 ((congrArg Subtype.val hmem) ▸ hiL)⟩,
       fun _ => Subtype.ext (Subtype.ext rfl),
       fun _ => Subtype.ext rfl⟩
    have hhom : substHomOn K L =
        (MvPolynomial.rename e_iso : MvPolynomial _ K →ₐ[K] MvPolynomial {j : ι // j ∉ L} K).toRingHom.comp
          ((substHomOn K ({i'} : Finset _)).comp (substHomOn K L')) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substHomOn]
      · intro j
        simp only [RingHom.coe_comp, Function.comp_apply, substHomOn, MvPolynomial.eval₂Hom_X']
        by_cases hjL' : j ∈ L'
        · have hjL : j ∈ L := Finset.erase_subset i L hjL'
          simp [hjL', hjL]
        · by_cases hji : j = i
          · subst hji
            have hjL : j ∈ L := hiL
            have heq : (⟨j, hjL'⟩ : {x : ι // x ∉ L'}) = i' := Subtype.ext rfl
            simp [hjL', hjL, heq]
          · have hjL : j ∉ L := fun h => hjL' (Finset.mem_erase.mpr ⟨hji, h⟩)
            have hne : (⟨j, hjL'⟩ : {x : ι // x ∉ L'}) ≠ i' :=
              fun hm => hji (congrArg Subtype.val hm)
            simp [hjL', hjL, hne, e_iso]
    have hmap : substSetOn K L I =
        Ideal.map (MvPolynomial.rename e_iso : MvPolynomial _ K →ₐ[K] MvPolynomial {j : ι // j ∉ L} K)
          (substSetOn K ({i'} : Finset _) (substSetOn K L' I)) := by
      unfold substSetOn
      rw [hhom, ← Ideal.map_map, ← Ideal.map_map]
      rfl
    rw [hmap]
    exact isPolymatroidalOn_rename K e_iso _ hI''


private lemma monomOf_eq_monomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u : ι → ℕ) :
    Audit.A1673.monomOf K u =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : K) := by
  unfold Audit.A1673.monomOf
  have h1 : (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ u i) =
      ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ ((Finsupp.equivFunOnFinite.symm u) i) :=
    Finset.prod_congr rfl fun i _ => by simp
  rw [h1, ← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have h0 : (Finsupp.equivFunOnFinite.symm u) i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h0, pow_zero]

private lemma mem_span_monomOf_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (S : Set (ι → ℕ)) (f : MvPolynomial ι K) :
    f ∈ Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S) ↔
      ∀ v ∈ f.support, ∃ w ∈ S, ∀ x : ι, w x ≤ v x := by
  let M : Ideal (MvPolynomial ι K) :=
    { carrier := { g | ∀ v ∈ g.support, ∃ w ∈ S, ∀ x : ι, w x ≤ v x }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hva | hvb
        · exact ha v hva
        · exact hb v hvb
      smul_mem' := fun c {a} ha v hv => by
        have hnz : (c * a).coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
        rw [MvPolynomial.coeff_mul] at hnz
        obtain ⟨p, hp_anti, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hp_eq : p.1 + p.2 = v := by simpa using hp_anti
        have hp2_supp : p.2 ∈ a.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_nz)
        obtain ⟨w, hwS, hwle⟩ := ha p.2 hp2_supp
        exact ⟨w, hwS, fun x => le_trans (hwle x) (hp_eq ▸ Nat.le_add_left _ _)⟩ }
  constructor
  · intro hf
    have hle : Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S) ≤ M := by
      rw [Ideal.span_le]
      rintro _ ⟨u, huS, rfl⟩ v hv
      dsimp only at hv
      rw [monomOf_eq_monomial] at hv
      have hv_eq : v = Finsupp.equivFunOnFinite.symm u :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
      subst hv_eq
      exact ⟨u, huS, fun x => by simp⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨w, hwS, hwle⟩ := hf v hv
    let r : ι →₀ ℕ := v - Finsupp.equivFunOnFinite.symm w
    have hv_eq : Finsupp.equivFunOnFinite.symm w + r = v := by
      ext x
      have hx := hwle x
      have hwx : (Finsupp.equivFunOnFinite.symm w) x = w x := rfl
      change (Finsupp.equivFunOnFinite.symm w) x + (v x - (Finsupp.equivFunOnFinite.symm w) x) = v x
      rw [hwx]
      omega
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        (MvPolynomial.C (f.coeff v) * MvPolynomial.monomial r (1 : K)) * Audit.A1673.monomOf K w := by
      rw [monomOf_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial,
        one_mul, add_comm r _, hv_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w, hwS, rfl⟩)

private def powSet {ι : Type*} (k : ℕ) (S : Set (ι → ℕ)) : Set (ι → ℕ) :=
  { w | ∃ f : Fin k → ι → ℕ, (∀ r, f r ∈ S) ∧ w = ∑ r, f r }

private lemma powSet_zero {ι : Type*} (S : Set (ι → ℕ)) :
    powSet 0 S = {(0 : ι → ℕ)} := by
  ext w
  simp only [powSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, _, rfl⟩; simp
  · rintro rfl; exact ⟨Fin.elim0, fun r => Fin.elim0 r, by simp⟩

private lemma powSet_one {ι : Type*} (S : Set (ι → ℕ)) :
    powSet 1 S = S := by
  ext w
  simp only [powSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩; simpa using hf 0
  · intro hw; exact ⟨fun _ => w, fun _ => hw, by simp⟩

private lemma powSet_succ {ι : Type*} (k : ℕ) (S : Set (ι → ℕ)) :
    powSet (k + 1) S = { w | ∃ u ∈ S, ∃ v ∈ powSet k S, w = u + v } := by
  ext w
  simp only [powSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, hf 0, ∑ r : Fin k, f r.succ, ⟨fun r => f r.succ, fun r => hf r.succ, rfl⟩, ?_⟩
    exact Fin.sum_univ_succ f
  · rintro ⟨u, hu, v, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons u g, Fin.cases hu hg, ?_⟩
    exact (Fin.sum_univ_succ (Fin.cons u g)).symm

private lemma ideal_pow_eq_span_powSet {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (S : Set (ι → ℕ))
    (I : Ideal (MvPolynomial ι K))
    (hI : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S)) :
    ∀ k : ℕ, I ^ k = Ideal.span ((fun w => Audit.A1673.monomOf K w) '' powSet k S) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, powSet_zero]
    symm
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial ι K) = Audit.A1673.monomOf K (0 : ι → ℕ) := by
      rw [monomOf_eq_monomial]
      have hz : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by
        ext i; rfl
      rw [hz, MvPolynomial.monomial_zero', MvPolynomial.C_1]
    rw [h1]
    exact Ideal.subset_span ⟨0, rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ, ih, hI, Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      have hadd : u + v ∈ powSet (k + 1) S := by
        rw [powSet_succ]
        exact ⟨v, hv, u, hu, (add_comm v u).symm⟩
      have hm : Audit.A1673.monomOf K u * Audit.A1673.monomOf K v =
          Audit.A1673.monomOf K (u + v) := (monomOf_add K u v).symm
      dsimp only
      rw [hm]
      exact Ideal.subset_span ⟨u + v, hadd, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [powSet_succ] at hw
      obtain ⟨v, hv, u, hu, rfl⟩ := hw
      have hm : Audit.A1673.monomOf K (v + u) =
          Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
        rw [add_comm v u]
        exact monomOf_add K u v
      dsimp only
      rw [hm]
      exact Ideal.subset_span ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩

private lemma powSet_deg {ι : Type} [Fintype ι] (d : ℕ) (B : Set (ι → ℕ))
    (hdeg : ∀ u ∈ B, ∑ x : ι, u x = d) (k : ℕ) :
    ∀ w ∈ powSet k B, ∑ x : ι, w x = k * d := by
  rintro w ⟨f, hf, rfl⟩
  calc ∑ x : ι, (∑ r : Fin k, f r) x
      = ∑ x : ι, ∑ r : Fin k, f r x := Finset.sum_congr rfl fun x _ => Finset.sum_apply x Finset.univ f
    _ = ∑ r : Fin k, ∑ x : ι, f r x := Finset.sum_comm
    _ = ∑ _r : Fin k, d := Finset.sum_congr rfl fun r _ => hdeg (f r) (hf r)
    _ = k * d := by simp

private lemma substHomOn_monomOf {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (L : Finset ι) (u : ι → ℕ) :
    substHomOn K L (Audit.A1673.monomOf K u) =
      Audit.A1673.monomOf K (fun j : {x : ι // x ∉ L} => u j.1) := by
  classical
  let ι' := {x : ι // x ∉ L}
  unfold Audit.A1673.monomOf
  rw [map_prod]
  have h1 : (∏ x : ι, substHomOn K L ((MvPolynomial.X x : MvPolynomial ι K) ^ u x)) =
      ∏ x : ι, (if h : x ∈ L then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨x, h⟩) ^ u x := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow]
    simp [substHomOn]
  rw [h1]
  have hL : (Finset.univ : Finset ι) = L ∪ Finset.univ.filter (fun x : ι => x ∉ L) := by
    ext x; simp [em]
  have hdisj : Disjoint L (Finset.univ.filter (fun x : ι => x ∉ L)) := by
    rw [Finset.disjoint_left]; intro x hx hnx; exact (Finset.mem_filter.mp hnx).2 hx
  rw [hL, Finset.prod_union hdisj]
  have hprod1 : (∏ x ∈ L, (if h : x ∈ L then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨x, h⟩) ^ u x) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    simp [hx]
  rw [hprod1, one_mul]
  let e : ι' ≃ {x : ι // x ∈ Finset.univ.filter (fun x : ι => x ∉ L)} :=
    { toFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      invFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.prod_coe_sort (Finset.univ.filter (fun x : ι => x ∉ L))]
  refine Fintype.prod_equiv e _ _ fun j => ?_
  simp [e, j.2]

private def HasExch {ι : Type} [DecidableEq ι] (B : Set (ι → ℕ)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ i : ι, v i < u i →
    ∃ j : ι, u j < v j ∧ (fun k => u k + (if k = j then 1 else 0) - (if k = i then 1 else 0)) ∈ B

private lemma X_mul_monomial {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (i : ι) (v : ι →₀ ℕ) (c : K) :
    MvPolynomial.X i * MvPolynomial.monomial v c =
      MvPolynomial.monomial (v + Finsupp.single i 1) c := by
  have hX : (MvPolynomial.X i : MvPolynomial ι K) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    rw [Finsupp.prod_single_index (pow_zero (MvPolynomial.X i)), pow_one]
  rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

private lemma discrete_polymatroid_add {ι : Type} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Set (ι → ℕ)) (hEx₁ : HasExch B₁) (hEx₂ : HasExch B₂) :
    HasExch { w | ∃ a₁ ∈ B₁, ∃ a₂ ∈ B₂, w = a₁ + a₂ } := by
  classical
  rintro u ⟨a₁, ha₁, a₂, ha₂, rfl⟩ v ⟨b₁, hb₁, b₂, hb₂, rfl⟩ i hvi
  let Φ : (ι → ℕ) × (ι → ℕ) → ℕ := fun p => ∑ t : ι, ((b₁ t - p.1 t) + (b₂ t - p.2 t))
  let P₀ : (ι → ℕ) × (ι → ℕ) → Prop :=
    fun p => p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ (∀ t : ι, p.1 t + p.2 t = a₁ t + a₂ t)
  have hP₀_ex : ∃ m : ℕ, ∃ p, P₀ p ∧ Φ p = m := ⟨Φ (a₁, a₂), (a₁, a₂), ⟨ha₁, ha₂, fun _ => rfl⟩, rfl⟩
  let m₀ := Nat.find hP₀_ex
  have hm₀_spec := Nat.find_spec hP₀_ex
  obtain ⟨⟨a₁s, a₂s⟩, ⟨ha₁s, ha₂s, ha_sum⟩, hΦ_m₀⟩ := hm₀_spec
  dsimp only [P₀] at ha₁s ha₂s ha_sum
  have hm₀_min : ∀ p, P₀ p → m₀ ≤ Φ p := fun p hp => Nat.find_min' hP₀_ex ⟨p, hp, rfl⟩
  have hvi' : b₁ i + b₂ i < a₁s i + a₂s i := by
    have hsum_i := ha_sum i
    have hvi0 : b₁ i + b₂ i < a₁ i + a₂ i := hvi
    omega
  let P₁ : ι × (ι → ℕ) × (ι → ℕ) → Prop := fun q =>
    q.1 ≠ i ∧ q.2.1 ∈ B₁ ∧ q.2.2 ∈ B₂ ∧
      ∀ t : ι, q.2.1 t + q.2.2 t + (if t = i then 1 else 0) = a₁ t + a₂ t + (if t = q.1 then 1 else 0)
  have hstep1 : ∀ {x c₁ c₂ c₁'}, c₁ ∈ B₁ → c₁' ∈ B₁ → c₂ ∈ B₂ →
      ∀ y : ι, x ≠ y → c₁ y < b₁ y → b₁ x < c₁ x →
      (∀ t : ι, c₁' t = c₁ t + (if t = y then 1 else 0) - (if t = x then 1 else 0)) →
      Φ (c₁', c₂) + 1 = Φ (c₁, c₂) := by
    intro x c₁ c₂ c₁' _ _ _ y hxy hcy hcx hc₁'
    have hterm : ∀ t : ι,
        ((b₁ t - c₁' t) + (b₂ t - c₂ t)) + (if t = y then 1 else 0) =
          (b₁ t - c₁ t) + (b₂ t - c₂ t) := by
      intro t
      have hct := hc₁' t
      by_cases hty : t = y
      · subst hty
        have htx : t ≠ x := hxy.symm
        simp only [htx, ↓reduceIte] at hct ⊢
        omega
      · by_cases htx : t = x
        · subst htx
          simp only [hty, ↓reduceIte] at hct ⊢
          omega
        · simp only [hty, htx, ↓reduceIte] at hct ⊢
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hstep2 : ∀ {x c₁ c₂ c₂'}, c₁ ∈ B₁ → c₂ ∈ B₂ → c₂' ∈ B₂ →
      ∀ y : ι, x ≠ y → c₂ y < b₂ y → b₂ x < c₂ x →
      (∀ t : ι, c₂' t = c₂ t + (if t = y then 1 else 0) - (if t = x then 1 else 0)) →
      Φ (c₁, c₂') + 1 = Φ (c₁, c₂) := by
    intro x c₁ c₂ c₂' _ _ _ y hxy hcy hcx hc₂'
    have hterm : ∀ t : ι,
        ((b₁ t - c₁ t) + (b₂ t - c₂' t)) + (if t = y then 1 else 0) =
          (b₁ t - c₁ t) + (b₂ t - c₂ t) := by
      intro t
      have hct := hc₂' t
      by_cases hty : t = y
      · subst hty
        have htx : t ≠ x := hxy.symm
        simp only [htx, ↓reduceIte] at hct ⊢
        omega
      · by_cases htx : t = x
        · subst htx
          simp only [hty, ↓reduceIte] at hct ⊢
          omega
        · simp only [hty, htx, ↓reduceIte] at hct ⊢
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hP₁_ex : ∃ m : ℕ, ∃ q, P₁ q ∧ Φ q.2 = m := by
    by_cases h1 : b₁ i < a₁s i
    · obtain ⟨j₀, hj₀, hc₁₀⟩ := hEx₁ a₁s ha₁s b₁ hb₁ i h1
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₁₀ := fun k => a₁s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      refine ⟨Φ (c₁₀, a₂s), (j₀, c₁₀, a₂s), ⟨hj₀i, hc₁₀, ha₂s, fun t => ?_⟩, rfl⟩
      have has := ha_sum t
      dsimp only
      by_cases hti : t = i
      · subst hti; simp only [c₁₀, hj₀i.symm, ↓reduceIte]; have := h1; omega
      · by_cases htj : t = j₀
        · subst htj; simp only [c₁₀, hti, ↓reduceIte]; omega
        · simp only [c₁₀, hti, htj, ↓reduceIte]; omega
    · have h2 : b₂ i < a₂s i := by omega
      obtain ⟨j₀, hj₀, hc₂₀⟩ := hEx₂ a₂s ha₂s b₂ hb₂ i h2
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₂₀ := fun k => a₂s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      refine ⟨Φ (a₁s, c₂₀), (j₀, a₁s, c₂₀), ⟨hj₀i, ha₁s, hc₂₀, fun t => ?_⟩, rfl⟩
      have has := ha_sum t
      dsimp only
      by_cases hti : t = i
      · subst hti; simp only [c₂₀, hj₀i.symm, ↓reduceIte]; have := h2; omega
      · by_cases htj : t = j₀
        · subst htj; simp only [c₂₀, hti, ↓reduceIte]; omega
        · simp only [c₂₀, hti, htj, ↓reduceIte]; omega
  have hm₁_lt_m₀ : Nat.find hP₁_ex < m₀ := by
    by_cases h1 : b₁ i < a₁s i
    · obtain ⟨j₀, hj₀, hc₁₀⟩ := hEx₁ a₁s ha₁s b₁ hb₁ i h1
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₁₀ := fun k => a₁s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      have hP₁_0 : P₁ (j₀, c₁₀, a₂s) := ⟨hj₀i, hc₁₀, ha₂s, fun t => by
        have has := ha_sum t
        dsimp only
        by_cases hti : t = i
        · subst hti; simp only [c₁₀, hj₀i.symm, ↓reduceIte]; have := h1; omega
        · by_cases htj : t = j₀
          · subst htj; simp only [c₁₀, hti, ↓reduceIte]; omega
          · simp only [c₁₀, hti, htj, ↓reduceIte]; omega⟩
      have hdec := hstep1 ha₁s hc₁₀ ha₂s j₀ hj₀i.symm hj₀ h1 (fun _ => rfl)
      have hle : Nat.find hP₁_ex ≤ Φ (c₁₀, a₂s) := Nat.find_min' hP₁_ex ⟨(j₀, c₁₀, a₂s), hP₁_0, rfl⟩
      have hlt_m0 : Φ (c₁₀, a₂s) < m₀ := by
        dsimp only [m₀]
        rw [← hΦ_m₀]
        exact Nat.lt_of_succ_le hdec.le
      exact lt_of_le_of_lt hle hlt_m0
    · have h2 : b₂ i < a₂s i := by omega
      obtain ⟨j₀, hj₀, hc₂₀⟩ := hEx₂ a₂s ha₂s b₂ hb₂ i h2
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₂₀ := fun k => a₂s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      have hP₁_0 : P₁ (j₀, a₁s, c₂₀) := ⟨hj₀i, ha₁s, hc₂₀, fun t => by
        have has := ha_sum t
        dsimp only
        by_cases hti : t = i
        · subst hti; simp only [c₂₀, hj₀i.symm, ↓reduceIte]; have := h2; omega
        · by_cases htj : t = j₀
          · subst htj; simp only [c₂₀, hti, ↓reduceIte]; omega
          · simp only [c₂₀, hti, htj, ↓reduceIte]; omega⟩
      have hdec := hstep2 ha₁s ha₂s hc₂₀ j₀ hj₀i.symm hj₀ h2 (fun _ => rfl)
      have hle : Nat.find hP₁_ex ≤ Φ (a₁s, c₂₀) := Nat.find_min' hP₁_ex ⟨(j₀, a₁s, c₂₀), hP₁_0, rfl⟩
      have hlt_m0 : Φ (a₁s, c₂₀) < m₀ := by
        dsimp only [m₀]
        rw [← hΦ_m₀]
        exact Nat.lt_of_succ_le hdec.le
      exact lt_of_le_of_lt hle hlt_m0
  obtain ⟨⟨j, c₁, c₂⟩, ⟨hji, hc₁, hc₂, hcsum⟩, hΦ_m₁⟩ := Nat.find_spec hP₁_ex
  dsimp only [P₁] at hji hc₁ hc₂ hcsum
  have hm₁_min : ∀ q, P₁ q → Nat.find hP₁_ex ≤ Φ q.2 := fun q hq => Nat.find_min' hP₁_ex ⟨q, hq, rfl⟩
  have hlt : a₁ j + a₂ j < b₁ j + b₂ j := by
    by_contra hnot
    have hcsum_j := hcsum j
    simp only [hji, ↓reduceIte] at hcsum_j
    have hbig : b₁ j + b₂ j < c₁ j + c₂ j := by omega
    by_cases hbj : b₁ j < c₁ j
    · obtain ⟨y, hy, hc₁'⟩ := hEx₁ c₁ hc₁ b₁ hb₁ j hbj
      have hyj : y ≠ j := by intro h; subst h; omega
      let c₁' := fun k => c₁ k + (if k = y then 1 else 0) - (if k = j then 1 else 0)
      have hdec := hstep1 hc₁ hc₁' hc₂ y hyj.symm hy hbj (fun _ => rfl)
      by_cases hyi : y = i
      · subst hyi
        have hP₀' : P₀ (c₁', c₂) := ⟨hc₁', hc₂, fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₁', hji, hji.symm] at ht ⊢; have := hbj; omega
          · by_cases htj : t = j
            · subst htj; simp [c₁', hty, hji, hji.symm] at ht ⊢; have := hbj; omega
            · simp [c₁', hty, htj] at ht ⊢; omega⟩
        have hle0 := hm₀_min (c₁', c₂) hP₀'
        have hlt_m1 : Φ (c₁', c₂) < Nat.find hP₁_ex := by
          rw [← hΦ_m₁]
          exact Nat.lt_of_succ_le hdec.le
        omega
      · have hP₁' : P₁ (y, c₁', c₂) := ⟨hyi, hc₁', hc₂, fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₁', hyi, hyj, hyj.symm] at ht ⊢; have := hbj; omega
          · by_cases hti : t = i
            · subst hti; simp [c₁', hty, hyi, hji, hji.symm] at ht ⊢; omega
            · by_cases htj : t = j
              · subst htj; simp [c₁', hty, hti, hji, hji.symm] at ht ⊢; have := hbj; omega
              · simp [c₁', hty, hti, htj] at ht ⊢; omega⟩
        have hle1 : Nat.find hP₁_ex ≤ Φ (c₁', c₂) := hm₁_min (y, c₁', c₂) hP₁'
        rw [hΦ_m₁] at hdec
        exact absurd hle1 (Nat.not_le_of_lt (Nat.lt_of_succ_le hdec.le))
    · have hbj2 : b₂ j < c₂ j := by omega
      obtain ⟨y, hy, hc₂'⟩ := hEx₂ c₂ hc₂ b₂ hb₂ j hbj2
      have hyj : y ≠ j := by intro h; subst h; omega
      let c₂' := fun k => c₂ k + (if k = y then 1 else 0) - (if k = j then 1 else 0)
      have hdec := hstep2 hc₁ hc₂ hc₂' y hyj.symm hy hbj2 (fun _ => rfl)
      by_cases hyi : y = i
      · subst hyi
        have hP₀' : P₀ (c₁, c₂') := ⟨hc₁, hc₂', fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₂', hji, hji.symm] at ht ⊢; have := hbj2; omega
          · by_cases htj : t = j
            · subst htj; simp [c₂', hty, hji, hji.symm] at ht ⊢; have := hbj2; omega
            · simp [c₂', hty, htj] at ht ⊢; omega⟩
        have hle0 := hm₀_min (c₁, c₂') hP₀'
        have hlt_m1 : Φ (c₁, c₂') < Nat.find hP₁_ex := by
          rw [← hΦ_m₁]
          exact Nat.lt_of_succ_le hdec.le
        omega
      · have hP₁' : P₁ (y, c₁, c₂') := ⟨hyi, hc₁, hc₂', fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₂', hyi, hyj, hyj.symm] at ht ⊢; have := hbj2; omega
          · by_cases hti : t = i
            · subst hti; simp [c₂', hty, hyi, hji, hji.symm] at ht ⊢; omega
            · by_cases htj : t = j
              · subst htj; simp [c₂', hty, hti, hji, hji.symm] at ht ⊢; have := hbj2; omega
              · simp [c₂', hty, hti, htj] at ht ⊢; omega⟩
        have hle1 : Nat.find hP₁_ex ≤ Φ (c₁, c₂') := hm₁_min (y, c₁, c₂') hP₁'
        rw [hΦ_m₁] at hdec
        exact absurd hle1 (Nat.not_le_of_lt (Nat.lt_of_succ_le hdec.le))
  refine ⟨j, hlt, c₁, hc₁, c₂, hc₂, ?_⟩
  ext t
  have ht := hcsum t
  simp only [Pi.add_apply]
  by_cases hti : t = i
  · subst hti
    simp only [hji.symm, ↓reduceIte] at ht ⊢
    omega
  · by_cases htj : t = j
    · subst htj
      simp only [hti, ↓reduceIte] at ht ⊢
      omega
    · simp only [hti, htj, ↓reduceIte] at ht ⊢
      omega

private lemma powSet_hasExch {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℕ)) (hEx : HasExch B) :
    ∀ k : ℕ, 1 ≤ k → HasExch (powSet k B) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa [powSet_one] using hEx
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have ihm := ih h1
    have hset : powSet (m + 1 + 1) B =
        { w | ∃ a₁ ∈ B, ∃ a₂ ∈ powSet (m + 1) B, w = a₁ + a₂ } := by
      ext w
      simp [powSet_succ]
    rw [hset]
    exact discrete_polymatroid_add B (powSet (m + 1) B) hEx ihm

private lemma deg_lt_of_ass_max {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (d : ℕ) (B : Set (ι → ℕ))
    (hB_ne : B.Nonempty) (hdeg : ∀ u ∈ B, ∑ x : ι, u x = d) (hEx : HasExch B)
    (I : Ideal (MvPolynomial ι K)) (hI : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B))
    (k : ℕ) (hk : 1 ≤ k) (v : ι →₀ ℕ)
    (hv_out : MvPolynomial.monomial v (1 : K) ∉ I ^ k)
    (hv_adj : ∀ j : ι, MvPolynomial.X j * MvPolynomial.monomial v (1 : K) ∈ I ^ k) :
    ∑ j : ι, v j < k * d := by
  classical
  by_contra hnot
  have hge : k * d ≤ ∑ j : ι, v j := by omega
  have hIk_eq := ideal_pow_eq_span_powSet K B I hI k
  have hpow_ne : (powSet k B).Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB_ne
    exact ⟨fun x => k * b₀ x, fun _ => b₀, fun _ => hb₀, by
      ext x; rw [Finset.sum_apply]; simp⟩
  let Ψ : (ι → ℕ) → ℕ := fun W => ∑ x : ι, (W x - v x)
  have hΨ_ex : ∃ m : ℕ, ∃ W ∈ powSet k B, Ψ W = m := by
    obtain ⟨W₀, hW₀⟩ := hpow_ne
    exact ⟨Ψ W₀, W₀, hW₀, rfl⟩
  obtain ⟨W, hW_mem, hΨ_W⟩ := Nat.find_spec hΨ_ex
  have hΨ_min : ∀ W' ∈ powSet k B, Ψ W ≤ Ψ W' := by
    intro W' hW'
    rw [hΨ_W]
    exact Nat.find_min' hΨ_ex ⟨W', hW', rfl⟩
  have hnot_le : ¬ (∀ x : ι, W x ≤ v x) := by
    intro hle
    apply hv_out
    rw [hIk_eq, mem_span_monomOf_iff]
    intro w hw
    have hw_eq : w = v := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
    subst hw_eq
    exact ⟨W, hW_mem, hle⟩
  push Not at hnot_le
  obtain ⟨i, hi_lt⟩ := hnot_le
  have hW_deg : ∑ x : ι, W x = k * d := powSet_deg d B hdeg k W hW_mem
  have hex_j : ∃ j : ι, W j < v j := by
    by_contra hno
    push Not at hno
    have hsum1 : ∑ x : ι, v x < ∑ x : ι, W x := by
      refine Finset.sum_lt_sum (fun x _ => hno x) ⟨i, Finset.mem_univ i, hi_lt⟩
    omega
  obtain ⟨j, hj_lt⟩ := hex_j
  have hij : i ≠ j := by intro h; subst h; omega
  have hXj_mem : MvPolynomial.X j * MvPolynomial.monomial v (1 : K) ∈ I ^ k := hv_adj j
  have hXj_mon : MvPolynomial.X j * MvPolynomial.monomial v (1 : K) =
      MvPolynomial.monomial (v + Finsupp.single j 1) (1 : K) :=
    X_mul_monomial K j v 1
  rw [hXj_mon, hIk_eq, mem_span_monomOf_iff] at hXj_mem
  have hmem_supp : v + Finsupp.single j 1 ∈
      (MvPolynomial.monomial (v + Finsupp.single j 1) (1 : K)).support := by
    simp
  obtain ⟨W', hW'_mem, hW'_le⟩ := hXj_mem _ hmem_supp
  have hW'_i : W' i < W i := by
    have hle_i := hW'_le i
    simp [Finsupp.single_eq_of_ne hij] at hle_i
    omega
  have hEx_pow : HasExch (powSet k B) := powSet_hasExch B hEx k hk
  obtain ⟨y, hy_lt, hW₁_mem⟩ := hEx_pow W hW_mem W' hW'_mem i hW'_i
  let W₁ : ι → ℕ := fun t => W t + (if t = y then 1 else 0) - (if t = i then 1 else 0)
  have hyi : y ≠ i := by intro h; subst h; omega
  have hy_bound : W y + 1 ≤ v y := by
    by_cases hyj : y = j
    · subst hyj; omega
    · have hle_y := hW'_le y
      simp [Finsupp.single_eq_of_ne hyj] at hle_y
      omega
  have hΨ_dec : Ψ W₁ + 1 = Ψ W := by
    have hterm : ∀ t : ι, (W₁ t - v t) + (if t = i then 1 else 0) = W t - v t := by
      intro t
      by_cases hti : t = i
      · subst hti
        simp only [W₁, hyi.symm, ↓reduceIte]
        omega
      · by_cases hty : t = y
        · subst hty
          simp only [W₁, hti, ↓reduceIte]
          omega
        · simp only [W₁, hti, hty, ↓reduceIte]
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hmin := hΨ_min W₁ hW₁_mem
  omega

private lemma prove_claim_3 : Audit.A1673.claim_3 := by
  intro n K _ I hI P k hk hP
  rcases hI with ⟨d, B, hB_ne, hB_deg, hB_ex, rfl⟩
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B)
  have hI_eq : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B) := rfl
  change P ∈ Audit.A1673.assSet (I ^ (k + 1))
  change P ∈ Audit.A1673.assSet (I ^ k) at hP
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have hsum0 : ∑ i : Fin n, b₀ i = 0 := by simpa [hd_zero] using hB_deg b₀ hb₀
    have hb₀_zero : b₀ = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    have h1_I : (1 : MvPolynomial (Fin n) K) ∈ I := by
      have hm : (1 : MvPolynomial (Fin n) K) = Audit.A1673.monomOf K b₀ := by
        rw [hb₀_zero, monomOf_eq_monomial]
        have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
          ext i; rfl
        rw [hz, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      rw [hm]
      exact Ideal.subset_span ⟨b₀, hb₀, rfl⟩
    have hI_top : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1_I
    have hIk_top : I ^ k = ⊤ := (Ideal.eq_top_iff_one (I ^ k)).mpr (by
      rw [hI_top]
      simpa only [one_pow] using
        Ideal.pow_mem_pow (Submodule.mem_top : (1 : MvPolynomial (Fin n) K) ∈ ⊤) k)
    rw [hIk_top, Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq,
      isAssociatedPrime_iff] at hP
    obtain ⟨hP_prime, x, hcol⟩ := hP
    have hx0 : x = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
    have hP_top : P = ⊤ := by
      rw [hcol, hx0]
      exact Submodule.colon_singleton_zero
    exact hP_prime.ne_top hP_top
  have hIk_mon : ∀ f ∈ I ^ k, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ I ^ k := by
    intro f hf v hv
    rw [ideal_pow_eq_span_powSet K B I hI_eq k, mem_span_monomOf_iff] at hf ⊢
    intro w hw
    have hw_eq : w = v := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
    rw [hw_eq]
    exact hf v hv
  obtain ⟨A, v, rfl, hv_out_k, hv_adj_k, hv_ext_k⟩ :=
    assSet_monomial_witness K (I ^ k) hIk_mon P hP
  let L : Finset (Fin n) := Finset.univ \ A
  let ι' := {j : Fin n // j ∉ L}
  let ψ : MvPolynomial (Fin n) K →+* MvPolynomial ι' K := substHomOn K L
  let I' : Ideal (MvPolynomial ι' K) := substSetOn K L I
  have hI'_poly : Audit.A1673.isPolymatroidalOn I' :=
    substSetOn_finset K L.card I L rfl ⟨d, B, hB_ne, hB_deg, hB_ex, hI_eq⟩
  rcases hI'_poly with ⟨d', B', hB'_ne, hB'_deg, hB'_ex, hI'_eq⟩
  let vA : ι' →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : ι' => v j.1)
  have hψ_mon : ∀ w : Fin n →₀ ℕ,
      ψ (MvPolynomial.monomial w (1 : K)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j : ι' => w j.1)) (1 : K) := by
    intro w
    have hw1 : MvPolynomial.monomial w (1 : K) = Audit.A1673.monomOf K w := by
      rw [monomOf_eq_monomial]
      congr 1
      ext i
      simp
    rw [hw1]
    change substHomOn K L (Audit.A1673.monomOf K w) = _
    rw [substHomOn_monomOf, monomOf_eq_monomial]
  have hI'_pow : ∀ m : ℕ, Ideal.map ψ (I ^ m) = I' ^ m := fun m => Ideal.map_pow ψ I m
  have hI'_span_B : I' = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' ((fun w (j : ι') => w j.1) '' B)) := by
    change Ideal.map ψ I = _
    rw [hI_eq, Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      exact ⟨fun j : ι' => w j.1, ⟨w, hwB, rfl⟩, (substHomOn_monomOf K L w).symm⟩
    · rintro ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      exact ⟨Audit.A1673.monomOf K w, ⟨w, hwB, rfl⟩, substHomOn_monomOf K L w⟩
  have hvA_out : MvPolynomial.monomial vA (1 : K) ∉ I' ^ k := by
    intro hmem
    rw [← hI'_pow k, ideal_pow_eq_span_powSet K B I hI_eq k, Ideal.map_span] at hmem
    have himg : ψ '' ((fun w => Audit.A1673.monomOf K w) '' powSet k B) =
        (fun u => Audit.A1673.monomOf K u) '' ((fun w (j : ι') => w j.1) '' powSet k B) := by
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨fun j : ι' => w j.1, ⟨w, hw, rfl⟩, (substHomOn_monomOf K L w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨Audit.A1673.monomOf K w, ⟨w, hw, rfl⟩, substHomOn_monomOf K L w⟩
    rw [himg, mem_span_monomOf_iff] at hmem
    have hvA_supp : vA ∈ (MvPolynomial.monomial vA (1 : K)).support := by simp
    obtain ⟨_, ⟨w, hw_pow, rfl⟩, hle⟩ := hmem vA hvA_supp
    let u_ext : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i (w i)
    have hu_A : ∀ i ∈ A, u_ext i = 0 := by
      intro i hiA
      dsimp [u_ext]
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun x hxL => ?_
      have hne : i ≠ x := fun h => (Finset.mem_sdiff.mp hxL).2 (h ▸ hiA)
      exact Finsupp.single_eq_of_ne hne
    apply hv_ext_k u_ext hu_A
    rw [ideal_pow_eq_span_powSet K B I hI_eq k, mem_span_monomOf_iff]
    intro z hz
    have hz_eq : z = v + u_ext := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hz)
    subst hz_eq
    refine ⟨w, hw_pow, fun x => ?_⟩
    by_cases hxA : x ∈ A
    · have hxL : x ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hxA
      have hle_x : w x ≤ vA ⟨x, hxL⟩ := hle ⟨x, hxL⟩
      have hvAx : vA ⟨x, hxL⟩ = v x := by simp [vA]
      simp only [Finsupp.add_apply]
      omega
    · have hxL : x ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
      have hu_x : u_ext x = w x := by
        dsimp [u_ext]
        rw [Finset.sum_apply', Finset.sum_eq_single x]
        · exact Finsupp.single_eq_same
        · intro y _ hyx; exact Finsupp.single_eq_of_ne hyx.symm
        · intro hnx; exact absurd hxL hnx
      simp only [Finsupp.add_apply, hu_x]
      omega
  have hvA_adj : ∀ j : ι', MvPolynomial.X j * MvPolynomial.monomial vA (1 : K) ∈ I' ^ k := by
    intro j
    have hjA : j.1 ∈ A := by
      have hjL := j.2
      simp [L] at hjL
      exact hjL
    have hmem := hv_adj_k j.1 hjA
    have hmap : ψ (MvPolynomial.X j.1 * MvPolynomial.monomial v (1 : K)) ∈ Ideal.map ψ (I ^ k) :=
      Ideal.mem_map_of_mem ψ hmem
    rw [hI'_pow k, map_mul, hψ_mon v] at hmap
    have hψX : ψ (MvPolynomial.X j.1) = MvPolynomial.X j := by
      change substHomOn K L (MvPolynomial.X j.1) = MvPolynomial.X j
      simp [substHomOn, j.2]
    rwa [hψX] at hmap
  have hvA_deg : ∑ j : ι', vA j < k * d' :=
    deg_lt_of_ass_max K d' B' hB'_ne hB'_deg (fun u hu v hv i hi => by
      convert hB'_ex u hu v hv i hi) I' hI'_eq k hk vA hvA_out hvA_adj
  have hd'_pos : 1 ≤ d' := by
    have : 0 < k * d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hvA_deg
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨b', hb'⟩ := hB'_ne
  have hb'_mem : Audit.A1673.monomOf K b' ∈ I' := by
    rw [hI'_eq]
    exact Ideal.subset_span ⟨b', hb', rfl⟩
  rw [hI'_span_B, mem_span_monomOf_iff] at hb'_mem
  have hb'_supp : Finsupp.equivFunOnFinite.symm b' ∈ (Audit.A1673.monomOf K b').support := by
    rw [monomOf_eq_monomial]
    simp
  obtain ⟨_, ⟨b, hb_mem, rfl⟩, hb_le⟩ := hb'_mem _ hb'_supp
  have hb_sum : ∑ j : ι', b j.1 ≤ d' := by
    calc ∑ j : ι', b j.1 ≤ ∑ j : ι', b' j := Finset.sum_le_sum fun j _ => by
            simpa using hb_le j
      _ = d' := hB'_deg b' hb'
  let v' : Fin n →₀ ℕ := v + Finsupp.equivFunOnFinite.symm b
  have hv'_adj : ∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
    intro i hiA
    have h1 := hv_adj_k i hiA
    have h2 : Audit.A1673.monomOf K b ∈ I := by
      rw [hI_eq]
      exact Ideal.subset_span ⟨b, hb_mem, rfl⟩
    have hmul : MvPolynomial.X i * MvPolynomial.monomial v' (1 : K) =
        (MvPolynomial.X i * MvPolynomial.monomial v (1 : K)) * Audit.A1673.monomOf K b := by
      rw [monomOf_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, pow_succ]
    exact Ideal.mul_mem_mul h1 h2
  have hv'_ext : ∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) →
      MvPolynomial.monomial (v' + u) (1 : K) ∉ I ^ (k + 1) := by
    intro u huA hmem
    have hmap : ψ (MvPolynomial.monomial (v' + u) (1 : K)) ∈ I' ^ (k + 1) := by
      rw [← hI'_pow (k + 1)]
      exact Ideal.mem_map_of_mem ψ hmem
    rw [hψ_mon (v' + u), ideal_pow_eq_span_powSet K B' I' hI'_eq (k + 1), mem_span_monomOf_iff] at hmap
    let wA : ι' →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : ι' => (v' + u) j.1)
    have hwA_supp : wA ∈ (MvPolynomial.monomial wA (1 : K)).support := by simp
    obtain ⟨W, hW_pow, hW_le⟩ := hmap wA hwA_supp
    have hW_deg : ∑ j : ι', W j = (k + 1) * d' := powSet_deg d' B' hB'_deg (k + 1) W hW_pow
    have hsum_le : ∑ j : ι', W j ≤ ∑ j : ι', (vA j + b j.1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hW_le j
      have hjA : j.1 ∈ A := by
        have hjL := j.2
        simp [L] at hjL
        exact hjL
      have huj : u j.1 = 0 := huA j.1 hjA
      have hwAj : wA j = vA j + b j.1 := by
        dsimp [wA, vA, v']
        simp [huj]
      omega
    have hsum_lt : ∑ j : ι', (vA j + b j.1) < (k + 1) * d' := by
      rw [Finset.sum_add_distrib, add_mul, one_mul]
      omega
    omega
  have hv'_out : MvPolynomial.monomial v' (1 : K) ∉ I ^ (k + 1) := by
    have := hv'_ext 0 (fun _ _ => rfl)
    simpa using this
  have hIk1_mon : ∀ f ∈ I ^ (k + 1), ∀ w ∈ f.support, MvPolynomial.monomial w (1 : K) ∈ I ^ (k + 1) := by
    intro f hf w hw
    rw [ideal_pow_eq_span_powSet K B I hI_eq (k + 1), mem_span_monomOf_iff] at hf ⊢
    intro z hz
    have hz_eq : z = w := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hz)
    rw [hz_eq]
    exact hf w hw
  rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff]
  refine ⟨monomPrime_isPrime K A, Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)), ?_⟩
  apply le_antisymm
  · intro g hgP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hg_mem : g ∈ Audit.A1673.monomPrime K A := hgP
    rw [mem_monomPrime_iff] at hg_mem
    have hzero : Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [← MvPolynomial.support_sum_monomial_coeff g, Finset.sum_mul]
      refine Ideal.sum_mem _ fun w hw => ?_
      obtain ⟨i, hiA, hwi⟩ := hg_mem w hw
      have hterm : MvPolynomial.monomial w (g.coeff w) * MvPolynomial.monomial v' (1 : K) =
          (MvPolynomial.C (g.coeff w) * MvPolynomial.monomial (w - Finsupp.single i 1) (1 : K)) *
            (MvPolynomial.X i * MvPolynomial.monomial v' (1 : K)) := by
        rw [X_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e _) ?_
        ext x
        by_cases hxi : x = i
        · subst hxi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxi]; omega
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (hv'_adj i hiA)
    have hsmul : g • Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)) =
        Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) := rfl
    rw [hsmul]
    exact hzero
  · intro g hg_col
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hg_col
    have hsmul : g • Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)) =
        Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) := rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem] at hg_col
    have hg_mem : g * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := hg_col
    rw [mem_monomPrime_iff]
    intro w hw
    by_contra hno
    push Not at hno
    letI : DecidablePred (fun u : Fin n →₀ ℕ => ∀ i ∈ A, u i = 0) := Classical.decPred _
    let g_out : MvPolynomial (Fin n) K :=
      ∑ u ∈ g.support with (∀ i ∈ A, u i = 0), MvPolynomial.monomial u (g.coeff u)
    let g_in : MvPolynomial (Fin n) K :=
      ∑ u ∈ g.support with ¬ (∀ i ∈ A, u i = 0), MvPolynomial.monomial u (g.coeff u)
    have hg_split : g = g_in + g_out := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
      rw [add_comm, ← Finset.sum_filter_add_sum_filter_not g.support (fun u => ∀ i ∈ A, u i = 0)]
    have hg_in_P : g_in ∈ Audit.A1673.monomPrime K A := by
      rw [mem_monomPrime_iff]
      intro u hu
      have hnz : g_in.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
      dsimp [g_in] at hnz
      rw [MvPolynomial.coeff_sum] at hnz
      obtain ⟨t, ht_filt, ht_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have htu : t = u := by
        by_contra hne
        exact ht_nz (by simp [MvPolynomial.coeff_monomial, hne])
      subst htu
      have ht_not : ¬ (∀ i ∈ A, t i = 0) := (Finset.mem_filter.mp ht_filt).2
      push Not at ht_not
      obtain ⟨i, hiA, hti⟩ := ht_not
      exact ⟨i, hiA, Nat.pos_of_ne_zero hti⟩
    have hg_in_mem : g_in * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
      rw [← MvPolynomial.support_sum_monomial_coeff g_in, Finset.sum_mul]
      refine Ideal.sum_mem _ fun u hu => ?_
      rw [mem_monomPrime_iff] at hg_in_P
      obtain ⟨i, hiA, hui⟩ := hg_in_P u hu
      have hterm : MvPolynomial.monomial u (g_in.coeff u) * MvPolynomial.monomial v' (1 : K) =
          (MvPolynomial.C (g_in.coeff u) * MvPolynomial.monomial (u - Finsupp.single i 1) (1 : K)) *
            (MvPolynomial.X i * MvPolynomial.monomial v' (1 : K)) := by
        rw [X_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e _) ?_
        ext x
        by_cases hxi : x = i
        · subst hxi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxi]; omega
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (hv'_adj i hiA)
    have hg_out_mem : g_out * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
      have hdiff : g_out * MvPolynomial.monomial v' (1 : K) =
          g * MvPolynomial.monomial v' (1 : K) - g_in * MvPolynomial.monomial v' (1 : K) := by
        rw [hg_split, add_mul]; ring
      rw [hdiff]
      exact (I ^ (k + 1)).sub_mem hg_mem hg_in_mem
    have hw_filt : w ∈ g.support.filter (fun u => ∀ i ∈ A, u i = 0) :=
      Finset.mem_filter.mpr ⟨hw, fun i hiA => Nat.eq_zero_of_le_zero (hno i hiA)⟩
    have hw_ne0 : g.coeff w ≠ 0 := MvPolynomial.mem_support_iff.mp hw
    have hprod_coeff : (g_out * MvPolynomial.monomial v' (1 : K)).coeff (v' + w) = g.coeff w := by
      dsimp [g_out]
      rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single w]
      · rw [MvPolynomial.monomial_mul_monomial, mul_one, add_comm w v', MvPolynomial.coeff_monomial,
          if_pos rfl]
      · intro b _ hbw
        rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        rw [add_comm v' w] at hEq
        exact hbw (add_right_cancel hEq)
      · intro hnw; exact absurd hw_filt hnw
    have hsupp_prod : v' + w ∈ (g_out * MvPolynomial.monomial v' (1 : K)).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hprod_coeff]; exact hw_ne0)
    have hbad := hIk1_mon _ hg_out_mem _ hsupp_prod
    exact hv'_ext w (fun i hiA => Nat.eq_zero_of_le_zero (hno i hiA)) hbad


private lemma monomPrime_isPolymatroidal {n : ℕ} (K : Type) [Field K]
    (A : Finset (Fin n)) (hA : A.Nonempty) :
    Audit.A1673.isPolymatroidalOn (Audit.A1673.monomPrime K A) := by
  classical
  let B : Set (Fin n → ℕ) := { u | ∃ i ∈ A, u = fun k => if k = i then 1 else 0 }
  obtain ⟨a₀, ha₀⟩ := hA
  refine ⟨1, B, ⟨_, ⟨a₀, ha₀, rfl⟩⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    simp
  · rintro _ ⟨a, haA, rfl⟩ _ ⟨b, hbA, rfl⟩ i hlt
    have hia : i = a := by
      by_contra hne
      simp [hne] at hlt
    subst hia
    have hbi : b ≠ i := by
      intro h
      subst h
      simp at hlt
    refine ⟨b, by simp [hbi], ⟨b, hbA, ?_⟩⟩
    ext k
    by_cases hkb : k = b
    · subst hkb; simp [hbi]
    · by_cases hki : k = i
      · subst hki; simp [hbi.symm]
      · simp [hkb, hki]
  · have hX : ∀ i : Fin n, Audit.A1673.monomOf K (fun k => if k = i then 1 else 0) =
        MvPolynomial.X i := by
      intro i
      unfold Audit.A1673.monomOf
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    have hset : ((fun u => Audit.A1673.monomOf K u) '' B) =
        ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K)) '' (A : Set (Fin n))) := by
      ext p
      simp only [Set.mem_image, B, Set.mem_setOf_eq, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨i, hiA, rfl⟩, rfl⟩
        exact ⟨i, hiA, (hX i).symm⟩
      · rintro ⟨i, hiA, rfl⟩
        exact ⟨fun k => if k = i then 1 else 0, ⟨i, hiA, rfl⟩, hX i⟩
    unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    rw [hset]

private lemma isPolymatroidalOn_mul {n : ℕ} (K : Type) [Field K]
    (I₁ I₂ : Ideal (MvPolynomial (Fin n) K))
    (hI₁ : Audit.A1673.isPolymatroidalOn I₁)
    (hI₂ : Audit.A1673.isPolymatroidalOn I₂) :
    Audit.A1673.isPolymatroidalOn (I₁ * I₂) := by
  classical
  rcases hI₁ with ⟨d₁, B₁, ⟨a₀, ha₀⟩, hdeg₁, hex₁, rfl⟩
  rcases hI₂ with ⟨d₂, B₂, ⟨b₀, hb₀⟩, hdeg₂, hex₂, rfl⟩
  let B : Set (Fin n → ℕ) := { w | ∃ a₁ ∈ B₁, ∃ a₂ ∈ B₂, w = a₁ + a₂ }
  refine ⟨d₁ + d₂, B, ⟨a₀ + b₀, a₀, ha₀, b₀, hb₀, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hdeg₁ a₁ ha₁, hdeg₂ a₂ ha₂]
  · exact discrete_polymatroid_add B₁ B₂ hex₁ hex₂
  · rw [Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      dsimp only
      rw [← monomOf_add K u v]
      exact Ideal.subset_span ⟨u + v, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      dsimp only
      rw [show (u + v : Fin n → ℕ) = fun i => u i + v i from rfl, monomOf_add K u v]
      exact Ideal.subset_span ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩

private lemma transversal_isPolymatroidal {n r : ℕ} (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) (hr : 1 ≤ r) (hF : ∀ i : Fin r, (F i).Nonempty) :
    Audit.A1673.isPolymatroidalOn (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) := by
  classical
  have hgen : ∀ s : Finset (Fin r), s.Nonempty →
      Audit.A1673.isPolymatroidalOn (∏ i ∈ s, Audit.A1673.monomPrime K (F i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      rw [Finset.prod_insert ha]
      by_cases hs : s.Nonempty
      · exact isPolymatroidalOn_mul K _ _ (monomPrime_isPolymatroidal K (F a) (hF a)) (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, mul_one]
        exact monomPrime_isPolymatroidal K (F a) (hF a)
  exact hgen Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩

private lemma monomPrime_pow_mem_iff {n : ℕ} (K : Type) [Field K]
    (A : Finset (Fin n)) (m : ℕ) (f : MvPolynomial (Fin n) K) :
    f ∈ (Audit.A1673.monomPrime K A) ^ m ↔
      ∀ v ∈ f.support, m ≤ ∑ x ∈ A, v x := by
  classical
  let B_A : Set (Fin n → ℕ) := { u | ∃ i ∈ A, u = fun k => if k = i then 1 else 0 }
  have hP_span : Audit.A1673.monomPrime K A =
      Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B_A) := by
    have hX : ∀ i : Fin n, Audit.A1673.monomOf K (fun k => if k = i then 1 else 0) =
        MvPolynomial.X i := by
      intro i
      unfold Audit.A1673.monomOf
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    have hset : ((fun u => Audit.A1673.monomOf K u) '' B_A) =
        ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K)) '' (A : Set (Fin n))) := by
      ext p
      simp only [Set.mem_image, B_A, Set.mem_setOf_eq, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨i, hiA, rfl⟩, rfl⟩
        exact ⟨i, hiA, (hX i).symm⟩
      · rintro ⟨i, hiA, rfl⟩
        exact ⟨fun k => if k = i then 1 else 0, ⟨i, hiA, rfl⟩, hX i⟩
    unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    rw [hset]
  rw [ideal_pow_eq_span_powSet K B_A (Audit.A1673.monomPrime K A) hP_span m, mem_span_monomOf_iff]
  constructor
  · intro hf v hv
    obtain ⟨w, hw_pow, hle⟩ := hf v hv
    have hw_sum : ∑ x ∈ A, w x = m := by
      rcases hw_pow with ⟨g, hg, rfl⟩
      have hterm : ∀ r : Fin m, ∑ x ∈ A, g r x = 1 := by
        intro r
        obtain ⟨i, hiA, hri⟩ := hg r
        rw [hri]
        simp [hiA]
      calc ∑ x ∈ A, (∑ r : Fin m, g r) x
          = ∑ x ∈ A, ∑ r : Fin m, g r x := Finset.sum_congr rfl fun x _ => Finset.sum_apply x Finset.univ g
        _ = ∑ r : Fin m, ∑ x ∈ A, g r x := Finset.sum_comm
        _ = ∑ _r : Fin m, 1 := Finset.sum_congr rfl fun r _ => hterm r
        _ = m := by simp
    calc m = ∑ x ∈ A, w x := hw_sum.symm
      _ ≤ ∑ x ∈ A, v x := Finset.sum_le_sum fun x _ => hle x
  · intro hf v hv
    have hsum : m ≤ ∑ x ∈ A, v x := hf v hv
    have hex : ∀ (s : ℕ) (u : Fin n → ℕ), s ≤ ∑ x ∈ A, u x →
        ∃ w ∈ powSet s B_A, ∀ x : Fin n, w x ≤ u x := by
      intro s
      induction s with
      | zero =>
        intro u _
        refine ⟨0, ?_, fun _ => Nat.zero_le _⟩
        rw [powSet_zero]
        rfl
      | succ s ih =>
        intro u hu
        have hex_a : ∃ a ∈ A, 1 ≤ u a := by
          by_contra hno
          push Not at hno
          have h0 : ∑ x ∈ A, u x = 0 := Finset.sum_eq_zero fun x hx => Nat.lt_one_iff.mp (hno x hx)
          omega
        obtain ⟨a, haA, hua⟩ := hex_a
        let u' : Fin n → ℕ := fun x => if x = a then u a - 1 else u x
        have hu' : s ≤ ∑ x ∈ A, u' x := by
          have hsplit : ∑ x ∈ A, u x = u a + ∑ x ∈ A.erase a, u x :=
            (Finset.add_sum_erase A u haA).symm
          have hsplit' : ∑ x ∈ A, u' x = u' a + ∑ x ∈ A.erase a, u' x :=
            (Finset.add_sum_erase A u' haA).symm
          have hcongr : ∑ x ∈ A.erase a, u' x = ∑ x ∈ A.erase a, u x :=
            Finset.sum_congr rfl fun x hx => by
              simp [u', (Finset.mem_erase.mp hx).1]
          have hua' : u' a = u a - 1 := by simp [u']
          omega
        obtain ⟨w', hw'_pow, hw'_le⟩ := ih u' hu'
        let ea : Fin n → ℕ := fun k => if k = a then 1 else 0
        refine ⟨ea + w', ?_, fun x => ?_⟩
        · rw [powSet_succ]
          exact ⟨ea, ⟨a, haA, rfl⟩, w', hw'_pow, rfl⟩
        · by_cases hxa : x = a
          · subst hxa
            have h1 := hw'_le x
            simp only [Pi.add_apply, ea, ↓reduceIte, u'] at h1 ⊢
            omega
          · have h1 := hw'_le x
            simp only [Pi.add_apply, ea, hxa, ↓reduceIte, u'] at h1 ⊢
            omega
    exact hex m v hsum

private def lexLayer {n : ℕ} (S : Finset (Fin n →₀ ℕ)) : ℕ → Finset (Fin n →₀ ℕ)
  | 0 => S
  | k + 1 =>
    let T := lexLayer S k
    if hk : k < n then
      if hT : T.Nonempty then
        T.filter (fun v => v ⟨k, hk⟩ = (T.image fun u => u ⟨k, hk⟩).min' (hT.image _))
      else T
    else T

private lemma lexLayer_sub_prev {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (k : ℕ) :
    lexLayer S (k + 1) ⊆ lexLayer S k := by
  dsimp [lexLayer]
  by_cases hk : k < n
  · rw [dif_pos hk]
    by_cases hT : (lexLayer S k).Nonempty
    · rw [dif_pos hT]; exact Finset.filter_subset _ _
    · rw [dif_neg hT]
  · rw [dif_neg hk]

private lemma lexLayer_sub {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (k : ℕ) :
    lexLayer S k ⊆ S := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact Finset.Subset.trans (lexLayer_sub_prev S k) ih

private lemma lexLayer_nonempty {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) (k : ℕ) :
    (lexLayer S k).Nonempty := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    dsimp [lexLayer]
    by_cases hk : k < n
    · rw [dif_pos hk]
      by_cases hT : (lexLayer S k).Nonempty
      · rw [dif_pos hT]
        obtain ⟨u, huT, hu_eq⟩ := Finset.mem_image.mp
          (Finset.min'_mem _ (hT.image (fun u : Fin n →₀ ℕ => u ⟨k, hk⟩)))
        exact ⟨u, Finset.mem_filter.mpr ⟨huT, hu_eq⟩⟩
      · exact absurd ih hT
    · rw [dif_neg hk]
      exact ih

private lemma lexLayer_antitone {n : ℕ} (S : Finset (Fin n →₀ ℕ)) {a b : ℕ} (hab : a ≤ b) :
    lexLayer S b ⊆ lexLayer S a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact Finset.Subset.trans (lexLayer_sub_prev S _) (ih (Nat.le_add_right a d))

private lemma exists_lex_min {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ u₀ ∈ S, ∀ v ∈ S, ∀ k : Fin n, (∀ j : Fin n, j < k → u₀ j = v j) → u₀ k ≤ v k := by
  obtain ⟨u₀, hu₀_n⟩ := lexLayer_nonempty S hS n
  refine ⟨u₀, lexLayer_sub S n hu₀_n, fun v hvS k hagree => ?_⟩
  have hv_layer : ∀ m : ℕ, m ≤ k.1 → v ∈ lexLayer S m := by
    intro m hm
    induction m with
    | zero => exact hvS
    | succ m ih =>
      have hm_lt : m < k.1 := hm
      have hm_n : m < n := lt_trans hm_lt k.2
      have hvm := ih (Nat.le_of_lt hm_lt)
      have hne : (lexLayer S m).Nonempty := ⟨v, hvm⟩
      have hu_m1 : u₀ ∈ lexLayer S (m + 1) := lexLayer_antitone S hm_n hu₀_n
      dsimp [lexLayer] at hu_m1 ⊢
      rw [dif_pos hm_n, dif_pos hne] at hu_m1 ⊢
      have hu_eq := (Finset.mem_filter.mp hu_m1).2
      have hag := hagree ⟨m, hm_n⟩ hm_lt
      exact Finset.mem_filter.mpr ⟨hvm, hag.symm.trans hu_eq⟩
  have hvk := hv_layer k.1 le_rfl
  have hne : (lexLayer S k.1).Nonempty := ⟨v, hvk⟩
  have hu_k1 : u₀ ∈ lexLayer S (k.1 + 1) := lexLayer_antitone S k.2 hu₀_n
  dsimp [lexLayer] at hu_k1
  rw [dif_pos k.2, dif_pos hne] at hu_k1
  have hu_eq := (Finset.mem_filter.mp hu_k1).2
  rw [hu_eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvk)

private lemma monomPrime_pow_isPrimary {n : ℕ} (K : Type) [Field K]
    (A : Finset (Fin n)) (m : ℕ) (hm : 1 ≤ m) :
    ((Audit.A1673.monomPrime K A) ^ m).IsPrimary ∧
      ((Audit.A1673.monomPrime K A) ^ m).radical = Audit.A1673.monomPrime K A := by
  classical
  let P := Audit.A1673.monomPrime K A
  have hP_prime : P.IsPrime := monomPrime_isPrime K A
  have hrad : (P ^ m).radical = P := by
    rw [Ideal.radical_pow P (Nat.ne_zero_of_lt hm), hP_prime.radical]
  refine ⟨?_, hrad⟩
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ P ^ m := by rw [htop]; exact Submodule.mem_top
    rw [monomPrime_pow_mem_iff] at h1
    have h0_supp : (0 : Fin n →₀ ℕ) ∈ (1 : MvPolynomial (Fin n) K).support := by simp
    have hle := h1 0 h0_supp
    simp at hle
    omega
  · intro a b hab
    rw [hrad]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha, hb⟩
    let wt : (Fin n →₀ ℕ) → ℕ := fun v => ∑ x ∈ A, v x
    have ha_out : (a.support.filter (fun v => wt v < m)).Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      apply ha
      rw [monomPrime_pow_mem_iff]
      intro v hv
      by_contra hlt
      have : v ∈ a.support.filter (fun v => wt v < m) := Finset.mem_filter.mpr ⟨hv, by dsimp [wt]; omega⟩
      rw [hno] at this
      exact Finset.notMem_empty v this
    have hb_out : (b.support.filter (fun u => wt u = 0)).Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      apply hb
      rw [mem_monomPrime_iff]
      intro u hu
      have hpos : 0 < wt u := by
        by_contra hz
        have h0 : wt u = 0 := by omega
        have : u ∈ b.support.filter (fun u => wt u = 0) := Finset.mem_filter.mpr ⟨hu, h0⟩
        rw [hno] at this
        exact Finset.notMem_empty u this
      by_contra hno_ex
      push Not at hno_ex
      have h0 : wt u = 0 := Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hno_ex x hx)
      omega
    let S_a0 := a.support.filter (fun v => wt v < m)
    let wmin := (S_a0.image wt).min' (ha_out.image wt)
    let S_a := S_a0.filter (fun v => wt v = wmin)
    have hSa_ne : S_a.Nonempty := by
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (S_a0.image wt) (ha_out.image wt))
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv_eq⟩⟩
    obtain ⟨v₀, hv₀_Sa, hv₀_lex⟩ := exists_lex_min S_a hSa_ne
    obtain ⟨u₀, hu₀_Sb, hu₀_lex⟩ := exists_lex_min (b.support.filter (fun u => wt u = 0)) hb_out
    have hv₀_S0 := (Finset.mem_filter.mp hv₀_Sa).1
    have hv₀_wt : wt v₀ = wmin := (Finset.mem_filter.mp hv₀_Sa).2
    have hv₀_supp : v₀ ∈ a.support := (Finset.mem_filter.mp hv₀_S0).1
    have hv₀_lt : wt v₀ < m := (Finset.mem_filter.mp hv₀_S0).2
    have hu₀_supp : u₀ ∈ b.support := (Finset.mem_filter.mp hu₀_Sb).1
    have hu₀_wt : wt u₀ = 0 := (Finset.mem_filter.mp hu₀_Sb).2
    have hcoeff : (a * b).coeff (v₀ + u₀) = a.coeff v₀ * b.coeff u₀ := by
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (v₀, u₀)]
      · intro p hp_anti hp_ne
        have hp_eq : p.1 + p.2 = v₀ + u₀ := by simpa using hp_anti
        by_cases hmem : p.1 ∈ a.support ∧ p.2 ∈ b.support
        · have hp1_wt : wt v₀ ≤ wt p.1 := by
            by_cases hp1_lt : wt p.1 < m
            · have hp1_S0 : p.1 ∈ S_a0 := Finset.mem_filter.mpr ⟨hmem.1, hp1_lt⟩
              rw [hv₀_wt]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp1_S0)
            · omega
          have hwt_add : wt p.1 + wt p.2 = wt v₀ + wt u₀ := by
            dsimp [wt]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hpx := congrArg (fun f : Fin n →₀ ℕ => f x) hp_eq
            simpa using hpx
          have hp1_eq_wt : wt p.1 = wt v₀ := by omega
          have hp2_eq_wt : wt p.2 = 0 := by omega
          have hp1_Sa : p.1 ∈ S_a :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1, by rw [hp1_eq_wt]; exact hv₀_lt⟩,
              by rw [hp1_eq_wt, hv₀_wt]⟩
          have hp2_Sb : p.2 ∈ b.support.filter (fun u => wt u = 0) := Finset.mem_filter.mpr ⟨hmem.2, hp2_eq_wt⟩
          have hdiff : ∃ k : ℕ, ∃ hk : k < n, p.1 ⟨k, hk⟩ ≠ v₀ ⟨k, hk⟩ ∨ p.2 ⟨k, hk⟩ ≠ u₀ ⟨k, hk⟩ := by
            by_contra hno
            push Not at hno
            apply hp_ne
            ext k
            · exact (hno k.1 k.2).1
            · exact (hno k.1 k.2).2
          let k₀ := Nat.find hdiff
          have hk₀ := Nat.find_spec hdiff
          obtain ⟨hk₀_n, hk₀_ne⟩ := hk₀
          have hagree1 : ∀ j : Fin n, j < ⟨k₀, hk₀_n⟩ → v₀ j = p.1 j := by
            intro j hj
            have hnot_find := Nat.find_min hdiff hj
            push Not at hnot_find
            exact (hnot_find j.2).1.symm
          have hagree2 : ∀ j : Fin n, j < ⟨k₀, hk₀_n⟩ → u₀ j = p.2 j := by
            intro j hj
            have hnot_find := Nat.find_min hdiff hj
            push Not at hnot_find
            exact (hnot_find j.2).2.symm
          have hle1 := hv₀_lex p.1 hp1_Sa ⟨k₀, hk₀_n⟩ hagree1
          have hle2 := hu₀_lex p.2 hp2_Sb ⟨k₀, hk₀_n⟩ hagree2
          have hsum_k := congrArg (fun f : Fin n →₀ ℕ => f ⟨k₀, hk₀_n⟩) hp_eq
          simp only [Finsupp.add_apply] at hsum_k
          rcases hk₀_ne with hne | hne
          · exact absurd (le_antisymm hle1 (by omega)) hne.symm
          · exact absurd (le_antisymm hle2 (by omega)) hne.symm
        · rw [not_and_or] at hmem
          rcases hmem with ha0 | hb0
          · rw [MvPolynomial.notMem_support_iff.mp ha0, zero_mul]
          · rw [MvPolynomial.notMem_support_iff.mp hb0, mul_zero]
      · intro hno
        exfalso
        apply hno
        simpa using (rfl : v₀ + u₀ = v₀ + u₀)
    have hnz : (a * b).coeff (v₀ + u₀) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hv₀_supp) (MvPolynomial.mem_support_iff.mp hu₀_supp)
    have hsupp_ab : v₀ + u₀ ∈ (a * b).support := MvPolynomial.mem_support_iff.mpr hnz
    rw [monomPrime_pow_mem_iff] at hab
    have hle := hab _ hsupp_ab
    have hwt_sum : ∑ x ∈ A, (v₀ + u₀) x = wt v₀ := by
      calc ∑ x ∈ A, (v₀ + u₀) x = ∑ x ∈ A, (v₀ x + u₀ x) := rfl
        _ = wt v₀ + wt u₀ := Finset.sum_add_distrib
        _ = wt v₀ := by rw [hu₀_wt, add_zero]
    omega

private lemma ideal_prod_le_pow {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ι → Ideal R) (B : Ideal R) (h : ∀ i ∈ s, A i ≤ B) :
    (∏ i ∈ s, A i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    refine Ideal.mul_mono (h a (Finset.mem_insert_self a s)) ?_
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma maximal_tree_eq_filter {n r : ℕ} (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) (hF : ∀ i : Fin r, (F i).Nonempty)
    (P : Ideal (MvPolynomial (Fin n) K)) (V : Finset (Fin r)) (T : SimpleGraph V)
    (hT : Audit.A1673.isTreeIn F V T)
    (hP : Audit.A1673.treePrime K F V = P)
    (hmax : ∀ (V' : Finset (Fin r)) (T' : SimpleGraph V'),
      Audit.A1673.isTreeIn F V' T' → Audit.A1673.treePrime K F V' = P → V ⊆ V' → V' = V) :
    V = Finset.univ.filter (fun i : Fin r => F i ⊆ V.biUnion F) := by
  classical
  apply le_antisymm
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.subset_biUnion_of_mem F hi⟩
  · intro i₀ hi₀
    by_contra hi₀_not
    have hsub : F i₀ ⊆ V.biUnion F := (Finset.mem_filter.mp hi₀).2
    obtain ⟨x, hx⟩ := hF i₀
    obtain ⟨i₁, hi₁, hxi₁⟩ := Finset.mem_biUnion.mp (hsub hx)
    have hne : i₀ ≠ i₁ := fun h => hi₀_not (h ▸ hi₁)
    let V' := insert i₀ V
    have hconn : ((Audit.A1673.interGraph F).induce V').Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨i₁, Finset.mem_insert_of_mem hi₁⟩, fun v => ?_⟩
      by_cases hv : v.1 = i₀
      · have hadj : ((Audit.A1673.interGraph F).induce V').Adj ⟨i₁, Finset.mem_insert_of_mem hi₁⟩ v := by
          change (Audit.A1673.interGraph F).Adj i₁ v.1
          rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj]
          refine ⟨fun h => hne (hv ▸ h).symm, Or.inl ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨x, hxi₁, hv ▸ hx⟩
        exact hadj.reachable
      · have hvV : v.1 ∈ V := (Finset.mem_insert.mp v.2).resolve_left hv
        obtain ⟨q⟩ := hT.2.2.connected ⟨i₁, hi₁⟩ ⟨v.1, hvV⟩
        obtain ⟨q⟩ := hT.2.2.connected ⟨i₁, hi₁⟩ ⟨v.1, hvV⟩
        let f : V → V' := fun u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
        have hf : ∀ {a b : V}, T.Adj a b → ((Audit.A1673.interGraph F).induce V').Adj (f a) (f b) :=
          fun {a b} hadj => hT.2.1 a b hadj
        exact ⟨(q.map ⟨f, hf⟩).copy rfl (Subtype.ext rfl)⟩
    obtain ⟨T', hT'_le, hT'_tree⟩ := hconn.exists_isTree_le
    have hT'_in : Audit.A1673.isTreeIn F V' T' :=
      ⟨⟨i₀, Finset.mem_insert_self i₀ V⟩, fun u v huv => hT'_le huv, hT'_tree⟩
    have hU_eq : V'.biUnion F = V.biUnion F := by
      ext z
      simp only [V', Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl | hj, hz⟩
        · exact Finset.mem_biUnion.mp (hsub hz)
        · exact ⟨j, hj, hz⟩
      · rintro ⟨j, hj, hz⟩
        exact ⟨j, Or.inr hj, hz⟩
    have hP' : Audit.A1673.treePrime K F V' = P := by
      rw [Audit.A1673.treePrime, hU_eq, ← Audit.A1673.treePrime, hP]
    have hV'_eq := hmax V' T' hT'_in hP' (Finset.subset_insert i₀ V)
    exact hi₀_not (hV'_eq ▸ Finset.mem_insert_self i₀ V)

private lemma walk_support_reachable {V : Type*} {H : SimpleGraph V} :
    ∀ {a b : V} (q : H.Walk a b) {u : V}, u ∈ q.support → H.Reachable a u
  | _, _, .nil, _, hu => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact SimpleGraph.Reachable.refl _
  | _, _, .cons h rest, _, hu => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable.trans (walk_support_reachable rest hu')

private def walkLiftInduce {V : Type*} {G : SimpleGraph V} {W C : Set V} :
    ∀ {a b : W} (q : (G.induce W).Walk a b) (ha : a.1 ∈ C) (hb : b.1 ∈ C)
      (_ : ∀ u ∈ q.support, u.1 ∈ C),
      (G.induce C).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := v) h rest, ha, hb, hq =>
    have hvC : v.1 ∈ C := hq v (by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr (SimpleGraph.Walk.start_mem_support rest))
    have hadj : (G.induce C).Adj ⟨_, ha⟩ ⟨v.1, hvC⟩ := h
    .cons hadj (walkLiftInduce rest hvC hb fun u hu =>
      hq u (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hu))

private lemma hall_bound_of_trees {n r l : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) (hF : ∀ i : Fin r, (F i).Nonempty)
    (P : Fin l → Ideal (MvPolynomial (Fin n) K))
    (V : Fin l → Finset (Fin r))
    (hPrange : Set.range P = Audit.A1673.assSet (∏ i : Fin r, Audit.A1673.monomPrime K (F i)))
    (hP_eq_tree : ∀ j : Fin l, Audit.A1673.monomPrime K ((V j).biUnion F) = P j)
    (hV_filt : ∀ j : Fin l, V j = Finset.univ.filter (fun i : Fin r => F i ⊆ (V j).biUnion F))
    (k : ℕ) (w : Fin n → ℕ)
    (hw : ∀ j : Fin l, k * (V j).card ≤ ∑ x ∈ (V j).biUnion F, w x) :
    ∀ W : Finset (Fin r), k * W.card ≤ ∑ x ∈ W.biUnion F, w x := by
  classical
  intro W
  induction hW_card : W.card using Nat.strong_induction_on generalizing W with
  | ind m ih =>
    by_cases hW_ne : W.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hW_ne
      let G := (Audit.A1673.interGraph F).induce (W : Set (Fin r))
      let C : Finset (Fin r) :=
        W.filter (fun i => ∃ h : i ∈ W, G.Reachable ⟨i₀, hi₀⟩ ⟨i, h⟩)
      have hi₀_C : i₀ ∈ C := Finset.mem_filter.mpr ⟨hi₀, hi₀, SimpleGraph.Reachable.refl _⟩
      have hCW : C ⊆ W := Finset.filter_subset _ _
      have hC_conn : ((Audit.A1673.interGraph F).induce (C : Set (Fin r))).Connected := by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨i₀, hi₀_C⟩, fun v => ?_⟩
        have hvC := Finset.mem_filter.mp v.2
        obtain ⟨_, hreach⟩ := hvC.2
        obtain ⟨q⟩ := hreach
        have hq_C : ∀ u ∈ q.support, u.1 ∈ C := fun u hu =>
          Finset.mem_filter.mpr ⟨u.2, u.2, walk_support_reachable q hu⟩
        exact ⟨walkLiftInduce q hi₀_C v.2 hq_C⟩
      obtain ⟨T_C, hTC_le, hTC_tree⟩ := hC_conn.exists_isTree_le
      have hTC_in : Audit.A1673.isTreeIn F C T_C :=
        ⟨⟨i₀, hi₀_C⟩, fun u v huv => hTC_le huv, hTC_tree⟩
      have htree_ass : Audit.A1673.treePrime K F C ∈
          Audit.A1673.assSet (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) := by
        rw [prove_claim_8 n r hn hr K F hF]
        exact ⟨C, T_C, hTC_in, rfl⟩
      rw [← hPrange, Set.mem_range] at htree_ass
      obtain ⟨j, hj_eq⟩ := htree_ass
      have hU_eq : C.biUnion F = (V j).biUnion F := by
        have hm1 : Audit.A1673.monomPrime K (C.biUnion F) =
            Audit.A1673.monomPrime K ((V j).biUnion F) := by
          dsimp only [Audit.A1673.treePrime] at hj_eq
          rw [← hj_eq, ← hP_eq_tree j]
        exact (monomPrime_eq_iff K).mp hm1
      have hCVj : C ⊆ V j := by
        intro i hiC
        rw [hV_filt j]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        rw [← hU_eq]
        exact Finset.subset_biUnion_of_mem F hiC
      have hC_le : k * C.card ≤ ∑ x ∈ C.biUnion F, w x := by
        calc k * C.card ≤ k * (V j).card := Nat.mul_le_mul_left k (Finset.card_le_card hCVj)
          _ ≤ ∑ x ∈ (V j).biUnion F, w x := hw j
          _ = ∑ x ∈ C.biUnion F, w x := by rw [hU_eq]
      have hW_split : (W \ C).card + C.card = W.card := Finset.card_sdiff_add_card_eq_card hCW
      have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨i₀, hi₀_C⟩
      have hsdiff_lt : (W \ C).card < m := by omega
      have hsdiff_le := ih (W \ C).card hsdiff_lt (W \ C) rfl
      have hdisj : Disjoint (C.biUnion F) ((W \ C).biUnion F) := by
        rw [Finset.disjoint_left]
        intro x hxC hxWC
        obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxC
        obtain ⟨b, hbWC, hxb⟩ := Finset.mem_biUnion.mp hxWC
        have hbW : b ∈ W := (Finset.mem_sdiff.mp hbWC).1
        have hb_not_C : b ∉ C := (Finset.mem_sdiff.mp hbWC).2
        have hab : a ≠ b := fun h => hb_not_C (h ▸ haC)
        have hadj : (Audit.A1673.interGraph F).Adj a b := by
          rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj]
          refine ⟨hab, Or.inl ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨x, hxa, hxb⟩
        obtain ⟨_, hreach_a⟩ := (Finset.mem_filter.mp haC).2
        have hreach_b : G.Reachable ⟨i₀, hi₀⟩ ⟨b, hbW⟩ :=
          hreach_a.trans (SimpleGraph.Adj.reachable hadj)
        exact hb_not_C (Finset.mem_filter.mpr ⟨hbW, hbW, hreach_b⟩)
      have hU_union : W.biUnion F = C.biUnion F ∪ (W \ C).biUnion F := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, haW, hza⟩
          by_cases haC : a ∈ C
          · exact Or.inl ⟨a, haC, hza⟩
          · exact Or.inr ⟨a, ⟨haW, haC⟩, hza⟩
        · rintro (⟨a, haC, hza⟩ | ⟨a, ⟨haW, _⟩, hza⟩)
          · exact ⟨a, hCW haC, hza⟩
          · exact ⟨a, haW, hza⟩
      rw [hU_union, Finset.sum_union hdisj, ← hW_card]
      calc k * W.card = k * C.card + k * (W \ C).card := by rw [← hW_split, add_comm, mul_add]
        _ ≤ ∑ x ∈ C.biUnion F, w x + ∑ x ∈ (W \ C).biUnion F, w x := add_le_add hC_le hsdiff_le
    · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW_ne
      subst hWe
      rw [← hW_card]
      simp

private lemma finset_prod_mem_ideal_pow {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) (J : Ideal R) (h : ∀ a ∈ s, f a ∈ J) :
    (∏ a ∈ s, f a) ∈ J ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Ideal.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma finset_prod_mem_ideal_prod {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) (J : ι → Ideal R) (h : ∀ a ∈ s, f a ∈ J a) :
    (∏ a ∈ s, f a) ∈ ∏ a ∈ s, J a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma monomOf_mem_transversal_pow {n r : ℕ} (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) (k : ℕ) (w : Fin n → ℕ)
    (hhall : ∀ W : Finset (Fin r), k * W.card ≤ ∑ x ∈ W.biUnion F, w x) :
    Audit.A1673.monomOf K w ∈ (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) ^ k := by
  classical
  let t : Fin r × Fin k → Finset (Fin n × ℕ) := fun p =>
    (F p.1).biUnion (fun x => (Finset.range (w x)).image (fun c => (x, c)))
  have hhall_t : ∀ s : Finset (Fin r × Fin k), s.card ≤ (s.biUnion t).card := by
    intro s
    let s₀ : Finset (Fin r) := s.image Prod.fst
    have hs_sub : s ⊆ s₀ ×ˢ (Finset.univ : Finset (Fin k)) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    have hs_card : s.card ≤ k * s₀.card := by
      calc s.card ≤ (s₀ ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hs_sub
        _ = s₀.card * k := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = k * s₀.card := mul_comm _ _
    let U_s : Finset (Fin n) := s₀.biUnion F
    let target : Finset (Fin n × ℕ) :=
      U_s.biUnion (fun x => (Finset.range (w x)).image (fun c => (x, c)))
    have htarget_sub : target ⊆ s.biUnion t := by
      intro y hy
      obtain ⟨x, hxU, hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨i, hi_s₀, hxi⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨p, hp_s, hpi⟩ := Finset.mem_image.mp hi_s₀
      refine Finset.mem_biUnion.mpr ⟨p, hp_s, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨x, hpi ▸ hxi, hyx⟩
    have htarget_card : target.card = ∑ x ∈ U_s, w x := by
      dsimp [target]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).2),
          Finset.card_range]
      · intro x _ y _ hxy
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hzx hzy
        obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp hzx
        obtain ⟨c2, _, heq⟩ := Finset.mem_image.mp hzy
        exact hxy (Prod.ext_iff.mp heq).1.symm
    calc s.card ≤ k * s₀.card := hs_card
      _ ≤ ∑ x ∈ U_s, w x := hhall s₀
      _ = target.card := htarget_card.symm
      _ ≤ (s.biUnion t).card := Finset.card_le_card htarget_sub
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall_t
  let u : Fin n → ℕ := fun x =>
    (Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x)).card
  have hu_le : ∀ x : Fin n, u x ≤ w x := by
    intro x
    dsimp [u]
    have hinj : Set.InjOn (fun p : Fin r × Fin k => (φ p).2)
        ((Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x)) : Set (Fin r × Fin k)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 : (φ p1).1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have h2 : (φ p2).1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      exact hφ_inj (Prod.ext (h1.trans h2.symm) heq)
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x),
        (φ p).2 ∈ Finset.range (w x) := by
      intro p hp
      have hx1 : (φ p).1 = x := (Finset.mem_filter.mp hp).2
      have hmp := Finset.mem_biUnion.mp (hφ_mem p)
      obtain ⟨y, _, hy⟩ := hmp
      obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hy
      have hyx : y = x := by rw [← hx1, ← hcy]
      have hc_eq : c = (φ p).2 := by rw [← hcy]
      rw [← hc_eq, Finset.mem_range]
      rw [← Finset.mem_range, ← hyx]
      exact hc
    calc (Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x)).card
        ≤ (Finset.range (w x)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = w x := Finset.card_range (w x)
  have hu_mem : Audit.A1673.monomOf K u ∈ (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) ^ k := by
    have hu_prod : Audit.A1673.monomOf K u =
        ∏ i : Fin r, ∏ s : Fin k, (MvPolynomial.X (φ (i, s)).1 : MvPolynomial (Fin n) K) := by
      unfold Audit.A1673.monomOf
      have hfib : (∏ p : Fin r × Fin k, (MvPolynomial.X (φ p).1 : MvPolynomial (Fin n) K)) =
          ∏ x : Fin n, (MvPolynomial.X x : MvPolynomial (Fin n) K) ^ u x := by
        rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
          (fun p _ => Finset.mem_univ (φ p).1)]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hconst : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x),
            (MvPolynomial.X (φ p).1 : MvPolynomial (Fin n) K)) =
            ∏ _p ∈ Finset.univ.filter (fun p : Fin r × Fin k => (φ p).1 = x),
              (MvPolynomial.X x : MvPolynomial (Fin n) K) :=
          Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [hconst, Finset.prod_const]
      rw [← hfib]
      exact Fintype.prod_prod_type (fun p : Fin r × Fin k => (MvPolynomial.X (φ p).1 : MvPolynomial (Fin n) K))
    rw [hu_prod]
    rw [← Finset.prod_pow]
    refine finset_prod_mem_ideal_prod Finset.univ _ _ fun i _ => ?_
    have hpow_k : (Audit.A1673.monomPrime K (F i)) ^ k =
        (Audit.A1673.monomPrime K (F i)) ^ (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hpow_k]
    refine finset_prod_mem_ideal_pow Finset.univ _ _ fun s _ => ?_
    obtain ⟨x, hxF, hxy⟩ := Finset.mem_biUnion.mp (hφ_mem (i, s))
    obtain ⟨c, _, hcy⟩ := Finset.mem_image.mp hxy
    have hx1 : (φ (i, s)).1 = x := by rw [← hcy]
    rw [hx1]
    exact Ideal.subset_span ⟨x, hxF, rfl⟩
  have hw_split : w = fun x => u x + (w x - u x) := by
    ext x
    have := hu_le x
    omega
  have hmul_mon : Audit.A1673.monomOf K w =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K (fun x => w x - u x) := by
    conv_lhs => rw [hw_split]
    exact monomOf_add K u (fun x => w x - u x)
  rw [hmul_mon]
  exact Ideal.mul_mem_right _ _ hu_mem

-- moved ideal_prod helpers above

theorem solution : Audit.A1673.claim_10 := by
  classical
  intro n r l hn hr K _ F P V T hF hPinj hPrange hmax k hk
  let I : Ideal (MvPolynomial (Fin n) K) := ∏ i : Fin r, Audit.A1673.monomPrime K (F i)
  have hP_eq_tree : ∀ j : Fin l, Audit.A1673.monomPrime K ((V j).biUnion F) = P j :=
    fun j => (hmax j).2.1
  have hP_prime : ∀ j : Fin l, (P j).IsPrime := by
    intro j
    rw [← hP_eq_tree j]
    exact monomPrime_isPrime K ((V j).biUnion F)
  have hV_filt : ∀ j : Fin l, V j = Finset.univ.filter (fun i : Fin r => F i ⊆ (V j).biUnion F) :=
    fun j => maximal_tree_eq_filter K F hF (P j) (V j) (T j) (hmax j).1 (hmax j).2.1 (hmax j).2.2
  have hle : I ^ k ≤ ⨅ j : Fin l, (P j) ^ (k * (V j).card) := by
    rw [le_iInf_iff]
    intro j
    have hI_le_Vj : I ≤ (P j) ^ (V j).card := by
      dsimp [I]
      rw [← Finset.prod_sdiff (Finset.subset_univ (V j))]
      calc (∏ i ∈ Finset.univ \ V j, Audit.A1673.monomPrime K (F i)) *
            (∏ i ∈ V j, Audit.A1673.monomPrime K (F i))
          ≤ ⊤ * (P j) ^ (V j).card := Ideal.mul_mono le_top (ideal_prod_le_pow (V j)
            (fun i => Audit.A1673.monomPrime K (F i)) (P j) fun i hi => by
              rw [← hP_eq_tree j]
              unfold Audit.A1673.monomPrime
              refine Ideal.span_mono ?_
              rintro _ ⟨x, hx, rfl⟩
              exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_coe.mp hx⟩, rfl⟩)
        _ ≤ (P j) ^ (V j).card := Ideal.mul_le_right
    have hpow : I ^ k ≤ ((P j) ^ (V j).card) ^ k := Ideal.pow_right_mono hI_le_Vj k
    simpa [pow_mul, mul_comm k (V j).card] using hpow
  have hge : (⨅ j : Fin l, (P j) ^ (k * (V j).card)) ≤ I ^ k := by
    intro f hf
    rw [Ideal.mem_iInf] at hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun w hw => ?_
    have hmon_w : Audit.A1673.monomOf K w ∈ I ^ k := by
      refine monomOf_mem_transversal_pow K F k w ?_
      refine hall_bound_of_trees hn hr K F hF P V hPrange hP_eq_tree hV_filt k w fun j => ?_
      have hfj := hf j
      rw [← hP_eq_tree j, monomPrime_pow_mem_iff] at hfj
      exact hfj w hw
    have hw_eq : w = Finsupp.equivFunOnFinite.symm w := Finsupp.ext fun _ => rfl
    have hterm : MvPolynomial.monomial w (f.coeff w) =
        MvPolynomial.C (f.coeff w) * Audit.A1673.monomOf K w := by
      rw [monomOf_eq_monomial, ← hw_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [hterm]
    exact Ideal.mul_mem_left _ _ hmon_w
  refine ⟨le_antisymm hle hge, ?_, ?_⟩
  · intro j
    have hVj_pos : 1 ≤ (V j).card := Finset.card_pos.mpr (hmax j).1.1
    have hkm : 1 ≤ k * (V j).card := Nat.mul_pos hk hVj_pos
    rw [← hP_eq_tree j]
    exact monomPrime_pow_isPrimary K ((V j).biUnion F) (k * (V j).card) hkm
  · intro j
    have hsub : I ^ k ≤ ⨅ (i : Fin l) (_ : i ≠ j), (P i) ^ (k * (V i).card) := by
      rw [le_iInf_iff]
      intro i
      rw [le_iInf_iff]
      intro _
      exact hle.trans (iInf_le (fun t => (P t) ^ (k * (V t).card)) i)
    refine lt_of_le_of_ne hsub ?_
    intro heq
    have hI_poly : Audit.A1673.isPolymatroidalOn I := transversal_isPolymatroidal K F hr hF
    have hPj_ass_I : P j ∈ Audit.A1673.assSet I := by
      rw [← hPrange]
      exact Set.mem_range_self j
    have hass_pow : ∀ m : ℕ, 1 ≤ m → P j ∈ Audit.A1673.assSet (I ^ m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simpa using hPj_ass_I
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          exact prove_claim_3 n K I hI_poly (P j) m hm1 (ih hm1)
    have hPj_ass_Ik : P j ∈ Audit.A1673.assSet (I ^ k) := hass_pow k hk
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff] at hPj_ass_Ik
    obtain ⟨_, x_q, hcol⟩ := hPj_ass_Ik
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x_q
    have hx_out : x ∉ I ^ k := by
      intro hx_in
      have h0 : Ideal.Quotient.mk (I ^ k) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx_in
      have htop : P j = ⊤ := by rw [hcol, h0]; exact Submodule.colon_singleton_zero
      exact (hP_prime j).ne_top htop
    have hcol_iff : ∀ g : MvPolynomial (Fin n) K, g ∈ P j ↔ g * x ∈ I ^ k := by
      intro g
      rw [hcol, Submodule.mem_colon_singleton, Submodule.mem_bot]
      have hsmul : g • Ideal.Quotient.mk (I ^ k) x = Ideal.Quotient.mk (I ^ k) (g * x) := rfl
      rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
    let S : Finset (Fin l) :=
      Finset.univ.filter (fun i : Fin l => i ≠ j ∧ x ∉ (P i) ^ (k * (V i).card))
    have hS_ne : S.Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      apply hx_out
      rw [heq, Ideal.mem_iInf]
      intro i
      rw [Ideal.mem_iInf]
      intro hij
      by_contra hxi
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hxi⟩
      rw [hno] at this
      exact Finset.notMem_empty i this
    have hex_le : ∃ i ∈ S, (P i) ^ (k * (V i).card) ≤ P j := by
      by_contra hno
      push Not at hno
      choose g hg_mem hg_not using fun i (hi : i ∈ S) => SetLike.not_le_iff_exists.mp (hno i hi)
      let prod_g : MvPolynomial (Fin n) K := ∏ i ∈ S.attach, g i.1 i.2
      have hprod_in : prod_g * x ∈ I ^ k := by
        rw [heq, Ideal.mem_iInf]
        intro i
        rw [Ideal.mem_iInf]
        intro hij
        by_cases hiS : i ∈ S
        · have hdvd : g i hiS ∣ prod_g := by
            refine Finset.dvd_prod_of_mem _ (Finset.mem_attach S ⟨i, hiS⟩)
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, mul_assoc]
          exact Ideal.mul_mem_right _ _ (hg_mem i hiS)
        · have hx_mem : x ∈ (P i) ^ (k * (V i).card) := by
            by_contra hxi
            exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hxi⟩)
          exact Ideal.mul_mem_left _ _ hx_mem
      have hprod_P : prod_g ∈ P j := (hcol_iff prod_g).mpr hprod_in
      obtain ⟨i, hiS, hgi_P⟩ := (hP_prime j).prod_mem_iff.mp hprod_P
      exact hg_not i.1 i.2 hgi_P
    obtain ⟨i, hiS, hi_le⟩ := hex_le
    have hij : i ≠ j := (Finset.mem_filter.mp hiS).2.1
    have hxi_out : x ∉ (P i) ^ (k * (V i).card) := (Finset.mem_filter.mp hiS).2.2
    have hPi_le_Pj : P i ≤ P j := by
      intro a ha
      exact (hP_prime j).mem_of_pow_mem (k * (V i).card) (hi_le (Ideal.pow_mem_pow ha _))
    have hPj_le_Pi : P j ≤ P i := by
      intro h hhP
      have hhx : h * x ∈ (P i) ^ (k * (V i).card) := by
        have hmem := (hcol_iff h).mp hhP
        rw [heq, Ideal.mem_iInf] at hmem
        exact Ideal.mem_iInf.mp (hmem i) hij
      have hVi_pos : 1 ≤ (V i).card := Finset.card_pos.mpr (hmax i).1.1
      have hkm : 1 ≤ k * (V i).card := Nat.mul_pos hk hVi_pos
      have hprim := monomPrime_pow_isPrimary K ((V i).biUnion F) (k * (V i).card) hkm
      rw [hP_eq_tree i] at hprim
      rcases (Ideal.isPrimary_iff.mp hprim.1).2 (mul_comm x h ▸ hhx) with hx_in | hh_rad
      · exact absurd hx_in hxi_out
      · rwa [hprim.2] at hh_rad
    exact hij (hPinj (le_antisymm hPi_le_Pj hPj_le_Pi))

end Sub.S2454
