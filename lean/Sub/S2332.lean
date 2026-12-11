import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2332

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


private lemma induce_reachable_of_proj_walk {V' : Type*} {G' : SimpleGraph V'}
    {V : Type*} {G : SimpleGraph V} (f : V' → V)
    (hf : ∀ a b : V', G'.Adj a b → f a = f b ∨ G.Adj (f a) (f b))
    {a b : V'} (q : G'.Walk a b) : G.Reachable (f a) (f b) := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    rcases hf u v hadj with heq | hG
    · rw [heq]; exact ih
    · exact hG.reachable.trans ih

private lemma prove_claim_7 : Audit.A1673.claim_7 := by
  intro n hn K _ I hI
  obtain ⟨r, F, hr, hF_ne, hI_eq⟩ := hI
  have hass_pow : ∀ m : ℕ, 1 ≤ m → Audit.A1673.assSet (I ^ m) = Audit.A1673.assSet I := by
    intro m hm
    let e := (finProdFinEquiv : Fin m × Fin r ≃ Fin (m * r))
    let F' : Fin (m * r) → Finset (Fin n) := fun k => F (e.symm k).2
    have hF'_ne : ∀ k : Fin (m * r), (F' k).Nonempty := fun k => hF_ne _
    have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
    have hpow_eq : I ^ m = ∏ k : Fin (m * r), Audit.A1673.monomPrime K (F' k) := by
      rw [hI_eq]
      calc (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) ^ m
          = ∏ _ : Fin m, ∏ i : Fin r, Audit.A1673.monomPrime K (F i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ p : Fin m × Fin r, Audit.A1673.monomPrime K (F p.2) := by
            rw [Fintype.prod_prod_type]
        _ = ∏ k : Fin (m * r), Audit.A1673.monomPrime K (F' k) := by
            refine Fintype.prod_equiv e _ _ fun p => ?_
            simp [F']
    rw [hpow_eq, prove_claim_8 n (m * r) hn hmr K F' hF'_ne, hI_eq, prove_claim_8 n r hn hr K F hF_ne]
    ext P
    constructor
    · rintro ⟨V', T', ⟨hV'_ne, hT'_adj, hT'_tree⟩, rfl⟩
      let V : Finset (Fin r) := V'.image (fun k => (e.symm k).2)
      have hV_ne : V.Nonempty := hV'_ne.image _
      have hU_eq : V'.biUnion F' = V.biUnion F := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, V, F']
        constructor
        · rintro ⟨k, hk, hx⟩
          exact ⟨(e.symm k).2, ⟨k, hk, rfl⟩, hx⟩
        · rintro ⟨i, ⟨k, hk, rfl⟩, hx⟩
          exact ⟨k, hk, hx⟩
      let G_V : SimpleGraph V := (Audit.A1673.interGraph F).induce (V : Set (Fin r))
      haveI : Nonempty V := hV_ne.to_subtype
      have hG_conn : G_V.Connected := by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        obtain ⟨k0, hk0⟩ := hV'_ne
        refine ⟨⟨(e.symm k0).2, Finset.mem_image_of_mem _ hk0⟩, fun w => ?_⟩
        obtain ⟨kw, hkwV', hkw_eq⟩ := Finset.mem_image.mp w.prop
        have hreach_T' : T'.Reachable ⟨k0, hk0⟩ ⟨kw, hkwV'⟩ := hT'_tree.connected _ _
        obtain ⟨q⟩ := hreach_T'
        have hproj : G_V.Reachable ⟨(e.symm k0).2, Finset.mem_image_of_mem _ hk0⟩
            ⟨(e.symm kw).2, Finset.mem_image_of_mem _ hkwV'⟩ := by
          refine induce_reachable_of_proj_walk
            (fun u : V' => (⟨(e.symm u.val).2, Finset.mem_image_of_mem _ u.prop⟩ : V))
            (fun u v huv => ?_) q
          have hadjF' := hT'_adj u v huv
          rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj] at hadjF'
          by_cases heq : (e.symm u.val).2 = (e.symm v.val).2
          · exact Or.inl (Subtype.ext heq)
          · refine Or.inr ?_
            change (Audit.A1673.interGraph F).Adj (e.symm u.val).2 (e.symm v.val).2
            rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj]
            exact ⟨heq, hadjF'.2⟩
        have hw_sub : (⟨(e.symm kw).2, Finset.mem_image_of_mem _ hkwV'⟩ : V) = w :=
          Subtype.ext hkw_eq
        rwa [hw_sub] at hproj
      obtain ⟨T, hT_le, hT_tree⟩ := hG_conn.exists_isTree_le
      refine ⟨V, T, ⟨hV_ne, fun u v huv => hT_le huv, hT_tree⟩, ?_⟩
      rw [Audit.A1673.treePrime, Audit.A1673.treePrime, hU_eq]
    · rintro ⟨V, T, ⟨hV_ne, hT_adj, hT_tree⟩, rfl⟩
      let inj : Fin r → Fin (m * r) := fun i => e (⟨0, hm⟩, i)
      have hinj : Function.Injective inj := fun a b hab =>
        (Prod.ext_iff.mp (e.injective hab)).2
      let V' : Finset (Fin (m * r)) := V.image inj
      have hV'_ne : V'.Nonempty := hV_ne.image inj
      have hU_eq : V.biUnion F = V'.biUnion F' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, V', F', inj]
        constructor
        · rintro ⟨i, hi, hx⟩
          refine ⟨e (⟨0, hm⟩, i), ⟨i, hi, rfl⟩, ?_⟩
          simpa using hx
        · rintro ⟨k, ⟨i, hi, rfl⟩, hx⟩
          refine ⟨i, hi, ?_⟩
          simpa using hx
      let equivVV' : V ≃ V' :=
        { toFun := fun v => ⟨inj v.val, Finset.mem_image_of_mem inj v.prop⟩
          invFun := fun v' => ⟨(e.symm v'.val).2, by
            obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp v'.prop
            dsimp [inj] at heq
            rw [← heq, Equiv.symm_apply_apply]
            exact hi⟩
          left_inv := fun v => by ext; simp [inj]
          right_inv := fun v' => by
            ext
            obtain ⟨i, _, heq⟩ := Finset.mem_image.mp v'.prop
            dsimp only [inj] at heq ⊢
            rw [← heq, Equiv.symm_apply_apply] }
      let T' : SimpleGraph V' :=
        { Adj := fun u v => T.Adj (equivVV'.symm u) (equivVV'.symm v)
          symm := ⟨fun _ _ h => T.symm.symm _ _ h⟩
          loopless := ⟨fun _ h => T.loopless.irrefl _ h⟩ }
      have hT'_iso : T ≃g T' :=
        { toEquiv := equivVV'
          map_rel_iff' := fun {a b} => by
            change T.Adj (equivVV'.symm (equivVV' a)) (equivVV'.symm (equivVV' b)) ↔ T.Adj a b
            simp }
      have hT'_tree : T'.IsTree := (SimpleGraph.Iso.isTree_iff hT'_iso).mp hT_tree
      have hT'_adj : ∀ u v : V', T'.Adj u v → (Audit.A1673.interGraph F').Adj u.val v.val := by
        intro u v huv
        have hadjF := hT_adj (equivVV'.symm u) (equivVV'.symm v) huv
        rw [Audit.A1673.interGraph, SimpleGraph.fromRel_adj] at hadjF ⊢
        refine ⟨fun heq => hadjF.1 (congrArg Subtype.val (congrArg equivVV'.symm (Subtype.ext heq))), ?_⟩
        simpa [F', equivVV'] using hadjF.2
      refine ⟨V', T', ⟨hV'_ne, hT'_adj, hT'_tree⟩, ?_⟩
      rw [Audit.A1673.treePrime, Audit.A1673.treePrime, hU_eq]
  refine ⟨⟨⟨le_rfl, fun m hm => by rw [hass_pow m hm, pow_one]⟩, fun k hk => hk.1⟩, ?_⟩
  ext P
  constructor
  · intro hP
    exact ⟨1, le_rfl, fun m hm => by rw [hass_pow m hm, pow_one], by simpa using hP⟩
  · rintro ⟨k₁, hk₁, _, hPk₁⟩
    rwa [hass_pow k₁ hk₁] at hPk₁

theorem solution : Audit.A1673.claim_6 := by
  intro n hn K _ I hI
  rw [(prove_claim_7 n hn K I hI).2]

end Sub.S2332
