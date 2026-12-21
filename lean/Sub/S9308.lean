import Mathlib
import Audit.A8653

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9308

open Audit.A8653

theorem w58_mem_expSet {F : Type} [Field F] [Fintype F] {n : ℕ} {d : ℝ}
    {e : Fin n → ℕ} :
    e ∈ capExpSet F n d ↔
      (∀ i, e i < Fintype.card F) ∧ (∑ i, e i : ℝ) ≤ d := by
  simp [capExpSet, Fintype.mem_piFinset]

theorem w58_capM_mono {F : Type} [Field F] [Fintype F] {n : ℕ} {d d' : ℝ}
    (h : d ≤ d') : capM F n d ≤ capM F n d' := by
  apply Finset.card_le_card
  intro e he
  rw [w58_mem_expSet] at he ⊢
  exact ⟨he.1, le_trans he.2 h⟩

theorem w58_mon_expand {F : Type} [Field F] {n : ℕ} (e : Fin n → ℕ)
    (α β : F) (a b : Fin n → F) :
    capMon F n e (α • a + β • b) =
      ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e i + 1)),
        (∏ i, ((e i).choose (f i) : F) * α ^ f i * β ^ (e i - f i)) *
          capMon F n f a * capMon F n (e - f) b := by
  classical
  unfold capMon
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  calc (∏ i, (α * a i + β * b i) ^ e i)
      = ∏ i, ∑ j ∈ Finset.range (e i + 1),
          (α * a i) ^ j * (β * b i) ^ (e i - j) * ((e i).choose j : F) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [add_pow]
    _ = ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e i + 1)),
          ∏ i, (α * a i) ^ f i * (β * b i) ^ (e i - f i) *
            ((e i).choose (f i) : F) := by
        rw [Finset.prod_univ_sum]
    _ = ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e i + 1)),
          (∏ i, ((e i).choose (f i) : F) * α ^ f i * β ^ (e i - f i)) *
            (∏ i, a i ^ f i) * (∏ i, b i ^ (e i - f i)) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [mul_pow, mul_pow]
        ring

noncomputable def w58_Fm {F : Type} [Field F] [Fintype F] {n : ℕ} {d : ℝ}
    (c : ↥(capExpSet F n d) → F) (α β : F)
    (m : ↥(capExpSet F n (d / 2))) (b : Fin n → F) : F :=
  ∑ e : ↥(capExpSet F n d),
    ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
      if f = m.val then
        c e * (∏ i, ((e.val i).choose (f i) : F) * α ^ f i *
          β ^ (e.val i - f i)) * capMon F n (e.val - f) b
      else 0

noncomputable def w58_Gm {F : Type} [Field F] [Fintype F] {n : ℕ} {d : ℝ}
    (c : ↥(capExpSet F n d) → F) (α β : F)
    (m : ↥(capExpSet F n (d / 2))) (a : Fin n → F) : F := by
  classical
  exact ∑ e : ↥(capExpSet F n d),
    ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
      if e.val - f = m.val ∧ ¬ (∑ i, f i : ℝ) ≤ d / 2 then
        c e * (∏ i, ((e.val i).choose (f i) : F) * α ^ f i *
          β ^ (e.val i - f i)) * capMon F n f a
      else 0

theorem w58_expand {F : Type} [Field F] [Fintype F] {n : ℕ} {d : ℝ}
    (P : (Fin n → F) → F) (hP : P ∈ capSpace F n d) (α β : F) :
    ∃ Fm Gm : ↥(capExpSet F n (d / 2)) → (Fin n → F) → F,
      ∀ a b, P (α • a + β • b) =
        (∑ m, capMon F n m.val a * Fm m b) +
          ∑ m, Gm m a * capMon F n m.val b := by
  classical
  rw [capSpace, Fintype.mem_span_image_iff_exists_fun] at hP
  obtain ⟨c, hc⟩ := hP
  refine ⟨w58_Fm c α β, w58_Gm c α β, fun a b => ?_⟩
  have hterm : ∀ e : ↥(capExpSet F n d),
      ∀ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
        (∀ i, f i ≤ e.val i) ∧ (∀ i, f i < Fintype.card F) := by
    intro e f hf
    rw [Fintype.mem_piFinset] at hf
    have he := (w58_mem_expSet.mp e.property).1
    constructor
    · intro i
      have := hf i
      simp only [Finset.mem_range] at this
      omega
    · intro i
      have h1 : f i ≤ e.val i := by
        have := hf i
        simp only [Finset.mem_range] at this
        omega
      exact lt_of_le_of_lt h1 (he i)
  have hPeq : P (α • a + β • b) =
      ∑ e : ↥(capExpSet F n d),
        ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
          c e * ((∏ i, ((e.val i).choose (f i) : F) * α ^ f i *
            β ^ (e.val i - f i)) * capMon F n f a *
            capMon F n (e.val - f) b) := by
    have h1 : P (α • a + β • b) =
        ∑ e : ↥(capExpSet F n d), c e * capMon F n e.val (α • a + β • b) := by
      rw [← hc]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    apply Finset.sum_congr rfl
    intro e _
    rw [w58_mon_expand, Finset.mul_sum]
  rw [hPeq]
  have hfirst : (∑ m : ↥(capExpSet F n (d / 2)), capMon F n m.val a * w58_Fm c α β m b) =
      ∑ e : ↥(capExpSet F n d),
        ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
          if (∑ i, f i : ℝ) ≤ d / 2 then
            c e * ((∏ i, ((e.val i).choose (f i) : F) * α ^ f i *
              β ^ (e.val i - f i)) * capMon F n f a *
              capMon F n (e.val - f) b)
          else 0 := by
    unfold w58_Fm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hdeg : (∑ i, f i : ℝ) ≤ d / 2
    · rw [ite_eq_left hdeg]
      have hfE : f ∈ capExpSet F n (d / 2) :=
        w58_mem_expSet.mpr ⟨(hterm e f hf).2, hdeg⟩
      refine Eq.trans (Finset.sum_eq_single
        (⟨f, hfE⟩ : ↥(capExpSet F n (d / 2))) ?_ ?_) ?_
      · intro m _ hmne
        have hne : f ≠ m.val := by
          intro h
          apply hmne
          apply Subtype.ext
          exact h.symm
        simp [hne]
      · simp
      · simp
        ring
    · rw [ite_eq_right hdeg]
      apply Finset.sum_eq_zero
      intro m _
      have hne : f ≠ m.val := by
        intro h
        apply hdeg
        rw [h]
        exact (w58_mem_expSet.mp m.property).2
      simp [hne]
  have hsecond : (∑ m : ↥(capExpSet F n (d / 2)), w58_Gm c α β m a * capMon F n m.val b) =
      ∑ e : ↥(capExpSet F n d),
        ∑ f ∈ Fintype.piFinset (fun i => Finset.range (e.val i + 1)),
          if ¬ (∑ i, f i : ℝ) ≤ d / 2 then
            c e * ((∏ i, ((e.val i).choose (f i) : F) * α ^ f i *
              β ^ (e.val i - f i)) * capMon F n f a *
              capMon F n (e.val - f) b)
          else 0 := by
    unfold w58_Gm
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hdeg : ¬ (∑ i, f i : ℝ) ≤ d / 2
    · rw [ite_eq_left hdeg]
      have hle := (hterm e f hf).1
      have hedeg : (∑ i, e.val i : ℝ) ≤ d :=
        (w58_mem_expSet.mp e.property).2
      have hsum : (∑ i, (e.val - f) i : ℝ) =
          (∑ i, e.val i : ℝ) - (∑ i, f i : ℝ) := by
        have hnat : ∑ i, (e.val - f) i =
            (∑ i, e.val i) - ∑ i, f i := by
          simp only [Pi.sub_apply]
          rw [Finset.sum_tsub_distrib]
          intro i _
          exact hle i
        have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
        simp only [Nat.cast_sum,
          Nat.cast_sub (Finset.sum_le_sum (fun i _ => hle i))] at hcast
        exact hcast
      have hfE : e.val - f ∈ capExpSet F n (d / 2) := by
        apply w58_mem_expSet.mpr
        constructor
        · intro i
          simp only [Pi.sub_apply]
          exact lt_of_le_of_lt (Nat.sub_le _ _)
            ((w58_mem_expSet.mp e.property).1 i)
        · rw [hsum]
          have hgt : d / 2 < (∑ i, f i : ℝ) := lt_of_not_ge hdeg
          linarith [hedeg, hgt]
      refine Eq.trans (Finset.sum_eq_single
        (⟨e.val - f, hfE⟩ : ↥(capExpSet F n (d / 2))) ?_ ?_) ?_
      · intro m _ hmne
        have hne : ¬ (e.val - f = m.val ∧
            ¬ (∑ i, f i : ℝ) ≤ d / 2) := by
          rintro ⟨h, -⟩
          apply hmne
          apply Subtype.ext
          exact h.symm
        rw [ite_eq_right hne]
        simp
      · simp
      · simp [hdeg]
        ring
    · rw [ite_eq_right hdeg]
      apply Finset.sum_eq_zero
      intro m _
      have hne : ¬ (e.val - f = m.val ∧
          ¬ (∑ i, f i : ℝ) ≤ d / 2) := by
        rintro ⟨-, h⟩
        exact hdeg h
      rw [ite_eq_right hne]
      simp
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : (∑ i, f i : ℝ) ≤ d / 2 <;> simp [h]

theorem aux_claim_1_helper : Audit.A8653.claim_1 := by
  intro F _ _ n A α β γ d P hsum hP hvan
  classical
  obtain ⟨Fm, Gm, hexp⟩ := w58_expand P hP α β
  set T := {a // a ∈ A ∧ P (-γ • a) ≠ 0} with hT
  set v : (↥(capExpSet F n (d / 2)) ⊕ ↥(capExpSet F n (d / 2))) →
      (↥A → F) :=
    fun i => Sum.elim (fun m b => Fm m b.val)
      (fun m b => capMon F n m.val b.val) i with hv
  set S : Submodule F (↥A → F) := Submodule.span F (Set.range v) with hS
  have hrow_mem : ∀ t : T,
      (fun b : ↥A => P (α • t.val + β • b.val)) ∈ S := by
    intro t
    have heq : (fun b : ↥A => P (α • t.val + β • b.val)) =
        (∑ m, capMon F n m.val t.val • v (Sum.inl m)) +
          ∑ m, Gm m t.val • v (Sum.inr m) := by
      funext b
      simp only [hv, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      exact hexp t.val b.val
    rw [heq]
    apply add_mem
    · apply sum_mem
      intro m _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨Sum.inl m, rfl⟩
    · apply sum_mem
      intro m _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨Sum.inr m, rfl⟩
  have hrow_indep : LinearIndependent F
      (fun t : T => fun b : ↥A => P (α • t.val + β • b.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have heval := congrFun hg ⟨t.val, t.property.1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at heval
    rw [Finset.sum_eq_single t ?_ ?_] at heval
    · have hdiag : P (α • t.val + β • t.val) = P (-γ • t.val) := by
        congr 1
        rw [← add_smul]
        congr 1
        exact eq_neg_of_add_eq_zero_left hsum
      rw [hdiag] at heval
      exact (mul_eq_zero.mp heval).resolve_right t.property.2
    · intro s _ hst
      have hne : s.val ≠ t.val := fun h => hst (Subtype.ext h)
      rw [hvan s.val s.property.1 t.val t.property.1 hne, mul_zero]
    · simp
  have hcard : Fintype.card T ≤ 2 * capM F n (d / 2) := by
    calc Fintype.card T ≤ Module.finrank F S := by
          apply LinearIndependent.fintype_card_le_finrank
          apply LinearIndependent.of_comp S.subtype
          have hcomp : (⇑S.subtype ∘
              fun t : T => (⟨fun b : ↥A => P (α • t.val + β • b.val),
                hrow_mem t⟩ : S)) =
              fun t : T => fun b : ↥A => P (α • t.val + β • b.val) := rfl
          rw [hcomp]
          exact hrow_indep
      _ ≤ Fintype.card
            (↥(capExpSet F n (d / 2)) ⊕ ↥(capExpSet F n (d / 2))) := by
          apply le_trans (finrank_span_le_card (Set.range v))
          rw [Set.toFinset_card]
          apply Fintype.card_le_of_surjective
            (fun i => (⟨v i, ⟨i, rfl⟩⟩ : Set.range v))
          rintro ⟨y, i, rfl⟩
          exact ⟨i, rfl⟩
      _ = 2 * capM F n (d / 2) := by
          simp [capM, Fintype.card_sum]
          ring
  rw [Nat.card_eq_fintype_card]
  exact hcard

theorem w58_eval_mem_span {F : Type} [Field F] [Fintype F] {n : ℕ}
    (P : MvPolynomial (Fin n) F)
    (hP : ∀ e ∈ P.support, ∀ i, e i < Fintype.card F) :
    (fun x => MvPolynomial.eval x P) ∈
      Submodule.span F (Set.range
        fun e : ↥(Fintype.piFinset
          fun _ : Fin n => Finset.range (Fintype.card F)) =>
          capMon F n e.val) := by
  classical
  have heq : (fun x => MvPolynomial.eval x P) =
      ∑ e ∈ P.support, P.coeff e • capMon F n (fun i => e i) := by
    funext x
    nth_rewrite 1 [P.as_sum]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      MvPolynomial.eval_monomial, capMon]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finsupp.prod_fintype]
    intro i
    simp
  rw [heq]
  apply sum_mem
  intro e he
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨fun i => e i, ?_⟩, rfl⟩
  rw [Fintype.mem_piFinset]
  intro i
  simp only [Finset.mem_range]
  exact hP e he i

theorem w58_single_mem_span {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (a : Fin n → F) :
    Pi.single a 1 ∈
      Submodule.span F (Set.range
        fun e : ↥(Fintype.piFinset
          fun _ : Fin n => Finset.range (Fintype.card F)) =>
          capMon F n e.val) := by
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set P : MvPolynomial (Fin n) F :=
    ∏ i, (1 - (MvPolynomial.X i - MvPolynomial.C (a i)) ^ (q - 1)) with hPdef
  have heval : (fun x => MvPolynomial.eval x P) = Pi.single a 1 := by
    funext x
    by_cases hxa : x = a
    · subst hxa
      simp only [hPdef, MvPolynomial.eval_prod, map_sub, map_one,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        sub_self, Pi.single_apply, ite_eq_left]
      apply Finset.prod_eq_one
      intro i _
      have : (0 : F) ^ (q - 1) = 0 :=
        zero_pow (by omega : q - 1 ≠ 0)
      rw [this, sub_zero]
    · have hex : ∃ i, x i ≠ a i := by
        by_contra h
        push_neg at h
        exact hxa (funext h)
      obtain ⟨i, hi⟩ := hex
      simp only [hPdef, MvPolynomial.eval_prod, map_sub, map_one,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Pi.single_apply, ite_eq_right hxa]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hne : x i - a i ≠ 0 := sub_ne_zero.mpr hi
      rw [FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]
  rw [← heval]
  apply w58_eval_mem_span
  intro e he i
  have hdeg : MvPolynomial.degreeOf i P ≤ q - 1 := by
    calc MvPolynomial.degreeOf i P
        ≤ ∑ j, MvPolynomial.degreeOf i
            (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (q - 1)) :=
          MvPolynomial.degreeOf_prod_le i Finset.univ _
      _ ≤ ∑ j, (if j = i then q - 1 else 0) := by
          apply Finset.sum_le_sum
          intro j _
          have h1 : MvPolynomial.degreeOf i
              (MvPolynomial.X j - MvPolynomial.C (a j)) ≤
              if j = i then 1 else 0 := by
            apply le_trans (MvPolynomial.degreeOf_sub_le i _ _)
            by_cases h : j = i
            · subst h
              simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
            · have h' : i ≠ j := fun hh => h hh.symm
              simp [h, h', MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
          have h2 : MvPolynomial.degreeOf i
              ((MvPolynomial.X j - MvPolynomial.C (a j)) ^ (q - 1)) ≤
              if j = i then q - 1 else 0 := by
            apply le_trans (MvPolynomial.degreeOf_pow_le i _ _)
            by_cases h : j = i
            · subst h
              simp only [ite_eq_left] at h1 ⊢
              calc (q - 1) * MvPolynomial.degreeOf j
                    (MvPolynomial.X j - MvPolynomial.C (a j))
                  ≤ (q - 1) * 1 := Nat.mul_le_mul_left _ h1
                _ = q - 1 := Nat.mul_one _
            · simp only [h, ite_false] at h1 ⊢
              rw [Nat.le_zero.mp h1, Nat.mul_zero]
          apply le_trans (MvPolynomial.degreeOf_sub_le i _ _)
          by_cases h : j = i
          · simp only [h, ite_eq_left] at h2 ⊢
            exact max_le (by simp [MvPolynomial.degreeOf_one]) h2
          · simp only [h, ite_false] at h2 ⊢
            exact max_le (by simp [MvPolynomial.degreeOf_one]) h2
      _ = q - 1 := by simp
  have := MvPolynomial.le_degreeOf_of_mem_support i he
  omega

theorem w58_mon_indep {F : Type} [Field F] [Fintype F] {n : ℕ} :
    LinearIndependent F
      (fun e : ↥(Fintype.piFinset
          fun _ : Fin n => Finset.range (Fintype.card F)) =>
        capMon F n e.val) := by
  classical
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro f _
    have heq : f = ∑ a, f a • Pi.single a 1 := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      simp
    rw [heq]
    apply sum_mem
    intro a _
    apply Submodule.smul_mem
    exact w58_single_mem_span a
  · rw [Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_piFinset, Fintype.card_fun]

theorem w58_finrank_capSpace {F : Type} [Field F] [Fintype F] {n : ℕ}
    (d : ℝ) :
    Module.finrank F (capSpace F n d) = capM F n d := by
  classical
  have hindep : LinearIndependent F
      (fun e : ↥(capExpSet F n d) => capMon F n e.val) := by
    have h := w58_mon_indep (F := F) (n := n)
    have hcomp := h.comp
      (fun e : ↥(capExpSet F n d) =>
        (⟨e.val, by
          rw [Fintype.mem_piFinset]
          intro i
          simp only [Finset.mem_range]
          exact (w58_mem_expSet.mp e.property).1 i⟩ :
          ↥(Fintype.piFinset
            fun _ : Fin n => Finset.range (Fintype.card F))))
      (fun e₁ e₂ h12 => Subtype.ext (congrArg
          (fun e : ↥(Fintype.piFinset
            fun _ : Fin n => Finset.range (Fintype.card F)) => e.val) h12))
    exact hcomp
  have hspan : capSpace F n d =
      Submodule.span F (Set.range
        fun e : ↥(capExpSet F n d) => capMon F n e.val) := by
    unfold capSpace
    congr 1
    ext y
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨⟨e, he⟩, rfl⟩
      exact ⟨e, he, rfl⟩
  rw [hspan]
  have h := (linearIndependent_iff_card_eq_finrank_span).mp hindep
  rw [Set.finrank] at h
  rw [← h]
  simp [capM]

theorem w58_complement_le {F : Type} [Field F] [Fintype F] {n : ℕ}
    (D : ℕ) (T : ℝ)
    (hT : ((Fintype.card F : ℝ) - 1) * n - D - 1 ≤ T) :
    Fintype.card F ^ n - capM F n (D : ℝ) ≤ capM F n T := by
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set Eall : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun _ : Fin n => Finset.range q with hEall
  have hcardall : Eall.card = q ^ n := by
    simp [hEall, Fintype.card_piFinset]
  have hsub : capExpSet F n (D : ℝ) ⊆ Eall := by
    intro e he
    rw [hEall, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_range]
    exact (w58_mem_expSet.mp he).1 i
  have hsdiff : (Eall \ capExpSet F n (D : ℝ)).card =
      q ^ n - capM F n (D : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, hcardall]
    rfl
  rw [← hsdiff]
  apply Finset.card_le_card_of_injOn (fun e i => q - 1 - e i)
  · intro e he
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at he
    have heall : ∀ i, e i < q := by
      have := he.1
      rw [hEall, Fintype.mem_piFinset] at this
      intro i
      have := this i
      simp only [Finset.mem_range] at this
      exact this
    have hdeg : (D : ℝ) < (∑ i, e i : ℝ) := by
      by_contra h
      push Not at h
      exact he.2 (w58_mem_expSet.mpr ⟨heall, h⟩)
    have hdeg' : D + 1 ≤ ∑ i, e i := by
      have h1 : D < ∑ i, e i := by exact_mod_cast hdeg
      omega
    simp only [Finset.mem_coe]
    apply w58_mem_expSet.mpr
    constructor
    · intro i
      omega
    · have hsum : (∑ i, (Nat.cast (q - 1 - e i) : ℝ)) =
          ((q : ℝ) - 1) * n - (∑ i, (e i : ℝ)) := by
        calc (∑ i, (Nat.cast (q - 1 - e i) : ℝ))
            = ∑ i, ((q : ℝ) - 1 - e i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Nat.cast_sub (by have := heall i; omega),
                Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          _ = ((q : ℝ) - 1) * n - (∑ i, (e i : ℝ)) := by
              rw [Finset.sum_sub_distrib]
              simp [Finset.sum_const, Finset.card_univ, mul_comm]
              ring
      rw [hsum]
      have hdeg'' : ((D : ℝ) + 1) ≤ (∑ i, (e i : ℝ)) := by exact_mod_cast hdeg'
      have hq' : (q : ℝ) = Fintype.card F := rfl
      linarith [hT, hdeg'']
  · intro e he e' he' hEq
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at he he'
    have heall : ∀ i, e i < q := by
      have h1 := he.1
      rw [hEall, Fintype.mem_piFinset] at h1
      intro i
      have := h1 i
      simp only [Finset.mem_range] at this
      exact this
    have he'all : ∀ i, e' i < q := by
      have h1 := he'.1
      rw [hEall, Fintype.mem_piFinset] at h1
      intro i
      have := h1 i
      simp only [Finset.mem_range] at this
      exact this
    funext i
    have hi := congrFun hEq i
    dsimp only at hi
    have h1 := heall i
    have h2 := he'all i
    omega

theorem w58_finrank_le_support {F : Type} [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F ((Fin n → F) → F)) :
    ∃ P ∈ V, Module.finrank F V ≤ Nat.card {x : Fin n → F // P x ≠ 0} := by
  classical
  obtain ⟨P, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun P : V => Nat.card {x : Fin n → F // P.val x ≠ 0})
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨P.val, P.property, ?_⟩
  by_contra hlt
  push Not at hlt
  set φ : V →ₗ[F] ({x : Fin n → F // P.val x ≠ 0} → F) :=
    (LinearMap.funLeft F F (fun x : {x : Fin n → F // P.val x ≠ 0} => x.val)).comp
      V.subtype with hφdef
  have hker : φ.ker ≠ ⊥ := by
    intro hker
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hker0 : Module.finrank F φ.ker = 0 := by
      rw [hker]
      simp
    have hrange : Module.finrank F φ.range ≤
        Nat.card {x : Fin n → F // P.val x ≠ 0} := by
      calc Module.finrank F φ.range
          ≤ Module.finrank F ({x : Fin n → F // P.val x ≠ 0} → F) :=
            Submodule.finrank_le _
        _ = Nat.card {x : Fin n → F // P.val x ≠ 0} := by
            rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
    omega
  obtain ⟨Q, hQker, hQne⟩ : ∃ Q ∈ φ.ker, Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hker ((Submodule.eq_bot_iff φ.ker).mpr h)
  have hQvan : ∀ x : Fin n → F, P.val x ≠ 0 → Q.val x = 0 := by
    intro x hx
    have h1 : φ Q = 0 := hQker
    have h2 := congrFun h1 ⟨x, hx⟩
    simpa [hφdef] using h2
  have hQfun : Q.val ≠ 0 := fun h => hQne (Subtype.ext h)
  obtain ⟨x, hx⟩ : ∃ x, Q.val x ≠ 0 := by
    by_contra h
    push Not at h
    exact hQfun (funext h)
  have hxP : P.val x = 0 := by
    by_contra h
    exact hx (hQvan x h)
  have hsub : {y | P.val y ≠ 0} ⊂ {y | (P + Q).val y ≠ 0} := by
    constructor
    · intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have hQy : Q.val y = 0 := hQvan y hy
      simp [hQy, hy]
    · intro hle
      have hxmem : x ∈ {y | (P + Q).val y ≠ 0} := by
        simp [hxP, hx]
      have := hle hxmem
      simp only [Set.mem_setOf_eq] at this
      exact this hxP
  have hcard : Nat.card {y : Fin n → F // P.val y ≠ 0} <
      Nat.card {y : Fin n → F // (P + Q).val y ≠ 0} := by
    show Nat.card ↥{y | P.val y ≠ 0} <
      Nat.card ↥{y | (P + Q).val y ≠ 0}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hle := hmax (P + Q) (Finset.mem_univ _)
  omega

theorem aux_claim_2_helper : Audit.A8653.claim_2 := by
  intro F _ _ n A α β γ hsum hγ hno
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set T : ℝ := ((q : ℝ) - 1) * n / 3 with hTdef
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg _ (Nat.cast_nonneg n)
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
    linarith
  set D : ℕ := ⌊2 * T⌋₊ with hDdef
  have hDle : (D : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hDgt : 2 * T < D + 1 := Nat.lt_floor_add_one _
  set B : Finset (Fin n → F) := A.image (fun a => -γ • a) with hBdef
  have hγ' : (-γ) ≠ 0 := neg_ne_zero.mpr hγ
  have hBcard : B.card = A.card :=
    Finset.card_image_of_injective A
      (smul_right_injective (Fin n → F) hγ')
  set V : Submodule F ((Fin n → F) → F) :=
    capSpace F n (D : ℝ) ⊓
      LinearMap.ker (LinearMap.funLeft F F
        (fun x : {x : Fin n → F // x ∉ B} => x.val)) with hVdef
  obtain ⟨P, hPV, hfinP⟩ := w58_finrank_le_support V
  have hPspace : P ∈ capSpace F n (D : ℝ) := hPV.1
  have hPvan : ∀ x : Fin n → F, x ∉ B → P x = 0 := by
    intro x hx
    have h1 : (LinearMap.funLeft F F
        (fun x : {x : Fin n → F // x ∉ B} => x.val)) P = 0 := hPV.2
    have h2 := congrFun h1 ⟨x, hx⟩
    simpa using h2
  have hprop2 : Nat.card {a // a ∈ A ∧ P (-γ • a) ≠ 0} ≤
      2 * capM F n T := by
    have h1 := aux_claim_1_helper F n A α β γ (D : ℝ) P hsum hPspace (by
      intro a ha b hb hab
      apply hPvan
      intro hmem
      rw [hBdef, Finset.mem_image] at hmem
      obtain ⟨c, hc, hceq⟩ := hmem
      have hzero : α • a + β • b + γ • c = 0 := by
        rw [← hceq]
        simp [neg_smul]
      exact hab (hno a ha b hb c hc hzero).1)
    apply le_trans h1
    apply Nat.mul_le_mul_left
    apply w58_capM_mono
    linarith
  have hsupport : Nat.card {x : Fin n → F // P x ≠ 0} ≤
      2 * capM F n T := by
    have hset : {x : Fin n → F | P x ≠ 0} =
        ↑((A.filter fun a => P (-γ • a) ≠ 0).image fun a => -γ • a) := by
      ext x
      constructor
      · intro hx
        simp only [Set.mem_setOf_eq] at hx
        have hxB : x ∈ B := by
          by_contra h
          exact hx (hPvan x h)
        rw [hBdef, Finset.mem_image] at hxB
        obtain ⟨a, ha, rfl⟩ := hxB
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image,
          Set.mem_setOf_eq]
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
      · intro hx
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image,
          Set.mem_setOf_eq] at hx
        obtain ⟨a, ⟨ha, hPa⟩, rfl⟩ := hx
        exact hPa
    have hcard1 : Nat.card {x : Fin n → F // P x ≠ 0} ≤
        (A.filter fun a => P (-γ • a) ≠ 0).card := by
      have h1 : Nat.card {x : Fin n → F // P x ≠ 0} =
          ((A.filter fun a => P (-γ • a) ≠ 0).image
            fun a => -γ • a).card := by
        show Nat.card ↥{x : Fin n → F | P x ≠ 0} = _
        rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [h1]
      exact Finset.card_image_le
    have hcard2 : (A.filter fun a => P (-γ • a) ≠ 0).card =
        Nat.card {a // a ∈ A ∧ P (-γ • a) ≠ 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp [and_comm]
    omega
  have hfinV : capM F n (D : ℝ) ≤
      Module.finrank F V + (q ^ n - A.card) := by
    set ψ : ↥(capSpace F n (D : ℝ)) →ₗ[F]
        ({x : Fin n → F // x ∉ B} → F) :=
      (LinearMap.funLeft F F
        (fun x : {x : Fin n → F // x ∉ B} => x.val)).comp
        (capSpace F n (D : ℝ)).subtype with hψdef
    have hkerfin : Module.finrank F ψ.ker = Module.finrank F V := by
      set θ : ψ.ker →ₗ[F] ((Fin n → F) → F) :=
        (capSpace F n (D : ℝ)).subtype.comp ψ.ker.subtype with hθdef
      have hθinj : Function.Injective θ := by
        intro Q₁ Q₂ h
        apply Subtype.ext
        apply Subtype.ext
        exact h
      have hθrange : LinearMap.range θ = V := by
        ext P
        constructor
        · rintro ⟨Q, rfl⟩
          constructor
          · exact Q.val.property
          · have h1 : ψ Q.val = 0 := Q.property
            exact h1
        · intro hP
          refine ⟨⟨⟨P, hP.1⟩, ?_⟩, rfl⟩
          show ψ ⟨P, hP.1⟩ = 0
          exact hP.2
      calc Module.finrank F ψ.ker
          = Module.finrank F (LinearMap.range θ) :=
            (LinearMap.finrank_range_of_inj hθinj).symm
        _ = Module.finrank F V := by rw [hθrange]
    have hsum := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange_le : Module.finrank F ψ.range ≤ q ^ n - A.card := by
      calc Module.finrank F ψ.range
          ≤ Module.finrank F ({x : Fin n → F // x ∉ B} → F) :=
            Submodule.finrank_le _
        _ = q ^ n - A.card := by
            rw [Module.finrank_fintype_fun_eq_card,
              Fintype.card_subtype_compl (fun x => x ∈ B),
              Fintype.card_coe, hBcard, Fintype.card_fun, Fintype.card_fin]
    have hfinspace : Module.finrank F (capSpace F n (D : ℝ)) =
        capM F n (D : ℝ) := w58_finrank_capSpace (D : ℝ)
    omega
  have hcompl : q ^ n - capM F n (D : ℝ) ≤ capM F n T := by
    apply w58_complement_le D T
    rw [hTdef]
    have hq' : (q : ℝ) = Fintype.card F := rfl
    linarith [hDgt]
  have hAcard : A.card ≤ q ^ n := by
    calc A.card ≤ Fintype.card (Fin n → F) := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ A)
      _ = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hmDle : capM F n (D : ℝ) ≤ q ^ n := by
    unfold capM capExpSet
    apply le_trans (Finset.card_filter_le _ _)
    simp [Fintype.card_piFinset, hq]
  have hgoal : A.card ≤ 3 * capM F n T := by omega
  exact hgoal

theorem w58_capM_le_pow {F : Type} [Field F] [Fintype F] {n : ℕ}
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    (capM F n (((Fintype.card F : ℝ) - 1) * n / 3) : ℝ) ≤
      ((∑ j ∈ Finset.range (Fintype.card F), s ^ (3 * j)) /
        s ^ (Fintype.card F - 1)) ^ n := by
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set Eall : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun _ : Fin n => Finset.range q with hEall
  have hsub : capExpSet F n (((q : ℝ) - 1) * n / 3) ⊆ Eall := by
    intro e he
    rw [hEall, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_range]
    exact (w58_mem_expSet.mp he).1 i
  have hsumall : (∑ e ∈ Eall, s ^ (3 * ∑ i, e i)) =
      (∑ j ∈ Finset.range q, s ^ (3 * j)) ^ n := by
    have h1 : (∑ e ∈ Eall, s ^ (3 * ∑ i, e i)) =
        ∏ _i : Fin n, ∑ j ∈ Finset.range q, s ^ (3 * j) := by
      rw [hEall, ← Finset.sum_prod_piFinset]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsumle : (∑ e ∈ capExpSet F n (((q : ℝ) - 1) * n / 3),
        s ^ (3 * ∑ i, e i)) ≤
      (∑ j ∈ Finset.range q, s ^ (3 * j)) ^ n := by
    rw [← hsumall]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro e _ _
    positivity
  have hterm : ∀ e ∈ capExpSet F n (((q : ℝ) - 1) * n / 3),
      s ^ ((q - 1) * n) ≤ s ^ (3 * ∑ i, e i) := by
    intro e he
    apply pow_le_pow_of_le_one hs0.le hs1.le
    have hdeg := (w58_mem_expSet.mp he).2
    have h1 : 3 * (∑ i, e i) ≤ (q - 1) * n := by
      have h2 : ((3 * ∑ i, e i : ℕ) : ℝ) ≤ (((q - 1) * n : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
        linarith [hdeg]
      exact_mod_cast h2
    exact h1
  have hcardle : (capM F n (((q : ℝ) - 1) * n / 3) : ℝ) *
        s ^ ((q - 1) * n) ≤
      (∑ j ∈ Finset.range q, s ^ (3 * j)) ^ n := by
    calc (capM F n (((q : ℝ) - 1) * n / 3) : ℝ) * s ^ ((q - 1) * n)
        = (capExpSet F n (((q : ℝ) - 1) * n / 3)).card •
            s ^ ((q - 1) * n) := by
          simp [capM, nsmul_eq_mul]
      _ ≤ ∑ e ∈ capExpSet F n (((q : ℝ) - 1) * n / 3),
            s ^ (3 * ∑ i, e i) :=
          Finset.card_nsmul_le_sum _ _ _ hterm
      _ ≤ (∑ j ∈ Finset.range q, s ^ (3 * j)) ^ n := hsumle
  rw [div_pow, ← pow_mul, le_div_iff₀ (pow_pos hs0 _)]
  exact hcardle

theorem w58_exists_ratio_lt {q : ℕ} (hq : 1 < q) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∑ j ∈ Finset.range q, s ^ (3 * j)) / s ^ (q - 1) < q := by
  classical
  set hfun : ℝ → ℝ :=
    fun s => q * s ^ (q - 1) - ∑ j ∈ Finset.range q, s ^ (3 * j) with hhdef
  have hderiv : HasDerivAt hfun (-((q : ℝ) * (q - 1) / 2)) 1 := by
    have h1 : HasDerivAt (fun s : ℝ => (q : ℝ) * s ^ (q - 1))
        ((q : ℝ) * (q - 1)) 1 := by
      have h := (hasDerivAt_pow (q - 1) (1 : ℝ)).const_mul (q : ℝ)
      convert h using 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
      ring
    have h2 : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range q, s ^ (3 * j))
        (∑ j ∈ Finset.range q, (3 * j : ℝ)) 1 := by
      have h := HasDerivAt.sum (u := Finset.range q)
        (A := fun (j : ℕ) (s : ℝ) => s ^ (3 * j))
        (A' := fun j => (3 * j : ℝ)) (x := (1 : ℝ)) (by
          intro j _
          have hj := hasDerivAt_pow (3 * j) (1 : ℝ)
          convert hj using 1
          push_cast
          ring)
      convert h using 1
      funext s
      rw [Finset.sum_apply]
    have hsub := h1.sub h2
    convert hsub using 1
    have hsum : (∑ j ∈ Finset.range q, (3 * j : ℝ)) =
        3 * q * (q - 1) / 2 := by
      have hnat : ∑ j ∈ Finset.range q, j = q * (q - 1) / 2 :=
        Finset.sum_range_id q
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      rw [Nat.cast_sum] at hcast
      have hdiv : ((q * (q - 1) / 2 : ℕ) : ℝ) =
          q * (q - 1) / 2 := by
        rw [Nat.cast_div]
        · push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          ring
        · obtain ⟨k, hk⟩ : Even (q * (q - 1)) := by
            rcases Nat.even_or_odd q with h | h
            · exact h.mul_right _
            · exact Even.mul_left (Nat.Odd.sub_odd h odd_one) _
          exact ⟨k, by omega⟩
        · norm_num
      rw [hdiv] at hcast
      calc (∑ j ∈ Finset.range q, (3 * j : ℝ))
          = 3 * ∑ j ∈ Finset.range q, (j : ℝ) := by
            simp [Finset.mul_sum]
        _ = 3 * q * (q - 1) / 2 := by
            rw [hcast]
            push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
            ring
    rw [hsum]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    ring
  have hlt : (-((q : ℝ) * (q - 1) / 2)) < 0 := by
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < q * (q - 1) / 2 := by positivity
    linarith
  have hev : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      slope hfun 1 s < 0 ∧ 0 < s ∧ s < 1 := by
    have hev1 : ∀ᶠ s in nhdsWithin (1 : ℝ) ({1}ᶜ : Set ℝ),
        slope hfun 1 s < 0 :=
      Filter.Tendsto.eventually_lt_const hlt hderiv.tendsto_slope
    rw [eventually_nhdsWithin_iff] at hev1 ⊢
    filter_upwards [hev1, Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)]
      with s hs hs0 hslt
    exact ⟨hs (ne_of_lt hslt), hs0, hslt⟩
  obtain ⟨s, hslope, hs0, hslt⟩ := hev.exists
  refine ⟨s, hs0, hslt, ?_⟩
  have hfun1 : hfun 1 = 0 := by
    simp [hhdef]
  rw [slope_def_field, hfun1, sub_zero] at hslope
  have hpos : 0 < hfun s := by
    have h1 : s - 1 < 0 := by linarith
    rcases (div_neg_iff).mp hslope with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith [h1, h]
  rw [div_lt_iff₀ (pow_pos hs0 _)]
  have h2 : (∑ j ∈ Finset.range q, s ^ (3 * j)) <
      q * s ^ (q - 1) := by
    have := hpos
    rw [hhdef] at this
    simp only at this
    linarith
  linarith [h2]

theorem w58_card_le_three_capM {F : Type} [Field F] [Fintype F] {n : ℕ}
    (A : Finset (Fin n → F))
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z) :
    (A.card : ℝ) ≤
      3 * capM F n (((Fintype.card F : ℝ) - 1) * n / 3) := by
  classical
  have h := aux_claim_2_helper F n A 1 (-2) 1 (by norm_num) one_ne_zero (by
    intro x hx y hy z hz heq
    apply hA x hx y hy z hz
    have h1 : x + z - 2 • y = 0 := by
      rw [← heq]
      simp only [one_smul]
      rw [show (-2 : F) • y = -(2 • y) by module]
      abel
    exact eq_of_sub_eq_zero h1)
  have h' : (A.card : ℝ) ≤
      ((3 * capM F n (((Fintype.card F : ℝ) - 1) * n / 3) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

theorem prove_claim_4 : claim_4 := by
  intro ε hε
  classical
  set s : ℝ := 21 / 25 with hsdef
  set r : ℝ := (∑ j ∈ Finset.range (Fintype.card (ZMod 3)), s ^ (3 * j)) /
    s ^ (Fintype.card (ZMod 3) - 1) with hrdef
  have hcard3 : Fintype.card (ZMod 3) = 3 := by
    rw [ZMod.card 3]
  have hrlt : r < 2756 / 1000 := by
    rw [hrdef, hcard3, hsdef]
    norm_num [Finset.sum_range_succ]
  have hr0 : 0 ≤ r := by
    rw [hrdef]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro j _
    positivity
  have hbound : ∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z) →
      (A.card : ℝ) ≤ 3 * r ^ n := by
    intro n A hA
    calc (A.card : ℝ)
        ≤ 3 * capM (ZMod 3) n
            (((Fintype.card (ZMod 3) : ℝ) - 1) * n / 3) :=
          w58_card_le_three_capM A hA
      _ ≤ 3 * r ^ n := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact w58_capM_le_pow s (by norm_num [hsdef])
            (by norm_num [hsdef])
  have hratio0 : 0 ≤ r / (2756 / 1000) := by
    apply div_nonneg hr0
    norm_num
  have hratio1 : r / (2756 / 1000) < 1 := by
    rw [div_lt_one (by norm_num)]
    exact hrlt
  have htend : Filter.Tendsto
      (fun n : ℕ => 3 * (r / (2756 / 1000)) ^ n)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      hratio0 hratio1).const_mul (3 : ℝ)
    simpa using h
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, ?_⟩
  intro n hn A hA
  have h1 : 3 * (r / (2756 / 1000)) ^ n < ε := by
    have h := hN n hn
    rw [dist_zero_right] at h
    rw [Real.norm_eq_abs, abs_of_nonneg] at h
    · exact h
    · positivity
  calc (A.card : ℝ)
      ≤ 3 * r ^ n := hbound n A hA
    _ = (3 * (r / (2756 / 1000)) ^ n) * (2756 / 1000) ^ n := by
        have hc : ((2756 / 1000 : ℝ) ^ n) ≠ 0 :=
          pow_ne_zero n (by norm_num)
        symm
        calc (3 * (r / (2756 / 1000)) ^ n) * (2756 / 1000) ^ n
            = 3 * ((r ^ n / (2756 / 1000) ^ n) * (2756 / 1000) ^ n) := by
              rw [div_pow]
              ring
          _ = 3 * r ^ n := by rw [div_mul_cancel₀ _ hc]
    _ ≤ ε * (2756 / 1000) ^ n := by
        apply mul_le_mul_of_nonneg_right h1.le
        positivity

end Sub.S9308
