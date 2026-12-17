import Mathlib
import Audit.A2185

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6190

open Audit.A2185

noncomputable def toFinsupp {ι : Type*} [Fintype ι] (u : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm u

lemma toFinsupp_apply {ι : Type*} [Fintype ι] (u : ι → ℕ) (i : ι) :
    toFinsupp u i = u i :=
  rfl

lemma toFinsupp_add {ι : Type*} [Fintype ι] (u v : ι → ℕ) :
    toFinsupp (u + v) = toFinsupp u + toFinsupp v := by
  ext i
  simp [toFinsupp_apply]

lemma toFinsupp_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℕ) :
    (∑ i : ι, Finsupp.single i (u i)) = toFinsupp u := by
  ext j
  simp [toFinsupp_apply, Finsupp.single_apply]

lemma monomial_sum_one {ι : Type*} [DecidableEq ι] {K : Type} [Field K]
    {α : Type*} (s : Finset α) (f : α → (ι →₀ ℕ)) :
    MvPolynomial.monomial (∑ a ∈ s, f a) (1 : K) =
      ∏ a ∈ s, MvPolynomial.monomial (f a) (1 : K) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

lemma monomOf_eq_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u : ι → ℕ) :
    monomOf K u = MvPolynomial.monomial (toFinsupp u) (1 : K) := by
  rw [← toFinsupp_sum_single, monomial_sum_one]
  unfold monomOf
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact MvPolynomial.X_pow_eq_monomial

lemma monomOf_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u v : ι → ℕ) :
    monomOf K (u + v) = monomOf K u * monomOf K v := by
  rw [monomOf_eq_monomial, monomOf_eq_monomial, monomOf_eq_monomial,
    toFinsupp_add, MvPolynomial.monomial_mul_monomial, mul_one]

lemma monomOf_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type) [Field K] :
    monomOf K (0 : ι → ℕ) = 1 := by
  simp [monomOf]

lemma X_eq_monomOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι K) = monomOf K (fun k => if k = i then 1 else 0) := by
  rw [monomOf_eq_monomial]
  have h : toFinsupp (fun k => if k = i then 1 else 0) = Finsupp.single i 1 := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [toFinsupp_apply]
    · simp [toFinsupp_apply, hk]
  rw [h, ← MvPolynomial.X_pow_eq_monomial, pow_one]

lemma X_mul_monomOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (i : ι) (u : ι → ℕ) :
    (MvPolynomial.X i : MvPolynomial ι K) * monomOf K u =
      monomOf K (fun k => u k + if k = i then 1 else 0) := by
  rw [X_eq_monomOf, ← monomOf_add]
  congr 1
  ext k
  simp [add_comm]

lemma mem_monomIdeal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (B : Set (ι → ℕ)) (f : MvPolynomial ι K) :
    f ∈ Ideal.span ((fun u => monomOf K u) '' B) ↔
      ∀ m ∈ f.support, ∃ u ∈ B, ∀ i : ι, u i ≤ m i := by
  classical
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨u, hu, rfl⟩ m hm
      dsimp only at hm
      rw [monomOf_eq_monomial, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
        Finset.mem_singleton] at hm
      subst hm
      exact ⟨u, hu, fun i => le_rfl⟩
    · intro m hm
      simp at hm
    · intro x y _ _ hx hy m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hadd : (x + y).coeff m = x.coeff m + y.coeff m := by
        simp [AddMonoidAlgebra.coeff_add]
      rw [hadd] at hm
      by_cases hxm : x.coeff m = 0
      · have hym : y.coeff m ≠ 0 := by simpa [hxm] using hm
        exact hy m (MvPolynomial.mem_support_iff.mpr hym)
      · exact hx m (MvPolynomial.mem_support_iff.mpr hxm)
    · intro r x _ hx m hm
      rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hxp : x.coeff p.2 ≠ 0 := right_ne_zero_of_mul hne
      obtain ⟨u, hu, hle⟩ := hx p.2 (MvPolynomial.mem_support_iff.mpr hxp)
      have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      refine ⟨u, hu, fun i => ?_⟩
      have h1 : u i ≤ p.2 i := hle i
      have h2 : p.2 i ≤ (p.1 + p.2) i := Nat.le_add_left _ _
      rw [hsum] at h2
      exact le_trans h1 h2
  · intro hf
    rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ (fun m hm => ?_)
    obtain ⟨u, hu, hle⟩ := hf m hm
    let d : ι →₀ ℕ := m - toFinsupp u
    have hd : d + toFinsupp u = m := by
      ext i
      simp only [d, Finsupp.add_apply, Finsupp.tsub_apply, toFinsupp_apply]
      exact Nat.sub_add_cancel (hle i)
    have hmul : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial d (f.coeff m) * monomOf K u := by
      rw [monomOf_eq_monomial, MvPolynomial.monomial_mul_monomial, hd, mul_one]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u, hu, rfl⟩)

lemma monomOf_mem_monomIdeal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (B : Set (ι → ℕ)) (m : ι → ℕ) :
    monomOf K m ∈ Ideal.span ((fun u => monomOf K u) '' B) ↔
      ∃ u ∈ B, ∀ i : ι, u i ≤ m i := by
  classical
  rw [mem_monomIdeal_iff, monomOf_eq_monomial, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp [toFinsupp_apply]

lemma monomPrimeOn_eq_monomIdeal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (A : Finset ι) :
    monomPrimeOn K A =
      Ideal.span ((fun u => monomOf K u) ''
        {u : ι → ℕ | ∃ i ∈ A, u = fun k => if k = i then 1 else 0}) := by
  unfold monomPrimeOn
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨fun k => if k = i then 1 else 0, ⟨i, hi, rfl⟩, (X_eq_monomOf K i).symm⟩
  · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, X_eq_monomOf K i⟩

lemma mem_monomPrimeOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (A : Finset ι) (f : MvPolynomial ι K) :
    f ∈ monomPrimeOn K A ↔ ∀ m ∈ f.support, ∃ i ∈ A, 0 < m i := by
  rw [monomPrimeOn_eq_monomIdeal, mem_monomIdeal_iff]
  constructor
  · intro hf m hm
    obtain ⟨u, ⟨i, hi, rfl⟩, hle⟩ := hf m hm
    have h1 : 1 ≤ m i := by simpa using hle i
    exact ⟨i, hi, by omega⟩
  · intro hf m hm
    obtain ⟨i, hi, hpos⟩ := hf m hm
    refine ⟨fun k => if k = i then 1 else 0, ⟨i, hi, rfl⟩, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]

lemma monomOf_mem_monomPrimeOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (A : Finset ι) (m : ι → ℕ) :
    monomOf K m ∈ monomPrimeOn K A ↔ ∃ i ∈ A, 0 < m i := by
  classical
  rw [mem_monomPrimeOn_iff, monomOf_eq_monomial, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp [toFinsupp_apply]

lemma monomPrimeOn_isPrime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (A : Finset ι) :
    (monomPrimeOn K A).IsPrime := by
  let φ : MvPolynomial ι K →+* MvPolynomial ι K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∈ A then 0 else MvPolynomial.X i)
  have hker : monomPrimeOn K A = RingHom.ker φ := by
    apply le_antisymm
    · unfold monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hiA : i ∈ A := Finset.mem_coe.mp hi
      simp [φ, RingHom.mem_ker, hiA]
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rw [mem_monomPrimeOn_iff]
      intro m hm
      by_contra hnone
      push Not at hnone
      have hcoeff : (φ f).coeff m = f.coeff m := by
        conv_lhs => rw [MvPolynomial.as_sum f]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [MvPolynomial.eval₂Hom_monomial]
          have hprod : (m.prod fun i k => (if i ∈ A then (0 : MvPolynomial ι K) else MvPolynomial.X i) ^ k) =
              monomOf K (fun i => m i) := by
            rw [Finsupp.prod]
            unfold monomOf
            rw [← Finset.prod_subset (Finset.subset_univ m.support)]
            · refine Finset.prod_congr rfl (fun i hi => ?_)
              have hiA : i ∉ A := by
                intro hA
                have h0 := Nat.eq_zero_of_le_zero (hnone i hA)
                exact (Finsupp.mem_support_iff.mp hi) h0
              simp [hiA]
            · intro i _ hi
              have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
              simp [h0]
          rw [hprod, monomOf_eq_monomial]
          have hto : toFinsupp (fun i => m i) = m := by ext i; rfl
          rw [hto, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro s _ hsm
          rw [MvPolynomial.eval₂Hom_monomial]
          by_cases hsA : ∃ i ∈ A, 0 < s i
          · obtain ⟨i, hiA, hpos⟩ := hsA
            have hprod0 : (s.prod fun j k => (if j ∈ A then (0 : MvPolynomial ι K) else MvPolynomial.X j) ^ k) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos)) ?_
              simp [hiA, Nat.ne_of_gt hpos]
            rw [hprod0, mul_zero]
            simp
          · push Not at hsA
            have hprod : (s.prod fun j k => (if j ∈ A then (0 : MvPolynomial ι K) else MvPolynomial.X j) ^ k) =
                monomOf K (fun j => s j) := by
              rw [Finsupp.prod]
              unfold monomOf
              rw [← Finset.prod_subset (Finset.subset_univ s.support)]
              · refine Finset.prod_congr rfl (fun j hj => ?_)
                have hjA : j ∉ A := by
                  intro hA
                  have h0 := Nat.eq_zero_of_le_zero (hsA j hA)
                  exact (Finsupp.mem_support_iff.mp hj) h0
                simp [hjA]
              · intro j _ hj
                have h0 : s j = 0 := Finsupp.notMem_support_iff.mp hj
                simp [h0]
            rw [hprod, monomOf_eq_monomial]
            have hto : toFinsupp (fun j => s j) = s := by ext j; rfl
            rw [hto, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right hsm]
        · intro hnm
          exact absurd hm hnm
      rw [hf] at hcoeff
      have hzero : (0 : MvPolynomial ι K).coeff m = 0 := by simp
      rw [hzero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
  rw [hker]
  exact RingHom.ker_isPrime φ

lemma mem_assSet_iff {n : ℕ} {K : Type} [Field K]
    (I P : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ assSet I ↔ P.IsPrime ∧ ∃ f : MvPolynomial (Fin n) K, P = Submodule.colon I {f} := by
  unfold assSet
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hP, x, hx⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨hP, f, ?_⟩
    rw [hx]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change r * Ideal.Quotient.mk I f = 0 ↔ r * f ∈ I
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨hP, f, hf⟩
    refine ⟨hP, Ideal.Quotient.mk I f, ?_⟩
    rw [hf]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change r * f ∈ I ↔ r * Ideal.Quotient.mk I f = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]

def toLexFn {n : ℕ} (m : Fin n →₀ ℕ) : Lex (Fin n → ℕ) :=
  toLex (fun i : Fin n => m i)

lemma toLexFn_injective {n : ℕ} : Function.Injective (@toLexFn n) := by
  intro a b h
  have h' : (fun i : Fin n => a i) = (fun i : Fin n => b i) := toLex.injective h
  ext i
  exact congrFun h' i

lemma toLexFn_add_lt_add_left {n : ℕ} {a b c : Fin n →₀ ℕ}
    (h : toLexFn a < toLexFn b) : toLexFn (a + c) < toLexFn (b + c) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · change (a + c) j = (b + c) j
    have hjeq : a j = b j := hi_eq j hj
    simp [hjeq]
  · change (a + c) i < (b + c) i
    have hilt : a i < b i := hi_lt
    simp [hilt]

lemma toLexFn_add_lt_add_right {n : ℕ} {a b c : Fin n →₀ ℕ}
    (h : toLexFn a < toLexFn b) : toLexFn (c + a) < toLexFn (c + b) := by
  rw [add_comm c a, add_comm c b]
  exact toLexFn_add_lt_add_left h

lemma toLexFn_add_le_add {n : ℕ} {a b c d : Fin n →₀ ℕ}
    (hab : toLexFn a ≤ toLexFn b) (hcd : toLexFn c ≤ toLexFn d) :
    toLexFn (a + c) ≤ toLexFn (b + d) := by
  rcases hab.eq_or_lt with h1 | h1
  · have ha : a = b := toLexFn_injective h1
    subst ha
    rcases hcd.eq_or_lt with h2 | h2
    · have hc : c = d := toLexFn_injective h2
      subst hc
      exact le_rfl
    · exact le_of_lt (toLexFn_add_lt_add_right h2)
  · rcases hcd.eq_or_lt with h2 | h2
    · have hc : c = d := toLexFn_injective h2
      subst hc
      exact le_of_lt (toLexFn_add_lt_add_left h1)
    · exact le_of_lt (lt_trans (toLexFn_add_lt_add_left h1) (toLexFn_add_lt_add_right h2))

lemma toLexFn_add_eq_iff {n : ℕ} {a b c d : Fin n →₀ ℕ}
    (hab : toLexFn a ≤ toLexFn b) (hcd : toLexFn c ≤ toLexFn d)
    (heq : a + c = b + d) : a = b ∧ c = d := by
  rcases hab.eq_or_lt with h1 | h1
  · have ha : a = b := toLexFn_injective h1
    subst ha
    exact ⟨rfl, add_left_cancel heq⟩
  · exfalso
    have hlt1 : toLexFn (a + c) < toLexFn (b + c) := toLexFn_add_lt_add_left h1
    have hle2 : toLexFn (b + c) ≤ toLexFn (b + d) := toLexFn_add_le_add le_rfl hcd
    have hlt : toLexFn (a + c) < toLexFn (b + d) := lt_of_lt_of_le hlt1 hle2
    rw [heq] at hlt
    exact lt_irrefl _ hlt

lemma exists_lex_max {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ a ∈ S, toLexFn a ≤ toLexFn m := by
  classical
  let T := S.image toLexFn
  have hT : T.Nonempty := hS.image toLexFn
  let M := T.max' hT
  have hM : M ∈ T := Finset.max'_mem T hT
  obtain ⟨m, hmS, hmeq⟩ := Finset.mem_image.mp hM
  refine ⟨m, hmS, fun a ha => ?_⟩
  rw [hmeq]
  exact Finset.le_max' T (toLexFn a) (Finset.mem_image_of_mem toLexFn ha)

lemma add_max_mem_support_mul {n : ℕ} {K : Type} [Field K]
    {g h : MvPolynomial (Fin n) K} {mg mh : Fin n →₀ ℕ}
    (hmg : mg ∈ g.support) (hgmax : ∀ a ∈ g.support, toLexFn a ≤ toLexFn mg)
    (hmh : mh ∈ h.support) (hhmax : ∀ b ∈ h.support, toLexFn b ≤ toLexFn mh) :
    mg + mh ∈ (g * h).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (mg, mh)]
  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmg) (MvPolynomial.mem_support_iff.mp hmh)
  · intro p hp hne
    by_cases h1 : g.coeff p.1 = 0
    · simp [h1]
    · by_cases h2 : h.coeff p.2 = 0
      · simp [h2]
      · exfalso
        have hp1 : p.1 ∈ g.support := MvPolynomial.mem_support_iff.mpr h1
        have hp2 : p.2 ∈ h.support := MvPolynomial.mem_support_iff.mpr h2
        have hsum : p.1 + p.2 = mg + mh := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        obtain ⟨r1, r2⟩ := toLexFn_add_eq_iff (hgmax p.1 hp1) (hhmax p.2 hp2) hsum
        exact hne (Prod.ext r1 r2)
  · intro hnm
    exfalso
    apply hnm
    rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma monom_mul_support_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (u : ι → ℕ) (f : MvPolynomial ι K) (m : ι →₀ ℕ) :
    (monomOf K u * f).coeff (toFinsupp u + m) = f.coeff m := by
  rw [monomOf_eq_monomial, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (toFinsupp u, m)]
  · simp [MvPolynomial.coeff_monomial]
  · intro p hp hne
    rw [MvPolynomial.coeff_monomial]
    by_cases h1 : toFinsupp u = p.1
    · exfalso
      have hsum : p.1 + p.2 = toFinsupp u + m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← h1] at hsum
      exact hne (Prod.ext h1.symm (add_left_cancel hsum))
    · simp [h1]
  · intro hnm
    exfalso
    apply hnm
    rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma monom_mul_support_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (u : ι → ℕ) (f : MvPolynomial ι K) :
    (monomOf K u * f).support ⊆ f.support.image (fun m => toFinsupp u + m) := by
  intro s hs
  rw [monomOf_eq_monomial, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.coeff_monomial] at hne
  by_cases h1 : toFinsupp u = p.1
  · have h2 : f.coeff p.2 ≠ 0 := by
      rw [ite_eq_left h1, one_mul] at hne
      exact hne
    refine Finset.mem_image.mpr ⟨p.2, MvPolynomial.mem_support_iff.mpr h2, ?_⟩
    rw [h1]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  · simp [h1] at hne

noncomputable def badSupport {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (h : MvPolynomial (Fin n) K) : Finset (Fin n →₀ ℕ) :=
  @Finset.filter (Fin n →₀ ℕ) (fun m => monomOf K (fun i => m i) ∉ I) (Classical.decPred _) h.support

lemma mem_badSupport {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (h : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    m ∈ badSupport I h ↔ m ∈ h.support ∧ monomOf K (fun i => m i) ∉ I := by
  unfold badSupport
  exact @Finset.mem_filter (Fin n →₀ ℕ) (fun m => monomOf K (fun i => m i) ∉ I)
    (Classical.decPred _) h.support m

noncomputable def restrictSupport {n : ℕ} {K : Type} [Field K]
    (S : Finset (Fin n →₀ ℕ)) (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ m ∈ S, MvPolynomial.monomial m (f.coeff m)

lemma restrictSupport_coeff {n : ℕ} {K : Type} [Field K]
    (S : Finset (Fin n →₀ ℕ)) (f : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (restrictSupport S f).coeff m = if m ∈ S then f.coeff m else 0 := by
  unfold restrictSupport
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ S
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro s _ hsm; simp [MvPolynomial.coeff_monomial, hsm]
    · intro hnm; exact absurd hm hnm
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero (fun s hs => ?_)
    have hsm : s ≠ m := fun h' => hm (h' ▸ hs)
    simp [MvPolynomial.coeff_monomial, hsm]

lemma sub_restrictSupport_badSupport_mem {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (f : MvPolynomial (Fin n) K) :
    f - restrictSupport (badSupport (Ideal.span ((fun u => monomOf K u) '' B)) f) f ∈
      Ideal.span ((fun u => monomOf K u) '' B) := by
  rw [mem_monomIdeal_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, restrictSupport_coeff] at hm
  by_cases hms : m ∈ badSupport (Ideal.span ((fun u => monomOf K u) '' B)) f
  · rw [ite_eq_left hms, sub_self] at hm
    exact absurd rfl hm
  · rw [ite_eq_right hms, sub_zero] at hm
    have hmh : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
    have hin : monomOf K (fun i => m i) ∈ Ideal.span ((fun u => monomOf K u) '' B) := by
      by_contra hnin
      exact hms ((mem_badSupport (Ideal.span ((fun u => monomOf K u) '' B)) f m).mpr ⟨hmh, hnin⟩)
    exact (monomOf_mem_monomIdeal_iff B (fun i => m i)).mp hin

lemma leading_pow_mul_mem {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (g : MvPolynomial (Fin n) K) (mg : Fin n →₀ ℕ)
    (hmg : mg ∈ g.support) (hgmax : ∀ a ∈ g.support, toLexFn a ≤ toLexFn mg) :
    ∀ (k : ℕ) (h : MvPolynomial (Fin n) K),
      (badSupport (Ideal.span ((fun u => monomOf K u) '' B)) h).card ≤ k →
      g * h ∈ Ideal.span ((fun u => monomOf K u) '' B) →
      (monomOf K (fun i => mg i)) ^ k * h ∈ Ideal.span ((fun u => monomOf K u) '' B) := by
  classical
  let I := Ideal.span ((fun u => monomOf K u) '' B)
  intro k
  induction k with
  | zero =>
    intro h hcard _
    rw [pow_zero, one_mul]
    rw [mem_monomIdeal_iff]
    intro m hm
    have hnot : m ∉ badSupport I h := by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
      simp
    rw [mem_badSupport] at hnot
    have hin : monomOf K (fun i => m i) ∈ I := by
      by_contra hnin
      exact hnot ⟨hm, hnin⟩
    exact (monomOf_mem_monomIdeal_iff B (fun i => m i)).mp hin
  | succ k ih =>
    intro h hcard hgh
    let Sbad := badSupport I h
    by_cases hne : Sbad.Nonempty
    · let hred : MvPolynomial (Fin n) K := ∑ m ∈ Sbad, MvPolynomial.monomial m (h.coeff m)
      have hred_coeff : ∀ m, hred.coeff m = if m ∈ Sbad then h.coeff m else 0 := by
        intro m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ Sbad
        · rw [ite_eq_left hm, Finset.sum_eq_single m]
          · simp [MvPolynomial.coeff_monomial]
          · intro s _ hsm; simp [MvPolynomial.coeff_monomial, hsm]
          · intro hnm; exact absurd hm hnm
        · rw [ite_eq_right hm]
          refine Finset.sum_eq_zero (fun s hs => ?_)
          have hsm : s ≠ m := fun h' => hm (h' ▸ hs)
          simp [MvPolynomial.coeff_monomial, hsm]
      have hred_supp : hred.support = Sbad := by
        ext m
        rw [MvPolynomial.mem_support_iff, hred_coeff]
        by_cases hm : m ∈ Sbad
        · have hmh : m ∈ h.support := ((mem_badSupport I h m).mp hm).1
          simp [hm, MvPolynomial.mem_support_iff.mp hmh]
        · simp [hm]
      have hdiff : h - hred ∈ I := by
        rw [mem_monomIdeal_iff]
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, hred_coeff] at hm
        by_cases hms : m ∈ Sbad
        · simp [hms] at hm
        · rw [ite_eq_right hms, sub_zero] at hm
          have hmh : m ∈ h.support := MvPolynomial.mem_support_iff.mpr hm
          have hin : monomOf K (fun i => m i) ∈ I := by
            by_contra hnin
            exact hms ((mem_badSupport I h m).mpr ⟨hmh, hnin⟩)
          exact (monomOf_mem_monomIdeal_iff B (fun i => m i)).mp hin
      have hghred : g * hred ∈ I := by
        have : g * hred = g * h - g * (h - hred) := by ring
        rw [this]
        exact I.sub_mem hgh (I.mul_mem_left g hdiff)
      obtain ⟨mh, hmhS, hhmax⟩ := exists_lex_max Sbad hne
      have hmh_supp : mh ∈ hred.support := hred_supp.symm ▸ hmhS
      have hhmax' : ∀ b ∈ hred.support, toLexFn b ≤ toLexFn mh := by
        intro b hb
        exact hhmax b (hred_supp ▸ hb)
      have hprod_supp : mg + mh ∈ (g * hred).support :=
        add_max_mem_support_mul hmg hgmax hmh_supp hhmax'
      have hprod_in : monomOf K (fun i => (mg + mh) i) ∈ I := by
        rw [monomOf_mem_monomIdeal_iff]
        exact (mem_monomIdeal_iff B (g * hred)).mp hghred (mg + mh) hprod_supp
      let h' : MvPolynomial (Fin n) K := monomOf K (fun i => mg i) * hred
      have hgh' : g * h' ∈ I := by
        have : g * h' = monomOf K (fun i => mg i) * (g * hred) := by ring
        rw [this]
        exact I.mul_mem_left _ hghred
      have hcard' : (badSupport I h').card ≤ k := by
        have hsub : badSupport I h' ⊆
            (Sbad.erase mh).image (fun b => toFinsupp (fun i => mg i) + b) := by
          intro m hm
          obtain ⟨hm1, hm2⟩ := (mem_badSupport I h' m).mp hm
          have hmimg := monom_mul_support_subset (fun i => mg i) hred hm1
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmimg
          rw [hred_supp] at hb
          refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨?_, hb⟩, rfl⟩
          intro hbmh
          subst hbmh
          have hto : toFinsupp (fun i => mg i) = mg := by ext i; rfl
          rw [hto] at hm2
          exact hm2 hprod_in
        calc (badSupport I h').card
            ≤ ((Sbad.erase mh).image (fun b => toFinsupp (fun i => mg i) + b)).card :=
              Finset.card_le_card hsub
          _ ≤ (Sbad.erase mh).card := Finset.card_image_le
          _ = Sbad.card - 1 := Finset.card_erase_of_mem hmhS
          _ ≤ k := Nat.sub_le_of_le_add (by omega)
      have hih := ih h' hcard' hgh'
      have hdecomp : (monomOf K (fun i => mg i)) ^ (k + 1) * h =
          (monomOf K (fun i => mg i)) ^ k * h' +
            (monomOf K (fun i => mg i)) ^ (k + 1) * (h - hred) := by
        simp only [h', pow_succ]
        ring
      rw [hdecomp]
      exact I.add_mem hih (I.mul_mem_left _ hdiff)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hhI : h ∈ I := by
        rw [mem_monomIdeal_iff]
        intro m hm
        by_contra hnin
        have hmS : m ∈ Sbad := (mem_badSupport I h m).mpr ⟨hm, by
          rw [monomOf_mem_monomIdeal_iff]
          exact hnin⟩
        rw [hne] at hmS
        exact Finset.notMem_empty m hmS
      exact I.mul_mem_left _ hhI

lemma prime_finset_colon_exists {n : ℕ} {K : Type} [Field K]
    (I P : Ideal (MvPolynomial (Fin n) K)) (hPrime : P.IsPrime)
    (T : Finset (Fin n →₀ ℕ)) (hT : T.Nonempty)
    (hle : ∀ r : MvPolynomial (Fin n) K,
      (∀ m ∈ T, r ∈ Submodule.colon I {monomOf K (fun i => m i)}) → r ∈ P) :
    ∃ m ∈ T, Submodule.colon I {monomOf K (fun i => m i)} ≤ P := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact absurd hT Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · by_cases haP : Submodule.colon I {monomOf K (fun i => a i)} ≤ P
      · exact ⟨a, Finset.mem_insert_self a s, haP⟩
      · have hnot : ∃ x ∈ Submodule.colon I {monomOf K (fun i => a i)}, x ∉ P := by
          by_contra h
          push Not at h
          exact haP h
        obtain ⟨x, hxa, hxP⟩ := hnot
        have hs_le : ∀ r : MvPolynomial (Fin n) K,
            (∀ b ∈ s, r ∈ Submodule.colon I {monomOf K (fun i => b i)}) → r ∈ P := by
          intro r hr
          have hxr : x * r ∈ P := by
            apply hle
            intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact (Submodule.colon I {monomOf K (fun i => b i)}).mul_mem_right r hxa
            · exact (Submodule.colon I {monomOf K (fun i => b i)}).mul_mem_left x (hr b hbs)
          exact (hPrime.mem_or_mem hxr).resolve_left hxP
        obtain ⟨b, hbs, hble⟩ := ih hs hs_le
        exact ⟨b, Finset.mem_insert_of_mem hbs, hble⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_insert_self a ∅, fun r hr => hle r (fun b hb => ?_)⟩
      rw [Finset.mem_singleton.mp hb]
      exact hr

lemma assPrime_is_monomPrime {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (P : Ideal (MvPolynomial (Fin n) K))
    (hPrime : P.IsPrime) (f : MvPolynomial (Fin n) K)
    (hfP : P = Submodule.colon (Ideal.span ((fun u => monomOf K u) '' B)) {f}) :
    ∃ A : Finset (Fin n), P = monomPrime K A := by
  classical
  let I := Ideal.span ((fun u => monomOf K u) '' B)
  have hmonomP : ∀ g ∈ P, ∀ m ∈ g.support, monomOf K (fun i => m i) ∈ P := by
    intro g
    induction hc : g.support.card using Nat.strong_induction_on generalizing g with
    | ind c ih =>
      intro hgP m hm
      have hne : g.support.Nonempty := ⟨m, hm⟩
      obtain ⟨mg, hmg, hgmax⟩ := exists_lex_max g.support hne
      have hmgP : monomOf K (fun i => mg i) ∈ P := by
        have hgf : g * f ∈ I := by
          have h1 : g ∈ Submodule.colon I {f} := hfP ▸ hgP
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at h1
          exact h1
        let r := (badSupport I f).card
        have hpow : (monomOf K (fun i => mg i)) ^ r * f ∈ I :=
          leading_pow_mul_mem B g mg hmg hgmax r f le_rfl hgf
        have hpowP : (monomOf K (fun i => mg i)) ^ r ∈ P := by
          rw [hfP, Submodule.mem_colon_singleton, smul_eq_mul]
          exact hpow
        exact hPrime.mem_of_pow_mem r hpowP
      by_cases hmmg : m = mg
      · subst hmmg; exact hmgP
      · let g' : MvPolynomial (Fin n) K := g - MvPolynomial.monomial mg (g.coeff mg)
        have hg'P : g' ∈ P := by
          have hterm : MvPolynomial.monomial mg (g.coeff mg) ∈ P := by
            have heq : MvPolynomial.monomial mg (g.coeff mg) =
                MvPolynomial.C (g.coeff mg) * monomOf K (fun i => mg i) := by
              rw [monomOf_eq_monomial]
              have hto : toFinsupp (fun i => mg i) = mg := by ext i; rfl
              rw [hto, MvPolynomial.C_mul_monomial, mul_one]
            rw [heq]
            exact P.mul_mem_left _ hmgP
          exact P.sub_mem hgP hterm
        have hg'supp : g'.support = g.support.erase mg := by
          ext s
          simp only [g', MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, Finset.mem_erase]
          by_cases hsmg : s = mg
          · subst hsmg; simp
          · have hne' : mg ≠ s := Ne.symm hsmg
            simp [hsmg, hne']
        have hcardlt : g'.support.card < c := by
          rw [hg'supp, ← hc]
          exact Finset.card_erase_lt_of_mem hmg
        exact ih g'.support.card hcardlt g' rfl hg'P m
          (hg'supp.symm ▸ Finset.mem_erase.mpr ⟨hmmg, hm⟩)
  let A : Finset (Fin n) := Finset.univ.filter (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ P)
  refine ⟨A, le_antisymm ?_ ?_⟩
  · intro g hgP
    rw [monomPrime, mem_monomPrimeOn_iff]
    intro m hm
    have hmp : monomOf K (fun i => m i) ∈ P := hmonomP g hgP m hm
    unfold monomOf at hmp
    obtain ⟨i, _, hi⟩ := (hPrime.prod_mem_iff).mp hmp
    dsimp only at hi
    have hpos : 0 < m i := by
      by_contra hle
      have h0 : m i = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
      rw [h0, pow_zero] at hi
      exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hi isUnit_one)
    have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ P := hPrime.mem_of_pow_mem (m i) hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hXi⟩, hpos⟩
  · unfold monomPrime monomPrimeOn
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2

lemma monomPrime_le_colon_of_mem_badSupport {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (A : Finset (Fin n)) (f : MvPolynomial (Fin n) K)
    (hfP : monomPrime K A = Submodule.colon (Ideal.span ((fun u => monomOf K u) '' B)) {f})
    (m : Fin n →₀ ℕ) (hmS : m ∈ badSupport (Ideal.span ((fun u => monomOf K u) '' B)) f) :
    monomPrime K A ≤ Submodule.colon (Ideal.span ((fun u => monomOf K u) '' B)) {monomOf K (fun i => m i)} := by
  classical
  let I := Ideal.span ((fun u => monomOf K u) '' B)
  let Sbad := badSupport I f
  let fbad : MvPolynomial (Fin n) K := restrictSupport Sbad f
  have hfdiff : f - fbad ∈ I := sub_restrictSupport_badSupport_mem B f
  unfold monomPrime monomPrimeOn
  rw [Ideal.span_le]
  rintro _ ⟨i, hiA, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, Submodule.mem_colon_singleton]
  have hXiP : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ monomPrime K A :=
    Ideal.subset_span ⟨i, hiA, rfl⟩
  have hXif : MvPolynomial.X i * f ∈ I := by
    have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Submodule.colon I {f} := hfP ▸ hXiP
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at h1
    exact h1
  have hXifbad : MvPolynomial.X i * fbad ∈ I := by
    have : MvPolynomial.X i * fbad = MvPolynomial.X i * f - MvPolynomial.X i * (f - fbad) := by
      rw [← mul_sub, sub_sub_cancel]
    rw [this]
    exact I.sub_mem hXif (I.mul_mem_left _ hfdiff)
  have hsupp : toFinsupp (fun k => if k = i then 1 else 0) + m ∈ (MvPolynomial.X i * fbad).support := by
    rw [MvPolynomial.mem_support_iff, X_eq_monomOf, monom_mul_support_shift,
      restrictSupport_coeff, ite_eq_left hmS]
    exact MvPolynomial.mem_support_iff.mp ((mem_badSupport I f m).mp hmS).1
  have hmem := (mem_monomIdeal_iff B (MvPolynomial.X i * fbad)).mp hXifbad _ hsupp
  rw [smul_eq_mul, X_mul_monomOf, monomOf_mem_monomIdeal_iff]
  obtain ⟨w, hwB, hwle⟩ := hmem
  refine ⟨w, hwB, fun k => ?_⟩
  have hk := hwle k
  simp only [Finsupp.add_apply, toFinsupp_apply] at hk
  omega

lemma forall_mem_colon_badSupport_mem {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (f : MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K)
    (hr : ∀ m ∈ badSupport (Ideal.span ((fun u => monomOf K u) '' B)) f,
      r ∈ Submodule.colon (Ideal.span ((fun u => monomOf K u) '' B)) {monomOf K (fun i => m i)}) :
    r ∈ Submodule.colon (Ideal.span ((fun u => monomOf K u) '' B)) {f} := by
  let I := Ideal.span ((fun u => monomOf K u) '' B)
  let Sbad := badSupport I f
  let fbad : MvPolynomial (Fin n) K := restrictSupport Sbad f
  have hfdiff : f - fbad ∈ I := sub_restrictSupport_badSupport_mem B f
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hrfbad : r * fbad ∈ I := by
    rw [show r * fbad = ∑ m ∈ Sbad, r * MvPolynomial.monomial m (f.coeff m) by
      unfold fbad restrictSupport
      rw [Finset.mul_sum]]
    refine Ideal.sum_mem I (fun m hmS => ?_)
    have hrm : r ∈ Submodule.colon I {monomOf K (fun i => m i)} := hr m hmS
    have hmulI : r * monomOf K (fun i => m i) ∈ I := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hrm
      exact hrm
    have heq : r * MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.C (f.coeff m) * (r * monomOf K (fun i => m i)) := by
      rw [monomOf_eq_monomial]
      have hto : toFinsupp (fun i => m i) = m := by ext i; rfl
      rw [hto, ← mul_assoc, mul_comm (MvPolynomial.C (f.coeff m)) r, mul_assoc,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [heq]
    exact I.mul_mem_left _ hmulI
  have : r * f = r * fbad + r * (f - fbad) := by
    rw [← mul_add, add_sub_cancel]
  rw [this]
  exact I.add_mem hrfbad (I.mul_mem_left r hfdiff)

lemma assPrime_monomIdeal_structure {n : ℕ} {K : Type} [Field K]
    (B : Set (Fin n → ℕ)) (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P ∈ assSet (Ideal.span ((fun u => monomOf K u) '' B))) :
    ∃ (A : Finset (Fin n)) (u : Fin n → ℕ),
      P = monomPrime K A ∧
      monomOf K u ∉ Ideal.span ((fun w => monomOf K w) '' B) ∧
      P = Submodule.colon (Ideal.span ((fun w => monomOf K w) '' B)) {monomOf K u} := by
  let I := Ideal.span ((fun u => monomOf K u) '' B)
  obtain ⟨hPrime, f, hfP⟩ := (mem_assSet_iff I P).mp hP
  obtain ⟨A, hPA⟩ := assPrime_is_monomPrime B P hPrime f hfP
  let Sbad := badSupport I f
  have hSbad_ne : Sbad.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hfI : f ∈ I := by
      rw [mem_monomIdeal_iff]
      intro m hm
      by_contra hnin
      have hmS : m ∈ Sbad := (mem_badSupport I f m).mpr ⟨hm, by
        rw [monomOf_mem_monomIdeal_iff]
        exact hnin⟩
      rw [hempty] at hmS
      exact Finset.notMem_empty m hmS
    have h1P : (1 : MvPolynomial (Fin n) K) ∈ P := by
      rw [hfP, Submodule.mem_colon_singleton, one_smul]
      exact hfI
    exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  have hle : ∀ r : MvPolynomial (Fin n) K,
      (∀ m ∈ Sbad, r ∈ Submodule.colon I {monomOf K (fun i => m i)}) → r ∈ P := by
    intro r hr
    rw [hfP]
    exact forall_mem_colon_badSupport_mem B f r hr
  obtain ⟨m, hmS, hmle⟩ :=
    prime_finset_colon_exists I P hPrime Sbad hSbad_ne hle
  refine ⟨A, fun i => m i, hPA, ((mem_badSupport I f m).mp hmS).2, ?_⟩
  apply le_antisymm _ hmle
  rw [hPA]
  exact monomPrime_le_colon_of_mem_badSupport B A f (hPA ▸ hfP) m hmS

def polyStep {ι : Type*} [DecidableEq ι] (u : ι → ℕ) (j i : ι) : ι → ℕ :=
  fun k => u k + (if k = j then 1 else 0) - (if k = i then 1 else 0)

def isPolyBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (B : Set (ι → ℕ)) : Prop :=
  B.Nonempty ∧
  (∀ u ∈ B, ∑ i : ι, u i = d) ∧
  (∀ u ∈ B, ∀ v ∈ B, ∀ i : ι, v i < u i →
    ∃ j : ι, u j < v j ∧ polyStep u j i ∈ B)

def halfDist {ι : Type*} [Fintype ι] (a b : ι → ℕ) : ℕ :=
  ∑ r : ι, (a r - b r)

lemma halfDist_polyStep_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℕ) {i j : ι} (hi : v i < u i) (hj : u j < v j) :
    halfDist (polyStep u j i) v < halfDist u v := by
  have hij : j ≠ i := by
    intro h
    subst h
    omega
  unfold halfDist
  refine Finset.sum_lt_sum (fun r _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hrj : r = j
    · subst hrj
      simp [polyStep, hij]
      omega
    · by_cases hri : r = i
      · subst hri
        simp [polyStep, hrj]
        omega
      · simp [polyStep, hrj, hri]
  · have hij' : i ≠ j := hij.symm
    simp [polyStep, hij']
    omega

lemma polyStep_self {ι : Type*} [DecidableEq ι] (u : ι → ℕ) (i : ι) :
    polyStep u i i = u := by
  ext k
  unfold polyStep
  split_ifs <;> omega

lemma polyStep_add_left {ι : Type*} [DecidableEq ι] (w₁ w₂ : ι → ℕ) {c' c : ι}
    (hc : 0 < w₁ c) :
    polyStep w₁ c' c + w₂ = polyStep (w₁ + w₂) c' c := by
  ext k
  simp only [Pi.add_apply, polyStep]
  by_cases hkc : k = c
  · subst hkc
    by_cases hkc' : k = c'
    · subst hkc'; simp
    · simp [hkc']; omega
  · simp [hkc]
    omega

lemma polyStep_polyStep {ι : Type*} [DecidableEq ι] (u : ι → ℕ) {i c c' : ι}
    (hui : 0 < u i) (hci : c ≠ i) (hcc' : c' ≠ c) :
    polyStep (polyStep u c i) c' c = polyStep u c' i := by
  ext k
  unfold polyStep
  by_cases hkc : k = c
  · subst hkc
    have h1 : k ≠ i := hci
    have h2 : k ≠ c' := hcc'.symm
    simp [h1, h2]
  · by_cases hki : k = i
    · subst hki
      have h1 : k ≠ c := hci.symm
      by_cases hkc' : k = c'
      · subst hkc'
        simp [h1]
        omega
      · simp [h1, hkc']
    · simp [hkc, hki]

lemma isPolyBasis_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d₁ d₂ : ℕ} {B₁ B₂ : Set (ι → ℕ)}
    (h₁ : isPolyBasis d₁ B₁) (h₂ : isPolyBasis d₂ B₂) :
    isPolyBasis (d₁ + d₂) {w | ∃ u₁ ∈ B₁, ∃ u₂ ∈ B₂, w = u₁ + u₂} := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u₁, hu₁⟩ := h₁.1
    obtain ⟨u₂, hu₂⟩ := h₂.1
    exact ⟨u₁ + u₂, u₁, hu₁, u₂, hu₂, rfl⟩
  · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, h₁.2.1 u₁ hu₁, h₂.2.1 u₂ hu₂]
  · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩ i hi
    have hstep : ∀ (N : ℕ) (w₁ w₂ : ι → ℕ) (c : ι),
        w₁ ∈ B₁ → w₂ ∈ B₂ →
        halfDist w₁ v₁ + halfDist w₂ v₂ = N →
        w₁ + w₂ = polyStep (u₁ + u₂) c i →
        ∃ j : ι, (u₁ + u₂) j < (v₁ + v₂) j ∧
          polyStep (u₁ + u₂) j i ∈ {w | ∃ a ∈ B₁, ∃ b ∈ B₂, w = a + b} := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro w₁ w₂ c hw₁ hw₂ hN heq
        have hui : 0 < (u₁ + u₂) i := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
        by_cases hci : c = i
        · subst c
          rw [polyStep_self] at heq
          have hsum_lt : v₁ i + v₂ i < w₁ i + w₂ i := by
            have := congrFun heq i
            simp only [Pi.add_apply] at this hi
            omega
          by_cases h1lt : v₁ i < w₁ i
          · obtain ⟨c', hc'lt, hw₁'⟩ := h₁.2.2 w₁ hw₁ v₁ hv₁ i h1lt
            have hdist : halfDist (polyStep w₁ c' i) v₁ + halfDist w₂ v₂ < N := by
              rw [← hN]
              exact Nat.add_lt_add_right (halfDist_polyStep_lt w₁ v₁ h1lt hc'lt) _
            have heq' : polyStep w₁ c' i + w₂ = polyStep (u₁ + u₂) c' i := by
              rw [polyStep_add_left w₁ w₂ (Nat.lt_of_le_of_lt (Nat.zero_le _) h1lt), heq]
            exact ih _ hdist (polyStep w₁ c' i) w₂ c' hw₁' hw₂ rfl heq'
          · have h2lt : v₂ i < w₂ i := by omega
            obtain ⟨c', hc'lt, hw₂'⟩ := h₂.2.2 w₂ hw₂ v₂ hv₂ i h2lt
            have hdist : halfDist w₁ v₁ + halfDist (polyStep w₂ c' i) v₂ < N := by
              rw [← hN]
              exact Nat.add_lt_add_left (halfDist_polyStep_lt w₂ v₂ h2lt hc'lt) _
            have heq' : w₁ + polyStep w₂ c' i = polyStep (u₁ + u₂) c' i := by
              rw [add_comm w₁, polyStep_add_left w₂ w₁ (Nat.lt_of_le_of_lt (Nat.zero_le _) h2lt),
                add_comm w₂, heq]
            exact ih _ hdist w₁ (polyStep w₂ c' i) c' hw₁ hw₂' rfl heq'
        · by_cases huc : (u₁ + u₂) c < (v₁ + v₂) c
          · exact ⟨c, huc, w₁, hw₁, w₂, hw₂, heq.symm⟩
          · have hwc : (v₁ + v₂) c < (w₁ + w₂) c := by
              have hval := congrFun heq c
              simp only [polyStep, hci, ite_true, ite_false, Nat.sub_zero] at hval
              omega
            simp only [Pi.add_apply] at hwc
            by_cases h1lt : v₁ c < w₁ c
            · obtain ⟨c', hc'lt, hw₁'⟩ := h₁.2.2 w₁ hw₁ v₁ hv₁ c h1lt
              have hcc' : c' ≠ c := by
                intro h; subst h; omega
              have hdist : halfDist (polyStep w₁ c' c) v₁ + halfDist w₂ v₂ < N := by
                rw [← hN]
                exact Nat.add_lt_add_right (halfDist_polyStep_lt w₁ v₁ h1lt hc'lt) _
              have heq' : polyStep w₁ c' c + w₂ = polyStep (u₁ + u₂) c' i := by
                rw [polyStep_add_left w₁ w₂ (Nat.lt_of_le_of_lt (Nat.zero_le _) h1lt), heq,
                  polyStep_polyStep (u₁ + u₂) hui hci hcc']
              exact ih _ hdist (polyStep w₁ c' c) w₂ c' hw₁' hw₂ rfl heq'
            · have h2lt : v₂ c < w₂ c := by omega
              obtain ⟨c', hc'lt, hw₂'⟩ := h₂.2.2 w₂ hw₂ v₂ hv₂ c h2lt
              have hcc' : c' ≠ c := by
                intro h; subst h; omega
              have hdist : halfDist w₁ v₁ + halfDist (polyStep w₂ c' c) v₂ < N := by
                rw [← hN]
                exact Nat.add_lt_add_left (halfDist_polyStep_lt w₂ v₂ h2lt hc'lt) _
              have heq' : w₁ + polyStep w₂ c' c = polyStep (u₁ + u₂) c' i := by
                rw [add_comm w₁, polyStep_add_left w₂ w₁ (Nat.lt_of_le_of_lt (Nat.zero_le _) h2lt),
                  add_comm w₂, heq, polyStep_polyStep (u₁ + u₂) hui hci hcc']
              exact ih _ hdist w₁ (polyStep w₂ c' c) c' hw₁ hw₂' rfl heq'
    exact hstep (halfDist u₁ v₁ + halfDist u₂ v₂) u₁ u₂ i hu₁ hu₂ rfl (polyStep_self (u₁ + u₂) i).symm

lemma monomIdeal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (B₁ B₂ : Set (ι → ℕ)) :
    Ideal.span ((fun u => monomOf K u) '' B₁) * Ideal.span ((fun u => monomOf K u) '' B₂) =
      Ideal.span ((fun u => monomOf K u) '' {w | ∃ u₁ ∈ B₁, ∃ u₂ ∈ B₂, w = u₁ + u₂}) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_mul, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
    exact ⟨u₁ + u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, monomOf_add K u₁ u₂⟩
  · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
    exact ⟨monomOf K u₁, ⟨u₁, hu₁, rfl⟩, monomOf K u₂, ⟨u₂, hu₂, rfl⟩, (monomOf_add K u₁ u₂).symm⟩

lemma isPolyBasis_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] {d : ℕ} {B : Set (ι → ℕ)}
    (hB : isPolyBasis d B) (k : ℕ) :
    ∃ Bk : Set (ι → ℕ),
      isPolyBasis (k * d) Bk ∧
      (Ideal.span ((fun u => monomOf K u) '' B)) ^ k = Ideal.span ((fun u => monomOf K u) '' Bk) := by
  induction k with
  | zero =>
    refine ⟨{0}, ?_, ?_⟩
    · refine ⟨⟨0, Set.mem_singleton 0⟩, ?_, ?_⟩
      · intro u hu; rw [Set.mem_singleton_iff.mp hu]; simp
      · intro u hu v hv i hi
        rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at hi
        simp at hi
    · rw [pow_zero, Set.image_singleton, monomOf_zero, Ideal.span_singleton_one, Ideal.one_eq_top]
  | succ k ih =>
    obtain ⟨Bk, hBk, hI⟩ := ih
    refine ⟨{w | ∃ u₁ ∈ Bk, ∃ u₂ ∈ B, w = u₁ + u₂}, ?_, ?_⟩
    · have hadd := isPolyBasis_add hBk hB
      rwa [show k * d + d = (k + 1) * d by ring] at hadd
    · rw [pow_succ, hI, monomIdeal_mul]

lemma substHom_monomOf {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n)) (u : Fin n → ℕ) :
    substHom K L (monomOf K u) = monomOf K (fun i : {i : Fin n // i ∉ L} => u i.val) := by
  unfold substHom monomOf
  rw [map_prod]
  have h1 : ∀ i : Fin n,
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if h : j ∈ L then (1 : MvPolynomial {i : Fin n // i ∉ L} K) else MvPolynomial.X ⟨j, h⟩))
        (MvPolynomial.X i ^ u i) =
      if h : i ∈ L then 1 else MvPolynomial.X ⟨i, h⟩ ^ u i := by
    intro i
    rw [map_pow, MvPolynomial.eval₂Hom_X']
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ L)]
  have hL1 : (∏ x ∈ Finset.univ.filter (fun i : Fin n => i ∈ L),
      if h : x ∈ L then (1 : MvPolynomial {i : Fin n // i ∉ L} K) else MvPolynomial.X ⟨x, h⟩ ^ u x) = 1 := by
    refine Finset.prod_eq_one (fun x hx => ?_)
    have hxL : x ∈ L := (Finset.mem_filter.mp hx).2
    simp [hxL]
  rw [hL1, one_mul]
  refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
  · intro y _; exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
  · intro x hx
    have hxL : x ∉ L := (Finset.mem_filter.mp hx).2
    simp [hxL]

lemma substSet_monomIdeal {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n))
    (B : Set (Fin n → ℕ)) :
    substSet K L (Ideal.span ((fun u => monomOf K u) '' B)) =
      Ideal.span ((fun u => monomOf K u) ''
        ((fun (u : Fin n → ℕ) (i : {i : Fin n // i ∉ L}) => u i.val) '' B)) := by
  unfold substSet
  rw [Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨fun i => u i.val, ⟨u, hu, rfl⟩, (substHom_monomOf K L u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨monomOf K u, ⟨u, hu, rfl⟩, substHom_monomOf K L u⟩

lemma sum_subtype_not_mem {n : ℕ} (L : Finset (Fin n)) (u : Fin n → ℕ) :
    (∑ i : {i : Fin n // i ∉ L}, u i.val) + (∑ i ∈ L, u i) = ∑ i : Fin n, u i := by
  have h1 : (∑ i : {i : Fin n // i ∉ L}, u i.val) =
      ∑ x ∈ Finset.univ.filter (fun i : Fin n => i ∉ L), u x := by
    refine Finset.sum_bij (fun (i : {i : Fin n // i ∉ L}) _ => i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2 : (∑ i ∈ L, u i) = ∑ x ∈ Finset.univ.filter (fun i : Fin n => i ∈ L), u x := by
    congr 1
    ext x
    simp
  rw [h1, h2, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ L) u

lemma isPolyBasis_substSet {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n))
    {d : ℕ} {B : Set (Fin n → ℕ)} (hB : isPolyBasis d B) :
    ∃ (d' : ℕ) (B' : Set ({i : Fin n // i ∉ L} → ℕ)),
      isPolyBasis d' B' ∧
      substSet K L (Ideal.span ((fun u => monomOf K u) '' B)) =
        Ideal.span ((fun u => monomOf K u) '' B') := by
  classical
  let Svals : Finset ℕ := (Finset.range (d + 1)).filter (fun m => ∃ u ∈ B, ∑ j ∈ L, u j = m)
  have hSvals_ne : Svals.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hB.1
    refine ⟨∑ j ∈ L, u₀ j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u₀, hu₀, rfl⟩⟩
    have hle : ∑ j ∈ L, u₀ j ≤ ∑ j : Fin n, u₀ j :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [hB.2.1 u₀ hu₀] at hle
    omega
  let M : ℕ := Svals.max' hSvals_ne
  have hM_mem : M ∈ Svals := Finset.max'_mem Svals hSvals_ne
  have hM_ex : ∃ u ∈ B, ∑ j ∈ L, u j = M := (Finset.mem_filter.mp hM_mem).2
  have hM_max : ∀ u ∈ B, ∑ j ∈ L, u j ≤ M := by
    intro u hu
    have hle : ∑ j ∈ L, u j ≤ d := by
      rw [← hB.2.1 u hu]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmem : ∑ j ∈ L, u j ∈ Svals :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), u, hu, rfl⟩
    exact Finset.le_max' Svals _ hmem
  let Bmax : Set (Fin n → ℕ) := {u ∈ B | ∑ j ∈ L, u j = M}
  let proj : (Fin n → ℕ) → ({i : Fin n // i ∉ L} → ℕ) := fun u i => u i.val
  let B' : Set ({i : Fin n // i ∉ L} → ℕ) := proj '' Bmax
  refine ⟨d - M, B', ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨u₀, hu₀, hsum₀⟩ := hM_ex
    exact ⟨proj u₀, u₀, ⟨hu₀, hsum₀⟩, rfl⟩
  · rintro _ ⟨u, ⟨huB, huM⟩, rfl⟩
    dsimp only [proj]
    have hsum := sum_subtype_not_mem L u
    rw [huM, hB.2.1 u huB] at hsum
    omega
  · rintro _ ⟨u, ⟨huB, huM⟩, rfl⟩ _ ⟨v, ⟨hvB, _⟩, rfl⟩ i hi
    obtain ⟨j, hjlt, hwB⟩ := hB.2.2 u huB v hvB i.val hi
    have hjnotL : j ∉ L := by
      intro hjL
      have hsumw : ∑ r ∈ L, polyStep u j i.val r = M + 1 := by
        have hstep : ∀ r ∈ L, polyStep u j i.val r = u r + (if r = j then 1 else 0) := by
          intro r hrL
          have hri : r ≠ i.val := fun h => i.property (h ▸ hrL)
          simp [polyStep, hri]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, huM, Finset.sum_ite_eq',
          ite_eq_left hjL]
      have hle := hM_max _ hwB
      omega
    have hsumw : ∑ r ∈ L, polyStep u j i.val r = M := by
      have hstep : ∀ r ∈ L, polyStep u j i.val r = u r := by
        intro r hrL
        have hri : r ≠ i.val := fun h => i.property (h ▸ hrL)
        have hrj : r ≠ j := fun h => hjnotL (h ▸ hrL)
        simp [polyStep, hri, hrj]
      rw [Finset.sum_congr rfl hstep, huM]
    refine ⟨⟨j, hjnotL⟩, hjlt, polyStep u j i.val, ⟨hwB, hsumw⟩, ?_⟩
    ext k
    simp only [proj, polyStep]
    have hkj : (k.val = j) ↔ (k = ⟨j, hjnotL⟩) := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    have hki : (k.val = i.val) ↔ (k = i) := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp [hkj, hki]
  · rw [substSet_monomIdeal]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨v, hvB, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, monomOf_mem_monomIdeal_iff]
      have hex_min : ∃ m : ℕ, ∃ u ∈ Bmax, halfDist (proj u) (proj v) = m := by
        obtain ⟨u₀, hu₀, hu₀M⟩ := hM_ex
        exact ⟨halfDist (proj u₀) (proj v), u₀, ⟨hu₀, hu₀M⟩, rfl⟩
      obtain ⟨u, ⟨huB, huM⟩, hu_dist⟩ := Nat.find_spec hex_min
      have hm0 : Nat.find hex_min = 0 := by
        by_contra hpos
        have hpos' : 0 < ∑ r : {r : Fin n // r ∉ L}, (u r.val - v r.val) := by
          change 0 < halfDist (proj u) (proj v)
          rw [hu_dist]
          exact Nat.pos_of_ne_zero hpos
        have hex_i : ∃ i : {r : Fin n // r ∉ L}, v i.val < u i.val := by
          by_contra hall
          push Not at hall
          have hzero : (∑ r : {r : Fin n // r ∉ L}, (u r.val - v r.val)) = 0 :=
            Finset.sum_eq_zero (fun r _ => Nat.sub_eq_zero_of_le (hall r))
          omega
        obtain ⟨i, hi⟩ := hex_i
        obtain ⟨j, hjlt, hwB⟩ := hB.2.2 u huB v hvB i.val hi
        have hjnotL : j ∉ L := by
          intro hjL
          have hsumw : ∑ r ∈ L, polyStep u j i.val r = M + 1 := by
            have hstep : ∀ r ∈ L, polyStep u j i.val r = u r + (if r = j then 1 else 0) := by
              intro r hrL
              have hri : r ≠ i.val := fun h => i.property (h ▸ hrL)
              simp [polyStep, hri]
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, huM, Finset.sum_ite_eq',
              ite_eq_left hjL]
          have hle := hM_max _ hwB
          omega
        have hsumw : ∑ r ∈ L, polyStep u j i.val r = M := by
          have hstep : ∀ r ∈ L, polyStep u j i.val r = u r := by
            intro r hrL
            have hri : r ≠ i.val := fun h => i.property (h ▸ hrL)
            have hrj : r ≠ j := fun h => hjnotL (h ▸ hrL)
            simp [polyStep, hri, hrj]
          rw [Finset.sum_congr rfl hstep, huM]
        have hproj_eq : proj (polyStep u j i.val) = polyStep (proj u) ⟨j, hjnotL⟩ i := by
          ext k
          simp only [proj, polyStep]
          have hkj : (k.val = j) ↔ (k = ⟨j, hjnotL⟩) := by
            constructor
            · intro h; exact Subtype.ext h
            · intro h; exact congrArg Subtype.val h
          have hki : (k.val = i.val) ↔ (k = i) := by
            constructor
            · intro h; exact Subtype.ext h
            · intro h; exact congrArg Subtype.val h
          simp [hkj, hki]
        have hlt : halfDist (proj (polyStep u j i.val)) (proj v) < Nat.find hex_min := by
          rw [hproj_eq, ← hu_dist]
          exact halfDist_polyStep_lt (proj u) (proj v) hi hjlt
        exact Nat.find_min hex_min hlt ⟨polyStep u j i.val, ⟨hwB, hsumw⟩, rfl⟩
      refine ⟨proj u, ⟨u, ⟨huB, huM⟩, rfl⟩, fun i => ?_⟩
      dsimp only [proj]
      have h0 : ∑ r : {r : Fin n // r ∉ L}, (u r.val - v r.val) = 0 := by
        change halfDist (proj u) (proj v) = 0
        rw [hu_dist, hm0]
      have hi0 : u i.val - v i.val = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      omega
    · refine Ideal.span_mono (Set.image_mono (Set.image_mono ?_))
      intro u hu
      exact hu.1

lemma degree_lt_of_max_colon {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] {D : ℕ} {B : Set (ι → ℕ)}
    (hB : isPolyBasis D B) {u : ι → ℕ}
    (hu : monomOf K u ∉ Ideal.span ((fun w => monomOf K w) '' B))
    (hX : ∀ i : ι, (MvPolynomial.X i : MvPolynomial ι K) * monomOf K u ∈
      Ideal.span ((fun w => monomOf K w) '' B)) :
    ∑ i : ι, u i < D := by
  classical
  by_contra hge
  push Not at hge
  have hex_min : ∃ m : ℕ, ∃ v ∈ B, halfDist v u = m := by
    obtain ⟨v₀, hv₀⟩ := hB.1
    exact ⟨halfDist v₀ u, v₀, hv₀, rfl⟩
  obtain ⟨v, hvB, hv_dist⟩ := Nat.find_spec hex_min
  have hm0_pos : 0 < Nat.find hex_min := by
    by_contra h0
    have h0' : halfDist v u = 0 := by omega
    have hle : ∀ i : ι, v i ≤ u i := by
      intro i
      have hi0 : v i - u i = 0 :=
        (Finset.sum_eq_zero_iff.mp h0') i (Finset.mem_univ i)
      omega
    exact hu ((monomOf_mem_monomIdeal_iff B u).mpr ⟨v, hvB, hle⟩)
  have hex_i : ∃ i : ι, u i < v i := by
    by_contra hall
    push Not at hall
    have h0 : halfDist v u = 0 :=
      Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (hall i))
    omega
  obtain ⟨i, hi⟩ := hex_i
  have hex_k : ∃ k : ι, v k < u k := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ r : ι, u r < ∑ r : ι, v r :=
      Finset.sum_lt_sum (fun r _ => hall r) ⟨i, Finset.mem_univ i, hi⟩
    rw [hB.2.1 v hvB] at hsum_lt
    omega
  obtain ⟨k, hk⟩ := hex_k
  have hik : i ≠ k := by
    intro h; subst h; omega
  have hXk := hX k
  rw [X_mul_monomOf, monomOf_mem_monomIdeal_iff] at hXk
  obtain ⟨w, hwB, hwle⟩ := hXk
  have hwi : w i < v i := by
    have := hwle i
    simp only [ite_eq_right hik] at this
    omega
  obtain ⟨j, hjlt, hv'B⟩ := hB.2.2 v hvB w hwB i hwi
  have hvju : v j < u j := by
    by_cases hjk : j = k
    · subst hjk; exact hk
    · have := hwle j
      simp only [ite_eq_right hjk, add_zero] at this
      omega
  have hdist_lt : halfDist (polyStep v j i) u < Nat.find hex_min := by
    rw [← hv_dist]
    exact halfDist_polyStep_lt v u hi hvju
  exact Nat.find_min hex_min hdist_lt ⟨polyStep v j i, hv'B, rfl⟩

theorem solution : Audit.A2185.claim_3 := by
  intro n K _ I hI P k _ hP
  classical
  obtain ⟨d, B, hBne, hBdeg, hBex, hIeq⟩ := hI
  have hB : isPolyBasis d B := ⟨hBne, hBdeg, hBex⟩
  obtain ⟨Bk, hBk, hIk⟩ := isPolyBasis_pow (K := K) hB k
  obtain ⟨Bk1, hBk1, hIk1⟩ := isPolyBasis_pow (K := K) hB (k + 1)
  rw [hIeq, hIk] at hP
  obtain ⟨A, u, hPA, hu_not, hu_col⟩ := assPrime_monomIdeal_structure Bk P hP
  let L : Finset (Fin n) := Finset.univ \ A
  have hnotL : ∀ i : Fin n, i ∉ L ↔ i ∈ A := by
    intro i
    simp [L]
  obtain ⟨d', BJ, hBJ, hJeq⟩ := isPolyBasis_substSet K L hB
  let J := substSet K L I
  have hJeq' : J = Ideal.span ((fun w => monomOf K w) '' BJ) := by
    simp only [J, hIeq, hJeq]
  obtain ⟨BJk, hBJk, hJk_eq⟩ := isPolyBasis_pow (K := K) hBJ k
  obtain ⟨BJk1, hBJk1, hJk1_eq⟩ := isPolyBasis_pow (K := K) hBJ (k + 1)
  have hJk_subst : J ^ k = substSet K L (I ^ k) := by
    simp only [J, substSet, Ideal.map_pow]
  have hJk1_subst : J ^ (k + 1) = substSet K L (I ^ (k + 1)) := by
    simp only [J, substSet, Ideal.map_pow]
  let uA : {i : Fin n // i ∉ L} → ℕ := fun i => u i.val
  have huA_not : monomOf K uA ∉ Ideal.span ((fun w => monomOf K w) '' BJk) := by
    rw [← hJk_eq, ← hJeq', hJk_subst, hIeq, hIk, substSet_monomIdeal, monomOf_mem_monomIdeal_iff]
    rintro ⟨_, ⟨w, hwBk, rfl⟩, hwle⟩
    let m : Fin n → ℕ := fun i => if i ∈ A then 0 else w i
    have hm_notP : monomOf K m ∉ P := by
      rw [hPA, monomPrime, monomOf_mem_monomPrimeOn_iff]
      rintro ⟨i, hiA, hpos⟩
      simp [m, hiA] at hpos
    have hm_in_col : monomOf K m ∈ Submodule.colon (Ideal.span ((fun w => monomOf K w) '' Bk)) {monomOf K u} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, ← monomOf_add, monomOf_mem_monomIdeal_iff]
      refine ⟨w, hwBk, fun i => ?_⟩
      by_cases hiA : i ∈ A
      · have hiL : i ∉ L := (hnotL i).mpr hiA
        have h1 := hwle ⟨i, hiL⟩
        simp only [uA, Pi.add_apply, m, ite_eq_left hiA, zero_add] at h1 ⊢
        exact h1
      · simp only [Pi.add_apply, m, ite_eq_right hiA]
        exact Nat.le_add_right _ _
    exact hm_notP (hu_col.symm ▸ hm_in_col)
  have huA_X : ∀ i : {i : Fin n // i ∉ L},
      (MvPolynomial.X i : MvPolynomial {i : Fin n // i ∉ L} K) * monomOf K uA ∈
        Ideal.span ((fun w => monomOf K w) '' BJk) := by
    intro i
    rw [← hJk_eq, ← hJeq', hJk_subst, hIeq, hIk]
    have hiA : i.val ∈ A := (hnotL i.val).mp i.property
    have hXiP : (MvPolynomial.X i.val : MvPolynomial (Fin n) K) ∈ P := by
      rw [hPA]
      exact Ideal.subset_span ⟨i.val, hiA, rfl⟩
    have hXiu : MvPolynomial.X i.val * monomOf K u ∈ Ideal.span ((fun w => monomOf K w) '' Bk) := by
      have h1 : (MvPolynomial.X i.val : MvPolynomial (Fin n) K) ∈
          Submodule.colon (Ideal.span ((fun w => monomOf K w) '' Bk)) {monomOf K u} := hu_col ▸ hXiP
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at h1
      exact h1
    have hmap : substHom K L (MvPolynomial.X i.val * monomOf K u) ∈
        substSet K L (Ideal.span ((fun w => monomOf K w) '' Bk)) :=
      Ideal.mem_map_of_mem (substHom K L) hXiu
    rw [map_mul, substHom_monomOf] at hmap
    have hXi_map : substHom K L (MvPolynomial.X i.val) = MvPolynomial.X i := by
      simp [substHom, i.property]
    rwa [hXi_map] at hmap
  have hdeg_lt : ∑ i : {i : Fin n // i ∉ L}, uA i < k * d' :=
    degree_lt_of_max_colon hBJk huA_not huA_X
  obtain ⟨wJ, hwJ⟩ := hBJ.1
  let vA : {i : Fin n // i ∉ L} → ℕ := uA + wJ
  have hvA_deg : ∑ i : {i : Fin n // i ∉ L}, vA i < (k + 1) * d' := by
    have : ∑ i : {i : Fin n // i ∉ L}, vA i =
        (∑ i : {i : Fin n // i ∉ L}, uA i) + (∑ i : {i : Fin n // i ∉ L}, wJ i) := by
      simp [vA, Finset.sum_add_distrib]
    rw [this, hBJ.2.1 wJ hwJ]
    linarith
  have hvA_not : monomOf K vA ∉ J ^ (k + 1) := by
    rw [hJeq', hJk1_eq, monomOf_mem_monomIdeal_iff]
    rintro ⟨t, htBJk1, htle⟩
    have hsum_le : ∑ i : {i : Fin n // i ∉ L}, t i ≤ ∑ i : {i : Fin n // i ∉ L}, vA i :=
      Finset.sum_le_sum (fun i _ => htle i)
    rw [hBJk1.2.1 t htBJk1] at hsum_le
    omega
  have hvA_X : ∀ i : {i : Fin n // i ∉ L},
      (MvPolynomial.X i : MvPolynomial {i : Fin n // i ∉ L} K) * monomOf K vA ∈ J ^ (k + 1) := by
    intro i
    have h1 : MvPolynomial.X i * monomOf K uA ∈ J ^ k := by
      rw [hJeq', hJk_eq]
      exact huA_X i
    have h2 : monomOf K wJ ∈ J := by
      rw [hJeq']
      exact Ideal.subset_span ⟨wJ, hwJ, rfl⟩
    have hmul : (MvPolynomial.X i * monomOf K uA) * monomOf K wJ ∈ J ^ k * J :=
      Ideal.mul_mem_mul h1 h2
    rw [← pow_succ] at hmul
    rwa [mul_assoc, ← monomOf_add] at hmul
  let v : Fin n → ℕ := fun i =>
    if h : i ∈ A then vA ⟨i, (hnotL i).mpr h⟩ else (k + 1) * d
  have hv_col : P = Submodule.colon (I ^ (k + 1)) {monomOf K v} := by
    rw [hPA]
    apply le_antisymm
    · unfold monomPrime monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hiA, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X_mul_monomOf,
        hIeq, hIk1, monomOf_mem_monomIdeal_iff]
      let i' : {r : Fin n // r ∉ L} := ⟨i, (hnotL i).mpr hiA⟩
      have hXi' := hvA_X i'
      rw [hJk1_subst, hIeq, hIk1, substSet_monomIdeal, X_mul_monomOf,
        monomOf_mem_monomIdeal_iff] at hXi'
      obtain ⟨_, ⟨t, htBk1, rfl⟩, htle⟩ := hXi'
      refine ⟨t, htBk1, fun r => ?_⟩
      by_cases hrA : r ∈ A
      · let r' : {s : Fin n // s ∉ L} := ⟨r, (hnotL r).mpr hrA⟩
        have h1 := htle r'
        have hri : (r' = i') ↔ (r = i) := by
          constructor
          · intro h; exact congrArg Subtype.val h
          · intro h; exact Subtype.ext h
        simp only [v, dite_eq_left hrA, hri] at h1 ⊢
        exact h1
      · simp only [v, dite_eq_right hrA]
        have htr : t r ≤ ∑ s : Fin n, t s :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [hBk1.2.1 t htBk1] at htr
        exact le_trans htr (Nat.le_add_right _ _)
    · intro f hf
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
      rw [monomPrime, mem_monomPrimeOn_iff]
      intro m hm
      by_contra hnone
      push Not at hnone
      have hm_zero : ∀ i ∈ A, m i = 0 := fun i hiA => Nat.eq_zero_of_le_zero (hnone i hiA)
      have hsupp : toFinsupp v + m ∈ (monomOf K v * f).support := by
        rw [MvPolynomial.mem_support_iff, monom_mul_support_shift]
        exact MvPolynomial.mem_support_iff.mp hm
      have hvf : monomOf K v * f ∈ Ideal.span ((fun w => monomOf K w) '' Bk1) := by
        rw [mul_comm, ← hIk1, ← hIeq]
        exact hf
      have hmonom_in : monomOf K (fun r => (toFinsupp v + m) r) ∈ I ^ (k + 1) := by
        rw [hIeq, hIk1, monomOf_mem_monomIdeal_iff]
        exact (mem_monomIdeal_iff Bk1 (monomOf K v * f)).mp hvf _ hsupp
      have hmap : substHom K L (monomOf K (fun r => (toFinsupp v + m) r)) ∈ J ^ (k + 1) := by
        rw [hJk1_subst]
        exact Ideal.mem_map_of_mem (substHom K L) hmonom_in
      rw [substHom_monomOf] at hmap
      have hv_eq : (fun i : {i : Fin n // i ∉ L} => (toFinsupp v + m) i.val) = vA := by
        ext i
        have hiA : i.val ∈ A := (hnotL i.val).mp i.property
        simp [toFinsupp_apply, v, dite_eq_left hiA, hm_zero i.val hiA]
      rw [hv_eq] at hmap
      exact hvA_not hmap
  rw [mem_assSet_iff]
  refine ⟨?_, monomOf K v, hv_col⟩
  rw [hPA]
  exact monomPrimeOn_isPrime K A

end Sub.S6190
