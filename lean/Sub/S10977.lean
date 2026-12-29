import Mathlib
import Audit.A2185

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10977

open Audit.A2185 MvPolynomial
variable {n : ℕ} {K : Type} [Field K] {d : ℕ} {a : Fin n → ℕ} {A : Finset (Fin n)}

def veSize (a : Fin n → ℕ) (u : Fin n →₀ ℕ) := ∑ i, min (u i) (a i)

theorem veMem (f : MvPolynomial (Fin n) K) :
    f ∈ veroneseIdeal K d a ↔ ∀ u ∈ f.support, d ≤ veSize a u := by
  let S : Set (Fin n →₀ ℕ) := {v | (∀ i, v i ≤ a i) ∧ Finsupp.degree v = d}
  have mon (v : Fin n →₀ ℕ) : monomial v (1 : K) = monomOf K (fun i => v i) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  have generators : {p | ∃ u : Fin n → ℕ, (∀ i, u i ≤ a i) ∧
      (∑ i, u i = d) ∧ p = monomOf K u} = (fun v => monomial v (1 : K)) '' S := by
    ext p
    constructor
    · rintro ⟨u, h, hd, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, ?_⟩
      · simpa [S, Finsupp.degree_eq_sum] using And.intro h hd
      · simpa using mon (Finsupp.equivFunOnFinite.symm u)
    · rintro ⟨v, ⟨h, hd⟩, rfl⟩
      exact ⟨(fun i => v i), h, (Finsupp.degree_eq_sum v).symm.trans hd, mon v⟩
  rw [veroneseIdeal, veroneseIdealOn, generators, mem_ideal_span_monomial_image]
  refine forall₂_congr fun u _ => ?_
  constructor
  · rintro ⟨v, ⟨ha, hd⟩, hv⟩
    exact hd.symm.le.trans ((Finsupp.degree_eq_sum v).le.trans
      (Finset.sum_le_sum fun i _ => le_min (hv i) (ha i)))
  · intro h
    let b := Finsupp.equivFunOnFinite.symm (fun i => min (u i) (a i))
    have hb : d ≤ Finsupp.degree b := by
      simpa [b, Finsupp.degree_eq_sum, veSize] using h
    obtain ⟨v, hv, hd⟩ := Finsupp.exists_le_degree_eq b d hb
    have bound (i) : v i ≤ min (u i) (a i) := by simpa [b] using hv i
    exact ⟨v, ⟨(fun i => (bound i).trans (min_le_right _ _)), hd⟩,
      Finsupp.le_def.mpr (fun i => (bound i).trans (min_le_left _ _))⟩

theorem vePrime (K : Type) [Field K] (A : Finset (Fin n)) : (monomPrime K A).IsPrime :=
  MvPolynomial.span_X_image_isPrime (R := K) (A : Set (Fin n))

theorem veOn (A : Finset (Fin n)) (f : MvPolynomial (Fin n) K) :
    f ∈ monomPrime K A ↔ ∀ u ∈ f.support, ∃ i ∈ A, 0 < u i := by
  simpa only [Finset.mem_coe, Nat.pos_iff_ne_zero, monomPrime, monomPrimeOn] using
    (MvPolynomial.mem_ideal_span_X_image (x := f) (s := (A : Set (Fin n))))

theorem veNec (hc : cond8 d a) (u : Fin n →₀ ℕ) (hu : veSize a u < d)
    (hs : ∀ i ∉ A, a i ≤ u i) (ht : ∀ i ∈ A, d ≤ veSize a (Finsupp.single i 1 + u)) :
    d - 1 + A.card ≤ ∑ i, a i ∧ ∑ i ∈ Finset.univ \ A, a i ≤ d - 1 := by
  have hall : (∑ i ∈ Finset.univ \ A, a i) ≤ veSize a u := by
    calc
      _ = ∑ i ∈ Finset.univ \ A, min (u i) (a i) :=
        Finset.sum_congr rfl fun i hi => (min_eq_right (hs i (Finset.mem_sdiff.mp hi).2)).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have ha : A.Nonempty := by
    by_contra! h
    rw [h, Finset.sdiff_empty] at hall
    exact (not_lt.mpr hall) (hu.trans hc.1)
  have hstep (i : Fin n) (hi : i ∈ A) :
      d ≤ veSize a u + (if u i < a i then 1 else 0) := by
    apply (ht i hi).trans
    calc
      _ ≤ ∑ j, (min (u j) (a j) + if i = j then (if u i < a i then 1 else 0) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst j
          simp only [ite_true]
          split <;> omega
        · simp [hij]
      _ = _ := by simp [Finset.sum_add_distrib, veSize]
  have hstrict (i : Fin n) (hi : i ∈ A) : u i < a i := by
    by_contra h
    have h' := hstep i hi
    simp [h] at h'
    exact hu.not_ge h'
  obtain ⟨i, hi⟩ := ha
  have he := hstep i hi
  rw [ite_eq_left (hstrict i hi)] at he
  have hd : d - 1 = veSize a u := by omega
  rw [hd]
  refine ⟨?_, hall⟩
  have hcard : (∑ i : Fin n, if i ∈ A then 1 else 0 : ℕ) = A.card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext j
    simp
  rw [← hcard, veSize, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split
  · next hj => exact Nat.succ_le_of_lt ((min_le_left _ _).trans_lt (hstrict j hj))
  · exact (Nat.add_zero _).le.trans (min_le_right _ _)

theorem veBoxPick (b c : Fin n → ℕ) (m : ℕ) (hbc : ∀ i, b i ≤ c i)
    (hb : (∑ i, b i) ≤ m) (hc : m ≤ ∑ i, c i) :
    ∃ v : Fin n → ℕ, (∀ i, b i ≤ v i ∧ v i ≤ c i) ∧ (∑ i, v i) = m := by
  induction m, hb using Nat.le_induction with
  | base => exact ⟨b, fun i => ⟨le_rfl, hbc i⟩, rfl⟩
  | succ m _ ih =>
    obtain ⟨v, hv, hm⟩ := ih ((Nat.le_succ m).trans hc)
    have hlt : (∑ i, v i) < ∑ i, c i := by rw [hm]; exact hc
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    refine ⟨fun j => v j + if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [ite_true]
        exact ⟨(hv i).1.trans (Nat.le_succ _), hi⟩
      · simpa [hj] using hv j
    · simp [Finset.sum_add_distrib, hm]

theorem veSuff (hc : cond8 d a) (h₁ : d - 1 + A.card ≤ ∑ i, a i)
    (h₂ : ∑ i ∈ Finset.univ \ A, a i ≤ d - 1) :
    ∃ u : Fin n →₀ ℕ, ∀ w : Fin n →₀ ℕ,
      d ≤ veSize a (w + u) ↔ ∃ i ∈ A, 0 < w i := by
  let b (i : Fin n) := if i ∉ A then a i else 0
  let c (i : Fin n) := if i ∈ A then a i - 1 else a i
  have hbc (i : Fin n) : b i ≤ c i := by
    by_cases hi : i ∈ A <;> simp [b, c, hi]
  have hb : (∑ i, b i) ≤ d - 1 := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter] at h₂
    exact h₂
  have hcap : (∑ i, c i) + A.card = ∑ i, a i := by
    have hcard : (∑ i : Fin n, if i ∈ A then 1 else 0 : ℕ) = A.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp
    rw [← hcard, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := hc.2.2 i
    unfold c
    split <;> omega
  obtain ⟨v, hv, hsum⟩ := veBoxPick b c (d-1) hbc hb (by omega)
  let u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm v
  have he (i : Fin n) : u i = v i := Finsupp.equivFunOnFinite_symm_apply_apply _ _
  have ha (i : Fin n) (hi : i ∈ A) : v i < a i := by
    have h := (hv i).2
    simp only [c, hi, ite_true] at h
    have hpos := hc.2.2 i
    omega
  have ho (i : Fin n) (hi : i ∉ A) : v i = a i := by
    have h := hv i
    simp only [b, c, hi, not_false_eq_true, ite_true, ite_false] at h
    exact le_antisymm h.2 h.1
  have hd := hc.2.1
  refine ⟨u, fun w => ?_⟩
  constructor
  · intro h
    by_contra! hzero
    have hvw : veSize a (w+u) = ∑ i, v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finsupp.add_apply, he]
      by_cases hi : i ∈ A
      · have hi0 := hzero i hi
        have hi1 := ha i hi
        omega
      · rw [ho i hi]
        omega
    omega
  · rintro ⟨i, hi, hp⟩
    have hlt : (∑ j, v j) < veSize a (w+u) := by
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, ?_⟩
      · intro j _
        rw [Finsupp.add_apply, he]
        by_cases hj : j ∈ A
        · have hj' := ha j hj
          omega
        · rw [ho j hj]
          omega
      · rw [Finsupp.add_apply, he]
        have hi' := ha i hi
        omega
    omega

theorem vePow (K : Type) [Field K] (k : ℕ) (hk : 1 ≤ k) :
    veroneseIdeal K d a ^ k = veroneseIdeal K (k*d) (fun i => k*a i) := by
  have mon (u v : Fin n → ℕ) :
      monomOf K u * monomOf K v = monomOf K (fun i => u i + v i) := by
    simp only [monomOf, pow_add, Finset.prod_mul_distrib]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ, ih]
    unfold veroneseIdeal veroneseIdealOn
    rw [Ideal.span_mul_span]
    apply congrArg Ideal.span
    ext f
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨u, hu, hd, rfl⟩, _, ⟨v, hv, he, rfl⟩, rfl⟩
      refine ⟨(fun i => u i + v i), ?_, ?_, mon u v⟩
      · intro i
        simpa only [add_mul, one_mul] using Nat.add_le_add (hu i) (hv i)
      · rw [Finset.sum_add_distrib, hd, he, Nat.succ_mul]
    · rintro ⟨u, hu, hd, rfl⟩
      let b (i : Fin n) := u i - k * a i
      let c (i : Fin n) := min (u i) (a i)
      have hbc (i : Fin n) : b i ≤ c i := by
        apply le_min (Nat.sub_le _ _)
        rw [Nat.sub_le_iff_le_add', ← Nat.succ_mul]
        exact hu i
      have hb : (∑ i, b i) ≤ d := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
        rw [Finset.mul_sum, ← hd]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold b
        rw [Nat.mul_sub, Nat.sub_le_iff_le_add, Nat.succ_mul, mul_left_comm (k+1) k,
          add_comm (k * u i)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left k (hu i)) _
      have hc : d ≤ ∑ i, c i := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
        rw [Finset.mul_sum, ← hd]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold c
        rw [← Nat.mul_min_mul_left]
        exact le_min (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (hu i)
      obtain ⟨v, hv, he⟩ := veBoxPick b c d hbc hb hc
      have hvu (i) : v i ≤ u i := (hv i).2.trans (min_le_left _ _)
      let w (i : Fin n) := u i - v i
      have hw (i) : w i ≤ k * a i := by
        apply Nat.sub_le_iff_le_add.mpr
        exact Nat.sub_le_iff_le_add'.mp (hv i).1
      have hw' : ∑ i, w i = k*d := by
        unfold w
        rw [Finset.sum_tsub_distrib _ (fun i _ => hvu i), hd, he, Nat.succ_mul, Nat.add_sub_cancel]
      refine ⟨monomOf K w, ⟨w, hw, hw', rfl⟩, monomOf K v,
        ⟨v, (fun i => (hv i).2.trans (min_le_right _ _)), he, rfl⟩, ?_⟩
      rw [mon]
      exact congrArg (monomOf K) (funext fun i => Nat.sub_add_cancel (hvu i))

theorem veExact {P : Ideal (MvPolynomial (Fin n) K)} (hA : ∀ i, X i ∈ P ↔ i ∈ A)
    (g : MvPolynomial (Fin n) K) (hg : ∀ f, f ∈ P ↔ f * g ∈ veroneseIdeal K d a)
    (hs : ∀ u ∈ g.support, ∀ i ∉ A, a i ≤ u i)
    (hne : g ∉ veroneseIdeal K d a) : P = monomPrime K A := by
  classical
  have hsub : monomPrime K A ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (hA i).mpr hi
  have splitPoly (p : MvPolynomial (Fin n) K) (Q : (Fin n →₀ ℕ) → Prop) :
      ∃ p₁ p₀ : MvPolynomial (Fin n) K, p₁ + p₀ = p ∧
        (∀ u ∈ p₁.support, Q u) ∧ (∀ u ∈ p₀.support, u ∈ p.support ∧ ¬ Q u) := by
    let t (u : Fin n →₀ ℕ) := monomial u (p.coeff u)
    have h (S : Finset (Fin n →₀ ℕ)) : (∑ u ∈ S, t u).support ⊆ S := by
      intro u hu
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
      have he : u = w := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset huw)
      exact he.symm ▸ hw
    refine ⟨∑ u ∈ p.support.filter Q, t u, ∑ u ∈ p.support.filter (fun w => ¬ Q w), t u,
      ?_, fun u hu => (Finset.mem_filter.mp (h _ hu)).2,
      fun u hu => Finset.mem_filter.mp (h _ hu)⟩
    rw [Finset.sum_filter_add_sum_filter_not]
    exact MvPolynomial.support_sum_monomial_coeff p
  obtain ⟨g₁,g₀,eg,hg₁,hg₀⟩ := splitPoly g (fun u => d ≤ veSize a u)
  have gi : g₁ ∈ veroneseIdeal K d a := (veMem g₁).mpr hg₁
  have gn : g₀ ≠ 0 := by
    intro hz
    apply hne
    simpa only [← eg, hz, add_zero] using gi
  refine le_antisymm ?_ hsub
  intro f hf
  obtain ⟨f₁,f₀,ef,hf₁,hf₀⟩ := splitPoly f (fun u => ∃ i ∈ A, 0 < u i)
  have fi : f₁ ∈ monomPrime K A := (veOn A f₁).mpr hf₁
  have fp : f₀ ∈ P := by
    have h := P.sub_mem hf (hsub fi)
    rwa [← ef, add_sub_cancel_left] at h
  have fg : f₀ * g₀ ∈ veroneseIdeal K d a := by
    have h := (veroneseIdeal K d a).sub_mem ((hg f₀).mp fp)
      ((veroneseIdeal K d a).mul_mem_left f₀ gi)
    rwa [← eg, mul_add, add_sub_cancel_left] at h
  have hz : f₀ * g₀ = 0 := by
    by_contra h
    obtain ⟨w, hw⟩ := MvPolynomial.support_nonempty.mpr h
    have hw' := (veMem _).mp fg w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f₀ g₀ hw)
    have hv' := hg₀ v hv
    apply hv'.2
    have eq : veSize a (u+v) = veSize a v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finsupp.add_apply]
      by_cases hi : i ∈ A
      · have hui : u i = 0 := Nat.eq_zero_of_not_pos
          (fun hpos => (hf₀ u hu).2 ⟨i, hi, hpos⟩)
        rw [hui, zero_add]
      · have hvi := hs v hv'.1 i hi
        rw [min_eq_right (show a i ≤ u i + v i by omega), min_eq_right hvi]
    exact eq ▸ hw'
  have hfz := (mul_eq_zero.mp hz).resolve_right gn
  rwa [← ef, hfz, add_zero]

theorem veContain (K : Type) [Field K] (hd : 1 ≤ d) :
    veroneseIdeal K d a ≤ monomPrime K A ↔ ∑ i ∈ Finset.univ \ A, a i ≤ d - 1 := by
  classical
  rw [Nat.le_sub_one_iff_lt hd]
  constructor
  · intro hi
    by_contra! h
    let u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i => if i ∉ A then a i else 0)
    have hsize : veSize a u = ∑ i ∈ Finset.univ \ A, a i := by
      rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hm : i ∈ A <;> simp [u, hm]
    have hsupp : (monomial u (1 : K)).support = {u} := by simp [MvPolynomial.support_monomial]
    have hp : monomial u (1 : K) ∈ veroneseIdeal K d a := by
      rw [veMem, hsupp]
      intro v hv
      rw [Finset.mem_singleton.mp hv, hsize]
      exact h
    obtain ⟨i, hm, hiu⟩ := (veOn A _).mp (hi hp) u (by rw [hsupp]; simp)
    simp [u, hm] at hiu
  · intro h f hf
    apply (veOn A f).mpr
    intro u hu
    have hd' := (veMem f).mp hf u hu
    by_contra! hzero
    have hle : veSize a u ≤ ∑ i ∈ Finset.univ \ A, a i := by
      rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split
      · exact min_le_right _ _
      · next hi => exact (min_le_left _ _).trans (hzero i (not_not.mp hi))
    exact h.not_ge (hd'.trans hle)

theorem veStable {k : ℕ} (hc : cond8 d a) (hk : n ≤ k) (hpos : 1 ≤ k) :
    cond8 (k*d) (fun i => k*a i) ∧ ∀ B : Finset (Fin n),
      ((k*d - 1 + B.card ≤ ∑ i, k*a i ∧ ∑ i ∈ Finset.univ \ B, k*a i ≤ k*d - 1)
        ↔ ∑ i ∈ Finset.univ \ B, a i ≤ d - 1) := by
  have hd : 1 < k*d := hc.2.1.trans_le (Nat.le_mul_of_pos_left d hpos)
  have hs : k*d + k ≤ ∑ i, k*a i := by
    rw [← Finset.mul_sum, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left k hc.1
  refine ⟨⟨?_, hd, fun i => (hc.2.2 i).trans (Nat.le_mul_of_pos_left _ hpos)⟩, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hs
  intro B
  have hb : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hsum : k*d - 1 + B.card ≤ ∑ i, k*a i := by omega
  rw [and_iff_right hsum, ← Finset.mul_sum, Nat.le_sub_one_iff_lt (by omega : 0 < k*d),
    Nat.le_sub_one_iff_lt (lt_trans Nat.zero_lt_one hc.2.1), Nat.mul_lt_mul_left hpos]

theorem veAss (P I : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ assSet I ↔ P.IsPrime ∧ ∃ g, ∀ f, f ∈ P ↔ f * g ∈ I := by
  change IsAssociatedPrime P (MvPolynomial (Fin n) K ⧸ I) ↔ _
  rw [isAssociatedPrime_iff]
  refine and_congr_right fun _ => ?_
  have h (f g : MvPolynomial (Fin n) K) :
      f ∈ (⊥ : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)).colon
        ({Ideal.Quotient.mk I g} : Set (MvPolynomial (Fin n) K ⧸ I)) ↔ f * g ∈ I := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨g, fun f => h f g⟩
  · rintro ⟨g, hg⟩
    exact ⟨Ideal.Quotient.mk I g, Submodule.ext fun f => (hg f).trans (h f g).symm⟩

theorem veX (K : Type) [Field K] (A : Finset (Fin n)) (i : Fin n) :
    X i ∈ monomPrime K A ↔ i ∈ A := by
  rw [veOn, support_X]
  simp [Finsupp.single_apply, apply_ite (0 < ·)]

theorem veShift (f : MvPolynomial (Fin n) K) (u : Fin n →₀ ℕ) :
    f * monomial u 1 ∈ veroneseIdeal K d a ↔ ∀ w ∈ f.support, d ≤ veSize a (w+u) := by
  classical
  rw [veMem]
  constructor
  · intro hf w hw
    apply hf
    simpa [mem_support_iff, coeff_mul_monomial] using hw
  · intro hf b hb
    obtain ⟨w, hw, r, hr, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hb)
    simp [support_monomial] at hr
    subst r
    exact hf w hw

theorem veMono (K : Type) [Field K] (u : Fin n →₀ ℕ) :
    monomial u (1:K) = monomOf K (fun i => u i) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem veSat {P : Ideal (MvPolynomial (Fin n) K)}
    (hp : P ∈ assSet (veroneseIdeal K d a)) (hA : ∀ i, X i ∈ P ↔ i ∈ A) :
    ∃ g, (∀ f, f ∈ P ↔ f * g ∈ veroneseIdeal K d a) ∧
      (∀ u ∈ g.support, ∀ i ∉ A, a i ≤ u i) ∧ g ∉ veroneseIdeal K d a := by
  classical
  obtain ⟨hpr,g,hg⟩ := (veAss _ _).mp hp
  let s := Finsupp.equivFunOnFinite.symm (fun i => if i ∈ A then 0 else a i)
  let m := monomial s (1:K)
  have hm : m ∉ P := by
    unfold m
    rw [veMono, monomOf, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, _, hi⟩
    have hiA := (hA i).mp (hpr.mem_of_pow_mem _ hi)
    simp [s, hiA] at hi
    exact hpr.one_notMem hi
  have hfg (f) : f ∈ P ↔ f * (m * g) ∈ veroneseIdeal K d a := by
    rw [← mul_assoc, ← hg]
    exact ⟨fun h => P.mul_mem_right _ h, fun h => (hpr.mem_or_mem h).resolve_right hm⟩
  refine ⟨m * g, hfg, ?_, fun h => hpr.one_notMem ((hfg 1).mpr (by simpa))⟩
  intro u hu i hi
  obtain ⟨r, hr, v, _, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  simp [m, support_monomial] at hr
  subst r
  simp [s, hi]

theorem veCriterion (K : Type) [Field K] (hc : cond8 d a) (B : Finset (Fin n)) :
    monomPrime K B ∈ assSet (veroneseIdeal K d a) ↔
      d - 1 + B.card ≤ ∑ i, a i ∧ ∑ i ∈ Finset.univ \ B, a i ≤ d - 1 := by
  constructor
  · intro hp
    obtain ⟨g,hg,hs,hne⟩ := veSat hp (veX K B)
    rw [veMem] at hne
    push Not at hne
    obtain ⟨u,hu,hm⟩ := hne
    refine veNec hc u hm (hs u hu) ?_
    intro i hi
    apply (veMem _).mp ((hg (X i)).mp ((veX K B i).mpr hi))
    rw [mem_support_iff, X, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hu
  · rintro ⟨h1,h2⟩
    obtain ⟨u,hu⟩ := veSuff hc h1 h2
    refine (veAss _ _).mpr ⟨vePrime K B, monomial u 1, fun f => ?_⟩
    rw [veOn, veShift]
    exact forall₂_congr fun w _ => (hu w).symm

theorem prove_claim_12 : claim_12 := by
  intro n d K _ a A _ hc
  exact veCriterion K hc A

theorem veClassify {P : Ideal (MvPolynomial (Fin n) K)}
    (hp : P ∈ assSet (veroneseIdeal K d a)) : ∃ B, P = monomPrime K B := by
  classical
  let B := Finset.univ.filter (fun i => X i ∈ P)
  have hB (i) : X i ∈ P ↔ i ∈ B := by simp [B]
  obtain ⟨g,hg,hs,hne⟩ := veSat hp hB
  exact ⟨B, veExact hB g hg hs hne⟩

-- [REPAIR] L993-L997: the choice |A|-1 can vanish for a singleton and the
-- strict inequality there is unnecessary. Use every k ≥ n ≥ 1 and the weak
-- inequality of Proposition 4.2, proving stabilization directly.
theorem vePowerSet (K : Type) [Field K] (hn : 1 ≤ n) (hc : cond8 d a)
    (k : ℕ) (hk : n ≤ k) :
    assSet (veroneseIdeal K d a ^ k) = VStar (veroneseIdeal K d a) := by
  have hd := Nat.le_of_lt hc.2.1
  obtain ⟨hc',hs⟩ := veStable hc hk (hn.trans hk)
  rw [vePow K k (hn.trans hk)]
  ext P
  constructor
  · intro h
    obtain ⟨B,rfl⟩ := veClassify h
    exact ⟨⟨B,rfl⟩, (veContain K hd).mpr ((hs B).mp ((veCriterion K hc' B).mp h))⟩
  · rintro ⟨⟨B,rfl⟩,h⟩
    exact (veCriterion K hc' B).mpr ((hs B).mpr ((veContain K hd).mp h))

theorem prove_claim_13 : claim_13 := by
  intro n d K _ a hn hc
  have h := vePowerSet K hn hc
  ext P
  constructor
  · rintro ⟨k,_,hs,hp⟩
    rwa [← h (max n k) (le_max_left _ _), hs _ (le_max_right _ _)]
  · intro hp
    exact ⟨n,hn,fun m hm => (h m hm).trans (h n le_rfl).symm, by rwa [h n le_rfl]⟩

theorem prove_claim_15 : claim_15 := by
  intro n d K _ a hn hc
  have hd := Nat.le_of_lt hc.2.1
  rw [prove_claim_13 n d K a hn hc]
  have hall : monomPrime K (Finset.univ : Finset (Fin n)) ∈ VStar (veroneseIdeal K d a) :=
    ⟨⟨_,rfl⟩,(veContain K hd).mpr (by simp)⟩
  have hmax : monomPrime K Finset.univ ∈ assSet (veroneseIdeal K d a) ↔
      d - 1 + n ≤ ∑ i, a i := by
    simp [veCriterion K hc]
  have he : assSet (veroneseIdeal K d a) = VStar (veroneseIdeal K d a) ↔
      d - 1 + n ≤ ∑ i, a i := by
    constructor
    · intro h
      exact hmax.mp (h.symm ▸ hall)
    · intro h
      ext P
      constructor
      · intro hp
        obtain ⟨B,rfl⟩ := veClassify hp
        exact ⟨⟨B,rfl⟩,(veContain K hd).mpr (((veCriterion K hc B).mp hp).2)⟩
      · rintro ⟨⟨B,rfl⟩,hB⟩
        have hb : B.card ≤ n := by simpa using B.card_le_univ
        exact (veCriterion K hc B).mpr ⟨(Nat.add_le_add_left hb _).trans h,(veContain K hd).mp hB⟩
  exact ⟨hmax.trans he.symm,he⟩

end Sub.S10977
