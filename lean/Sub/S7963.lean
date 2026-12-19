import Mathlib
import Audit.A2185

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7963

open Audit.A2185

open Finset MvPolynomial
open scoped Pointwise Classical

abbrev DegVec (n : ℕ) := Fin n →₀ ℕ

noncomputable def degrees {n : ℕ} (u : Fin n → ℕ) : DegVec n :=
  Finsupp.equivFunOnFinite.symm u

theorem asMonomial {n : ℕ} (K : Type) [Field K] (u : Fin n → ℕ) :
    monomOf K u = monomial (degrees u) 1 := by
  rw [monomOf,monomial_eq,Finsupp.prod_fintype _ _ (by intro i; rw [pow_zero]),map_one,one_mul]
  rfl


theorem primeCriterion {n : ℕ} {K : Type} [Field K] {A : Finset (Fin n)}
    {f : MvPolynomial (Fin n) K} :
    f ∈ monomPrime K A ↔ ∀ m ∈ f.support, ∃ i ∈ A, m i ≠ 0 :=
  mem_ideal_span_X_image

theorem primeVariables {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    (monomPrime K A).IsPrime := span_X_image_isPrime _

theorem assWitness {n : ℕ} {K : Type} [Field K] {I P : Ideal (MvPolynomial (Fin n) K)} :
    P ∈ assSet I ↔ P.IsPrime ∧ ∃ f : MvPolynomial (Fin n) K, ∀ g, g ∈ P ↔ g*f ∈ I := by
  rw [assSet, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  have ht (g f : MvPolynomial (Fin n) K) :
      g ∈ (⊥ : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)).colon
        {Ideal.Quotient.mk I f} ↔ g*f ∈ I := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨f,fun g => by rw [hx]; exact ht g f⟩
  · rintro ⟨f,hf⟩
    exact ⟨Ideal.Quotient.mk I f,Ideal.ext fun g => (hf g).trans (ht g f).symm⟩


noncomputable def keepTerms {n : ℕ} {K : Type} [Field K] (f : MvPolynomial (Fin n) K)
    (T : DegVec n → Prop) : MvPolynomial (Fin n) K :=
  ∑ m ∈ f.support.filter T, monomial m (f.coeff m)

theorem keepCoeff {n : ℕ} {K : Type} [Field K] (f : MvPolynomial (Fin n) K)
    (T : DegVec n → Prop) (m : DegVec n) :
    (keepTerms f T).coeff m = if T m then f.coeff m else 0 := by
  rw [keepTerms, coeff_sum]
  simp only [coeff_monomial,sum_ite_eq',mem_filter]
  by_cases h : m ∈ f.support
  · simp [h]
  · simp [h,notMem_support_iff.mp h]

theorem keepSupport {n : ℕ} {K : Type} [Field K] {f : MvPolynomial (Fin n) K}
    {T : DegVec n → Prop} {m : DegVec n} :
    m ∈ (keepTerms f T).support ↔ m ∈ f.support ∧ T m := by
  rw [mem_support_iff,keepCoeff,mem_support_iff]
  by_cases h : T m <;> simp [h]

theorem removedTerms {n : ℕ} {K : Type} [Field K] {f : MvPolynomial (Fin n) K}
    {T : DegVec n → Prop} {m : DegVec n} (hm : m ∈ (f - keepTerms f T).support) : ¬ T m := by
  rw [mem_support_iff,coeff_sub,keepCoeff] at hm
  intro h
  exact hm (by rw [ite_eq_left h, sub_self])

theorem elementOutside {n : ℕ} {K : Type} [Field K] {P : Ideal (MvPolynomial (Fin n) K)}
    (hp : P.IsPrime) {A : Finset (Fin n)} (hA : ∀ i, i ∈ A ↔ X i ∈ P)
    (a : Fin n → ℕ) :
    monomOf K (fun i => if i ∈ A then 0 else a i) ∉ P := by
  intro h
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
  by_cases hm : i ∈ A
  · simp only [ite_eq_left hm,pow_zero] at hi
    exact hp.one_notMem hi
  · exact hm ((hA i).mpr (hp.mem_of_pow_mem _ hi))



theorem variableMember {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) (i : Fin n) :
    i ∈ A ↔ X i ∈ monomPrime K A := by
  constructor
  · exact fun hi => Ideal.subset_span ⟨i,hi,rfl⟩
  · intro h
    obtain ⟨j,hj,hne⟩ := primeCriterion.mp h _ (by rw [support_X]; exact mem_singleton_self _)
    by_contra hi
    exact hne (Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction))

variable {ι : Type} {n : ℕ}

noncomputable def tally (V : Finset ι) (f : ι → Fin n) : DegVec n :=
  ∑ i ∈ V, Finsupp.single (f i) 1

def fits (F : ι → Finset (Fin n)) (V : Finset ι) (m : DegVec n) :=
  ∃ f : ι → Fin n, (∀ i ∈ V, f i ∈ F i) ∧ tally V f ≤ m

theorem tallyCount (V : Finset ι) (f : ι → Fin n) (x : Fin n) :
    tally V f x = (V.filter (fun i => f i = x)).card := by
  rw [tally,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,sum_boole,Nat.cast_id]

theorem tallyTotal (V : Finset ι) (f : ι → Fin n) : ∑ x, tally V f x = V.card := by
  simp only [tally,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [sum_comm]
  simp

theorem tallyInsert [DecidableEq ι] (V : Finset ι) (f : ι → Fin n) (i : ι) (hi : i ∉ V) :
    tally (insert i V) f = Finsupp.single (f i) 1 + tally V f := by
  rw [tally,sum_insert hi]
  rfl

theorem tallyUpdate [DecidableEq ι] (V : Finset ι) (f : ι → Fin n)
    {i : ι} (hi : i ∉ V) (x : Fin n) :
    tally (insert i V) (Function.update f i x) = Finsupp.single x 1 + tally V f := by
  rw [tallyInsert V _ _ hi, Function.update_self]
  have he : tally V (Function.update f i x) = tally V f := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  rw [he]

theorem fitsAdd [DecidableEq ι] {F : ι → Finset (Fin n)} {V : Finset ι} {i : ι}
    {m : DegVec n} (h : fits F V m) (hi : i ∉ V) {x : Fin n} (hx : x ∈ F i) :
    fits F (insert i V) (Finsupp.single x 1 + m) := by
  obtain ⟨f,hf,hle⟩ := h
  refine ⟨Function.update f i x,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hf j h
  · rw [tallyUpdate _ _ hi]
    exact add_le_add_right hle _

theorem fitsMono {F : ι → Finset (Fin n)} {V : Finset ι} {m m' : DegVec n}
    (h : fits F V m) (he : m ≤ m') : fits F V m' :=
  let ⟨f,hf,hg⟩ := h; ⟨f,hf,hg.trans he⟩

theorem fitsRestrict {F : ι → Finset (Fin n)} {V W : Finset ι} {m : DegVec n}
    (h : fits F W m) (he : V ⊆ W) : fits F V m := by
  obtain ⟨f,hf,hg⟩ := h
  refine ⟨f,fun i hi => hf i (he hi),?_⟩
  intro x
  apply le_trans _ (hg x)
  rw [tallyCount,tallyCount]
  exact card_le_card (filter_subset_filter _ he)

theorem spanChoices {K : Type} [Field K] (F : ι → Finset (Fin n)) (V : Finset ι)
    (hf : ∀ i, (F i).Nonempty) :
    (∏ i ∈ V, monomPrime K (F i)) =
      Ideal.span ((fun m => monomial m (1:K)) ''
        {m | ∃ f : ι → Fin n, (∀ i ∈ V, f i ∈ F i) ∧ tally V f = m}) := by
  induction V using Finset.induction_on with
  | empty =>
    have hs : {m | ∃ f : ι → Fin n, (∀ i ∈ (∅ : Finset ι), f i ∈ F i) ∧ tally ∅ f = m} =
        ({0} : Set (DegVec n)) := by
      ext m
      constructor
      · rintro ⟨f,_,rfl⟩
        simp [tally]
      · rintro rfl
        exact ⟨fun i => (hf i).choose,by simp,by simp [tally]⟩
    rw [hs,Set.image_singleton,prod_empty]
    simp
  | @insert i V hi ih =>
    rw [prod_insert hi,ih,monomPrime,monomPrimeOn, Ideal.span_mul_span]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨f,hf',rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨Function.update f i x,?_,rfl⟩,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|h
        · rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact hf' _ h
      · change monomial _ (1:K) = monomial (Finsupp.single x 1) 1 * monomial _ 1
        rw [tallyUpdate _ _ hi, monomial_mul_monomial,one_mul]
    · rintro ⟨_,⟨f,hf',rfl⟩,rfl⟩
      refine ⟨X (f i),⟨f i,hf' i (mem_insert_self _ _),rfl⟩,monomial (tally V f) 1,?_,?_⟩
      · exact ⟨_,⟨f,fun j hj => hf' _ (mem_insert_of_mem hj),rfl⟩,rfl⟩
      · change monomial (Finsupp.single (f i) 1) (1:K) * monomial _ 1 = monomial _ 1
        rw [tallyInsert _ _ _ hi, monomial_mul_monomial, one_mul]

theorem productCriterion {K : Type} [Field K] {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (V : Finset ι) {p : MvPolynomial (Fin n) K} :
    p ∈ ∏ i ∈ V, monomPrime K (F i) ↔ ∀ m ∈ p.support, fits F V m := by
  rw [spanChoices F V hf,mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    obtain ⟨_,⟨f,hf',rfl⟩,he⟩ := h m hm
    exact ⟨f,hf',he⟩
  · intro h m hm
    obtain ⟨f,hf',he⟩ := h m hm
    exact ⟨_,⟨f,hf',rfl⟩,he⟩

def inside [Fintype ι] (F : ι → Finset (Fin n)) (A : Finset (Fin n)) :=
  univ.filter fun i => F i ⊆ A

theorem insideMem [Fintype ι] {F : ι → Finset (Fin n)} {A : Finset (Fin n)} {i : ι} :
    i ∈ inside F A ↔ F i ⊆ A := by simp [inside]

theorem fitsOnUnion {F : ι → Finset (Fin n)} {V : Finset ι} {m m' : DegVec n}
    (h : fits F V m) (he : ∀ i ∈ V, ∀ x ∈ F i, m x ≤ m' x) : fits F V m' := by
  obtain ⟨f,hf,hm⟩ := h
  refine ⟨f,hf,?_⟩
  intro x
  by_cases hx : ∃ i ∈ V, f i = x
  · obtain ⟨i,hi,rfl⟩ := hx
    exact (hm _).trans (he i hi _ (hf i hi))
  · rw [tallyCount,filter_eq_empty_iff.mpr (fun i hi h => hx ⟨i,hi,h⟩),card_empty]
    exact Nat.zero_le _

theorem fillsOutside [Fintype ι] {F : ι → Finset (Fin n)} {A : Finset (Fin n)}
    {m : DegVec n} (hf : ∀ i, (F i).Nonempty) (h : fits F (inside F A) m)
    (hs : ∀ x ∉ A, Fintype.card ι ≤ m x) : fits F univ m := by
  have ho (i : ι) : ∃ y ∈ F i, i ∈ inside F A ∨ y ∉ A := by
    by_cases hi : i ∈ inside F A
    · obtain ⟨y,hy⟩ := hf i
      exact ⟨y,hy,Or.inl hi⟩
    · obtain ⟨y,hy,hn⟩ := not_subset.mp (mt insideMem.mpr hi)
      exact ⟨y,hy,Or.inr hn⟩
  choose v hv hv' using ho
  obtain ⟨f,hu,hm⟩ := h
  let w (i : ι) := if i ∈ inside F A then f i else v i
  refine ⟨w,?_,?_⟩
  · intro i _
    unfold w
    split
    · next h => exact hu i h
    · exact hv i
  · intro x
    by_cases hx : x ∈ A
    · apply le_trans _ (hm x)
      rw [tallyCount,tallyCount]
      apply card_le_card
      intro i hi
      have hw : w i = x := (mem_filter.mp hi).2
      by_cases he : i ∈ inside F A
      · exact mem_filter.mpr ⟨he,by simpa [w,he] using hw⟩
      · have hvx : v i = x := by simpa [w,he] using hw
        exact ((hv' i).resolve_left he (hvx.symm ▸ hx)).elim
    · rw [tallyCount]
      exact (card_le_univ _).trans (hs x hx)

theorem chosenWitness [Fintype ι] {K : Type} [Field K] {P : Ideal (MvPolynomial (Fin n) K)}
    {A : Finset (Fin n)} (hA : ∀ i, i ∈ A ↔ X i ∈ P)
    {F : ι → Finset (Fin n)} (hf : ∀ i, (F i).Nonempty)
    (h : P ∈ assSet (∏ i, monomPrime K (F i))) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ (∀ g, g ∈ P ↔ g*f ∈ ∏ i, monomPrime K (F i)) ∧
      ∀ m ∈ f.support, ¬fits F (inside F A) m := by
  obtain ⟨hp,u,hu⟩ := assWitness.mp h
  let e (i : Fin n) := if i ∈ A then 0 else Fintype.card ι
  let v := monomOf K e * u
  let I := ∏ i, monomPrime K (F i)
  have hv (g : MvPolynomial (Fin n) K) : g ∈ P ↔ g*v ∈ I := by
    rw [show g*v = g*monomOf K e*u by unfold v; rw [mul_assoc]]
    exact (show g ∈ P ↔ g*monomOf K e ∈ P from
      ⟨fun hg => P.mul_mem_right _ hg,
      fun hg => (hp.mem_or_mem hg).resolve_right (elementOutside hp hA fun _ => Fintype.card ι)⟩).trans
      (hu _)
  let f := keepTerms v (fun m => ¬fits F univ m)
  have hd : v-f ∈ I := by
    apply (productCriterion hf univ).mpr
    intro m hm
    exact not_not.mp (removedTerms hm)
  have hann (g : MvPolynomial (Fin n) K) : g ∈ P ↔ g*f ∈ I := by
    have ht := I.mul_mem_left g hd
    rw [mul_sub] at ht
    rw [hv]
    constructor
    · intro hg
      simpa only [sub_sub_cancel] using I.sub_mem hg ht
    · intro hg
      simpa only [sub_add_cancel] using I.add_mem ht hg
  refine ⟨f,fun he => hp.one_notMem ((hann 1).mpr (by simp [he])),hann,?_⟩
  intro m hm hfit
  obtain ⟨hm,hc⟩ := keepSupport.mp hm
  apply hc
  apply fillsOutside hf hfit
  unfold v at hm
  rw [asMonomial] at hm
  obtain ⟨b,hb,c,_,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have heq : b = degrees e := mem_singleton.mp (support_monomial_subset hb)
  intro i hi
  rw [heq,Finsupp.add_apply]
  change Fintype.card ι ≤ e i + c i
  rw [show e i = Fintype.card ι from ite_eq_right hi]
  exact Nat.le_add_right _ _

theorem assocMonomial [Fintype ι] {K : Type} [Field K]
    {P : Ideal (MvPolynomial (Fin n) K)} {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (h : P ∈ assSet (∏ i, monomPrime K (F i))) :
    ∃ A, P = monomPrime K A := by
  let A := univ.filter fun i : Fin n => X i ∈ P
  have hA (i : Fin n) : i ∈ A ↔ X i ∈ P := by simp [A]
  obtain ⟨f,hfn,hann,hbad⟩ := chosenWitness hA hf h
  have hl : monomPrime K A ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (hA i).mp hi
  refine ⟨A,le_antisymm ?_ hl⟩
  intro g hg
  let T (m : DegVec n) := ∀ i ∈ A, m i = 0
  let u := keepTerms g T
  have hrem : g-u ∈ monomPrime K A := by
    apply primeCriterion.mpr
    intro m hm
    have h := removedTerms hm
    unfold T at h
    push Not at h
    exact h
  have hu : u ∈ P := by simpa only [sub_sub_cancel] using P.sub_mem hg (hl hrem)
  by_contra hn
  have hne : u ≠ 0 := by
    intro he
    exact hn (by simpa [he] using hrem)
  obtain ⟨m,hm⟩ := support_nonempty.mpr (mul_ne_zero hne hfn)
  have hfit := (productCriterion hf univ).mp ((hann u).mp hu) m hm
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have ht := (keepSupport.mp hv).2
  apply hbad w hw
  apply fitsOnUnion (fitsRestrict hfit (subset_univ _))
  intro i hi x hx
  rw [Finsupp.add_apply,ht x (insideMem.mp hi hx),zero_add]

def deficient [Fintype ι] (F : ι → Finset (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∃ m : DegVec n, ¬fits F (inside F A) m ∧
    ∀ x ∈ A, fits F (inside F A) (Finsupp.single x 1 + m)

theorem associatedIffDeficient [Fintype ι] {K : Type} [Field K] {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (A : Finset (Fin n)) :
    monomPrime K A ∈ assSet (∏ i, monomPrime K (F i)) ↔ deficient F A := by
  constructor
  · intro h
    obtain ⟨f,hne,hann,hbad⟩ := chosenWitness (variableMember K A) hf h
    obtain ⟨m,hm⟩ := support_nonempty.mpr hne
    refine ⟨m,hbad m hm,?_⟩
    intro x hx
    have ht := (hann (X x)).mp ((variableMember K A x).mp hx)
    apply fitsRestrict _ (subset_univ _)
    apply (productCriterion hf univ).mp ht
    rw [mem_support_iff,coeff_X_mul]
    exact mem_support_iff.mp hm
  · rintro ⟨m,hbad,hadd⟩
    let b := degrees (fun i => if i ∈ A then 0 else Fintype.card ι)
    refine assWitness.mpr ⟨primeVariables K A, monomial (b+m) 1, ?_⟩
    intro g
    rw [primeCriterion, mul_comm g,productCriterion hf univ]
    constructor
    · intro h w hw
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hw)
      rw [show u = b+m from mem_singleton.mp (support_monomial_subset hu)]
      obtain ⟨x,hx,hvx⟩ := h v hv
      apply fillsOutside hf (fitsMono (hadd x hx) ?_)
      · intro y hy
        simp only [Finsupp.add_apply]
        have he : b y = Fintype.card ι := ite_eq_right hy
        omega
      · intro y
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split
        · next hxy => subst y; omega
        · omega
    · intro h v hv
      have ht : b + m + v ∈ (monomial (b+m) 1 * g).support := by
        rw [mem_support_iff,coeff_monomial_mul,one_mul]
        exact mem_support_iff.mp hv
      by_contra! hn
      apply hbad
      apply fitsOnUnion (fitsRestrict (h _ ht) (subset_univ _))
      intro i hi y hy
      have hya := insideMem.mp hi hy
      have hby : b y = 0 := ite_eq_left hya
      simp [Finsupp.add_apply, hby, hn _ hya]

-- Connectivity expressed by propagation of predicates across each factor
-- contained in A. Repeating any positive number of copies has no effect.
def linked (F : ι → Finset (Fin n)) (A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ (∀ x ∈ A, ∃ i, F i ⊆ A ∧ x ∈ F i) ∧
    ∀ P : Fin n → Prop, (∀ i, F i ⊆ A → ∀ x ∈ F i, ∀ y ∈ F i, P x → P y) →
      ∀ x ∈ A, ∀ y ∈ A, P x → P y

theorem deficientLinked [Fintype ι] {F : ι → Finset (Fin n)} {A : Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (h : deficient F A) : linked F A := by
  obtain ⟨m,hbad,hadd⟩ := h
  have hne : A.Nonempty := by
    by_contra he
    have hv : inside F A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact he ((hf i).mono (insideMem.mp hi))
    apply hbad
    rw [hv]
    exact ⟨fun i => (hf i).choose,by simp,by simp [tally]⟩
  refine ⟨hne,?_,?_⟩
  · intro x hx
    by_contra he
    apply hbad
    apply fitsOnUnion (hadd x hx)
    intro i hi y hy
    have hxy : x ≠ y := by
      rintro rfl
      exact he ⟨i,insideMem.mp hi,hy⟩
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hxy.symm, zero_add]
  · intro P hP x hx y hy hpx
    by_contra hpy
    obtain ⟨f,hf',hfm⟩ := hadd x hx
    obtain ⟨g,hg',hgm⟩ := hadd y hy
    let w (i : ι) := if P (f i) then g i else f i
    apply hbad
    refine ⟨w,fun i hi => ?_,?_⟩
    · unfold w
      split
      · exact hg' i hi
      · exact hf' i hi
    intro z
    by_cases hz : P z
    · have hzy : z ≠ y := by rintro rfl; contradiction
      have ht := hgm z
      rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hzy,zero_add] at ht
      apply le_trans _ ht
      rw [tallyCount,tallyCount]
      apply card_le_card
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩
      unfold w at he
      split at he
      · exact he
      · next hpf => exact (hpf (he.symm ▸ hz)).elim
    · have hzx : z ≠ x := by rintro rfl; contradiction
      have ht := hfm z
      rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hzx,zero_add] at ht
      apply le_trans _ ht
      rw [tallyCount,tallyCount]
      apply card_le_card
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩
      unfold w at he
      split at he
      · next hp =>
        exact (hz (hP i (insideMem.mp hi) _ (hf' i hi) z (he ▸ hg' i hi) hp)).elim
      · exact he

def rootedAssignment (F : ι → Finset (Fin n)) (V : Finset ι) : Prop :=
  ∃ m : DegVec n, (∑ x, m x) + 1 = V.card ∧
    ∀ x ∈ V.biUnion F, fits F V (Finsupp.single x 1 + m)

theorem startRooted {F : ι → Finset (Fin n)} (hf : ∀ i, (F i).Nonempty)
    (i : ι) : rootedAssignment F {i} := by
  refine ⟨0,by simp,?_⟩
  intro x hx
  have hi : x ∈ F i := by simpa using hx
  exact fitsAdd (V := ∅) ⟨fun j => (hf j).choose,by simp,by simp [tally]⟩ (notMem_empty i) hi

theorem extendRooted [DecidableEq ι] {F : ι → Finset (Fin n)} {V : Finset ι}
    (h : rootedAssignment F V) {i : ι} (hi : i ∉ V) {z : Fin n} (hz : z ∈ F i)
    (hv : z ∈ V.biUnion F) : rootedAssignment F (insert i V) := by
  obtain ⟨m,hm,ht⟩ := h
  refine ⟨Finsupp.single z 1 + m, ?_,?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_apply, sum_add_distrib, sum_ite_eq,
      ite_eq_left (mem_univ _), card_insert_of_notMem hi]
    omega
  · intro x hx
    rw [biUnion_insert,mem_union] at hx
    rcases hx with hx|hx
    · exact fitsAdd (ht z hv) hi hx
    · rw [add_left_comm]
      exact fitsAdd (ht x hx) hi hz

theorem linkedDeficient [Fintype ι] {F : ι → Finset (Fin n)} {A : Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (h : linked F A) : deficient F A := by
  classical
  let S := (inside F A).powerset.filter (rootedAssignment F)
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨i,hi,_⟩ := h.2.1 x hx
  have hS : S.Nonempty := ⟨{i},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr (insideMem.mpr hi)),startRooted hf i⟩⟩
  obtain ⟨V,hV,hmax⟩ := exists_max_image S Finset.card hS
  obtain ⟨hsub,ht⟩ := mem_filter.mp hV
  rw [mem_powerset] at hsub
  have hclosed (j : ι) (hj : F j ⊆ A) (y : Fin n) (hy : y ∈ F j) (hy' : y ∈ V.biUnion F) :
      j ∈ V := by
    by_contra hn
    have he : insert j V ∈ S := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (insideMem.mpr hj) hsub),extendRooted ht hn hy hy'⟩
    have hle := hmax _ he
    rw [card_insert_of_notMem hn] at hle
    omega
  have hc : A ⊆ V.biUnion F := by
    have hne : V.Nonempty := by
      obtain ⟨m,hm,_⟩ := ht
      exact card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := hne
    obtain ⟨z,hz⟩ := hf j
    have hzA := insideMem.mp (hsub hj) hz
    intro y hy
    apply h.2.2 (fun p => p ∈ V.biUnion F) _ z hzA y hy (mem_biUnion.mpr ⟨j,hj,hz⟩)
    intro k hk a ha b hb hA
    exact mem_biUnion.mpr ⟨k,hclosed k hk a ha hA,hb⟩
  have he : inside F A = V := by
    apply Subset.antisymm _ hsub
    intro j hj
    obtain ⟨z,hz⟩ := hf j
    exact hclosed j (insideMem.mp hj) z hz (hc (insideMem.mp hj hz))
  obtain ⟨m,hm,hw⟩ := ht
  unfold deficient
  rw [he]
  refine ⟨m,?_,fun y hy => hw y (hc hy)⟩
  rintro ⟨f,_,hle⟩
  have hh := sum_le_sum (s := univ) (fun i _ => hle i)
  rw [tallyTotal] at hh
  omega

theorem productAss [Fintype ι] {K : Type} [Field K] {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (A : Finset (Fin n)) :
    monomPrime K A ∈ assSet (∏ i, monomPrime K (F i)) ↔ linked F A :=
  (associatedIffDeficient hf A).trans ⟨deficientLinked hf,linkedDeficient hf⟩

theorem productAssAll [Fintype ι] {K : Type} [Field K] {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (P : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ assSet (∏ i, monomPrime K (F i)) ↔ ∃ A, P = monomPrime K A ∧ linked F A := by
  constructor
  · intro h
    obtain ⟨A,rfl⟩ := assocMonomial hf h
    exact ⟨A,rfl,(productAss hf _).mp h⟩
  · rintro ⟨A,rfl,h⟩
    exact (productAss hf _).mpr h

theorem connectedLabels {τ : Type} {G : SimpleGraph τ} {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) {A : Finset (Fin n)} (h : linked F A) (w : τ → ι)
    (hs : ∀ v, F (w v) ⊆ A) (hall : ∀ i, F i ⊆ A → ∃ v, w v = i)
    (ha : ∀ i j, i ≠ j → ¬Disjoint (F (w i)) (F (w j)) → G.Adj i j) : G.Connected := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨i,hi,_⟩ := h.2.1 x hx
  obtain ⟨r,_⟩ := hall i hi
  have _ : Nonempty τ := ⟨r⟩
  apply SimpleGraph.Connected.mk
  intro a b
  have bridge (u v : τ) (x : Fin n) (hu : x ∈ F (w u)) (hv : x ∈ F (w v)) :
      G.Reachable u v := by
    by_cases he : u = v
    · subst v
      exact .refl _
    · exact (ha u v he (not_disjoint_iff.mpr ⟨x,hu,hv⟩)).reachable
  let P (x : Fin n) := ∃ v, G.Reachable a v ∧ x ∈ F (w v)
  have hP (j : ι) (hj : F j ⊆ A) (s : Fin n) (hsj : s ∈ F j)
      (t : Fin n) (htj : t ∈ F j) (hps : P s) : P t := by
    obtain ⟨v,rfl⟩ := hall j hj
    obtain ⟨u,hu,hm⟩ := hps
    exact ⟨v,hu.trans (bridge u v s hm hsj),htj⟩
  obtain ⟨s,hs'⟩ := hf (w a)
  obtain ⟨t,ht'⟩ := hf (w b)
  obtain ⟨v,hv,hvt⟩ := h.2.2 P hP s (hs a hs') t (hs b ht') ⟨a,.refl _,hs'⟩
  exact hv.trans (bridge _ _ _ hvt ht')

theorem linkedLabels {τ : Type} {G : SimpleGraph τ} {F : ι → Finset (Fin n)}
    {A : Finset (Fin n)} (hne : A.Nonempty) (w : τ → ι)
    (hs : ∀ v, F (w v) ⊆ A) (hall : ∀ x ∈ A, ∃ i, x ∈ F (w i))
    (hg : G.Connected) (ha : ∀ i j, G.Adj i j → ¬Disjoint (F (w i)) (F (w j))) :
    linked F A := by
  refine ⟨hne,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hall x hx
    exact ⟨w i,hs i,hi⟩
  intro P hP x hx y hy hpx
  let Q (i : τ) := ∀ z ∈ F (w i), P z
  have hs' (i j : τ) (h : G.Adj i j) (hi : Q i) : Q j := by
    obtain ⟨t,ht,hj⟩ := not_disjoint_iff.mp (ha i j h)
    exact fun z hz => hP _ (hs j) t hj z hz (hi _ ht)
  obtain ⟨i,hi⟩ := hall x hx
  obtain ⟨j,hj⟩ := hall y hy
  have hw {u v : τ} (p : G.Walk u v) : Q u → Q v := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hq => ih (hs' _ _ h hq)
  obtain ⟨p⟩ := hg.preconnected i j
  exact hw p (fun z hz => hP _ (hs i) x hi z hz hpx) y hj

theorem overlapAdj {r : ℕ} {F : Fin r → Finset (Fin n)} {i j : Fin r} :
    (interGraph F).Adj i j ↔ i ≠ j ∧ ¬Disjoint (F i) (F j) := by
  rw [interGraph,SimpleGraph.fromRel_adj,disjoint_comm (a := F j),or_self]

theorem prove_claim_5 : Audit.A2185.claim_5 := by
  intro n r hn _ K _ F hf
  rw [productAss hf]
  constructor
  · intro h
    refine ⟨?_,connectedLabels hf h id (fun _ => subset_univ _) (fun i _ => ⟨i,rfl⟩)
      (fun _ _ he hnd => overlapAdj.mpr ⟨he,hnd⟩)⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,_,hi⟩ := h.2.1 x (mem_univ _)
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  · rintro ⟨he,hg⟩
    refine linkedLabels ⟨⟨0,hn⟩,mem_univ _⟩ id (fun _ => subset_univ _) ?_ hg
      (fun _ _ h => (overlapAdj.mp h).2)
    intro x _
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show x ∈ univ.biUnion F by rw [he]; exact mem_univ _)
    exact ⟨i,hi⟩

theorem completeTree {r : ℕ} {F : Fin r → Finset (Fin n)} (hf : ∀ i, (F i).Nonempty)
    {A : Finset (Fin n)} (h : linked F A) :
    ∃ T : SimpleGraph (inside F A), isTreeIn F (inside F A) T ∧ (inside F A).biUnion F = A := by
  let V := inside F A
  have hs (v : V) : F v.val ⊆ A := insideMem.mp v.property
  have he : V.biUnion F = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
      exact insideMem.mp hi hix
    · intro hx
      obtain ⟨i,hi,hix⟩ := h.2.1 x hx
      exact mem_biUnion.mpr ⟨i,insideMem.mpr hi,hix⟩
  have hc : ((interGraph F).induce (V : Set (Fin r))).Connected := by
    apply connectedLabels hf h (fun i : V => i.val) hs (fun i hi => ⟨⟨i,insideMem.mpr hi⟩,rfl⟩)
    exact fun i j hne hdis => SimpleGraph.induce_adj.mpr
      (overlapAdj.mpr ⟨fun he => hne (Subtype.ext he),hdis⟩)
  obtain ⟨T,hT,ht⟩ := hc.exists_isTree_le
  obtain ⟨i⟩ := hc.nonempty
  exact ⟨T,⟨⟨i.val,i.property⟩,fun _ _ ha => SimpleGraph.induce_adj.mp (hT ha),ht⟩,he⟩

theorem prove_claim_8 : Audit.A2185.claim_8 := by
  intro n r _ _ K _ F hf
  ext P
  rw [productAssAll hf]
  constructor
  · rintro ⟨A,rfl,h⟩
    obtain ⟨T,hT,he⟩ := completeTree hf h
    exact ⟨inside F A,T,hT,by rw [treePrime,he]⟩
  · rintro ⟨V,T,⟨hne,hadj,ht⟩,rfl⟩
    obtain ⟨i,hi⟩ := hne
    obtain ⟨x,hx⟩ := hf i
    refine ⟨V.biUnion F,rfl,linkedLabels ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩ (fun j : V => j.val)
      (fun j _ h => mem_biUnion.mpr ⟨j.val,j.property,h⟩) ?_ ht.connected
      (fun a b h => (overlapAdj.mp (hadj a b h)).2)⟩
    intro y hy
    obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp hy
    exact ⟨⟨j,hj⟩,hjy⟩

theorem repeatLinks {r k : ℕ} (F : Fin r → Finset (Fin n)) (A : Finset (Fin n))
    (hk : 1 ≤ k) :
    linked (fun p : Fin k × Fin r => F p.2) A ↔ linked F A := by
  have _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp [linked,Prod.forall,Prod.exists]

theorem repeatedPowers {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin n) K)}
    (h : isTransversal I) (k : ℕ) (hk : 1 ≤ k) : assSet (I^k) = assSet I := by
  obtain ⟨r,F,_,hf,rfl⟩ := h
  let G (p : Fin k × Fin r) := F p.2
  have hg (i) : (G i).Nonempty := hf i.2
  have he : (∏ i, monomPrime K (F i))^k = ∏ p, monomPrime K (G p) := by
    rw [Fintype.prod_prod_type]
    simp [G]
  ext P
  rw [he,productAssAll hg,productAssAll hf]
  simp only [G,repeatLinks F _ hk]

theorem prove_claim_7 : Audit.A2185.claim_7 := by
  intro n _ K _ I hi
  constructor
  · refine ⟨⟨le_rfl,?_⟩,fun _ hk => hk.1⟩
    exact fun m hm => by rw [repeatedPowers hi m hm,pow_one]
  · ext P
    constructor
    · intro hp
      refine ⟨1,le_rfl,?_,by rwa [pow_one]⟩
      exact fun m hm => by rw [repeatedPowers hi m hm,pow_one]
    · rintro ⟨k,hk,_,hp⟩
      rwa [repeatedPowers hi k hk] at hp

theorem prove_claim_6 : Audit.A2185.claim_6 := by
  intro n hn K _ I hi
  rw [(prove_claim_7 n hn K I hi).2]

def mass (m : DegVec n) (A : Finset (Fin n)) : ℕ := ∑ x ∈ A, m x

theorem hallNecessary [Fintype ι] {F : ι → Finset (Fin n)} {m : DegVec n}
    (h : fits F univ m) (A : Finset (Fin n)) : (inside F A).card ≤ mass m A := by
  obtain ⟨f,hf,hle⟩ := fitsRestrict h (subset_univ (inside F A))
  have hc : (inside F A).card = ∑ x ∈ A, tally (inside F A) f x := by
    simp_rw [tallyCount]
    apply card_eq_sum_card_fiberwise
    exact fun i hi => insideMem.mp hi (hf i hi)
  exact hc.le.trans (sum_le_sum fun i _ => hle i)

-- Hall's theorem, with m(x) distinguishable slots for variable x.
theorem hallSufficient [Fintype ι] {F : ι → Finset (Fin n)} {m : DegVec n}
    (h : ∀ A, (inside F A).card ≤ mass m A) : fits F univ m := by
  let slots (A : Finset (Fin n)) : Finset (Σ _ : Fin n, ℕ) := A.sigma fun x => range (m x)
  let T (i : ι) := slots (F i)
  have ht (s : Finset ι) : s.card ≤ (s.biUnion T).card := by
    have hs : s ⊆ inside F (s.biUnion F) :=
      fun i hi => insideMem.mpr (fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
    have hm : mass m (s.biUnion F) = (slots (s.biUnion F)).card := by simp [mass,slots,card_sigma]
    apply (card_le_card hs).trans
    apply (h _).trans
    rw [hm]
    apply card_le_card
    intro t hh
    obtain ⟨ha,hb⟩ := mem_sigma.mp hh
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_sigma.mpr ⟨hx,hb⟩⟩
  obtain ⟨f,hf,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp ht
  refine ⟨fun i => (f i).1,fun i _ => (mem_sigma.mp (hg i)).1,?_⟩
  intro x
  rw [tallyCount, ← card_range (m x)]
  apply card_le_card_of_injOn (fun i => (f i).2)
  · intro i hi
    have he : (f i).1 = x := (mem_filter.mp hi).2
    rw [← he]
    exact (mem_sigma.mp (hg i)).2
  · intro i hi j hj he
    have hi' : (f i).1 = x := (mem_filter.mp hi).2
    have hj' : (f j).1 = x := (mem_filter.mp hj).2
    exact hf (Sigma.ext (hi'.trans hj'.symm) (heq_of_eq he))

theorem linkedTests [Fintype ι] {F : ι → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) {m : DegVec n}
    (h : ∀ A, linked F A → (inside F A).card ≤ mass m A)
    (A : Finset (Fin n)) : (inside F A).card ≤ mass m A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.Nonempty
    swap
    · have hem : inside F A = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun i hi => he ((hf i).mono (insideMem.mp hi)))
      rw [hem,card_empty]
      exact Nat.zero_le _
    by_cases hcov : ∀ x ∈ A, ∃ i, F i ⊆ A ∧ x ∈ F i
    swap
    · push Not at hcov
      obtain ⟨x,hx,hno⟩ := hcov
      have hs : inside F A ⊆ inside F (A.erase x) := by
        intro i hi
        apply insideMem.mpr
        intro y hy
        have hin := insideMem.mp hi
        exact mem_erase.mpr ⟨fun he => hno i hin (he ▸ hy),hin hy⟩
      exact (card_le_card hs).trans ((ih _ (erase_ssubset hx)).trans
        (sum_le_sum_of_subset (erase_subset _ _)))
    by_cases hlink : linked F A
    · exact h _ hlink
    have hfail : ¬ ∀ P : Fin n → Prop, (∀ i, F i ⊆ A → ∀ x ∈ F i, ∀ y ∈ F i, P x → P y) →
        ∀ x ∈ A, ∀ y ∈ A, P x → P y := fun h => hlink ⟨he,hcov,h⟩
    push Not at hfail
    obtain ⟨P,hP,x,hx,y,hy,px,py⟩ := hfail
    let B := A.filter P
    let C := A.filter (fun i => ¬ P i)
    have hb : B ⊂ A := ⟨filter_subset _ _, fun h => py (mem_filter.mp (h hy)).2⟩
    have hc : C ⊂ A := ⟨filter_subset _ _, fun h => (mem_filter.mp (h hx)).2 px⟩
    have hs : inside F A ⊆ inside F B ∪ inside F C := by
      intro i hi
      have h := insideMem.mp hi
      obtain ⟨z,hz⟩ := hf i
      by_cases hp : P z
      · exact mem_union_left _ (insideMem.mpr fun t ht => mem_filter.mpr ⟨h ht,hP i h z hz t ht hp⟩)
      · exact mem_union_right _ (insideMem.mpr fun t ht =>
          mem_filter.mpr ⟨h ht,fun hpt => hp (hP i h t ht z hz hpt)⟩)
    calc
      _ ≤ (inside F B).card + (inside F C).card := (card_le_card hs).trans (card_union_le _ _)
      _ ≤ mass m B + mass m C := Nat.add_le_add (ih _ hb) (ih _ hc)
      _ = _ := sum_filter_add_sum_filter_not A P m

theorem powerDemand {K : Type} [Field K] {r k : ℕ} {F : Fin r → Finset (Fin n)}
    (hf : ∀ i, (F i).Nonempty) (hk : 1 ≤ k) (f : MvPolynomial (Fin n) K) :
    f ∈ (∏ i, monomPrime K (F i)) ^ k ↔
      ∀ m ∈ f.support, ∀ A, linked F A → k*(inside F A).card ≤ mass m A := by
  let G (p : Fin k × Fin r) := F p.2
  have hg (i) : (G i).Nonempty := hf i.2
  have he : (∏ i, monomPrime K (F i))^k = ∏ p, monomPrime K (G p) := by
    rw [Fintype.prod_prod_type]
    simp [G]
  have hc (A : Finset (Fin n)) : (inside G A).card = k*(inside F A).card := by
    have heq : inside G A = (univ : Finset (Fin k)) ×ˢ inside F A := by
      ext p
      simp [insideMem,G]
    rw [heq,card_product,card_univ,Fintype.card_fin]
  rw [he,productCriterion hg]
  constructor
  · intro h m hm A _
    rw [← hc]
    exact hallNecessary (h m hm) A
  · intro h m hm
    apply hallSufficient
    apply linkedTests hg
    intro A hA
    rw [hc]
    exact h m hm A ((repeatLinks F A hk).mp hA)

theorem varPowerCriterion {K : Type} [Field K] {A : Finset (Fin n)} (ha : A.Nonempty)
    (k : ℕ) (f : MvPolynomial (Fin n) K) :
    f ∈ monomPrime K A ^ k ↔ ∀ m ∈ f.support, k ≤ mass m A := by
  let F (_ : Fin k) := A
  have he : monomPrime K A ^ k = ∏ i : Fin k, monomPrime K (F i) := by simp [F]
  rw [he,productCriterion (F := F) (fun _ => ha)]
  constructor
  · intro h m hm
    have ht := hallNecessary (h m hm) A
    simpa [inside,F] using ht
  · intro h m hm
    apply hallSufficient
    intro B
    by_cases hs : A ⊆ B
    · have hle : (inside F B).card ≤ k := by simpa using (inside F B).card_le_univ
      exact hle.trans ((h m hm).trans (sum_le_sum_of_subset hs))
    · have hh : inside F B = ∅ := by ext; simp [insideMem,F,hs]
      rw [hh,card_empty]
      exact Nat.zero_le _

theorem massAdd (u v : DegVec n) (A : Finset (Fin n)) : mass (u+v) A = mass u A + mass v A := by
  simp only [mass,Finsupp.add_apply,sum_add_distrib]

theorem cancelOutside {K : Type} [Field K] {A : Finset (Fin n)} (ha : A.Nonempty)
    (k : ℕ) {f g : MvPolynomial (Fin n) K} (h : f*g ∈ monomPrime K A ^ k)
    (hg : g ∉ monomPrime K A) : f ∈ monomPrime K A ^ k := by
  let P := monomPrime K A
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    have ht : P^(k+1) ≤ P^k := Ideal.pow_le_pow_right (by omega)
    have hf : f ∈ P^k := ih (ht h)
    let u := keepTerms f (fun m => mass m A < k+1)
    let v := keepTerms g (fun m => mass m A = 0)
    have hu : f-u ∈ P^(k+1) := by
      apply (varPowerCriterion ha _ _).mpr
      intro m hm
      exact le_of_not_gt (removedTerms hm)
    have hv : g-v ∈ P := by
      rw [← pow_one P]
      apply (varPowerCriterion ha _ _).mpr
      intro m hm
      exact Nat.pos_of_ne_zero (removedTerms hm)
    have hnv : v ≠ 0 := by
      intro he
      exact hg (by simpa [he] using hv)
    have huv : u*v ∈ P^(k+1) := by
      have hh : f*(g-v) ∈ P^(k+1) := by rw [pow_succ]; exact Ideal.mul_mem_mul hf hv
      have h' := (P^(k+1)).mul_mem_right v hu
      rw [show u*v = f*g - f*(g-v) - (f-u)*v by ring]
      exact (P^(k+1)).sub_mem ((P^(k+1)).sub_mem h hh) h'
    by_contra hn
    have hnu : u ≠ 0 := by
      intro he
      exact hn (by simpa [he] using hu)
    obtain ⟨m,hm⟩ := support_nonempty.mpr (mul_ne_zero hnu hnv)
    have hge := (varPowerCriterion ha _ _).mp huv m hm
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [massAdd,(keepSupport.mp hc).2,add_zero] at hge
    exact ((keepSupport.mp hb).2).not_ge hge

theorem varPowerPrimary {K : Type} [Field K] {A : Finset (Fin n)} (ha : A.Nonempty)
    {k : ℕ} (hk : 0 < k) :
    (monomPrime K A ^ k).IsPrimary ∧ (monomPrime K A ^ k).radical = monomPrime K A := by
  have hp := primeVariables K A
  have hr := (Ideal.radical_pow (monomPrime K A) hk.ne').trans hp.radical
  refine ⟨Ideal.isPrimary_iff.mpr ⟨?_,?_⟩,hr⟩
  · intro he
    exact hp.ne_top (top_unique (he ▸ Ideal.pow_le_self hk.ne'))
  · intro f g h
    rw [hr,or_iff_not_imp_right]
    exact cancelOutside ha k h

theorem variableInjective {K : Type} [Field K] :
    Function.Injective (monomPrime (n := n) K) := by
  intro A B h
  ext i
  rw [variableMember K A, variableMember K B, h]

-- An associated prime cannot be redundant in a decomposition with
-- distinct radicals. Combine witnesses outside that prime by multiplication.
theorem essentialComponent {K : Type} [Field K] {l : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {P Q : Fin l → Ideal (MvPolynomial (Fin n) K)} (hi : Function.Injective P)
    (hp : ∀ j, P j ∈ assSet I) (he : I = ⨅ j, Q j)
    (hq : ∀ j, (Q j).IsPrimary ∧ (Q j).radical = P j) (j : Fin l) :
    I < ⨅ i, ⨅ (_ : i ≠ j), Q i := by
  have hle (i : Fin l) : I ≤ Q i := he.le.trans (iInf_le _ i)
  refine lt_of_le_not_ge (le_iInf fun i => le_iInf fun _ => hle i) ?_
  intro hbad
  obtain ⟨hpj,f,hf⟩ := assWitness.mp (hp j)
  have hu (i : Fin l) : ∃ u, u ∉ P j ∧ (i ≠ j → u*f ∈ Q i) := by
    by_cases hij : i = j
    · exact ⟨1,hpj.one_notMem,fun h => (h hij).elim⟩
    by_cases hm : f ∈ Q i
    · exact ⟨1,hpj.one_notMem,fun _ => by simpa using hm⟩
    have hs : P j ≤ P i := by
      intro g hg
      have ht : f*g ∈ Q i := hle i (by rw [mul_comm]; exact (hf _).mp hg)
      rw [← (hq i).2]
      exact ((Ideal.isPrimary_iff.mp (hq i).1).2 ht).resolve_left hm
    have hnot : ¬ P i ≤ P j := fun heq => hij (hi (le_antisymm heq hs))
    obtain ⟨v,hv,hvj⟩ := Set.not_subset.mp
      (show ¬(P i : Set (MvPolynomial (Fin n) K)) ⊆ P j from hnot)
    have hvr : v ∈ (Q i).radical := (hq i).2.symm ▸ hv
    obtain ⟨b,hb⟩ := Ideal.mem_radical_iff.mp hvr
    exact ⟨v^b,fun h => hvj (hpj.mem_of_pow_mem b h),fun _ => (Q i).mul_mem_right _ hb⟩
  choose u hu' hmul using hu
  have hmem : (∏ i, u i)*f ∈ I := by
    apply hbad
    rw [Ideal.mem_iInf]
    intro i
    rw [Ideal.mem_iInf]
    intro hij
    exact Ideal.mem_of_dvd _ (mul_dvd_mul_right (prod_dvd_prod_of_subset {i} univ u
      (subset_univ _)) f) (by rw [prod_singleton]; exact hmul _ hij)
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ((hf _).mpr hmem)
  exact hu' i hi

theorem prove_claim_10 : Audit.A2185.claim_10 := by
  intro n r l _ hr K _ F P V T hf hi hass hmax k hk
  let I := ∏ i, monomPrime K (F i)
  let A (j : Fin l) := (V j).biUnion F
  let Q (j : Fin l) := P j ^ (k*(V j).card)
  have hp (j : Fin l) : P j = monomPrime K (A j) := (hmax j).2.1.symm
  have hmem (j : Fin l) : P j ∈ assSet I := by
    rw [show assSet I = Set.range P from hass.symm]
    exact Set.mem_range_self _
  have hl (j : Fin l) : linked F (A j) :=
    (productAss hf _).mp (show monomPrime K (A j) ∈ assSet I by rw [← hp]; exact hmem j)
  have he (j : Fin l) : inside F (A j) = V j := by
    obtain ⟨T',ht,hs⟩ := completeTree hf (hl j)
    apply (hmax j).2.2 _ T' ht
    · rw [treePrime,hs,← hp]
    · exact fun i hi => insideMem.mpr (fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
  have hq (j : Fin l) : (Q j).IsPrimary ∧ (Q j).radical = P j := by
    unfold Q
    rw [hp]
    exact varPowerPrimary (hl j).1 (Nat.mul_pos hk (card_pos.mpr (hmax j).1.1))
  have hdecomp : I^k = ⨅ j, Q j := by
    ext f
    unfold I
    rw [powerDemand hf hk,Ideal.mem_iInf]
    constructor
    · intro h j
      unfold Q
      rw [hp,← he, varPowerCriterion (hl j).1]
      exact fun m hm => h _ hm _ (hl j)
    · intro h m hm S hs
      have hS := (productAss (K := K) hf S).mpr hs
      rw [← hass] at hS
      obtain ⟨j,hj⟩ := hS
      have heq : A j = S := variableInjective ((hp j).symm.trans hj)
      subst S
      have ht := h j
      unfold Q at ht
      rw [hp,← he, varPowerCriterion (hl j).1] at ht
      exact ht _ hm
  have hI : isTransversal I := ⟨r,F,hr,hf,rfl⟩
  exact ⟨hdecomp,hq,essentialComponent hi (fun j => by rw [repeatedPowers hI k hk]; exact hmem j)
    hdecomp hq⟩

end Sub.S7963
