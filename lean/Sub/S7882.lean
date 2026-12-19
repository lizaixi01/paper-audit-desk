import Mathlib
import Audit.A2185

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7882

open Audit.A2185

open Finset

abbrev retained {n : ℕ} (L : Finset (Fin n)) := {i : Fin n // i ∉ L}

def restrictPowers {n : ℕ} (L : Finset (Fin n)) (u : Fin n → ℕ) (i : retained L) := u i

def remainingDegree {n : ℕ} (L : Finset (Fin n)) (u : Fin n → ℕ) :=
  ∑ i : retained L, restrictPowers L u i

def transfer {ι : Type} [DecidableEq ι] (u : ι → ℕ) (i j k : ι) :=
  u k + (if k = j then 1 else 0) - (if k = i then 1 else 0)

def exchangeLaw {n : ℕ} (B : Set (Fin n → ℕ)) :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ i, v i < u i → ∃ j, u j < v j ∧ transfer u i j ∈ B

theorem minimumExists {α : Type} {B : Set α} (hb : B.Nonempty) (w : α → ℕ) :
    ∃ a ∈ B, ∀ b ∈ B, w a ≤ w b := by
  classical
  obtain ⟨x,hx⟩ := hb
  have h : ∃ k, ∃ a ∈ B, w a = k := ⟨w x,x,hx,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec h
  exact ⟨a,ha,fun b hB => he.le.trans (Nat.find_min' h ⟨b,hB,rfl⟩)⟩

theorem degreeMove {n : ℕ} (L : Finset (Fin n)) (u : Fin n → ℕ) (i : retained L)
    (j : Fin n) (hi : 0 < u i) :
    remainingDegree L (transfer u i j) + 1 =
      remainingDegree L u + ∑ k : retained L, if k.val = j then 1 else 0 := by
  have hh (k : retained L) :
      transfer u i.val j k.val + (if k = i then 1 else 0) =
        u k + (if k.val = j then 1 else 0) := by
    by_cases hk : k = i
    · subst k
      simp [transfer]
      omega
    · have hn : k.val ≠ i.val := fun h => hk (Subtype.ext h)
      simp [transfer,hk,hn]
  have he := sum_congr (s₁ := univ) rfl (fun k _ => hh k)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at he
  exact he

theorem degreeExchange {n : ℕ} {L : Finset (Fin n)} {B : Set (Fin n → ℕ)}
    (hx : exchangeLaw B) {u v : Fin n → ℕ} (hu : u ∈ B)
    (hmin : ∀ w ∈ B, remainingDegree L u ≤ remainingDegree L w)
    (hv : v ∈ B) (i : retained L) (hi : v i < u i) :
    ∃ j : retained L, u j < v j ∧ transfer u i.val j.val ∈ B ∧
      remainingDegree L (transfer u i.val j.val) = remainingDegree L u := by
  obtain ⟨j, hj, hw⟩ := hx u hu v hv i hi
  have he := degreeMove L u i j (Nat.zero_lt_of_lt hi)
  have hnj : j ∉ L := by
    intro h
    have hn (k : retained L) : k.val ≠ j := by
      intro hk
      exact k.property (hk.symm ▸ h)
    simp only [ite_eq_right (hn _), sum_const_zero, add_zero] at he
    have hm := hmin _ hw
    omega
  let q : retained L := ⟨j, hnj⟩
  refine ⟨q,hj,hw,?_⟩
  have hs : (∑ k : retained L, if k.val = j then 1 else 0) = 1 := by
    rw [sum_eq_single q]
    · exact ite_eq_left rfl
    · intro k _ hk
      exact ite_eq_right (fun h => hk (Subtype.ext h))
    · exact fun hn => (hn (mem_univ _)).elim
  rw [hs] at he
  exact Nat.add_right_cancel he

theorem restrictMove {n : ℕ} {L : Finset (Fin n)} (u : Fin n → ℕ) (i j : retained L) :
    restrictPowers L (transfer u i.val j.val) = transfer (restrictPowers L u) i j := by
  funext k
  simp [restrictPowers,transfer,Subtype.val_inj]

def excess {n : ℕ} (L : Finset (Fin n)) (v u : Fin n → ℕ) :=
  ∑ i : retained L, (u i - v i)

theorem excessDrop {n : ℕ} {L : Finset (Fin n)} {u v : Fin n → ℕ} {i j : retained L}
    (hi : v i < u i) (hj : u j < v j) :
    excess L v (transfer u i.val j.val) + 1 = excess L v u := by
  have hn : i.val ≠ j.val := by
    intro he
    rw [he] at hi
    omega
  have hh (k : retained L) :
      (transfer u i.val j.val k.val - v k) + (if k = i then 1 else 0) = u k - v k := by
    by_cases he : k = i
    · subst k
      simp [transfer,hn]
      omega
    by_cases he' : k = j
    · subst k
      simp [transfer,hn.symm,he]
      omega
    simp [transfer, Subtype.val_inj, he, he']
  have ht := sum_congr (s₁ := univ) rfl (fun k _ => hh k)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at ht
  exact ht

-- Among the bases of least remaining degree, minimize the excess above a
-- prescribed exponent vector. Any positive excess permits another exchange.
theorem minimumDominates {n : ℕ} {L : Finset (Fin n)} {B : Set (Fin n → ℕ)}
    {d : ℕ} (hx : exchangeLaw B) (hl : ∀ u ∈ B, d ≤ remainingDegree L u)
    (hb : {u ∈ B | remainingDegree L u = d}.Nonempty)
    {v : Fin n → ℕ} (hv : v ∈ B) :
    ∃ u ∈ B, remainingDegree L u = d ∧ restrictPowers L u ≤ restrictPowers L v := by
  obtain ⟨u, ⟨hu,hud⟩, hm⟩ := minimumExists hb (excess L v)
  refine ⟨u,hu,hud,?_⟩
  intro i
  by_contra! hi
  obtain ⟨j,hj,hw,hd⟩ := degreeExchange hx hu (fun w hw => hud.le.trans (hl w hw)) hv i hi
  have he := hm _ ⟨hw,hd.trans hud⟩
  have hd' := excessDrop (i := i) (j := j) (u := u) (v := v) hi hj
  omega

theorem substMonomial {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n)) (u : Fin n → ℕ) :
    substHom K L (monomOf K u) = monomOf K (restrictPowers L u) := by
  rw [monomOf, monomOf, map_prod]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ L)]
  rw [prod_eq_one (fun i _ => by
    rw [map_pow, substHom, MvPolynomial.eval₂Hom_X', dite_eq_left i.property, one_pow]),
    one_mul]
  apply prod_congr rfl
  intro i _
  rw [map_pow, substHom, MvPolynomial.eval₂Hom_X', dite_eq_right i.property]
  rfl

theorem substitutePolymatroid {n : ℕ} {K : Type} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} (hi : isPolymatroidalOn I) (L : Finset (Fin n)) :
    isPolymatroidalOn (substSet K L I) := by
  obtain ⟨_,B,hb,_,hx,hI⟩ := hi
  obtain ⟨u₀,hu₀,hm⟩ := minimumExists hb (remainingDegree L)
  let d := remainingDegree L u₀
  let D := {u ∈ B | remainingDegree L u = d}
  have hd : D.Nonempty := ⟨u₀,hu₀,rfl⟩
  refine ⟨d, restrictPowers L '' D, hd.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hu.2
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ i hi
    obtain ⟨j,hj,hw,he⟩ := degreeExchange hx hu.1
      (fun w hw => hu.2.le.trans (hm w hw)) hv.1 i hi
    exact ⟨j,hj, _, ⟨hw, he.trans hu.2⟩, restrictMove u i j⟩
  · rw [substSet,hI,Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨v,hv,rfl⟩,rfl⟩
      rw [substMonomial]
      obtain ⟨u,hu,he,hdiv⟩ := minimumDominates hx hm hd hv
      have hdvd : monomOf K (restrictPowers L u) ∣ monomOf K (restrictPowers L v) :=
        prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (hdiv i))
      exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span ⟨_, ⟨u, ⟨hu,he⟩, rfl⟩, rfl⟩)
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨u,hu,rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨_, ⟨u, hu.1, rfl⟩, substMonomial K L u⟩

theorem prove_claim_1 : Audit.A2185.claim_1 := by
  intro n K _ I i hi
  exact substitutePolymatroid hi {i}

theorem prove_claim_2 : Audit.A2185.claim_2 := by
  intro n K _ I A hi _
  exact substitutePolymatroid hi (univ \ A)

-- Send variables indexed by A to X and all others to 1. The image of a
-- product of monomial primes records the total exponent on subsets of A.
noncomputable def testVariables {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i ∈ A then Polynomial.X else 1)

theorem testPrime {n : ℕ} (K : Type) [Field K] (A G : Finset (Fin n)) (hg : G.Nonempty) :
    Ideal.mapHom (testVariables K A) (monomPrime K G) =
      if G ⊆ A then Ideal.span {Polynomial.X} else 1 := by
  change Ideal.map _ _ = _
  rw [monomPrime, monomPrimeOn, Ideal.map_span, Set.image_image]
  split
  · next hs =>
    have he : (fun i => testVariables K A (MvPolynomial.X i)) '' (G : Set (Fin n)) =
        {Polynomial.X} := by
      ext y
      constructor
      · rintro ⟨i,hi,rfl⟩
        simp [testVariables, MvPolynomial.eval₂Hom_X', hs hi]
      · rintro rfl
        obtain ⟨i,hi⟩ := hg
        exact ⟨i,hi,by simp [testVariables, MvPolynomial.eval₂Hom_X', hs hi]⟩
    rw [he]
  · next hs =>
    obtain ⟨i, hi, hia⟩ := not_subset.mp hs
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    exact ⟨i,hi,by simp [testVariables, MvPolynomial.eval₂Hom_X', hia]⟩

theorem testProduct {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) (e : Finset (Fin n) → ℕ)
    (he : ∀ G, 0 < e G → G.Nonempty) :
    Ideal.mapHom (testVariables K A) (∏ G, monomPrime K G ^ e G) =
      Ideal.span {Polynomial.X ^ (∑ G ∈ A.powerset, e G)} := by
  have hf : (univ.filter fun G : Finset (Fin n) => G ⊆ A) = A.powerset := by
    ext
    simp
  rw [map_prod, ← Ideal.span_singleton_pow, ← prod_pow_eq_pow_sum, ← hf, prod_filter]
  refine prod_congr rfl ?_
  intro G _
  rw [map_pow]
  by_cases hg : e G = 0
  · simp [hg]
  rw [testPrime K A G (he G (Nat.pos_of_ne_zero hg))]
  split <;> simp

theorem exponentDetermined {n : ℕ} (K : Type) [Field K] (e f : Finset (Fin n) → ℕ)
    (he : ∀ G, 0 < e G → G.Nonempty) (hf : ∀ G, 0 < f G → G.Nonempty)
    (h : (∏ G, monomPrime K G ^ e G) = ∏ G, monomPrime K G ^ f G) :
    e = f := by
  have ht (A : Finset (Fin n)) : ∑ G ∈ A.powerset, e G = ∑ G ∈ A.powerset, f G := by
    have hh := congrArg (Ideal.mapHom (testVariables K A)) h
    rw [testProduct _ _ _ he, testProduct _ _ _ hf] at hh
    have hle := Ideal.span_singleton_le_span_singleton.mp hh.le
    have hge := Ideal.span_singleton_le_span_singleton.mp hh.ge
    apply le_antisymm
    · simpa only [Polynomial.natDegree_X_pow] using
        Polynomial.natDegree_le_of_dvd hge (pow_ne_zero _ Polynomial.X_ne_zero)
    · simpa only [Polynomial.natDegree_X_pow] using
        Polynomial.natDegree_le_of_dvd hle (pow_ne_zero _ Polynomial.X_ne_zero)
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hh := ht A
    have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ f ha] at hh
    have eq : ∑ G ∈ A.powerset.erase A, e G = ∑ G ∈ A.powerset.erase A, f G := by
      apply sum_congr rfl
      intro G hG
      obtain ⟨hne, hsub⟩ := mem_erase.mp hG
      exact ih G (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub, hne⟩)
    omega

theorem prove_claim_4 : Audit.A2185.claim_4 := by
  rintro n _ K _ I ⟨r,F,hr,hF,hI⟩
  let e (G : Finset (Fin n)) := (univ.filter fun i => F i = G).card
  have he : ∀ G, 0 < e G → G.Nonempty := by
    intro G hG
    obtain ⟨i,hi⟩ := card_pos.mp hG
    rw [← (mem_filter.mp hi).2]
    exact hF i
  have hp : I = ∏ G, monomPrime K G ^ e G := by
    rw [hI, ← prod_fiberwise_of_maps_to (g := F) (t := univ) (fun _ _ => mem_univ _)]
    apply prod_congr rfl
    intro G _
    rw [show monomPrime K G ^ e G = ∏ _i ∈ univ.filter (fun i => F i = G),
        monomPrime K G by rw [prod_const]]
    exact prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  refine ⟨e, ⟨he, ?_, hp⟩, ?_⟩
  · let i : Fin r := ⟨0,hr⟩
    exact ⟨F i, card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  · rintro f ⟨hf,_,hf'⟩
    exact exponentDetermined K f e hf he (hf'.symm.trans hp)

-- A bounded vector can be trimmed to any smaller total.
theorem trimExponents {ι : Type} [Fintype ι] (u : ι → ℕ) (d : ℕ)
    (hd : d ≤ ∑ i, u i) : ∃ v : ι → ℕ, (∀ i, v i ≤ u i) ∧ (∑ i, v i) = d := by
  classical
  induction d with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ d ih =>
    obtain ⟨v,hv,hs⟩ := ih (Nat.le_of_succ_le hd)
    have he : ∃ i, v i < u i := by
      by_contra! h
      have hu := sum_le_sum (s := univ) (fun i _ => h i)
      omega
    obtain ⟨j,hj⟩ := he
    refine ⟨fun i => v i + if i = j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · subst i
        simpa using hj
      · simpa [h] using hv i
    · rw [sum_add_distrib, hs, sum_ite_eq', ite_eq_left (mem_univ _)]

theorem betweenVectors {ι : Type} [Fintype ι] (l r : ι → ℕ) (d : ℕ)
    (hlr : ∀ i, l i ≤ r i) (hl : ∑ i, l i ≤ d) (hr : d ≤ ∑ i, r i) :
    ∃ v : ι → ℕ, (∀ i, l i ≤ v i ∧ v i ≤ r i) ∧ (∑ i, v i) = d := by
  have he : (∑ i, (r i - l i)) + ∑ i, l i = ∑ i, r i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hlr i)
  obtain ⟨u,hu,hs⟩ := trimExponents (fun i => r i - l i) (d - ∑ i, l i) (by omega)
  refine ⟨fun i => u i + l i, ?_, ?_⟩
  · intro i
    have h1 := hu i
    have h2 := hlr i
    change l i ≤ u i + l i ∧ u i + l i ≤ r i
    omega
  · rw [sum_add_distrib, hs, Nat.sub_add_cancel hl]

theorem splitExponents {ι : Type} [Fintype ι] (a u : ι → ℕ) (k d : ℕ)
    (hu : ∀ i, u i ≤ (k+1)*a i) (hs : ∑ i, u i = (k+1)*d) :
    ∃ v w : ι → ℕ, (∀ i, v i ≤ k*a i) ∧ (∑ i, v i) = k*d ∧
      (∀ i, w i ≤ a i) ∧ (∑ i, w i) = d ∧ ∀ i, u i = v i + w i := by
  let l (i : ι) := u i - k*a i
  let r (i : ι) := min (u i) (a i)
  have hl (i : ι) : l i ≤ r i := by
    have hi := hu i
    rw [Nat.succ_mul] at hi
    unfold l r
    omega
  have hl' : ∑ i, l i ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [mul_sum, ← hs]
    apply sum_le_sum
    intro i _
    by_cases h : k*a i ≤ u i
    · rw [Nat.succ_mul]
      have hle : k * l i ≤ k * a i := Nat.mul_le_mul_left k ((hl i).trans (min_le_right _ _))
      have he : k*a i + l i = u i := Nat.add_sub_of_le h
      omega
    · have he : l i = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      simp [he]
  have hr' : d ≤ ∑ i, r i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [mul_sum, ← hs]
    apply sum_le_sum
    intro i _
    unfold r
    rcases le_total (u i) (a i) with h | h
    · rw [min_eq_left h, Nat.succ_mul]; omega
    · rw [min_eq_right h]; exact hu i
  obtain ⟨w,hw,hw'⟩ := betweenVectors l r d hl hl' hr'
  have hwle (i : ι) : w i ≤ u i := (hw i).2.trans (min_le_left _ _)
  have he (i : ι) : u i = (u i - w i) + w i := (Nat.sub_add_cancel (hwle i)).symm
  refine ⟨fun i => u i - w i, w, ?_, ?_, fun i => (hw i).2.trans (min_le_right _ _), hw', he⟩
  · intro i
    have hi : u i - k*a i ≤ w i := (hw i).1
    change u i - w i ≤ k*a i
    omega
  · have hh := sum_congr (s₁ := univ) rfl (fun i _ => he i)
    rw [sum_add_distrib, hw', hs, Nat.succ_mul] at hh
    exact Nat.add_right_cancel hh.symm

theorem monomAdd {ι : Type} [DecidableEq ι] [Fintype ι] (K : Type) [Field K]
    (u v : ι → ℕ) : monomOf K (fun i => u i + v i) = monomOf K u * monomOf K v := by
  simp only [monomOf, pow_add, prod_mul_distrib]

theorem veronesePower {n : ℕ} (K : Type) [Field K] (d : ℕ) (a : Fin n → ℕ)
    (k : ℕ) (hk : 1 ≤ k) :
    veroneseIdeal K d a ^ k = veroneseIdeal K (k*d) (fun i => k*a i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ, ih]
    unfold veroneseIdeal veroneseIdealOn
    rw [Ideal.span_mul_span]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨_,⟨v,hv,hs,rfl⟩,_,⟨w,hw,ht,rfl⟩,rfl⟩
      refine ⟨fun i => v i + w i, ?_, ?_, (monomAdd K v w).symm⟩
      · intro i
        change v i + w i ≤ (k+1)*a i
        rw [Nat.succ_mul]
        exact Nat.add_le_add (hv i) (hw i)
      · rw [sum_add_distrib, hs, ht, Nat.succ_mul]
    · rintro ⟨u,hu,hs,rfl⟩
      obtain ⟨v,w,hv,he,hw,hf,heq⟩ := splitExponents a u k d hu hs
      rw [show u = (fun i => v i + w i) from funext heq, monomAdd]
      exact Set.mul_mem_mul ⟨v,hv,he,rfl⟩ ⟨w,hw,hf,rfl⟩

theorem degreeSingleton {n : ℕ} (u : Fin n → ℕ) (i : Fin n) :
    u i + remainingDegree {i} u = ∑ j, u j := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ ({i} : Finset (Fin n))) u
  rw [← Finset.sum_subtype ({i} : Finset (Fin n)) (fun _ => Iff.rfl), sum_singleton] at he
  exact he

theorem veroneseSubstitution {n : ℕ} (K : Type) [Field K] (d : ℕ) (a : Fin n → ℕ)
    (i : Fin n) (b : ℕ)
    (hb : IsGreatest {m : ℕ | ∃ u : Fin n → ℕ, (∀ j, u j ≤ a j) ∧ (∑ j, u j) = d ∧ u i = m} b) :
    substSet K {i} (veroneseIdeal K d a) =
      veroneseIdealOn K (d-b) (fun j : retained {i} => a j.val) := by
  obtain ⟨t,ht,hs,htb⟩ := hb.1
  have hba : b ≤ a i := htb ▸ ht i
  have hbd : b ≤ d := by
    have he := degreeSingleton t i
    omega
  unfold substSet veroneseIdeal veroneseIdealOn
  rw [Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨u,hu,hsu,rfl⟩,rfl⟩
    rw [substMonomial]
    have hui : u i ≤ b := hb.2 ⟨u,hu,hsu,rfl⟩
    have hsum : d-b ≤ ∑ j, restrictPowers {i} u j := by
      change d-b ≤ remainingDegree {i} u
      have hh := degreeSingleton u i
      omega
    obtain ⟨v,hv,he⟩ := trimExponents (restrictPowers {i} u) (d-b) hsum
    have hdvd : monomOf K v ∣ monomOf K (restrictPowers {i} u) :=
      prod_dvd_prod_of_dvd _ _ (fun j _ => pow_dvd_pow _ (hv j))
    exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span
      ⟨v, fun j => (hv j).trans (hu j), he, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,he,rfl⟩
    let u (j : Fin n) := if h : j ∈ ({i} : Finset (Fin n)) then b else v ⟨j,h⟩
    have hu (j : Fin n) : u j ≤ a j := by
      unfold u
      split
      · next hj => rwa [mem_singleton.mp hj]
      · next hj => exact hv ⟨j,hj⟩
    have hr : restrictPowers {i} u = v := by
      funext j
      exact dite_eq_right j.property
    have hsum : ∑ j, u j = d := by
      rw [← degreeSingleton u i, remainingDegree, hr, he,
        show u i = b from dite_eq_left (mem_singleton_self _), Nat.add_sub_of_le hbd]
    exact Ideal.subset_span ⟨_, ⟨u,hu,hsum,rfl⟩, (substMonomial K {i} u).trans (congrArg (monomOf K) hr)⟩

theorem prove_claim_11 : Audit.A2185.claim_11 := by
  intro n d K _ a _ _ _
  exact ⟨veronesePower K d a, veroneseSubstitution K d a⟩

theorem monomialInPrime {n : ℕ} (K : Type) [Field K] (u : Fin n → ℕ) (F : Finset (Fin n)) :
    monomOf K u ∈ monomPrime K F ↔ ∃ i ∈ F, 0 < u i := by
  constructor
  · intro hu
    by_contra! h
    let ev : MvPolynomial (Fin n) K →+* K :=
      MvPolynomial.eval₂Hom (RingHom.id K) (fun i => if i ∈ F then 0 else 1)
    have ht : monomPrime K F ≤ RingHom.ker ev := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change i ∈ F at hi
      apply RingHom.mem_ker.mpr
      simp [ev, MvPolynomial.eval₂Hom_X', hi]
    have he : ev (monomOf K u) = 1 := by
      rw [monomOf, map_prod]
      apply prod_eq_one
      intro i _
      rw [map_pow]
      by_cases hi : i ∈ F
      · rw [Nat.eq_zero_of_le_zero (h i hi), pow_zero]
      · simp [ev, MvPolynomial.eval₂Hom_X', hi]
    exact one_ne_zero (he.symm.trans (RingHom.mem_ker.mp (ht hu)))
  · rintro ⟨i,hi,hpos⟩
    have hx : MvPolynomial.X i ∈ monomPrime K F := Ideal.subset_span ⟨i,hi,rfl⟩
    have hdvd : (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ u i ∣ monomOf K u :=
      dvd_prod_of_mem _ (mem_univ i)
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ hpos.ne').trans hdvd) hx

theorem prove_claim_14 : Audit.A2185.claim_14 := by
  intro n d K _ a _ _ ha F i j hf hij hj hi
  let G := F.erase j ∪ {i}
  refine ⟨⟨G,rfl⟩, ?_⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨u,hu,hs,rfl⟩
  apply (monomialInPrime K u G).mpr
  by_contra! h
  have hi0 : u i = 0 := Nat.eq_zero_of_le_zero (h i (by simp [G]))
  let v := fun k => u (Equiv.swap i j k)
  have hv (k : Fin n) : v k ≤ a k := by
    unfold v
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left]
      exact (hu j).trans (ha i j hij.le)
    by_cases hkj : k = j
    · rw [hkj, Equiv.swap_apply_right, hi0]
      exact Nat.zero_le _
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact hu k
  have hm : monomOf K v ∈ veroneseIdeal K d a :=
    Ideal.subset_span ⟨v,hv,(Equiv.sum_comp (Equiv.swap i j) u).trans hs,rfl⟩
  obtain ⟨k,hk,hpos⟩ := (monomialInPrime K v F).mp (hf.2 hm)
  have hki : k ≠ i := fun he => hi (he ▸ hk)
  unfold v at hpos
  by_cases hkj : k = j
  · rw [hkj, Equiv.swap_apply_right, hi0] at hpos
    exact lt_irrefl _ hpos
  · rw [Equiv.swap_apply_of_ne_of_ne hki hkj] at hpos
    exact hpos.not_ge (h k (mem_union_left _ (mem_erase.mpr ⟨hkj,hk⟩)))

end Sub.S7882
