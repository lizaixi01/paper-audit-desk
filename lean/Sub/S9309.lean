import Mathlib
import Audit.A8657

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9309

open Audit.A8657

-- Proof body. Helper names carry the w69 tag.

open scoped Classical commutatorElement

theorem w69_card_pos (G : Type) [Group G] [Finite G] : 0 < Nat.card G :=
  Nat.card_pos

theorem w69_sigma_pos {p : ℕ} (hp : 0 < p) (G : Type) [Group G] :
    0 < sylowSigma p G :=
  pow_pos hp _

theorem w69_card_sylow {p : ℕ} {G : Type} [Group G] [Finite G]
    [Fact p.Prime] (P : Sylow p G) :
    Nat.card P = sylowSigma p G :=
  Sylow.card_eq_multiplicity P

theorem w69_sigma_pi (ι : Type) [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (p : ℕ) :
    sylowSigma p (∀ i, G i) = ∏ i, sylowSigma p (G i) := by
  unfold sylowSigma
  rw [Nat.card_pi,
    Nat.factorization_prod (fun i _ => (w69_card_pos (G i)).ne'),
    Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]

theorem w69_sigma_prod (G H : Type) [Group G] [Finite G] [Group H]
    [Finite H] (p : ℕ) :
    sylowSigma p (G × H) = sylowSigma p G * sylowSigma p H := by
  unfold sylowSigma
  rw [Nat.card_prod,
    Nat.factorization_mul (w69_card_pos G).ne' (w69_card_pos H).ne']
  simp [pow_add]

theorem w69_card_pi_subgroup (ι : Type) [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] (H : ∀ i, Subgroup (G i)) :
    Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i) := by
  rw [← Nat.card_pi]
  apply Nat.card_congr
  exact
    { toFun := fun x i => ⟨x.1 i, ((Subgroup.mem_pi Set.univ).mp x.2) i (Set.mem_univ i)⟩
      invFun := fun x =>
        ⟨fun i => (x i).1, (Subgroup.mem_pi Set.univ).mpr (fun i _ => (x i).2)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => funext (fun i => Subtype.ext rfl) }

theorem w69_card_prod_subgroup (G H : Type) [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) :
    Nat.card (A.prod B) = Nat.card A * Nat.card B := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Prod.ext rfl rfl }

theorem w69_proj_card (ι : Type) [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {p : ℕ} [Fact p.Prime]
    (P : Sylow p (∀ i, G i)) (i : ι) :
    Nat.card (Subgroup.map (Pi.evalMonoidHom G i) (P : Subgroup (∀ i, G i)))
      = sylowSigma p (G i) := by
  have hp : p.Prime := Fact.out
  set H : ∀ j, Subgroup (G j) :=
    fun j => Subgroup.map (Pi.evalMonoidHom G j) (P : Subgroup (∀ i, G i))
    with hH
  have hcardP : Nat.card P
      = p ^ (∑ j, (Nat.card (G j)).factorization p) := by
    rw [w69_card_sylow, w69_sigma_pi]
    simp only [sylowSigma]
    rw [Finset.prod_pow_eq_pow_sum]
  have hexp : ∀ j, ∃ k : ℕ, Nat.card (H j) = p ^ k
      ∧ k ≤ (Nat.card (G j)).factorization p := by
    intro j
    have hdvd : Nat.card (H j)
        ∣ p ^ (∑ j, (Nat.card (G j)).factorization p) := by
      rw [← hcardP]
      exact Subgroup.card_map_dvd _ _
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    refine ⟨k, hk, ?_⟩
    have hdvd2 : p ^ k ∣ Nat.card (G j) := by
      rw [← hk]
      exact Subgroup.card_subgroup_dvd_card _
    exact (hp.pow_dvd_iff_le_factorization (w69_card_pos (G j)).ne').mp hdvd2
  choose k hk using hexp
  have hle : (P : Subgroup (∀ i, G i)) ≤ Subgroup.pi Set.univ H := by
    intro x hx
    rw [Subgroup.mem_pi]
    intro j _
    exact ⟨x, hx, rfl⟩
  have hcardle : p ^ (∑ j, (Nat.card (G j)).factorization p)
      ≤ p ^ (∑ j, k j) := by
    calc p ^ (∑ j, (Nat.card (G j)).factorization p)
        = Nat.card P := hcardP.symm
      _ ≤ Nat.card (Subgroup.pi Set.univ H) := Subgroup.card_le_of_le hle
      _ = ∏ j, Nat.card (H j) := w69_card_pi_subgroup ι G H
      _ = p ^ (∑ j, k j) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl (fun j _ => (hk j).1)
  have hsumle : (∑ j, (Nat.card (G j)).factorization p) ≤ ∑ j, k j :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hcardle
  have hsumge : (∑ j, k j)
      ≤ ∑ j, (Nat.card (G j)).factorization p :=
    Finset.sum_le_sum (fun j _ => (hk j).2)
  have hsumeq : (∑ j, k j)
      = ∑ j, (Nat.card (G j)).factorization p :=
    le_antisymm hsumge hsumle
  have hki : k i = (Nat.card (G i)).factorization p :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => (hk j).2)).mp hsumeq i
      (Finset.mem_univ i)
  rw [(hk i).1, hki]
  rfl

noncomputable def w69_sylowPiEquiv (ι : Type) [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (p : ℕ) [Fact p.Prime] :
    Sylow p (∀ i, G i) ≃ ∀ i, Sylow p (G i) where
  toFun P i := Sylow.ofCard _ (w69_proj_card ι G P i)
  invFun Q := Sylow.ofCard
    (Subgroup.pi Set.univ (fun i => (Q i : Subgroup (G i)))) (by
    rw [w69_card_pi_subgroup]
    show (∏ i, Nat.card (Q i)) = sylowSigma p (∀ i, G i)
    rw [w69_sigma_pi]
    exact Finset.prod_congr rfl
      (fun i _ => w69_card_sylow (Q i)))
  left_inv P := by
    apply Sylow.ext
    simp only [Sylow.coe_ofCard]
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      rw [Subgroup.mem_pi]
      intro j _
      exact ⟨x, hx, rfl⟩
    · rw [w69_card_pi_subgroup, w69_card_sylow, w69_sigma_pi]
      exact le_of_eq (Finset.prod_congr rfl
        (fun i _ => w69_proj_card ι G P i))
  right_inv Q := by
    classical
    funext i
    apply Sylow.ext
    simp only [Sylow.coe_ofCard]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ((Subgroup.mem_pi Set.univ).mp hy) i (Set.mem_univ i)
    · intro hx
      refine ⟨Function.update 1 i x, ?_, ?_⟩
      · refine (Subgroup.mem_pi Set.univ).mpr ?_
        intro j _
        by_cases hji : j = i
        · subst hji
          simp [hx]
        · rw [Function.update_of_ne hji]; exact one_mem _
      · simp

theorem w69_nu_pi (ι : Type) [Fintype ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {p : ℕ} [Fact p.Prime] :
    sylowNu p (∀ i, G i) = ∏ i, sylowNu p (G i) := by
  unfold sylowNu
  rw [Nat.card_congr (w69_sylowPiEquiv ι G p), Nat.card_pi]

theorem w69_proj_card_prod (G H : Type) [Group G] [Finite G] [Group H]
    [Finite H] {p : ℕ} [Fact p.Prime] (P : Sylow p (G × H)) :
    Nat.card (Subgroup.map (MonoidHom.fst G H) (P : Subgroup (G × H)))
        = sylowSigma p G
      ∧ Nat.card (Subgroup.map (MonoidHom.snd G H) (P : Subgroup (G × H)))
        = sylowSigma p H := by
  have hp : p.Prime := Fact.out
  set A : Subgroup G :=
    Subgroup.map (MonoidHom.fst G H) (P : Subgroup (G × H)) with hA
  set B : Subgroup H :=
    Subgroup.map (MonoidHom.snd G H) (P : Subgroup (G × H)) with hB
  have hcardP : Nat.card P
      = p ^ ((Nat.card G).factorization p
          + (Nat.card H).factorization p) := by
    rw [w69_card_sylow, w69_sigma_prod]
    unfold sylowSigma
    rw [pow_add]
  have hexp : ∀ (K : Type) [Group K] [Finite K] (A' : Subgroup K),
      Nat.card A' ∣ Nat.card P →
      ∃ k : ℕ, Nat.card A' = p ^ k ∧ k ≤ (Nat.card K).factorization p := by
    intro K _ _ A' hdvd
    rw [hcardP] at hdvd
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    refine ⟨k, hk, ?_⟩
    have hdvd2 : p ^ k ∣ Nat.card K := by
      rw [← hk]
      exact Subgroup.card_subgroup_dvd_card _
    exact (hp.pow_dvd_iff_le_factorization (w69_card_pos K).ne').mp hdvd2
  obtain ⟨k₁, hk₁, hk₁le⟩ := hexp G A (Subgroup.card_map_dvd _ _)
  obtain ⟨k₂, hk₂, hk₂le⟩ := hexp H B (Subgroup.card_map_dvd _ _)
  have hle : (P : Subgroup (G × H)) ≤ A.prod B := by
    intro x hx
    constructor
    · exact ⟨x, hx, rfl⟩
    · exact ⟨x, hx, rfl⟩
  have hcardle : p ^ ((Nat.card G).factorization p
        + (Nat.card H).factorization p) ≤ p ^ (k₁ + k₂) := by
    calc p ^ ((Nat.card G).factorization p
          + (Nat.card H).factorization p)
        = Nat.card P := hcardP.symm
      _ ≤ Nat.card (A.prod B) := Subgroup.card_le_of_le hle
      _ = Nat.card A * Nat.card B := w69_card_prod_subgroup G H A B
      _ = p ^ (k₁ + k₂) := by rw [hk₁, hk₂, pow_add]
  have hsumle : (Nat.card G).factorization p
        + (Nat.card H).factorization p ≤ k₁ + k₂ :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hcardle
  have hk₁eq : k₁ = (Nat.card G).factorization p := by omega
  have hk₂eq : k₂ = (Nat.card H).factorization p := by omega
  constructor
  · rw [hk₁, hk₁eq]; rfl
  · rw [hk₂, hk₂eq]; rfl

noncomputable def w69_sylowProdEquiv (G H : Type) [Group G] [Finite G]
    [Group H] [Finite H] (p : ℕ) [Fact p.Prime] :
    Sylow p (G × H) ≃ Sylow p G × Sylow p H where
  toFun P := (Sylow.ofCard _ (w69_proj_card_prod G H P).1,
    Sylow.ofCard _ (w69_proj_card_prod G H P).2)
  invFun Q := Sylow.ofCard
    ((Q.1 : Subgroup G).prod (Q.2 : Subgroup H)) (by
    rw [w69_card_prod_subgroup]
    show Nat.card Q.1 * Nat.card Q.2 = sylowSigma p (G × H)
    rw [w69_sigma_prod, w69_card_sylow Q.1, w69_card_sylow Q.2])
  left_inv P := by
    apply Sylow.ext
    simp only [Sylow.coe_ofCard]
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rw [w69_card_prod_subgroup]
      show Nat.card (Subgroup.map (MonoidHom.fst G H)
            (P : Subgroup (G × H)))
          * Nat.card (Subgroup.map (MonoidHom.snd G H)
            (P : Subgroup (G × H))) ≤ Nat.card P
      rw [(w69_proj_card_prod G H P).1, (w69_proj_card_prod G H P).2,
        w69_card_sylow P, w69_sigma_prod]
  right_inv Q := by
    apply Prod.ext <;> apply Sylow.ext <;> simp only [Sylow.coe_ofCard]
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.1
      · intro hx
        exact ⟨(x, 1), ⟨hx, one_mem _⟩, rfl⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.2
      · intro hx
        exact ⟨(1, x), ⟨one_mem _, hx⟩, rfl⟩

theorem w69_nu_prod (G H : Type) [Group G] [Finite G] [Group H]
    [Finite H] {p : ℕ} [Fact p.Prime] :
    sylowNu p (G × H) = sylowNu p G * sylowNu p H := by
  unfold sylowNu
  rw [Nat.card_congr (w69_sylowProdEquiv G H p), Nat.card_prod]

theorem w69_primeFactors_prod (G H : Type) [Group G] [Finite G]
    [Group H] [Finite H] :
    (Nat.card (G × H)).primeFactors
      = (Nat.card G).primeFactors ∪ (Nat.card H).primeFactors := by
  rw [Nat.card_prod,
    Nat.primeFactors_mul (w69_card_pos G).ne' (w69_card_pos H).ne']

theorem w69_gamma_prod (G H : Type) [Group G] [Finite G] [Group H]
    [Finite H] :
    sylowGamma (G × H)
      = ∑ p ∈ (Nat.card G).primeFactors ∪ (Nat.card H).primeFactors,
          ((sylowNu p G * sylowNu p H : ℕ) : ℚ)
            / (((sylowSigma p G * sylowSigma p H : ℕ) : ℚ) + 1) := by
  unfold sylowGamma
  rw [w69_primeFactors_prod]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime : p.Prime := by
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (Nat.mem_primeFactors.mp hp).1
    · exact (Nat.mem_primeFactors.mp hp).1
  haveI : Fact p.Prime := ⟨hprime⟩
  rw [w69_nu_prod, w69_sigma_prod]

theorem w69_nu_nilpotent (N : Type) [Group N] [Finite N]
    (hN : Group.IsNilpotent N) {p : ℕ} [Fact p.Prime] :
    sylowNu p N = 1 := by
  have hnorm : ∀ p : ℕ, Fact p.Prime → ∀ P : Sylow p N,
      (P : Subgroup N).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mp hN
  obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
  haveI : Unique (Sylow p N) := Sylow.unique_of_normal P (hnorm p inferInstance P)
  unfold sylowNu
  simp

theorem w69_sigma_eq_one_of_not_dvd {p : ℕ} {G : Type} [Group G]
    [Finite G] (h : ¬ p ∣ Nat.card G) : sylowSigma p G = 1 := by
  unfold sylowSigma
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

theorem w69_nu_eq_one_of_not_dvd {p : ℕ} (hp : p.Prime) {G : Type}
    [Group G] [Finite G] (h : ¬ p ∣ Nat.card G) : sylowNu p G = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsub : Subsingleton (Sylow p G) := by
    constructor
    intro P Q
    apply Sylow.ext
    have hP : (P : Subgroup G) = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      rw [w69_card_sylow, w69_sigma_eq_one_of_not_dvd h]
    have hQ : (Q : Subgroup G) = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      rw [w69_card_sylow, w69_sigma_eq_one_of_not_dvd h]
    rw [hP, hQ]
  unfold sylowNu
  simp

theorem prove_claim_2 : claim_2 := by
  intro p G _ _ hp hdvd
  exact ⟨w69_nu_eq_one_of_not_dvd hp hdvd,
    w69_sigma_eq_one_of_not_dvd hdvd⟩

theorem prove_claim_3 : claim_3 := by
  intro ι _ G _ _ p hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, w69_nu_pi ι G, w69_sigma_pi ι G p, ?_, ?_⟩
  · intro P
    refine ⟨w69_sylowPiEquiv ι G p P, ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      rw [Subgroup.mem_pi]
      intro j _
      exact ⟨x, hx, rfl⟩
    · rw [w69_card_pi_subgroup, w69_card_sylow, w69_sigma_pi]
      exact le_of_eq (Finset.prod_congr rfl
        (fun i _ => w69_proj_card ι G P i))
  · intro Q
    refine ⟨(w69_sylowPiEquiv ι G p).symm Q, ?_⟩
    rfl
  · classical
    rw [Nat.card_pi]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hq
      have hq' := Nat.mem_primeFactors.mp hq
      obtain ⟨i, -, hi⟩ := (hq'.1.prime.dvd_finsetProd_iff _).mp hq'.2.1
      exact ⟨i, Nat.mem_primeFactors.mpr
        ⟨hq'.1, hi, (w69_card_pos (G i)).ne'⟩⟩
    · rintro ⟨i, hi⟩
      have hi' := Nat.mem_primeFactors.mp hi
      refine Nat.mem_primeFactors.mpr ⟨hi'.1, ?_, ?_⟩
      · exact hi'.2.1.trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      · exact Finset.prod_ne_zero_iff.mpr
          (fun j _ => (w69_card_pos (G j)).ne')
  · unfold sylowGamma
    rw [Nat.card_pi]
    apply Finset.sum_congr rfl
    intro q hq
    have hprime : q.Prime := (Nat.mem_primeFactors.mp hq).1
    haveI : Fact q.Prime := ⟨hprime⟩
    rw [w69_nu_pi, w69_sigma_pi]
    push_cast
    ring

theorem w69_gamma_nilpotent_prod (H N : Type) [Group H] [Finite H]
    [Group N] [Finite N] (hN : Group.IsNilpotent N) :
    sylowGamma (H × N)
      = ∑ p ∈ (Nat.card H).primeFactors,
          (sylowNu p H : ℚ)
            / ((sylowSigma p H : ℚ) * (sylowSigma p N : ℚ) + 1)
        + ∑ q ∈ (Nat.card N).primeFactors \ (Nat.card H).primeFactors,
            1 / ((sylowSigma q N : ℚ) + 1) := by
  classical
  rw [w69_gamma_prod]
  have hunion : (Nat.card H).primeFactors ∪ (Nat.card N).primeFactors
      = (Nat.card H).primeFactors
        ∪ ((Nat.card N).primeFactors \ (Nat.card H).primeFactors) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, Finset.sum_union]
  · congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      haveI : Fact p.Prime := ⟨hprime⟩
      rw [w69_nu_nilpotent N hN]
      push_cast
      ring
    · apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hprime : q.Prime := (Nat.mem_primeFactors.mp hq.1).1
      haveI : Fact q.Prime := ⟨hprime⟩
      have hndvd : ¬ q ∣ Nat.card H := by
        intro hd
        exact hq.2 (Nat.mem_primeFactors.mpr
          ⟨hprime, hd, (w69_card_pos H).ne'⟩)
      rw [w69_nu_eq_one_of_not_dvd hprime hndvd,
        w69_sigma_eq_one_of_not_dvd hndvd, w69_nu_nilpotent N hN]
      push_cast
      ring
  · rw [Finset.disjoint_left]
    intro q hq hq2
    exact (Finset.mem_sdiff.mp hq2).2 hq

theorem prove_claim_4 : claim_4 := by
  classical
  intro H N _ _ _ _ hN
  refine ⟨fun p hp => by
      haveI : Fact p.Prime := ⟨hp⟩
      exact w69_nu_nilpotent N hN, ?_, ?_⟩
  · rw [w69_gamma_prod]
    apply Finset.sum_congr rfl
    intro p hp
    have hprime : p.Prime := by
      rw [Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (Nat.mem_primeFactors.mp hp).1
      · exact (Nat.mem_primeFactors.mp hp).1
    haveI : Fact p.Prime := ⟨hprime⟩
    rw [w69_nu_nilpotent N hN]
    push_cast
    ring
  rw [w69_gamma_nilpotent_prod H N hN]
  have hgammaH : sylowGamma H
      = ∑ p ∈ (Nat.card H).primeFactors,
          (sylowNu p H : ℚ) / ((sylowSigma p H : ℚ) + 1) := rfl
  rw [hgammaH, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hsub : ∑ p ∈ (Nat.card H).primeFactors,
        ((sylowNu p H : ℚ)
            / ((sylowSigma p H : ℚ) * (sylowSigma p N : ℚ) + 1)
          - (sylowNu p H : ℚ) / ((sylowSigma p H : ℚ) + 1))
      = ∑ p ∈ (Nat.card H).primeFactors ∩ (Nat.card N).primeFactors,
          ((sylowNu p H : ℚ)
              / ((sylowSigma p H : ℚ) * (sylowSigma p N : ℚ) + 1)
            - (sylowNu p H : ℚ) / ((sylowSigma p H : ℚ) + 1)) := by
    apply Eq.symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hpnot
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hndvd : ¬ p ∣ Nat.card N := by
      intro hd
      exact hpnot (Finset.mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr
          ⟨hprime, hd, (w69_card_pos N).ne'⟩⟩)
    rw [w69_sigma_eq_one_of_not_dvd hndvd]
    push_cast
    ring
  rw [hsub]

theorem w69_card_a5 : Nat.card a5Group = 60 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem w69_pf_a5 : (Nat.card a5Group).primeFactors = {2, 3, 5} := by
  rw [w69_card_a5]
  decide +kernel

theorem w69_sigma_a5_2 : sylowSigma 2 a5Group = 4 := by
  unfold sylowSigma
  rw [w69_card_a5]
  decide +kernel

theorem w69_sigma_a5_3 : sylowSigma 3 a5Group = 3 := by
  unfold sylowSigma
  rw [w69_card_a5]
  decide +kernel

theorem w69_sigma_a5_5 : sylowSigma 5 a5Group = 5 := by
  unfold sylowSigma
  rw [w69_card_a5]
  decide +kernel

theorem w69_count_order_a5 {p m : ℕ} (hp : p.Prime)
    (hcount : (Finset.univ.filter (fun f : Equiv.Perm (Fin 5) =>
      Equiv.Perm.sign f = 1 ∧ f ^ p = 1 ∧ f ≠ 1)).card = m) :
    (Finset.univ.filter (fun x : a5Group => orderOf x = p)).card = m := by
  classical
  rw [← hcount]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact Equiv.Perm.mem_alternatingGroup.mp x.2
    · have h : x ^ p = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [hx.2])
      have h2 := congrArg Subtype.val h
      simpa using h2
    · intro h1
      have : x = 1 := Subtype.ext h1
      rw [this] at hx
      simp at hx
      have := hp.two_le
      omega
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨-, hsign, hpow, hne⟩ := hf
    refine ⟨⟨f, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : orderOf (⟨f, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩
        : a5Group) ∣ p := by
      rw [orderOf_dvd_iff_pow_eq_one]
      apply Subtype.ext
      show f ^ p = 1
      exact hpow
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exfalso
      apply hne
      have : (⟨f, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩
          : a5Group) = 1 := orderOf_eq_one_iff.mp h1
      exact congrArg Subtype.val this
    · exact hp'

theorem w69_piece_card {G : Type} [Group G] [Finite G]
    {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (s : Finset G)
    (hs : ∀ x : G, x ∈ s) :
    (s.filter (fun x : G =>
      x ∈ (P : Subgroup G) ∧ x ≠ 1)).card = sylowSigma p G - 1 := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  have hbij : (s.filter (fun x : G =>
        x ∈ (P : Subgroup G) ∧ x ≠ 1)).card
      = (Finset.univ.filter (fun y : P => y ≠ 1)).card := by
    apply Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, fun h =>
        hx.2.2 (congrArg Subtype.val h)⟩
    · intro x _ y _ hxy
      exact congrArg Subtype.val hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨y.1, Finset.mem_filter.mpr
        ⟨hs y.1, y.2, fun h => hy.2 (Subtype.ext h)⟩, rfl⟩
  rw [hbij]
  have hset : Finset.univ.filter (fun y : P => y ≠ 1)
      = Finset.univ \ {1} := by
    ext y
    simp
  rw [hset, Finset.card_sdiff]
  simp only [Finset.singleton_inter_of_mem (Finset.mem_univ (1 : P)),
    Finset.card_singleton, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  exact congrArg (fun n : ℕ => n - 1) (w69_card_sylow P)

theorem w69_order_of_mem_sylow {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hsigma : sylowSigma p G = p) {x : G} {P : Sylow p G}
    (hxP : x ∈ (P : Subgroup G)) (hx1 : x ≠ 1) : orderOf x = p := by
  have hdvd : orderOf x ∣ p := by
    have h := Subgroup.orderOf_dvd_natCard (P : Subgroup G) hxP
    rwa [w69_card_sylow, hsigma] at h
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · exact absurd (orderOf_eq_one_iff.mp h1) hx1
  · exact hp'

theorem w69_nu_prime_sylow {G : Type} [Group G] [Finite G] [Fintype G]
    {p m : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hsigma : sylowSigma p G = p)
    (hcount : (Finset.univ.filter
      (fun x : G => orderOf x = p)).card = m) :
    sylowNu p G * (p - 1) = m := by
  classical
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  have hunion : Finset.univ.filter (fun x : G => orderOf x = p)
      = Finset.univ.biUnion (fun P : Sylow p G =>
          Finset.univ.filter (fun x : G =>
            x ∈ (P : Subgroup G) ∧ x ≠ 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro hx
      have hx1 : x ≠ 1 := by
        intro h
        rw [h] at hx
        simp at hx
        have := hp.two_le
        omega
      refine ⟨Sylow.ofCard (Subgroup.zpowers x) ?_, ?_, hx1⟩
      · rw [Nat.card_zpowers, hx]
        exact hsigma.symm
      · exact Subgroup.mem_zpowers x
    · rintro ⟨P, hxP, hx1⟩
      exact w69_order_of_mem_sylow hp hsigma hxP hx1
  have hdisj : ((Finset.univ : Finset (Sylow p G)) : Set _).PairwiseDisjoint
      (fun P : Sylow p G => Finset.univ.filter (fun x : G =>
        x ∈ (P : Subgroup G) ∧ x ≠ 1)) := by
    intro P _ Q _ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_filter] at hxP hxQ
    apply hPQ
    apply Sylow.ext
    have horder : orderOf x = p :=
      w69_order_of_mem_sylow hp hsigma hxP.2.1 hxP.2.2
    have hleP : Subgroup.zpowers x ≤ (P : Subgroup G) :=
      Subgroup.zpowers_le.mpr hxP.2.1
    have hleQ : Subgroup.zpowers x ≤ (Q : Subgroup G) :=
      Subgroup.zpowers_le.mpr hxQ.2.1
    have hcard : Nat.card (P : Subgroup G)
        ≤ Nat.card (Subgroup.zpowers x) := by
      rw [w69_card_sylow, hsigma, Nat.card_zpowers, horder]
    have hcardQ : Nat.card (Q : Subgroup G)
        ≤ Nat.card (Subgroup.zpowers x) := by
      rw [w69_card_sylow, hsigma, Nat.card_zpowers, horder]
    have e1 := Subgroup.eq_of_le_of_card_ge hleP hcard
    have e2 := Subgroup.eq_of_le_of_card_ge hleQ hcardQ
    rw [← e1, ← e2]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj] at hcard
  rw [hcount] at hcard
  rw [hcard]
  rw [Finset.sum_congr rfl (g := fun _ : Sylow p G => p - 1)
    (fun P _ => by rw [w69_piece_card P Finset.univ (fun x => Finset.mem_univ x), hsigma])]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

theorem w69_nu_a5_3 : sylowNu 3 a5Group = 10 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := w69_nu_prime_sylow (G := a5Group) (p := 3) (m := 20)
    (by norm_num) w69_sigma_a5_3
    (w69_count_order_a5 (by norm_num) (by decide +kernel))
  omega

theorem w69_nu_a5_5 : sylowNu 5 a5Group = 6 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := w69_nu_prime_sylow (G := a5Group) (p := 5) (m := 24)
    (by norm_num) w69_sigma_a5_5
    (w69_count_order_a5 (by norm_num) (by decide +kernel))
  omega

theorem w69_a5_sq (x : a5Group) (h4 : x ^ 4 = 1) : x ^ 2 = 1 := by
  by_contra h2
  have hdec : ∀ f : Equiv.Perm (Fin 5), Equiv.Perm.sign f = 1 →
      ¬ (f ^ 4 = 1 ∧ f ^ 2 ≠ 1) := by decide +kernel
  apply hdec x.1 (Equiv.Perm.mem_alternatingGroup.mp x.2)
  constructor
  · have := congrArg Subtype.val h4
    simpa using this
  · intro h
    apply h2
    apply Subtype.ext
    show (x ^ 2).1 = (1 : a5Group).1
    simpa using h

theorem w69_sq_of_mem_sylow2 {x : a5Group} {P : Sylow 2 a5Group}
    (hxP : x ∈ (P : Subgroup a5Group)) (hx1 : x ≠ 1) : x ^ 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hdvd : orderOf x ∣ 4 := by
    have h := Subgroup.orderOf_dvd_natCard (P : Subgroup a5Group) hxP
    rwa [w69_card_sylow, w69_sigma_a5_2] at h
  have h4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact w69_a5_sq x h4

theorem w69_centralizer_card {x : a5Group} (hx2 : x ^ 2 = 1)
    (hx1 : x ≠ 1) :
    Nat.card (Subgroup.centralizer ({x} : Set a5Group)) = 4 := by
  classical
  have hdec : ∀ f : Equiv.Perm (Fin 5), Equiv.Perm.sign f = 1 →
      f ^ 2 = 1 → f ≠ 1 →
      (Finset.univ.filter (fun g : Equiv.Perm (Fin 5) =>
        Equiv.Perm.sign g = 1 ∧ g * f = f * g)).card = 4 := by
    decide +kernel
  have hx2' : x.1 ^ 2 = 1 := by
    have := congrArg Subtype.val hx2
    simpa using this
  have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext h)
  have hcount := hdec x.1
    (Equiv.Perm.mem_alternatingGroup.mp x.2) hx2' hx1'
  have hbij : (Finset.univ.filter (fun g : a5Group =>
        g * x = x * g)).card = 4 := by
    rw [← hcount]
    apply Finset.card_bij (fun g _ => g.1)
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _,
        Equiv.Perm.mem_alternatingGroup.mp g.2, ?_⟩
      have := congrArg Subtype.val hg.2
      simpa using this
    · intro g _ h _ hgh
      exact Subtype.ext hgh
    · intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨-, hsign, hcomm⟩ := hf
      refine ⟨⟨f, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      show f * x.1 = x.1 * f
      exact hcomm
  have hcard : Nat.card (Subgroup.centralizer ({x} : Set a5Group))
      = (Finset.univ.filter (fun g : a5Group => g * x = x * g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h
      exact (h x (Set.mem_singleton x)).symm
    · intro h y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h.symm
  rw [hcard, hbij]

theorem w69_nu_a5_2 : sylowNu 2 a5Group = 5 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hcount : (Finset.univ.filter
      (fun x : a5Group => orderOf x = 2)).card = 15 :=
    w69_count_order_a5 (by norm_num) (by decide +kernel)
  letI : Fintype (Sylow 2 a5Group) := Fintype.ofFinite _
  have hunion : Finset.univ.filter (fun x : a5Group => orderOf x = 2)
      = Finset.univ.biUnion (fun P : Sylow 2 a5Group =>
          Finset.univ.filter (fun x : a5Group =>
            x ∈ (P : Subgroup a5Group) ∧ x ≠ 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro hx
      have hx1 : x ≠ 1 := by
        intro h
        rw [h] at hx
        simp at hx
      have hpg : IsPGroup 2 (Subgroup.zpowers x) := by
        apply IsPGroup.of_card (n := 1)
        rw [Nat.card_zpowers, hx]
        norm_num
      obtain ⟨P, hle⟩ := hpg.exists_le_sylow
      exact ⟨P, hle (Subgroup.mem_zpowers x), hx1⟩
    · rintro ⟨P, hxP, hx1⟩
      have h2 := w69_sq_of_mem_sylow2 hxP hx1
      have hdvd : orderOf x ∣ 2 :=
        orderOf_dvd_iff_pow_eq_one.mpr h2
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd
        with h1 | h2'
      · exact absurd (orderOf_eq_one_iff.mp h1) hx1
      · exact h2'
  have hdisj : ((Finset.univ : Finset (Sylow 2 a5Group)) : Set _)
      |>.PairwiseDisjoint
      (fun P : Sylow 2 a5Group => Finset.univ.filter
        (fun x : a5Group => x ∈ (P : Subgroup a5Group) ∧ x ≠ 1)) := by
    intro P _ Q _ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_filter] at hxP hxQ
    apply hPQ
    apply Sylow.ext
    have hx2 : x ^ 2 = 1 := w69_sq_of_mem_sylow2 hxP.2.1 hxP.2.2
    have hcent : Nat.card (Subgroup.centralizer ({x} : Set a5Group))
        = 4 := w69_centralizer_card hx2 hxP.2.2
    have hle : ∀ R : Sylow 2 a5Group,
        x ∈ (R : Subgroup a5Group) →
        (R : Subgroup a5Group)
          ≤ Subgroup.centralizer ({x} : Set a5Group) := by
      intro R hxR y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      by_cases hy1 : y = 1
      · rw [hy1, mul_one, one_mul]
      · have hy2 : y ^ 2 = 1 := w69_sq_of_mem_sylow2 hy hy1
        have hxy : (x * y) ^ 2 = 1 := by
          by_cases hxy1 : x * y = 1
          · rw [hxy1]
            norm_num
          · exact w69_sq_of_mem_sylow2
              (mul_mem hxR hy) hxy1
        have hinv : (x * y)⁻¹ = x * y :=
          inv_eq_of_mul_eq_one_left (by
            have : (x * y) * (x * y) = 1 := by
              have h := hxy
              rwa [pow_two] at h
            exact this)
        have hxinv : x⁻¹ = x :=
          inv_eq_of_mul_eq_one_left (by rwa [pow_two] at hx2)
        have hyinv : y⁻¹ = y :=
          inv_eq_of_mul_eq_one_left (by rwa [pow_two] at hy2)
        calc x * y = (x * y)⁻¹ := hinv.symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hxinv, hyinv]
    have e1 : (P : Subgroup a5Group)
        = Subgroup.centralizer ({x} : Set a5Group) :=
      Subgroup.eq_of_le_of_card_ge (hle P hxP.2.1) (by
        rw [hcent, w69_card_sylow, w69_sigma_a5_2])
    have e2 : (Q : Subgroup a5Group)
        = Subgroup.centralizer ({x} : Set a5Group) :=
      Subgroup.eq_of_le_of_card_ge (hle Q hxQ.2.1) (by
        rw [hcent, w69_card_sylow, w69_sigma_a5_2])
    rw [e1, e2]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, hcount] at hcard
  have hsum : ∑ P : Sylow 2 a5Group,
      (Finset.univ.filter (fun x : a5Group =>
        x ∈ (P : Subgroup a5Group) ∧ x ≠ 1)).card
      = sylowNu 2 a5Group * 3 := by
    rw [Finset.sum_congr rfl (g := fun _ : Sylow 2 a5Group => 3)
      (fun P _ => by
        have h := w69_piece_card P Finset.univ
          (fun x => Finset.mem_univ x)
        rw [w69_sigma_a5_2] at h
        convert h using 2
        · ext x
          simp)]
    rw [Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  omega

theorem w69_gamma_a5 : sylowGamma a5Group = 9 / 2 := by
  unfold sylowGamma
  rw [w69_pf_a5]
  simp only [Finset.sum_insert (by norm_num : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by norm_num : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton]
  rw [w69_nu_a5_2, w69_nu_a5_3, w69_nu_a5_5,
    w69_sigma_a5_2, w69_sigma_a5_3, w69_sigma_a5_5]
  norm_num

theorem prove_claim_5 : claim_5 := by
  exact ⟨w69_nu_a5_2, w69_sigma_a5_2, w69_nu_a5_3, w69_sigma_a5_3,
    w69_nu_a5_5, w69_sigma_a5_5, w69_gamma_a5⟩

theorem w69_gamma_a5_prod (N : Type) [Group N] [Finite N]
    (hN : Group.IsNilpotent N) :
    sylowGamma (a5Group × N)
      = 5 / (4 * (sylowSigma 2 N : ℚ) + 1)
        + 10 / (3 * (sylowSigma 3 N : ℚ) + 1)
        + 6 / (5 * (sylowSigma 5 N : ℚ) + 1)
        + ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
            1 / ((sylowSigma q N : ℚ) + 1) := by
  rw [w69_gamma_nilpotent_prod a5Group N hN, w69_pf_a5]
  simp only [Finset.sum_insert (by norm_num : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by norm_num : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, w69_nu_a5_2, w69_nu_a5_3, w69_nu_a5_5,
    w69_sigma_a5_2, w69_sigma_a5_3, w69_sigma_a5_5]
  push_cast
  ring

theorem prove_claim_6 : claim_6 := by
  intro N _ _ hN
  refine ⟨w69_gamma_a5_prod N hN, ?_, ?_⟩
  · rw [w69_gamma_a5_prod N hN]
    ring
  · rw [w69_gamma_a5_prod N hN]
    constructor <;> intro h <;> linarith

theorem w69_sigma_eq_one_iff {p : ℕ} (hp : p.Prime) {G : Type}
    [Group G] [Finite G] :
    sylowSigma p G = 1 ↔ ¬ p ∣ Nat.card G := by
  constructor
  · intro h hdvd
    have hfact : 1 ≤ (Nat.card G).factorization p :=
      (hp.dvd_iff_one_le_factorization (w69_card_pos G).ne').mp hdvd
    unfold sylowSigma at h
    have hle : p ≤ p ^ (Nat.card G).factorization p :=
      Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega
  · exact w69_sigma_eq_one_of_not_dvd

theorem w69_sigma_gt_one_of_mem {p : ℕ} (hp : p.Prime) {G : Type}
    [Group G] [Finite G] (h : p ∈ (Nat.card G).primeFactors) :
    1 < sylowSigma p G := by
  have hdvd : p ∣ Nat.card G := (Nat.mem_primeFactors.mp h).2.1
  have hge : 1 ≤ sylowSigma p G := w69_sigma_pos hp.pos G
  have hne : sylowSigma p G ≠ 1 := by
    have h : ¬ sylowSigma p G = 1 := by
      rw [w69_sigma_eq_one_iff hp]
      exact not_not_intro hdvd
    exact h
  omega

theorem w69_pf_nonempty (N : Type) [Group N] [Finite N]
    [Nontrivial N] : (Nat.card N).primeFactors.Nonempty := by
  have hcard : 1 < Nat.card N :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.card N) (by omega)
  exact ⟨p, Nat.mem_primeFactors.mpr
    ⟨hp, hdvd, (w69_card_pos N).ne'⟩⟩

theorem w69_term_bounds (N : Type) [Group N] [Finite N] :
    5 / (4 * (sylowSigma 2 N : ℚ) + 1) ≤ 1
    ∧ 10 / (3 * (sylowSigma 3 N : ℚ) + 1) ≤ 5 / 2
    ∧ 6 / (5 * (sylowSigma 5 N : ℚ) + 1) ≤ 1 := by
  have h2 : (1 : ℚ) ≤ sylowSigma 2 N := by
    exact_mod_cast w69_sigma_pos (by norm_num) N
  have h3 : (1 : ℚ) ≤ sylowSigma 3 N := by
    exact_mod_cast w69_sigma_pos (by norm_num) N
  have h5 : (1 : ℚ) ≤ sylowSigma 5 N := by
    exact_mod_cast w69_sigma_pos (by norm_num) N
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_le_iff₀ (by positivity)] <;> linarith

theorem prove_claim_7 : claim_7 := by
  classical
  intro N _ _ hN hnt
  haveI : Nontrivial N := hnt
  obtain ⟨hb2, hb3, hb5⟩ := w69_term_bounds N
  have hSnn : 0 ≤ ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
      1 / ((sylowSigma q N : ℚ) + 1) := by
    apply Finset.sum_nonneg
    intro q _
    positivity
  constructor
  · intro hsub
    have hS : ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
        1 / ((sylowSigma q N : ℚ) + 1) = 0 := by
      have : (Nat.card N).primeFactors \ {2, 3, 5} = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact hsub
      rw [this]
      simp
    obtain ⟨p, hp⟩ := w69_pf_nonempty N
    have hp235 : p ∈ ({2, 3, 5} : Finset ℕ) := hsub hp
    rw [w69_gamma_a5_prod N hN, hS, add_zero]
    fin_cases hp235
    · have hd : 1 < sylowSigma 2 N :=
        w69_sigma_gt_one_of_mem (by norm_num) hp
      have hd' : (1 : ℚ) < sylowSigma 2 N := by exact_mod_cast hd
      have hstrict : 5 / (4 * (sylowSigma 2 N : ℚ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    · have hd : 1 < sylowSigma 3 N :=
        w69_sigma_gt_one_of_mem (by norm_num) hp
      have hd' : (1 : ℚ) < sylowSigma 3 N := by exact_mod_cast hd
      have hstrict : 10 / (3 * (sylowSigma 3 N : ℚ) + 1) < 5 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    · have hd : 1 < sylowSigma 5 N :=
        w69_sigma_gt_one_of_mem (by norm_num) hp
      have hd' : (1 : ℚ) < sylowSigma 5 N := by exact_mod_cast hd
      have hstrict : 6 / (5 * (sylowSigma 5 N : ℚ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
  · intro hdisj
    have h2 : sylowSigma 2 N = 1 := by
      rw [w69_sigma_eq_one_iff (by norm_num)]
      intro hdvd
      have hmem : 2 ∈ (Nat.card N).primeFactors :=
        Nat.mem_primeFactors.mpr
          ⟨by norm_num, hdvd, (w69_card_pos N).ne'⟩
      exact Finset.disjoint_left.mp hdisj hmem (by norm_num)
    have h3 : sylowSigma 3 N = 1 := by
      rw [w69_sigma_eq_one_iff (by norm_num)]
      intro hdvd
      have hmem : 3 ∈ (Nat.card N).primeFactors :=
        Nat.mem_primeFactors.mpr
          ⟨by norm_num, hdvd, (w69_card_pos N).ne'⟩
      exact Finset.disjoint_left.mp hdisj hmem (by norm_num)
    have h5 : sylowSigma 5 N = 1 := by
      rw [w69_sigma_eq_one_iff (by norm_num)]
      intro hdvd
      have hmem : 5 ∈ (Nat.card N).primeFactors :=
        Nat.mem_primeFactors.mpr
          ⟨by norm_num, hdvd, (w69_card_pos N).ne'⟩
      exact Finset.disjoint_left.mp hdisj hmem (by norm_num)
    have hSpos : 0 < ∑ q ∈ (Nat.card N).primeFactors \ {2, 3, 5},
        1 / ((sylowSigma q N : ℚ) + 1) := by
      apply Finset.sum_pos
      · intro q _
        positivity
      · obtain ⟨p, hp⟩ := w69_pf_nonempty N
        refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, ?_⟩⟩
        intro hp235
        exact Finset.disjoint_left.mp hdisj hp hp235
    rw [w69_gamma_a5_prod N hN, h2, h3, h5]
    push_cast
    linarith [hSpos]

theorem prove_claim_12 : claim_12 := by
  classical
  intro N _ _ hN hnt
  have h7 := prove_claim_7 N hN hnt
  constructor
  · intro hgamma
    constructor
    · rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hdisj : Disjoint (Nat.card N).primeFactors {2, 3, 5} := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact hempty
      have hgt := h7.2 hdisj
      linarith
    · rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Nat.card N).primeFactors ⊆ {2, 3, 5} := by
        rw [← Finset.sdiff_eq_empty_iff_subset]
        exact hempty
      have hlt := h7.1 hsub
      linarith
  · intro hinter hsigma2
    have h3 : sylowSigma 3 N = 1 := by
      rw [w69_sigma_eq_one_iff (by norm_num)]
      intro hdvd
      have hmem : 3 ∈ (Nat.card N).primeFactors ∩ {2, 3, 5} :=
        Finset.mem_inter.mpr
          ⟨Nat.mem_primeFactors.mpr
            ⟨by norm_num, hdvd, (w69_card_pos N).ne'⟩, by norm_num⟩
      rw [hinter] at hmem
      norm_num at hmem
    have h5 : sylowSigma 5 N = 1 := by
      rw [w69_sigma_eq_one_iff (by norm_num)]
      intro hdvd
      have hmem : 5 ∈ (Nat.card N).primeFactors ∩ {2, 3, 5} :=
        Finset.mem_inter.mpr
          ⟨Nat.mem_primeFactors.mpr
            ⟨by norm_num, hdvd, (w69_card_pos N).ne'⟩, by norm_num⟩
      rw [hinter] at hmem
      norm_num at hmem
    rw [w69_gamma_a5_prod N hN, hsigma2, h3, h5]
    norm_num
    constructor <;> intro h <;> linarith

theorem prove_claim_8 : claim_8 := by
  intro a b c Q e N _ _ hN _hQ h2 h3 h5 hpf hsigma
  have hformula : sylowGamma (a5Group × N) = compValue a b c Q e := by
    rw [w69_gamma_a5_prod N hN, h2, h3, h5, hpf]
    unfold compValue
    have e2 : (5 : ℚ) / (4 * ((2 ^ a : ℕ) : ℚ) + 1)
        = 5 / ((2 : ℚ) ^ (a + 2) + 1) := by
      congr 2
      push_cast
      rw [pow_add]
      norm_num
      ring
    have e3 : (10 : ℚ) / (3 * ((3 ^ b : ℕ) : ℚ) + 1)
        = 10 / ((3 : ℚ) ^ (b + 1) + 1) := by
      congr 2
      push_cast
      rw [pow_add]
      norm_num
      ring
    have e5 : (6 : ℚ) / (5 * ((5 ^ c : ℕ) : ℚ) + 1)
        = 6 / ((5 : ℚ) ^ (c + 1) + 1) := by
      congr 2
      push_cast
      rw [pow_add]
      norm_num
      ring
    rw [e2, e3, e5]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    rw [hsigma q hq]
    push_cast
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  unfold compValue
  constructor <;> intro h <;> linear_combination h

theorem prove_claim_19 : claim_19 := by
  intro a b c Q e N _ _ hN hQ h2 h3 h5 hpf hsigma
  have h8 := prove_claim_8 a b c Q e N hN hQ h2 h3 h5 hpf hsigma
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8.1]
    unfold compValue defect2 defect3 defect5
    push_cast
    ring
  · rw [h8.1]
    unfold compValue defect2 defect3 defect5
    push_cast
    constructor <;> intro h <;> linear_combination h
  · unfold compValue
    norm_num
  · unfold compValue
    norm_num
  · unfold compValue
    norm_num
  · unfold compValue
    norm_num

theorem w69_defect2_closed (d : ℕ) :
    defect2 d = 4 * ((d : ℚ) - 1) / (4 * (d : ℚ) + 1) := by
  unfold defect2
  have hd : (0 : ℚ) ≤ d := by positivity
  field_simp
  ring

theorem w69_defect3_closed (d : ℕ) :
    defect3 d = 15 * ((d : ℚ) - 1) / (2 * (3 * (d : ℚ) + 1)) := by
  unfold defect3
  have hd : (0 : ℚ) ≤ d := by positivity
  field_simp
  ring

theorem w69_defect5_closed (d : ℕ) :
    defect5 d = 5 * ((d : ℚ) - 1) / (5 * (d : ℚ) + 1) := by
  unfold defect5
  have hd : (0 : ℚ) ≤ d := by positivity
  field_simp
  ring

theorem w69_defect_mono (d d' : ℕ) (hd : 1 ≤ d) (hlt : d < d') :
    defect2 d < defect2 d' ∧ defect3 d < defect3 d'
      ∧ defect5 d < defect5 d' := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hlt' : (d : ℚ) < d' := by exact_mod_cast hlt
  have hdiff2 : defect2 d' - defect2 d
      = 20 * ((d' : ℚ) - d)
        / ((4 * (d' : ℚ) + 1) * (4 * (d : ℚ) + 1)) := by
    unfold defect2
    field_simp
    ring
  have hdiff3 : defect3 d' - defect3 d
      = 30 * ((d' : ℚ) - d)
        / ((3 * (d' : ℚ) + 1) * (3 * (d : ℚ) + 1)) := by
    unfold defect3
    field_simp
    ring
  have hdiff5 : defect5 d' - defect5 d
      = 30 * ((d' : ℚ) - d)
        / ((5 * (d' : ℚ) + 1) * (5 * (d : ℚ) + 1)) := by
    unfold defect5
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < defect2 d' - defect2 d := by
      rw [hdiff2]
      positivity
    linarith
  · have : 0 < defect3 d' - defect3 d := by
      rw [hdiff3]
      positivity
    linarith
  · have : 0 < defect5 d' - defect5 d := by
      rw [hdiff5]
      positivity
    linarith

theorem prove_claim_23 : claim_23 := by
  refine ⟨w69_defect2_closed, w69_defect3_closed, w69_defect5_closed,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_⟩
    · rw [w69_defect2_closed]
      apply div_nonneg <;> linarith
    · rw [w69_defect3_closed]
      apply div_nonneg <;> linarith
    · rw [w69_defect5_closed]
      apply div_nonneg <;> linarith
  · intro d hd
    have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_⟩ <;> constructor
    · intro h
      rw [w69_defect2_closed] at h
      have : (d : ℚ) = 1 := by
        have h2 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
        linarith
      exact_mod_cast this
    · intro h
      rw [h]
      unfold defect2
      norm_num
    · intro h
      rw [w69_defect3_closed] at h
      have : (d : ℚ) = 1 := by
        have h2 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
        linarith
      exact_mod_cast this
    · intro h
      rw [h]
      unfold defect3
      norm_num
    · intro h
      rw [w69_defect5_closed] at h
      have : (d : ℚ) = 1 := by
        have h2 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
        linarith
      exact_mod_cast this
    · intro h
      rw [h]
      unfold defect5
      norm_num
  · intro d d' hd hlt
    exact w69_defect_mono d d' hd hlt
  · unfold defect2
    norm_num
  · unfold defect3
    norm_num
  · unfold defect5
    norm_num
  · norm_num
  · norm_num
  · intro a ha
    have hge : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rcases eq_or_lt_of_le hge with h | h
    · rw [← h]
      unfold defect2
      norm_num
    · have hlt := (w69_defect_mono 2 (2 ^ a) (by norm_num) h).1
      unfold defect2 at hlt ⊢
      norm_num at hlt
      push_cast
      linarith
  · intro b hb
    have hge : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    rcases eq_or_lt_of_le hge with h | h
    · rw [← h]
      unfold defect3
      norm_num
    · have hlt := (w69_defect_mono 3 (3 ^ b) (by norm_num) h).2.1
      unfold defect3 at hlt ⊢
      norm_num at hlt
      push_cast
      linarith
  · intro c hc
    have hge : 5 ≤ 5 ^ c := by
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    rcases eq_or_lt_of_le hge with h | h
    · rw [← h]
      unfold defect5
      norm_num
    · have hlt := (w69_defect_mono 5 (5 ^ c) (by norm_num) h).2.2
      unfold defect5 at hlt ⊢
      norm_num at hlt
      push_cast
      linarith
  · intro N _ _ hN
    constructor
    · rw [w69_gamma_a5_prod N hN]
      unfold defect2 defect3 defect5
      ring
    · rw [w69_gamma_a5_prod N hN]
      unfold defect2 defect3 defect5
      constructor <;> intro h <;> linarith

theorem w69_div_term_lt {c x y : ℚ} (hc : 0 < c) (hx : 0 < x)
    (hxy : x < y) : c / (y + 1) < c / (x + 1) := by
  apply div_lt_div_of_pos_left hc (by linarith) (by linarith)

theorem prove_claim_10 : claim_10 := by
  constructor
  · norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem prove_claim_24 : claim_24 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Sub.S9309
