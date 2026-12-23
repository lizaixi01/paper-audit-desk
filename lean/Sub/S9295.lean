import Mathlib
import Audit.A8657

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9295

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


theorem w69_card_cyclic (n : ℕ) [NeZero n] :
    Nat.card (cyclicGroup n) = n := by
  rw [Nat.card_eq_fintype_card]
  simp [cyclicGroup, ZMod.card n]

theorem w69_finite_primeSetGroup (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) : Finite (primeSetGroup Q) := by
  haveI : ∀ q : Q, Finite (cyclicGroup (q : ℕ)) := by
    intro q
    haveI : NeZero (q : ℕ) := ⟨(hQ q q.2).pos.ne'⟩
    infer_instance
  infer_instance

theorem w69_card_primeSetGroup (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) :
    Nat.card (primeSetGroup Q) = ∏ q ∈ Q, q := by
  haveI := w69_finite_primeSetGroup Q hQ
  calc Nat.card (primeSetGroup Q)
      = ∏ q : Q, (q : ℕ) := by
        rw [Nat.card_pi]
        apply Finset.prod_congr rfl
        intro q _
        haveI : NeZero (q : ℕ) := ⟨(hQ q q.2).pos.ne'⟩
        exact w69_card_cyclic (q : ℕ)
    _ = ∏ q ∈ Q, q := Finset.prod_attach Q (fun q : ℕ => q)

theorem w69_card_certGroup (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) :
    Nat.card (certGroup Q) = 120 * ∏ q ∈ Q, q := by
  haveI := w69_finite_primeSetGroup Q (fun q hq => (hQ q hq).1)
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  show Nat.card (a5Group × cyclicGroup 2 × primeSetGroup Q) = _
  rw [Nat.card_prod, Nat.card_prod, w69_card_a5, w69_card_cyclic 2,
    w69_card_primeSetGroup Q (fun q hq => (hQ q hq).1)]
  ring

theorem w69_nilpotent_comm (G : Type) [CommGroup G] :
    Group.IsNilpotent G :=
  CommGroup.isNilpotent

theorem w69_sigma_cyclic_prime {p r : ℕ} (hr : r.Prime) :
    sylowSigma p (cyclicGroup r) = if p = r then r else 1 := by
  haveI : NeZero r := ⟨hr.pos.ne'⟩
  unfold sylowSigma
  rw [w69_card_cyclic r, hr.factorization]
  by_cases h : p = r
  · subst h
    simp
  · simp [Finsupp.single_apply, h]

theorem w69_sigma_primeSetGroup (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) :
    sylowSigma p (primeSetGroup Q) = if p ∈ Q then p else 1 := by
  classical
  haveI : ∀ q : Q, Finite (cyclicGroup (q : ℕ)) := by
    intro q
    haveI : NeZero (q : ℕ) := ⟨(hQ q q.2).pos.ne'⟩
    infer_instance
  rw [w69_sigma_pi]
  by_cases hpQ : p ∈ Q
  · rw [if_pos hpQ]
    rw [Finset.prod_eq_single ⟨p, hpQ⟩]
    · rw [w69_sigma_cyclic_prime (hQ p hpQ)]
      simp
    · intro r _ hr
      rw [w69_sigma_cyclic_prime (hQ r r.2)]
      have hpr : p ≠ r := by
        intro h
        apply hr
        apply Subtype.ext
        exact h.symm
      simp [hpr]
    · intro h
      exact absurd (Finset.mem_univ (⟨p, hpQ⟩ : Q)) h
  · rw [if_neg hpQ]
    apply Finset.prod_eq_one
    intro r _
    rw [w69_sigma_cyclic_prime (hQ r r.2)]
    have hpr : p ≠ (r : ℕ) := by
      intro h
      apply hpQ
      rw [h]
      exact r.2
    simp [hpr]

theorem w69_cert_factor_data (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) :
    Group.IsNilpotent (cyclicGroup 2 × primeSetGroup Q)
    ∧ sylowSigma 2 (cyclicGroup 2 × primeSetGroup Q) = 2
    ∧ sylowSigma 3 (cyclicGroup 2 × primeSetGroup Q) = 1
    ∧ sylowSigma 5 (cyclicGroup 2 × primeSetGroup Q) = 1
    ∧ (Nat.card (cyclicGroup 2 × primeSetGroup Q)).primeFactors
        \ {2, 3, 5} = Q
    ∧ ∀ q ∈ Q, sylowSigma q (cyclicGroup 2 × primeSetGroup Q) = q := by
  classical
  haveI := w69_finite_primeSetGroup Q (fun q hq => (hQ q hq).1)
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have hsigma : ∀ p : ℕ,
      sylowSigma p (cyclicGroup 2 × primeSetGroup Q)
        = sylowSigma p (cyclicGroup 2)
          * sylowSigma p (primeSetGroup Q) :=
    fun p => w69_sigma_prod _ _ p
  refine ⟨w69_nilpotent_comm _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsigma, w69_sigma_cyclic_prime (by norm_num),
      w69_sigma_primeSetGroup Q (fun q hq => (hQ q hq).1)]
    have h2Q : (2 : ℕ) ∉ Q := by
      intro h
      exact (hQ 2 h).2 (by norm_num)
    simp [h2Q]
  · rw [hsigma, w69_sigma_cyclic_prime (by norm_num),
      w69_sigma_primeSetGroup Q (fun q hq => (hQ q hq).1)]
    have h3Q : (3 : ℕ) ∉ Q := by
      intro h
      exact (hQ 3 h).2 (by norm_num)
    simp [h3Q]
  · rw [hsigma, w69_sigma_cyclic_prime (by norm_num),
      w69_sigma_primeSetGroup Q (fun q hq => (hQ q hq).1)]
    have h5Q : (5 : ℕ) ∉ Q := by
      intro h
      exact (hQ 5 h).2 (by norm_num)
    simp [h5Q]
  · have hcard : Nat.card (cyclicGroup 2 × primeSetGroup Q)
        = 2 * ∏ q ∈ Q, q := by
      rw [Nat.card_prod, w69_card_cyclic 2,
        w69_card_primeSetGroup Q (fun q hq => (hQ q hq).1)]
    rw [hcard]
    have hprod_ne : (∏ q ∈ Q, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr
        (fun q hq => (hQ q hq).1.pos.ne')
    rw [Nat.primeFactors_mul (by norm_num) hprod_ne,
      Nat.primeFactors_prod (fun q hq => (hQ q hq).1)]
    have hpf2 : Nat.primeFactors 2 = {2} := by decide +kernel
    rw [hpf2]
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨h | h, hnot⟩
      · exfalso
        apply hnot
        left
        exact h
      · exact h
    · intro hq
      refine ⟨Or.inr hq, ?_⟩
      have hnot := (hQ q hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      push_neg at hnot
      tauto
  · intro q hq
    rw [hsigma, w69_sigma_cyclic_prime (by norm_num),
      w69_sigma_primeSetGroup Q (fun q hq => (hQ q hq).1)]
    have hq2 : q ≠ 2 := by
      intro h
      subst h
      exact (hQ 2 hq).2 (by norm_num)
    simp [hq, hq2]

theorem w69_gamma_certGroup (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) :
    sylowGamma (certGroup Q)
      = 73 / 18 + ∑ q ∈ Q, 1 / ((q : ℚ) + 1) := by
  classical
  haveI := w69_finite_primeSetGroup Q (fun q hq => (hQ q hq).1)
  obtain ⟨hnil, hs2, hs3, hs5, hpf, hsigma⟩ :=
    w69_cert_factor_data Q hQ
  show sylowGamma (a5Group × (cyclicGroup 2 × primeSetGroup Q)) = _
  rw [w69_gamma_a5_prod _ hnil, hs2, hs3, hs5, hpf]
  have hsum : ∑ q ∈ Q,
        1 / ((sylowSigma q (cyclicGroup 2 × primeSetGroup Q) : ℚ) + 1)
      = ∑ q ∈ Q, 1 / ((q : ℚ) + 1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hsigma q hq]
  rw [hsum]
  norm_num

theorem prove_claim_9 : claim_9 := by
  intro Q hQ
  refine ⟨w69_gamma_certGroup Q hQ, ?_⟩
  rw [w69_gamma_certGroup Q hQ]
  constructor <;> intro h <;> linarith

theorem w69_a5_noncommuting :
    ∃ x y : a5Group, x * y ≠ y * x := by
  have hdec : ∃ f g : Equiv.Perm (Fin 5),
      Equiv.Perm.sign f = 1 ∧ Equiv.Perm.sign g = 1
        ∧ f * g ≠ g * f := by decide +kernel
  obtain ⟨f, g, hf, hg, hne⟩ := hdec
  exact ⟨⟨f, Equiv.Perm.mem_alternatingGroup.mpr hf⟩,
    ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hg⟩,
    fun h => hne (congrArg Subtype.val h)⟩

theorem w69_a5_simple : IsSimpleGroup a5Group := by
  apply alternatingGroup.isSimpleGroup
  simp

theorem w69_commutator_a5 : commutator a5Group = ⊤ := by
  haveI : IsSimpleGroup a5Group := w69_a5_simple
  have hnormal : (commutator a5Group).Normal := inferInstance
  rcases Subgroup.Normal.eq_bot_or_eq_top (commutator a5Group)
    with h | h
  · exfalso
    obtain ⟨x, y, hne⟩ := w69_a5_noncommuting
    apply hne
    have hmem : ⁅x, y⁆ ∈ commutator a5Group :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
        (Subgroup.mem_top y)
    rw [h] at hmem
    have h1 : ⁅x, y⁆ = 1 := by
      simpa using hmem
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  · exact h

theorem w69_center_a5 : Subgroup.center a5Group = ⊥ := by
  haveI : IsSimpleGroup a5Group := w69_a5_simple
  have hnormal : (Subgroup.center a5Group).Normal := inferInstance
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center a5Group)
    with h | h
  · exact h
  · exfalso
    obtain ⟨x, y, hne⟩ := w69_a5_noncommuting
    apply hne
    have hx : x ∈ Subgroup.center a5Group := by
      rw [h]
      exact Subgroup.mem_top x
    rw [Subgroup.mem_center_iff] at hx
    exact (hx y).symm

theorem w69_a5_not_solvable : ¬ Group.IsSolvable a5Group := by
  intro hsolv
  obtain ⟨n, hn⟩ := hsolv.solvable
  cases n with
  | zero =>
    simp only [Subgroup.derivedSeries_zero] at hn
    have hcard : Nat.card a5Group = 1 := by
      have : (⊤ : Subgroup a5Group) = ⊥ := hn
      have h := congrArg (fun H : Subgroup a5Group => Nat.card H) this
      simpa using h
    rw [w69_card_a5] at hcard
    norm_num at hcard
  | succ m =>
    haveI : IsSimpleGroup a5Group := w69_a5_simple
    rw [IsSimpleGroup.derivedSeries_succ] at hn
    rw [w69_commutator_a5] at hn
    have hcard : Nat.card a5Group = 1 := by
      have h := congrArg (fun H : Subgroup a5Group => Nat.card H) hn
      simpa using h
    rw [w69_card_a5] at hcard
    norm_num at hcard

theorem w69_cert_not_solvable (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) :
    ¬ Group.IsSolvable (certGroup Q) := by
  intro hsolv
  apply w69_a5_not_solvable
  haveI := w69_finite_primeSetGroup Q (fun q hq => (hQ q hq).1)
  haveI : Group.IsSolvable (certGroup Q) := hsolv
  exact solvable_of_surjective
    (f := MonoidHom.fst a5Group (cyclicGroup 2 × primeSetGroup Q))
    (fun x => ⟨(x, 1), rfl⟩)

theorem w69_cert_not_iso_a5 (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) :
    ¬ Nonempty (certGroup Q ≃* a5Group) := by
  rintro ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [w69_card_certGroup Q hQ, w69_card_a5] at hcard
  have hprod : 1 ≤ ∏ q ∈ Q, q :=
    Finset.one_le_prod (fun q hq => (hQ q hq).1.pos)
  omega

theorem prove_claim_18 : claim_18 := by
  intro Q hQ
  refine ⟨w69_card_certGroup Q hQ, ?_⟩
  constructor
  · rintro ⟨-, -, hgamma⟩
    exact (prove_claim_9 Q hQ).2.mp hgamma
  · intro hsum
    exact ⟨w69_cert_not_solvable Q hQ, w69_cert_not_iso_a5 Q hQ,
      (prove_claim_9 Q hQ).2.mpr hsum⟩

theorem w69_cert_prime_conditions {Q : Finset ℕ}
    (hQ : Q ∈ ({({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      {7, 11, 13, 17, 19, 23, 83, 179},
      {7, 11, 13, 17, 19, 29, 41, 503},
      {7, 11, 13, 17, 19, 23, 59, 1259}} : Finset (Finset ℕ))) :
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ))
    ∧ (∑ q ∈ Q, 1 / ((q : ℚ) + 1)) = 4 / 9 := by
  fin_cases hQ <;> constructor
  · intro q hq
    fin_cases hq <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · intro q hq
    fin_cases hq <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · intro q hq
    fin_cases hq <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · intro q hq
    fin_cases hq <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem prove_claim_11 : claim_11 := by
  intro Q hQ
  obtain ⟨hprime, hsum⟩ := w69_cert_prime_conditions hQ
  exact ⟨hsum, w69_cert_not_solvable Q hprime,
    w69_cert_not_iso_a5 Q hprime,
    (prove_claim_9 Q hprime).2.mpr hsum⟩

theorem prove_claim_16 : claim_16 := by
  constructor
  · intro Q hQ
    obtain ⟨hprime, hsum⟩ := w69_cert_prime_conditions hQ
    exact ⟨w69_cert_not_solvable Q hprime,
      w69_cert_not_iso_a5 Q hprime,
      (prove_claim_9 Q hprime).2.mpr hsum⟩
  · intro Q hQ R hR hne ⟨e⟩
    obtain ⟨hQprime, -⟩ := w69_cert_prime_conditions hQ
    obtain ⟨hRprime, -⟩ := w69_cert_prime_conditions hR
    have hcard := Nat.card_congr e.toEquiv
    rw [w69_card_certGroup Q hQprime,
      w69_card_certGroup R hRprime] at hcard
    fin_cases hQ <;> fin_cases hR <;>
      norm_num [Finset.prod_insert, Finset.prod_singleton] at hcard <;>
      simp at hne

theorem w69_g0_prime_conditions :
    ∀ q ∈ ({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ),
      q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ) := by
  intro q hq
  fin_cases hq <;> norm_num

theorem w69_gamma_g0 : sylowGamma g0Group = 9 / 2 :=
  (prove_claim_9 _ w69_g0_prime_conditions).2.mpr
    (by norm_num [Finset.sum_insert, Finset.sum_singleton])

theorem prove_claim_1 : claim_1 := by
  refine ⟨by norm_num, w69_cert_not_solvable _ w69_g0_prime_conditions,
    w69_cert_not_iso_a5 _ w69_g0_prime_conditions, w69_gamma_g0, ?_⟩
  intro h
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  have hfin : Finite g0Group := by infer_instance
  exact w69_cert_not_iso_a5 _ w69_g0_prime_conditions
    (h g0Group (w69_cert_not_solvable _ w69_g0_prime_conditions)
      w69_gamma_g0)

theorem prove_claim_14 : claim_14 :=
  prove_claim_1.2.2.2.2

theorem prove_claim_17 : claim_17 := by
  intro Q hQ
  rw [w69_gamma_certGroup Q hQ]
  refine ⟨by ring, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

theorem w69_gamma_a5_cyclic2 :
    sylowGamma (a5Group × cyclicGroup 2) = 73 / 18 := by
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  rw [w69_gamma_a5_prod _ (w69_nilpotent_comm (cyclicGroup 2))]
  have hs2 : sylowSigma 2 (cyclicGroup 2) = 2 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hs3 : sylowSigma 3 (cyclicGroup 2) = 1 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hs5 : sylowSigma 5 (cyclicGroup 2) = 1 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hpf : (Nat.card (cyclicGroup 2)).primeFactors \ {2, 3, 5}
      = ∅ := by
    rw [w69_card_cyclic 2]
    decide +kernel
  rw [hs2, hs3, hs5, hpf]
  norm_num

theorem w69_gamma_a5_cyclic7 :
    sylowGamma (a5Group × cyclicGroup 7) = 37 / 8 := by
  haveI : NeZero (7 : ℕ) := ⟨by norm_num⟩
  rw [w69_gamma_a5_prod _ (w69_nilpotent_comm (cyclicGroup 7))]
  have hs2 : sylowSigma 2 (cyclicGroup 7) = 1 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hs3 : sylowSigma 3 (cyclicGroup 7) = 1 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hs5 : sylowSigma 5 (cyclicGroup 7) = 1 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  have hpf : (Nat.card (cyclicGroup 7)).primeFactors \ {2, 3, 5}
      = {7} := by
    rw [w69_card_cyclic 7]
    decide +kernel
  have hs7 : sylowSigma 7 (cyclicGroup 7) = 7 := by
    rw [w69_sigma_cyclic_prime (by norm_num)]
    simp
  rw [hs2, hs3, hs5, hpf, Finset.sum_singleton, hs7]
  norm_num

theorem w69_ker_fst_solvable (N : Type) [Group N] [Finite N]
    (hN : Group.IsNilpotent N) :
    ∃ f : (a5Group × N) →* a5Group, Function.Surjective f
      ∧ Group.IsSolvable (MonoidHom.ker f) := by
  refine ⟨MonoidHom.fst a5Group N, fun x => ⟨(x, 1), rfl⟩, ?_⟩
  haveI : Group.IsSolvable N := hN.to_isSolvable
  have e : N ≃* MonoidHom.ker (MonoidHom.fst a5Group N) :=
    { toEquiv :=
        { toFun := fun n => ⟨(1, n), MonoidHom.mem_ker.mpr rfl⟩
          invFun := fun x => x.1.2
          left_inv := fun n => rfl
          right_inv := fun x => by
            apply Subtype.ext
            apply Prod.ext
            · have hx : x.1.1 = 1 := by
                exact MonoidHom.mem_ker.mp x.2
              exact hx.symm
            · rfl }
      map_mul' := fun x y => rfl }
  exact solvable_of_surjective (f := e.toMonoidHom)
    (fun x => ⟨e.symm x, by simp⟩)

theorem prove_claim_15 : claim_15 := by
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  refine ⟨w69_gamma_a5, w69_gamma_a5_cyclic2, w69_gamma_a5_cyclic7,
    w69_gamma_g0, w69_cert_not_iso_a5 _ w69_g0_prime_conditions,
    ?_, w69_ker_fst_solvable _ (w69_nilpotent_comm (cyclicGroup 2)),
    w69_ker_fst_solvable _ (w69_nilpotent_comm (cyclicGroup 7))⟩
  exact w69_ker_fst_solvable _
    (w69_cert_factor_data _ w69_g0_prime_conditions).1

theorem prove_claim_21 : claim_21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [w69_gamma_a5_cyclic2, w69_gamma_a5]
    norm_num
  · rw [w69_gamma_a5_cyclic7, w69_gamma_a5]
    norm_num
  · rw [w69_gamma_g0, w69_gamma_a5]
    norm_num

theorem prove_claim_20 : claim_20 := by
  classical
  intro N _ _ hN
  have hcenter : Subgroup.center (a5Group × N)
      = (⊥ : Subgroup a5Group).prod (Subgroup.center N) := by
    rw [Subgroup.center_prod, w69_center_a5]
  refine ⟨hcenter, ?_, ?_, ?_⟩
  · intro hnt
    haveI : Nontrivial N := hnt
    have hne : (⊤ : Subgroup N) ⊓ Subgroup.center N ≠ ⊥ :=
      hN.inf_center_ne_bot_of_normal (by
        intro h
        have hcard : Nat.card N = 1 := by
          have hh := congrArg (fun H : Subgroup N => Nat.card H) h
          simpa using hh
        have : 1 < Nat.card N :=
          Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        omega)
    rw [top_inf_eq] at hne
    obtain ⟨x, hx, hx1⟩ : ∃ x ∈ Subgroup.center N, x ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      apply hne
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        exact hcon x hx
      · intro hx
        rw [hx]
        exact one_mem _
    exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
  · constructor
    · intro hnt
      rw [hcenter]
      have hsub : Subsingleton N := not_nontrivial_iff_subsingleton.mp hnt
      ext x
      simp only [Subgroup.mem_prod, Subgroup.mem_bot]
      constructor
      · rintro ⟨hx1, hx2⟩
        apply Prod.ext hx1
        exact Subsingleton.elim _ _
      · intro hx
        rw [hx]
        exact ⟨rfl, one_mem _⟩
    · intro hcenterbot hnt
      haveI : Nontrivial N := hnt
      have hcent_nt : Nontrivial (Subgroup.center N) := by
        have hne : (⊤ : Subgroup N) ⊓ Subgroup.center N ≠ ⊥ :=
          hN.inf_center_ne_bot_of_normal (by
            intro h
            have hcard : Nat.card N = 1 := by
              have hh := congrArg (fun H : Subgroup N => Nat.card H) h
              simpa using hh
            have : 1 < Nat.card N :=
              Finite.one_lt_card_iff_nontrivial.mpr inferInstance
            omega)
        rw [top_inf_eq] at hne
        obtain ⟨x, hx, hx1⟩ : ∃ x ∈ Subgroup.center N, x ≠ 1 := by
          by_contra hcon
          push_neg at hcon
          apply hne
          ext x
          simp only [Subgroup.mem_bot]
          constructor
          · intro hx
            exact hcon x hx
          · intro hx
            rw [hx]
            exact one_mem _
        exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      obtain ⟨⟨x, hx⟩, hx1⟩ : ∃ x : Subgroup.center (a5Group × N),
          x ≠ 1 := by
        obtain ⟨y, hy⟩ := exists_ne (1 : Subgroup.center N)
        refine ⟨⟨(1, y.1), ?_⟩, ?_⟩
        · rw [hcenter]
          exact ⟨rfl, y.2⟩
        · intro h
          apply hy
          apply Subtype.ext
          have h2 := congrArg Subtype.val h
          have h3 := congrArg Prod.snd h2
          simpa using h3
      rw [hcenterbot] at hx
      simp at hx
      exact hx1 (Subtype.ext hx)
  · constructor
    · intro hnt
      have hsub : Subsingleton N := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨({ toEquiv :=
                   { toFun := Prod.fst
                     invFun := fun x => (x, 1)
                     left_inv := fun x => by
                       obtain ⟨a, n⟩ := x
                       simp only [Prod.mk.injEq]
                       exact ⟨trivial, Subsingleton.elim _ _⟩
                     right_inv := fun x => rfl }
                 map_mul' := fun x y => rfl }
               : (a5Group × N) ≃* a5Group)⟩
    · rintro ⟨e⟩ hnt
      have hcard := Nat.card_congr e.toEquiv
      rw [Nat.card_prod, w69_card_a5] at hcard
      have hNcard : Nat.card N = 1 := by omega
      haveI : Nontrivial N := hnt
      have : 1 < Nat.card N :=
        Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      omega

theorem w69_normalizer_prod (G H : Type) [Group G] [Group H]
    (P : Subgroup G) (Q : Subgroup H) :
    Subgroup.normalizer ((P.prod Q : Subgroup (G × H)) : Set (G × H))
      = (Subgroup.normalizer (P : Set G)).prod
          (Subgroup.normalizer (Q : Set H)) := by
  ext x
  simp only [Subgroup.mem_prod]
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    constructor
    · rw [Subgroup.mem_normalizer_iff]
      intro g
      have h1 := h (g, 1)
      simp only [Subgroup.mem_prod, one_mem, and_true] at h1
      constructor
      · intro hg
        have := h1.mp hg
        simpa using this
      · intro hg
        exact h1.mpr (by simpa using hg)
    · rw [Subgroup.mem_normalizer_iff]
      intro g
      have h1 := h (1, g)
      simp only [Subgroup.mem_prod, one_mem, true_and] at h1
      constructor
      · intro hg
        have := h1.mp hg
        simpa using this
      · intro hg
        exact h1.mpr (by simpa using hg)
  · rintro ⟨hx1, hx2⟩
    rw [Subgroup.mem_normalizer_iff] at hx1 hx2
    intro y
    simp only [Subgroup.mem_prod]
    constructor
    · rintro ⟨hy1, hy2⟩
      constructor
      · have := (hx1 y.1).mp hy1
        simpa using this
      · have := (hx2 y.2).mp hy2
        simpa using this
    · rintro ⟨hy1, hy2⟩
      constructor
      · have h1 : x.1 * y.1 * x.1⁻¹ ∈ P := by
          simpa using hy1
        exact (hx1 y.1).mpr h1
      · have h2 : x.2 * y.2 * x.2⁻¹ ∈ Q := by
          simpa using hy2
        exact (hx2 y.2).mpr h2

theorem prove_claim_22 : claim_22 := by
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ p hp P
    haveI : Fact p.Prime := ⟨hp⟩
    unfold sylowNu
    exact Sylow.card_eq_index_normalizer P
  · intro G H _ _ _ _ p hp P Q
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨(w69_sylowProdEquiv G H p).symm (P, Q), rfl, ?_,
      w69_nu_prod G H, w69_sigma_prod G H p⟩
    exact w69_normalizer_prod G H (P : Subgroup G) (Q : Subgroup H)
  · intro P
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hindex : (Subgroup.normalizer (P : Set a5Group)).index = 5 := by
      have h := Sylow.card_eq_index_normalizer P
      rw [← h]
      exact w69_nu_a5_2
    have hmul := Subgroup.index_mul_card
      (Subgroup.normalizer (P : Set a5Group))
    rw [hindex, w69_card_a5] at hmul
    omega
  · intro P
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hindex : (Subgroup.normalizer (P : Set a5Group)).index
        = 10 := by
      have h := Sylow.card_eq_index_normalizer P
      rw [← h]
      exact w69_nu_a5_3
    have hmul := Subgroup.index_mul_card
      (Subgroup.normalizer (P : Set a5Group))
    rw [hindex, w69_card_a5] at hmul
    omega
  · intro P
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hindex : (Subgroup.normalizer (P : Set a5Group)).index = 6 := by
      have h := Sylow.card_eq_index_normalizer P
      rw [← h]
      exact w69_nu_a5_5
    have hmul := Subgroup.index_mul_card
      (Subgroup.normalizer (P : Set a5Group))
    rw [hindex, w69_card_a5] at hmul
    omega
  · intro P
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have h := Sylow.card_eq_index_normalizer P
    rw [← h]
    show sylowNu 2 (a5Group × (cyclicGroup 2
      × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83})) = 5
    rw [w69_nu_prod, w69_nu_a5_2,
      w69_nu_nilpotent _
        (w69_cert_factor_data _ w69_g0_prime_conditions).1]
  · intro P
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have h := Sylow.card_eq_index_normalizer P
    rw [← h]
    show sylowNu 3 (a5Group × (cyclicGroup 2
      × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83})) = 10
    rw [w69_nu_prod, w69_nu_a5_3,
      w69_nu_nilpotent _
        (w69_cert_factor_data _ w69_g0_prime_conditions).1]
  · intro P
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h := Sylow.card_eq_index_normalizer P
    rw [← h]
    show sylowNu 5 (a5Group × (cyclicGroup 2
      × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83})) = 6
    rw [w69_nu_prod, w69_nu_a5_5,
      w69_nu_nilpotent _
        (w69_cert_factor_data _ w69_g0_prime_conditions).1]

theorem w69_card_n0 : Nat.card n0Group = 110509861462 := by
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  show Nat.card (cyclicGroup 2
    × primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}) = _
  rw [Nat.card_prod, w69_card_cyclic 2,
    w69_card_primeSetGroup _
      (fun q hq => (w69_g0_prime_conditions q hq).1)]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem w69_card_g0 : Nat.card g0Group = 6630591687720 := by
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  show Nat.card (a5Group × n0Group) = _
  rw [Nat.card_prod, w69_card_a5, w69_card_n0]

theorem w69_center_n0 :
    Subgroup.center n0Group = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [Subgroup.mem_center_iff]
  intro g
  exact mul_comm g x

theorem w69_commutator_n0 : commutator n0Group = ⊥ := by
  show ⁅(⊤ : Subgroup n0Group), ⊤⁆ = ⊥
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x _ y _
  exact mul_comm y x

theorem w69_isCyclic_n0 : IsCyclic n0Group := by
  classical
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  have hfin : Finite n0Group := by infer_instance
  rw [isCyclic_iff_exists_orderOf_eq_natCard]
  refine ⟨(Multiplicative.ofAdd (1 : ZMod 2),
    fun q => Multiplicative.ofAdd (1 : ZMod (q : ℕ))), ?_⟩
  rw [Prod.orderOf]
  have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h2 : orderOf (fun q : ({7, 11, 13, 17, 19, 29, 71, 83} :
        Finset ℕ) =>
        Multiplicative.ofAdd (1 : ZMod (q : ℕ)))
      = ∏ q ∈ ({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ), q := by
    rw [Pi.orderOf]
    have hfun : (fun q : ({7, 11, 13, 17, 19, 29, 71, 83} :
          Finset ℕ) =>
          orderOf (Multiplicative.ofAdd (1 : ZMod (q : ℕ))))
        = fun q : ({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ) =>
          (q : ℕ) := by
      funext q
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    rw [hfun]
    rw [Finset.lcm_eq_prod]
    · exact Finset.prod_attach ({7, 11, 13, 17, 19, 29, 71, 83} : Finset ℕ) (fun q : ℕ => q)
    · intro x _ y _ hxy
      simp only [Function.onFun]
      apply Nat.coprime_primes
        (w69_g0_prime_conditions x x.2).1
        (w69_g0_prime_conditions y y.2).1 |>.mpr
      intro h
      apply hxy
      apply Subtype.ext
      exact h
  rw [h1, h2, w69_card_n0]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem prove_claim_25 : claim_25 := by
  haveI := w69_finite_primeSetGroup {7, 11, 13, 17, 19, 29, 71, 83}
    (fun q hq => (w69_g0_prime_conditions q hq).1)
  refine ⟨w69_isCyclic_n0, w69_card_n0, w69_card_g0, ?_, ?_⟩
  · show Subgroup.center (a5Group × n0Group) = _
    rw [(prove_claim_20 n0Group
      (w69_nilpotent_comm n0Group)).1, w69_center_n0]
  · show commutator (a5Group × n0Group) = _
    have htop : (⊤ : Subgroup (a5Group × n0Group))
        = (⊤ : Subgroup a5Group).prod (⊤ : Subgroup n0Group) :=
      Subgroup.top_prod_top.symm
    show ⁅(⊤ : Subgroup (a5Group × n0Group)), ⊤⁆ = _
    rw [htop, Subgroup.commutator_prod_prod]
    have h1 : ⁅(⊤ : Subgroup a5Group), ⊤⁆ = ⊤ :=
      w69_commutator_a5
    have h2 : ⁅(⊤ : Subgroup n0Group), ⊤⁆ = ⊥ :=
      w69_commutator_n0
    rw [h1, h2]

end Sub.S9295
