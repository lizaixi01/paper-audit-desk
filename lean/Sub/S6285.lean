import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6285

open Audit.A3749
open scoped Pointwise

-- ============================================================
-- Part 1: Bridge Lemmas and Dilation / Pointwise Identities
-- ============================================================

private lemma auditAdd_eq_add {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    auditAdd A B = A + B := by
  ext x
  simp only [auditAdd, Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private lemma auditMul_eq_mul {G : Type*} [Mul G] [DecidableEq G] (A B : Finset G) :
    auditMul A B = A * B := by
  ext x
  simp only [auditMul, Finset.mem_image, Finset.mem_mul]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private def dil {F : Type*} [Field F] [DecidableEq F] (a : F) (S : Finset F) : Finset F :=
  S.image (fun x => a * x)

private lemma mem_dil {F : Type*} [Field F] [DecidableEq F] {a x : F} {S : Finset F} :
    x ∈ dil a S ↔ ∃ s ∈ S, a * s = x :=
  Finset.mem_image

private lemma card_dil {F : Type*} [Field F] [DecidableEq F] {a : F} (ha : a ≠ 0) (S : Finset F) :
    (dil a S).card = S.card :=
  Finset.card_image_of_injective S (mul_right_injective₀ ha)

private lemma dil_add {F : Type*} [Field F] [DecidableEq F] (a : F) (S T : Finset F) :
    dil a (S + T) = dil a S + dil a T := by
  ext x
  simp only [mem_dil, Finset.mem_add]
  constructor
  · rintro ⟨y, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, a * t, ⟨t, ht, rfl⟩, (mul_add a s t).symm⟩
  · rintro ⟨u, ⟨s, hs, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, ⟨s, hs, t, ht, rfl⟩, mul_add a s t⟩

private lemma dil_neg {F : Type*} [Field F] [DecidableEq F] (a : F) (S : Finset F) :
    dil (-a) S = -(dil a S) := by
  ext x
  simp only [mem_dil, Finset.mem_neg]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, by ring⟩
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by ring⟩

private lemma dil_dil {F : Type*} [Field F] [DecidableEq F] (a b : F) (S : Finset F) :
    dil a (dil b S) = dil (a * b) S := by
  ext x
  simp only [mem_dil]
  constructor
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, mul_assoc a b s⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨b * s, ⟨s, hs, rfl⟩, (mul_assoc a b s).symm⟩

private lemma dil_one {F : Type*} [Field F] [DecidableEq F] (S : Finset F) :
    dil 1 S = S := by
  ext x; simp [mem_dil]

private lemma dil_sub_subset {F : Type*} [Field F] [DecidableEq F] (a b : F) (S : Finset F) :
    dil (a - b) S ⊆ dil a S + dil (-b) S := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_dil.mp hx
  rw [Finset.mem_add]
  exact ⟨a * s, mem_dil.mpr ⟨s, hs, rfl⟩, (-b) * s, mem_dil.mpr ⟨s, hs, rfl⟩, by ring⟩

private lemma dil_add_subset {F : Type*} [Field F] [DecidableEq F] (a b : F) (S : Finset F) :
    dil (a + b) S ⊆ dil a S + dil b S := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_dil.mp hx
  rw [Finset.mem_add]
  exact ⟨a * s, mem_dil.mpr ⟨s, hs, rfl⟩, b * s, mem_dil.mpr ⟨s, hs, rfl⟩, by ring⟩

private lemma card_add_ge_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (hT : T.Nonempty) : S.card ≤ (S + T).card := by
  obtain ⟨t, ht⟩ := hT
  have hinj : Function.Injective (fun s : G => s + t) := fun x y h => add_right_cancel h
  calc S.card = (S.image (fun s => s + t)).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (S + T).card := Finset.card_le_card (by
        intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.add_mem_add hs ht)

-- ============================================================
-- Part 2: Multiplicative Energy and Dyadic Pigeonhole
-- ============================================================

private lemma cauchy_schwarz_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ) +
          ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2
          = ∑ y ∈ s, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2) := by
            apply Finset.sum_congr rfl; intro y _; ring
        _ = (∑ _y ∈ s, (f x : ℤ) ^ 2) - (∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) +
              (∑ y ∈ s, (f y : ℤ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * (f x : ℤ) = 2 * ∑ x ∈ s, (f x : ℤ) := (Finset.mul_sum _ _ _).symm
    rw [h2]; ring
  have hZ : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast hZ

private lemma exists_dyadic_mul_slice {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) :
    ∃ (b0 : F) (N : ℕ) (A1 : Finset F),
      b0 ∈ A ∧ 1 ≤ N ∧ N ≤ A.card ∧ A1 ⊆ A ∧
      (∀ a ∈ A1, N ≤ (dil a A ∩ dil b0 A).card) ∧
      A.card ^ 3 ≤ 2 * (Nat.log 2 A.card + 1) * N * A1.card * (A * A).card := by
  -- Step 1: Multiplicative energy lower bound via Cauchy-Schwarz
  set r : F → ℕ := fun z => ((A ×ˢ A).filter (fun p => p.1 * p.2 = z)).card
  have hsum_r : ∑ z ∈ A * A, r z = A.card ^ 2 := by
    have hbij : (A ×ˢ A).card = ∑ z ∈ A * A, r z := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨p.1 * p.2, Finset.mul_mem_mul h1 h2, ⟨h1, h2⟩, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro z1 _ z2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hbij, Finset.card_product, sq]
  have hCS : A.card ^ 4 ≤ (A * A).card * ∑ z ∈ A * A, r z ^ 2 := by
    have h1 := cauchy_schwarz_nat (A * A) r
    rw [hsum_r] at h1
    calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ (A * A).card * ∑ z ∈ A * A, r z ^ 2 := h1
  -- Express ∑ r(z)^2 as ∑_{a ∈ A} ∑_{b ∈ A} |(a*A) ∩ (b*A)|
  have henergy : ∑ z ∈ A * A, r z ^ 2 = ∑ a ∈ A, ∑ b ∈ A, (dil a A ∩ dil b A).card := by
    have h1 : ∀ z ∈ A * A, r z ^ 2 =
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 * q.1.2 = z ∧ q.2.1 * q.2.2 = z)).card := by
      intro z _
      rw [sq, ← Finset.card_product]
      congr 1
      ext q
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    have hlhs : ∑ z ∈ A * A, r z ^ 2 =
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)).card := by
      rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨z, _, ⟨⟨h1, h2⟩, h3, h4⟩, e1, e2⟩
          exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, e1.trans e2.symm⟩
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, heq⟩
          exact ⟨q.1.1 * q.1.2, Finset.mul_mem_mul h1 h2, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, heq.symm⟩
      · intro z1 _ z2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have h2 : ∀ a ∈ A, ∀ b ∈ A, (dil a A ∩ dil b A).card =
        ((A ×ˢ A).filter (fun xy => a * xy.1 = b * xy.2)).card := by
      intro a ha b hb
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
      have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
      apply Finset.card_bij (fun z _ => (a⁻¹ * z, b⁻¹ * z))
      · intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        obtain ⟨x, hx, rfl⟩ := mem_dil.mp hz1
        obtain ⟨y, hy, hyz⟩ := mem_dil.mp hz2
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simpa [inv_mul_cancel_left₀ ha0] using hx
        · rw [← hyz]; simpa [inv_mul_cancel_left₀ hb0] using hy
        · simp [mul_inv_cancel_left₀ ha0, mul_inv_cancel_left₀ hb0]
      · intro z1 _ z2 _ heq
        have hfst := congrArg Prod.fst heq
        exact (mul_right_injective₀ (inv_ne_zero ha0)) hfst
      · intro xy hxy
        obtain ⟨hxyP, heq⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyP
        refine ⟨a * xy.1, Finset.mem_inter.mpr ⟨mem_dil.mpr ⟨xy.1, hx, rfl⟩,
          mem_dil.mpr ⟨xy.2, hy, heq.symm⟩⟩, ?_⟩
        ext
        · simp [inv_mul_cancel_left₀ ha0]
        · rw [heq]; simp [inv_mul_cancel_left₀ hb0]
    have hrhs : ∑ a ∈ A, ∑ b ∈ A, (dil a A ∩ dil b A).card =
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)).card := by
      have hpair : ∑ a ∈ A, ∑ b ∈ A, (dil a A ∩ dil b A).card =
          ∑ ab ∈ A ×ˢ A, ((A ×ˢ A).filter (fun xy => ab.1 * xy.1 = ab.2 * xy.2)).card := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact h2 a ha b hb
      rw [hpair]
      have hpart : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)).card =
          ∑ ab ∈ A ×ˢ A, ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)).filter
            (fun q => q.1.1 = ab.1 ∧ q.2.1 = ab.2)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
          constructor
          · intro hq
            exact ⟨(q.1.1, q.2.1), ⟨hq.1.1.1, hq.1.2.1⟩, hq, rfl, rfl⟩
          · rintro ⟨_, _, hq, _⟩; exact hq
        · intro p1 _ p2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2))
      rw [hpart]
      apply Finset.sum_congr rfl
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      apply Finset.card_bij (fun xy _ => ((ab.1, xy.1), (ab.2, xy.2)))
      · intro xy hxy
        obtain ⟨hxyP, heq⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyP
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨ha, hx⟩, hb, hy⟩, heq⟩, trivial, trivial⟩
      · intro xy1 _ xy2 _ heq
        exact Prod.ext (congrArg (fun q => q.1.2) heq) (congrArg (fun q => q.2.2) heq)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        obtain ⟨⟨⟨⟨_, hx⟩, _, hy⟩, heq⟩, hq1, hq2⟩ := hq
        refine ⟨(q.1.2, q.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, ?_⟩
        · rw [← hq1, ← hq2]; exact heq
        · exact Prod.ext (Prod.ext hq1.symm rfl) (Prod.ext hq2.symm rfl)
    rw [hlhs, hrhs]
  -- Step 2: Pick b0 maximizing ∑_{a ∈ A} |(a*A) ∩ (b0*A)|
  rw [henergy] at hCS
  have hcomm : ∑ a ∈ A, ∑ b ∈ A, (dil a A ∩ dil b A).card =
      ∑ b ∈ A, ∑ a ∈ A, (dil a A ∩ dil b A).card := Finset.sum_comm
  rw [hcomm] at hCS
  obtain ⟨b0, hb0, hb0max⟩ := Finset.exists_max_image A (fun b => ∑ a ∈ A, (dil a A ∩ dil b A).card) hA
  have hb0_sum : A.card ^ 3 ≤ (A * A).card * ∑ a ∈ A, (dil a A ∩ dil b0 A).card := by
    have h1 : A.card * A.card ^ 3 ≤ A.card * ((A * A).card * ∑ a ∈ A, (dil a A ∩ dil b0 A).card) := by
      calc A.card * A.card ^ 3 = A.card ^ 4 := by ring
        _ ≤ (A * A).card * ∑ b ∈ A, ∑ a ∈ A, (dil a A ∩ dil b A).card := hCS
        _ ≤ (A * A).card * ∑ _b ∈ A, ∑ a ∈ A, (dil a A ∩ dil b0 A).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun b hb => hb0max b hb))
        _ = A.card * ((A * A).card * ∑ a ∈ A, (dil a A ∩ dil b0 A).card) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
    exact Nat.le_of_mul_le_mul_left h1 hA.card_pos
  -- Step 3: Dyadic pigeonhole over j ∈ range L
  set L := Nat.log 2 A.card + 1
  set D : ℕ → Finset F := fun j =>
    A.filter (fun a => 2 ^ j ≤ (dil a A ∩ dil b0 A).card ∧ (dil a A ∩ dil b0 A).card < 2 ^ (j + 1))
  have hcover : ∑ a ∈ A, (dil a A ∩ dil b0 A).card ≤ ∑ j ∈ Finset.range L, 2 * 2 ^ j * (D j).card := by
    have hsub : A.filter (fun a => 0 < (dil a A ∩ dil b0 A).card) ⊆ (Finset.range L).biUnion D := by
      intro a ha
      obtain ⟨haA, hpos⟩ := Finset.mem_filter.mp ha
      rw [Finset.mem_biUnion]
      set c := (dil a A ∩ dil b0 A).card
      set j := Nat.log 2 c
      have hc_le : c ≤ A.card := by
        calc c ≤ (dil b0 A).card := Finset.card_le_card Finset.inter_subset_right
          _ = A.card := card_dil (fun h => h0 (h ▸ hb0)) A
      have hj_lt : j < L := by
        have : Nat.log 2 c ≤ Nat.log 2 A.card := Nat.log_mono_right hc_le
        omega
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨haA, ?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) c
    have hdisj : ((Finset.range L : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a h1 h2
      have b1 := (Finset.mem_filter.mp h1).2
      have b2 := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hpow : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hpos_sum : ∑ a ∈ A, (dil a A ∩ dil b0 A).card =
        ∑ a ∈ A.filter (fun a => 0 < (dil a A ∩ dil b0 A).card), (dil a A ∩ dil b0 A).card := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hnot
      rw [Finset.mem_filter] at hnot
      have hzero : ¬ (0 < (dil a A ∩ dil b0 A).card) := fun h => hnot ⟨ha, h⟩
      omega
    calc ∑ a ∈ A, (dil a A ∩ dil b0 A).card
        = ∑ a ∈ A.filter (fun a => 0 < (dil a A ∩ dil b0 A).card), (dil a A ∩ dil b0 A).card := hpos_sum
      _ ≤ ∑ a ∈ (Finset.range L).biUnion D, (dil a A ∩ dil b0 A).card :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ j ∈ Finset.range L, ∑ a ∈ D j, (dil a A ∩ dil b0 A).card := Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.range L, ∑ _a ∈ D j, 2 * 2 ^ j := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro a ha
          have hb := (Finset.mem_filter.mp ha).2.2
          rw [pow_succ'] at hb
          omega
      _ = ∑ j ∈ Finset.range L, 2 * 2 ^ j * (D j).card := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hLne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j0, hj0, hj0max⟩ := Finset.exists_max_image (Finset.range L) (fun j => 2 * 2 ^ j * (D j).card) hLne
  have hj0_lt : j0 < L := Finset.mem_range.mp hj0
  have hsum_le : ∑ j ∈ Finset.range L, 2 * 2 ^ j * (D j).card ≤ L * (2 * 2 ^ j0 * (D j0).card) := by
    calc ∑ j ∈ Finset.range L, 2 * 2 ^ j * (D j).card
        ≤ ∑ _j ∈ Finset.range L, 2 * 2 ^ j0 * (D j0).card :=
          Finset.sum_le_sum (fun j hj => hj0max j hj)
      _ = L * (2 * 2 ^ j0 * (D j0).card) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hN_le : 2 ^ j0 ≤ A.card := by
    have hj0_le : j0 ≤ Nat.log 2 A.card := by omega
    calc 2 ^ j0 ≤ 2 ^ Nat.log 2 A.card := Nat.pow_le_pow_right (by norm_num) hj0_le
      _ ≤ A.card := Nat.pow_log_le_self 2 (by have := hA.card_pos; omega)
  refine ⟨b0, 2 ^ j0, D j0, hb0, Nat.one_le_pow j0 2 (by norm_num), hN_le,
    Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  calc A.card ^ 3
      ≤ (A * A).card * ∑ a ∈ A, (dil a A ∩ dil b0 A).card := hb0_sum
    _ ≤ (A * A).card * (L * (2 * 2 ^ j0 * (D j0).card)) :=
        Nat.mul_le_mul_left _ (le_trans hcover hsum_le)
    _ = 2 * L * 2 ^ j0 * (D j0).card * (A * A).card := by ring

-- ============================================================
-- Part 3: Ruzsa + Plunnecke-Ruzsa Dilate Bounds
-- ============================================================

private lemma card_dil_add_dil_le {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {a b0 : F} {N : ℕ} (ha : a ≠ 0) (hb0 : b0 ≠ 0)
    (hN : N ≤ (dil a A ∩ dil b0 A).card) :
    (dil b0 A + dil a A).card * N ≤ (A + A).card ^ 2 := by
  set Y := dil a A ∩ dil b0 A
  have h1 : (dil b0 A + dil a A).card * Y.card ≤ (dil b0 A + Y).card * (Y + dil a A).card :=
    Finset.ruzsa_triangle_inequality_add_add_add (dil b0 A) Y (dil a A)
  have h2 : (dil b0 A + Y).card ≤ (A + A).card := by
    calc (dil b0 A + Y).card ≤ (dil b0 A + dil b0 A).card :=
          Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_right)
      _ = (dil b0 (A + A)).card := by rw [dil_add]
      _ = (A + A).card := card_dil hb0 _
  have h3 : (Y + dil a A).card ≤ (A + A).card := by
    calc (Y + dil a A).card ≤ (dil a A + dil a A).card :=
          Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_left)
      _ = (dil a (A + A)).card := by rw [dil_add]
      _ = (A + A).card := card_dil ha _
  calc (dil b0 A + dil a A).card * N
      ≤ (dil b0 A + dil a A).card * Y.card := Nat.mul_le_mul_left _ hN
    _ ≤ (dil b0 A + Y).card * (Y + dil a A).card := h1
    _ ≤ (A + A).card * (A + A).card := Nat.mul_le_mul h2 h3
    _ = (A + A).card ^ 2 := (sq _).symm

private lemma card_dil_sub_dil_le {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {a b0 : F} {N : ℕ} (ha : a ≠ 0) (hb0 : b0 ≠ 0)
    (hN : N ≤ (dil a A ∩ dil b0 A).card) :
    (dil b0 A + dil (-a) A).card * N ≤ (A + A).card ^ 2 := by
  set Y := dil a A ∩ dil b0 A
  have hsub : dil b0 A + dil (-a) A = dil b0 A - dil a A := by
    rw [dil_neg, sub_eq_add_neg]
  rw [hsub]
  have h1 : (dil b0 A - dil a A).card * Y.card ≤ (dil b0 A + Y).card * (dil a A + Y).card :=
    Finset.ruzsa_triangle_inequality_sub_add_add (dil b0 A) Y (dil a A)
  have h2 : (dil b0 A + Y).card ≤ (A + A).card := by
    calc (dil b0 A + Y).card ≤ (dil b0 A + dil b0 A).card :=
          Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_right)
      _ = (dil b0 (A + A)).card := by rw [dil_add]
      _ = (A + A).card := card_dil hb0 _
  have h3 : (dil a A + Y).card ≤ (A + A).card := by
    calc (dil a A + Y).card ≤ (dil a A + dil a A).card :=
          Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_left)
      _ = (dil a (A + A)).card := by rw [dil_add]
      _ = (A + A).card := card_dil ha _
  calc (dil b0 A - dil a A).card * N
      ≤ (dil b0 A - dil a A).card * Y.card := Nat.mul_le_mul_left _ hN
    _ ≤ (dil b0 A + Y).card * (dil a A + Y).card := h1
    _ ≤ (A + A).card * (A + A).card := Nat.mul_le_mul h2 h3
    _ = (A + A).card ^ 2 := (sq _).symm

private lemma pluennecke_four_dilates {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A)
    {b0 a1 a2 b1 b2 : F} {N : ℕ}
    (hb0 : b0 ∈ A) (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ A) (hb2 : b2 ∈ A)
    (h1 : N ≤ (dil a1 A ∩ dil b0 A).card)
    (h2 : N ≤ (dil a2 A ∩ dil b0 A).card)
    (h3 : N ≤ (dil b1 A ∩ dil b0 A).card)
    (h4 : N ≤ (dil b2 A ∩ dil b0 A).card)
    (m : ℕ) (hm : 1 ≤ m) :
    let B := dil a1 A ∪ dil (-a2) A ∪ dil b1 A ∪ dil (-b2) A
    (m • B).card * N ^ m * A.card ^ (m - 1) ≤ (4 * (A + A).card ^ 2) ^ m := by
  intro B
  have hb0_ne : b0 ≠ 0 := fun h => h0 (h ▸ hb0)
  have ha1_ne : a1 ≠ 0 := fun h => h0 (h ▸ ha1)
  have ha2_ne : a2 ≠ 0 := fun h => h0 (h ▸ ha2)
  have hb1_ne : b1 ≠ 0 := fun h => h0 (h ▸ hb1)
  have hb2_ne : b2 ≠ 0 := fun h => h0 (h ▸ hb2)
  set X := dil b0 A
  have hXne : X.Nonempty := hA.image _
  have hXcard : X.card = A.card := card_dil hb0_ne A
  have hXB : (X + B).card * N ≤ 4 * (A + A).card ^ 2 := by
    have hun : X + B =
        (X + dil a1 A) ∪ (X + dil (-a2) A) ∪ (X + dil b1 A) ∪ (X + dil (-b2) A) := by
      simp only [B, Finset.add_union]
    have hle : (X + B).card ≤ (X + dil a1 A).card + (X + dil (-a2) A).card +
        (X + dil b1 A).card + (X + dil (-b2) A).card := by
      rw [hun]
      have c1 := Finset.card_union_le ((X + dil a1 A) ∪ (X + dil (-a2) A) ∪ (X + dil b1 A)) (X + dil (-b2) A)
      have c2 := Finset.card_union_le ((X + dil a1 A) ∪ (X + dil (-a2) A)) (X + dil b1 A)
      have c3 := Finset.card_union_le (X + dil a1 A) (X + dil (-a2) A)
      omega
    have s1 : (X + dil a1 A).card * N ≤ (A + A).card ^ 2 := card_dil_add_dil_le ha1_ne hb0_ne h1
    have s2 : (X + dil (-a2) A).card * N ≤ (A + A).card ^ 2 := card_dil_sub_dil_le ha2_ne hb0_ne h2
    have s3 : (X + dil b1 A).card * N ≤ (A + A).card ^ 2 := card_dil_add_dil_le hb1_ne hb0_ne h3
    have s4 : (X + dil (-b2) A).card * N ≤ (A + A).card ^ 2 := card_dil_sub_dil_le hb2_ne hb0_ne h4
    calc (X + B).card * N
        ≤ ((X + dil a1 A).card + (X + dil (-a2) A).card +
            (X + dil b1 A).card + (X + dil (-b2) A).card) * N := Nat.mul_le_mul_right N hle
      _ = (X + dil a1 A).card * N + (X + dil (-a2) A).card * N +
          (X + dil b1 A).card * N + (X + dil (-b2) A).card * N := by ring
      _ ≤ (A + A).card ^ 2 + (A + A).card ^ 2 + (A + A).card ^ 2 + (A + A).card ^ 2 := by omega
      _ = 4 * (A + A).card ^ 2 := by ring
  have hPR := Finset.pluennecke_ruzsa_inequality_nsmul_add hXne B m
  have hXpos : (0 : ℚ≥0) < (X.card : ℚ≥0) := by exact_mod_cast hXne.card_pos
  have hPR_nat : (m • B).card * X.card ^ (m - 1) ≤ (X + B).card ^ m := by
    have hq : ((m • B).card : ℚ≥0) * (X.card : ℚ≥0) ^ (m - 1) ≤ ((X + B).card : ℚ≥0) ^ m := by
      have hpow_eq : ((X.card : ℚ≥0) ^ m) = (X.card : ℚ≥0) * (X.card : ℚ≥0) ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      calc ((m • B).card : ℚ≥0) * (X.card : ℚ≥0) ^ (m - 1)
          ≤ (((X + B).card : ℚ≥0) / (X.card : ℚ≥0)) ^ m * (X.card : ℚ≥0) * (X.card : ℚ≥0) ^ (m - 1) := by
            gcongr
        _ = ((X + B).card : ℚ≥0) ^ m / (X.card : ℚ≥0) ^ m * ((X.card : ℚ≥0) * (X.card : ℚ≥0) ^ (m - 1)) := by
            rw [div_pow, mul_assoc]
        _ = ((X + B).card : ℚ≥0) ^ m / (X.card : ℚ≥0) ^ m * (X.card : ℚ≥0) ^ m := by rw [← hpow_eq]
        _ = ((X + B).card : ℚ≥0) ^ m := div_mul_cancel₀ _ (pow_ne_zero m (ne_of_gt hXpos))
    exact_mod_cast hq
  rw [hXcard] at hPR_nat
  calc (m • B).card * N ^ m * A.card ^ (m - 1)
      = ((m • B).card * A.card ^ (m - 1)) * N ^ m := by ring
    _ ≤ (X + B).card ^ m * N ^ m := Nat.mul_le_mul_right _ hPR_nat
    _ = ((X + B).card * N) ^ m := (mul_pow _ _ _).symm
    _ ≤ (4 * (A + A).card ^ 2) ^ m := Nat.pow_le_pow_left hXB m

-- ============================================================
-- Part 4: Glibichuk-Konyagin / BGK Quotient & Averaging Lemmas
-- ============================================================

private lemma exists_dilate_add_card_ge {F : Type*} [Field F] [DecidableEq F]
    (X Y G : Finset F) (hG : G.Nonempty) :
    ∃ ξ ∈ G, X.card * Y.card * G.card ≤ (X.card * Y.card + G.card) * (X + dil ξ Y).card := by
  -- Count solutions to x1 + ξ*y1 = x2 + ξ*y2 over ξ ∈ G, x1, x2 ∈ X, y1, y2 ∈ Y
  set E : F → ℕ := fun ξ =>
    ((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun q => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2) |>.card
  -- For each ξ, Cauchy-Schwarz gives (|X|*|Y|)^2 ≤ |X + ξ*Y| * E(ξ)
  have hCS_xi : ∀ ξ : F, (X.card * Y.card) ^ 2 ≤ (X + dil ξ Y).card * E ξ := by
    intro ξ
    set f : F → ℕ := fun z => ((X ×ˢ Y).filter (fun p => p.1 + ξ * p.2 = z)).card
    have hsum_f : ∑ z ∈ X + dil ξ Y, f z = X.card * Y.card := by
      have hbij : (X ×ˢ Y).card = ∑ z ∈ X + dil ξ Y, f z := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
          constructor
          · intro ⟨hx, hy⟩
            exact ⟨p.1 + ξ * p.2, Finset.add_mem_add hx (mem_dil.mpr ⟨p.2, hy, rfl⟩), ⟨hx, hy⟩, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro z1 _ z2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hbij, Finset.card_product]
    have hsq_f : ∑ z ∈ X + dil ξ Y, f z ^ 2 = E ξ := by
      have h1 : ∀ z ∈ X + dil ξ Y, f z ^ 2 =
          (((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun q => q.1.1 + ξ * q.1.2 = z ∧ q.2.1 + ξ * q.2.2 = z)).card := by
        intro z _
        rw [sq, ← Finset.card_product]
        congr 1; ext q; simp only [Finset.mem_product, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨z, _, ⟨⟨h1, h2⟩, h3, h4⟩, e1, e2⟩
          exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, e1.trans e2.symm⟩
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, heq⟩
          exact ⟨q.1.1 + ξ * q.1.2, Finset.add_mem_add h1 (mem_dil.mpr ⟨q.1.2, h2, rfl⟩),
            ⟨⟨h1, h2⟩, h3, h4⟩, rfl, heq.symm⟩
      · intro z1 _ z2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hcs := cauchy_schwarz_nat (X + dil ξ Y) f
    rw [hsum_f, hsq_f] at hcs
    exact hcs
  -- Upper bound ∑_{ξ ∈ G} E(ξ) ≤ |G| * |X| * |Y| + |X|^2 * |Y|^2
  have hsum_E : ∑ ξ ∈ G, E ξ ≤ G.card * (X.card * Y.card) + (X.card * Y.card) ^ 2 := by
    have hswap : ∑ ξ ∈ G, E ξ =
        ∑ q ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y), (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card := by
      simp only [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    set S := (X ×ˢ Y) ×ˢ (X ×ˢ Y)
    set Sdiag := S.filter (fun q => q.1.2 = q.2.2)
    set Soff := S.filter (fun q => q.1.2 ≠ q.2.2)
    have hsplit : ∑ q ∈ S, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card =
        (∑ q ∈ Sdiag, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card) +
        (∑ q ∈ Soff, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q => q.1.2 = q.2.2)]
    rw [hsplit]
    have hdiag_le : ∑ q ∈ Sdiag, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card ≤
        G.card * (X.card * Y.card) := by
      set Sdiag2 := Sdiag.filter (fun q => q.1.1 = q.2.1)
      have hzero : ∑ q ∈ Sdiag, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card =
          ∑ q ∈ Sdiag2, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro q hq hnot
        have hy : q.1.2 = q.2.2 := (Finset.mem_filter.mp hq).2
        have hxne : q.1.1 ≠ q.2.1 := fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ξ _ heq
        rw [hy] at heq
        exact hxne (add_right_cancel heq)
      rw [hzero]
      have hcard_d2 : Sdiag2.card ≤ X.card * Y.card := by
        rw [← Finset.card_product]
        apply Finset.card_le_card_of_injOn (fun q => q.1)
        · intro q hq
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        · intro q1 h1 q2 h2 heq
          have hy1 : q1.1.2 = q1.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hx1 : q1.1.1 = q1.2.1 := (Finset.mem_filter.mp h1).2
          have hy2 : q2.1.2 = q2.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hx2 : q2.1.1 = q2.2.1 := (Finset.mem_filter.mp h2).2
          have hq1 : q1.2 = q1.1 := Prod.ext hx1.symm hy1.symm
          have hq2 : q2.2 = q2.1 := Prod.ext hx2.symm hy2.symm
          exact Prod.ext heq (hq1.trans (heq.trans hq2.symm))
      calc ∑ q ∈ Sdiag2, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card
          ≤ ∑ _q ∈ Sdiag2, G.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
        _ = Sdiag2.card * G.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (X.card * Y.card) * G.card := Nat.mul_le_mul_right _ hcard_d2
        _ = G.card * (X.card * Y.card) := mul_comm _ _
    have hoff_le : ∑ q ∈ Soff, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card ≤
        (X.card * Y.card) ^ 2 := by
      have hone : ∀ q ∈ Soff, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card ≤ 1 := by
        intro q hq
        have hyne : q.1.2 ≠ q.2.2 := (Finset.mem_filter.mp hq).2
        have hsub : q.1.2 - q.2.2 ≠ 0 := sub_ne_zero.mpr hyne
        rw [Finset.card_le_one]
        intro ξ1 h1 ξ2 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have hdiff : (ξ1 - ξ2) * (q.1.2 - q.2.2) = 0 := by linear_combination e1 - e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub)
      calc ∑ q ∈ Soff, (G.filter (fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)).card
          ≤ ∑ _q ∈ Soff, 1 := Finset.sum_le_sum hone
        _ = Soff.card := by simp
        _ ≤ S.card := Finset.card_filter_le _ _
        _ = (X.card * Y.card) ^ 2 := by simp [S, Finset.card_product, sq]
    omega
  -- Average over ξ ∈ G
  obtain ⟨ξ, hξG, hξmin⟩ := Finset.exists_min_image G E hG
  have hE_le : G.card * E ξ ≤ G.card * (X.card * Y.card) + (X.card * Y.card) ^ 2 := by
    calc G.card * E ξ = ∑ _g ∈ G, E ξ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ G, E g := Finset.sum_le_sum (fun g hg => hξmin g hg)
      _ ≤ G.card * (X.card * Y.card) + (X.card * Y.card) ^ 2 := hsum_E
  refine ⟨ξ, hξG, ?_⟩
  by_cases hXY0 : X.card * Y.card = 0
  · rw [hXY0, zero_mul]; exact Nat.zero_le _
  · have hXYpos : 0 < X.card * Y.card := Nat.pos_of_ne_zero hXY0
    by_cases hE0 : E ξ = 0
    · have hcs := hCS_xi ξ
      rw [hE0, mul_zero] at hcs
      have : 0 < (X.card * Y.card) ^ 2 := Nat.pow_pos hXYpos
      omega
    · have hEpos : 0 < E ξ := Nat.pos_of_ne_zero hE0
      have hmul : (X.card * Y.card * G.card) * (X.card * Y.card * E ξ) ≤
          ((X.card * Y.card + G.card) * (X + dil ξ Y).card) * (X.card * Y.card * E ξ) := by
        calc (X.card * Y.card * G.card) * (X.card * Y.card * E ξ)
            = (X.card * Y.card) ^ 2 * (G.card * E ξ) := by ring
          _ ≤ ((X + dil ξ Y).card * E ξ) * (G.card * (X.card * Y.card) + (X.card * Y.card) ^ 2) :=
              Nat.mul_le_mul (hCS_xi ξ) hE_le
          _ = ((X.card * Y.card + G.card) * (X + dil ξ Y).card) * (X.card * Y.card * E ξ) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hXYpos hEpos)

private def quotSet {F : Type*} [Field F] [DecidableEq F] (S : Finset F) : Finset F :=
  ((S ×ˢ S) ×ˢ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2))).image
    (fun q => (q.1.1 - q.1.2) / (q.2.1 - q.2.2))

private lemma card_add_dil_of_notMem_quotSet {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {ξ : F} (hξ : ξ ∉ quotSet S) :
    (S + dil ξ S).card = S.card ^ 2 := by
  have hinj : Set.InjOn (fun p : F × F => p.1 + ξ * p.2) (S ×ˢ S : Finset (F × F)) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    obtain ⟨h11, h12⟩ := Finset.mem_product.mp hp1
    obtain ⟨h21, h22⟩ := Finset.mem_product.mp hp2
    by_cases hy : p1.2 = p2.2
    · rw [hy] at heq
      exact Prod.ext (add_right_cancel heq) hy
    · exfalso
      apply hξ
      rw [quotSet, Finset.mem_image]
      refine ⟨((p2.1, p1.1), (p1.2, p2.2)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h21, h11⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h12, h22⟩, hy⟩⟩, ?_⟩
      have hne : p1.2 - p2.2 ≠ 0 := sub_ne_zero.mpr hy
      rw [div_eq_iff hne]
      linear_combination -heq
  have himg : (S ×ˢ S).image (fun p : F × F => p.1 + ξ * p.2) = S + dil ξ S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, mem_dil, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, ξ * b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨a, ha, u, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, sq]

private lemma glibichuk_konyagin_small {q : ℕ} [Fact q.Prime]
    {A1 : Finset (ZMod q)} (hA1 : 2 ≤ A1.card) (hlt : A1.card ^ 2 < q) :
    ∃ a1 ∈ A1, ∃ a2 ∈ A1, ∃ b1 ∈ A1, ∃ b2 ∈ A1, a1 ≠ a2 ∧
      A1.card ^ 2 ≤ 2 * (dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
  by_cases hfull : quotSet A1 = Finset.univ
  · have hGne : (Finset.univ : Finset (ZMod q)).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨ξ, -, hξ⟩ := exists_dilate_add_card_ge A1 A1 Finset.univ hGne
    rw [Finset.card_univ, ZMod.card] at hξ
    have hξQ : ξ ∈ quotSet A1 := by rw [hfull]; exact Finset.mem_univ _
    obtain ⟨⟨⟨b1, b2⟩, ⟨a1, a2⟩⟩, hmem, hξeq⟩ := Finset.mem_image.mp hξQ
    obtain ⟨hb12, ha12⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb12
    obtain ⟨ha12', hne⟩ := Finset.mem_filter.mp ha12
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha12'
    have hsub_ne : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
    have hcard_eq : (A1 + dil ξ A1).card = (dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
      rw [← card_dil hsub_ne (A1 + dil ξ A1), dil_add, dil_dil, ← hξeq, mul_div_cancel₀ _ hsub_ne]
    have hle_three : (dil (a1 - a2) A1 + dil (b1 - b2) A1).card ≤
        (dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
      have hcomm : dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1 =
          (dil (a1 - a2) A1 + dil (b1 - b2) A1) + dil (a1 - a2) A1 := by abel
      rw [hcomm]
      exact card_add_ge_left _ _ ((Finset.card_pos.mp (by omega)).image _)
    have hq_pos : 0 < q := (Fact.out : q.Prime).pos
    have h2 : A1.card ^ 2 * q ≤ (2 * (A1 + dil ξ A1).card) * q := by
      calc A1.card ^ 2 * q
          = A1.card * A1.card * q := by ring
        _ ≤ (A1.card * A1.card + q) * (A1 + dil ξ A1).card := hξ
        _ ≤ (q + q) * (A1 + dil ξ A1).card := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (2 * (A1 + dil ξ A1).card) * q := by ring
    have h3 : A1.card ^ 2 ≤ 2 * (A1 + dil ξ A1).card := Nat.le_of_mul_le_mul_right h2 hq_pos
    exact ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, hne, by rw [hcard_eq] at h3; omega⟩
  · -- quotSet A1 ≠ univ: find ξ ∈ quotSet A1 with ξ + 1 ∉ quotSet A1
    have h0mem : (0 : ZMod q) ∈ quotSet A1 := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A1.card)
      rw [quotSet, Finset.mem_image]
      refine ⟨((x, x), (x, y)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩, by simp⟩
    have hex_not : ∃ m : ℕ, ((m : ℕ) : ZMod q) ∉ quotSet A1 := by
      have hne_u : ∃ z : ZMod q, z ∉ quotSet A1 := by
        by_contra hall
        push Not at hall
        exact hfull (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨z, hz⟩ := hne_u
      exact ⟨z.val, by rwa [ZMod.natCast_zmod_val]⟩
    classical
    set m0 := Nat.find hex_not
    have hm0_not : ((m0 : ℕ) : ZMod q) ∉ quotSet A1 := Nat.find_spec hex_not
    have hm0_pos : 0 < m0 := by
      by_contra h0
      have hm0z : m0 = 0 := by omega
      rw [hm0z, Nat.cast_zero] at hm0_not
      exact hm0_not h0mem
    have hm0_prev : (((m0 - 1 : ℕ) : ZMod q)) ∈ quotSet A1 := by
      by_contra hnot
      exact Nat.find_min hex_not (by omega : m0 - 1 < m0) hnot
    set ξ : ZMod q := ((m0 - 1 : ℕ) : ZMod q)
    have hξ1_not : ξ + 1 ∉ quotSet A1 := by
      have heq : ξ + 1 = ((m0 : ℕ) : ZMod q) := by
        simp only [ξ]
        have hsub : ((m0 - 1 + 1 : ℕ) : ZMod q) = ((m0 : ℕ) : ZMod q) :=
          congrArg Nat.cast (Nat.sub_add_cancel hm0_pos)
        simpa [Nat.cast_add] using hsub
      rwa [heq]
    obtain ⟨⟨⟨b1, b2⟩, ⟨a1, a2⟩⟩, hmem, hξeq⟩ := Finset.mem_image.mp hm0_prev
    obtain ⟨hb12, ha12⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb12
    obtain ⟨ha12', hne⟩ := Finset.mem_filter.mp ha12
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha12'
    have hsub_ne : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
    have hcard_sq : (A1 + dil (ξ + 1) A1).card = A1.card ^ 2 :=
      card_add_dil_of_notMem_quotSet hξ1_not
    have hsub : dil (a1 - a2) (A1 + dil (ξ + 1) A1) ⊆
        dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1 := by
      rw [dil_add, dil_dil]
      have hmul : (a1 - a2) * (ξ + 1) = (a1 - a2) + (b1 - b2) := by
        rw [← hξeq, mul_add, mul_one, mul_div_cancel₀ _ hsub_ne]; ring
      rw [hmul]
      have h1 : dil (a1 - a2) A1 + dil (a1 - a2 + (b1 - b2)) A1 ⊆
          dil (a1 - a2) A1 + (dil (a1 - a2) A1 + dil (b1 - b2) A1) :=
        Finset.add_subset_add_left (dil_add_subset (a1 - a2) (b1 - b2) A1)
      simpa [add_assoc] using h1
    have hle : A1.card ^ 2 ≤ (dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
      calc A1.card ^ 2 = (A1 + dil (ξ + 1) A1).card := hcard_sq.symm
        _ = (dil (a1 - a2) (A1 + dil (ξ + 1) A1)).card := (card_dil hsub_ne _).symm
        _ ≤ (dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1).card := Finset.card_le_card hsub
    exact ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, hne, by omega⟩

private lemma glibichuk_konyagin_large {q : ℕ} [Fact q.Prime]
    {A1 : Finset (ZMod q)} (hge : q ≤ A1.card ^ 2) :
    ∃ a1 ∈ A1, ∃ a2 ∈ A1, ∃ b1 ∈ A1, ∃ b2 ∈ A1, a1 ≠ a2 ∧
      q ≤ 2 * (dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
  have hgt : q < A1.card ^ 2 := by
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have hp : q.Prime := Fact.out
      have hdvd : A1.card ∣ q := ⟨A1.card, by rw [← sq]; exact heq⟩
      rcases hp.eq_one_or_self_of_dvd A1.card hdvd with h1 | hq
      · rw [h1] at heq; have := hp.two_le; omega
      · rw [hq, sq] at heq
        have := hp.two_le
        nlinarith
  have hfull : quotSet A1 = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro ξ
    by_contra hnot
    have hsq := card_add_dil_of_notMem_quotSet hnot
    have hle : (A1 + dil ξ A1).card ≤ q := by
      calc (A1 + dil ξ A1).card ≤ (Finset.univ : Finset (ZMod q)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = q := by rw [Finset.card_univ, ZMod.card]
    omega
  have hGne : (Finset.univ : Finset (ZMod q)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨ξ, -, hξ⟩ := exists_dilate_add_card_ge A1 A1 Finset.univ hGne
  rw [Finset.card_univ, ZMod.card] at hξ
  have hξQ : ξ ∈ quotSet A1 := by rw [hfull]; exact Finset.mem_univ _
  obtain ⟨⟨⟨b1, b2⟩, ⟨a1, a2⟩⟩, hmem, hξeq⟩ := Finset.mem_image.mp hξQ
  obtain ⟨hb12, ha12⟩ := Finset.mem_product.mp hmem
  obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb12
  obtain ⟨ha12', hne⟩ := Finset.mem_filter.mp ha12
  obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha12'
  have hsub_ne : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
  have hcard_eq : (A1 + dil ξ A1).card = (dil (a1 - a2) A1 + dil (b1 - b2) A1).card := by
    rw [← card_dil hsub_ne (A1 + dil ξ A1), dil_add, dil_dil, ← hξeq, mul_div_cancel₀ _ hsub_ne]
  have hA1sq_pos : 0 < A1.card ^ 2 := by
    have := (Fact.out : q.Prime).pos; omega
  have h2 : q * A1.card ^ 2 ≤ (2 * (A1 + dil ξ A1).card) * A1.card ^ 2 := by
    calc q * A1.card ^ 2
        = A1.card * A1.card * q := by ring
      _ ≤ (A1.card * A1.card + q) * (A1 + dil ξ A1).card := hξ
      _ ≤ (A1.card ^ 2 + A1.card ^ 2) * (A1 + dil ξ A1).card := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * (A1 + dil ξ A1).card) * A1.card ^ 2 := by ring
  have h3 : q ≤ 2 * (A1 + dil ξ A1).card := Nat.le_of_mul_le_mul_right h2 hA1sq_pos
  exact ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, hne, by rwa [← hcard_eq]⟩

-- ============================================================
-- Part 5: Master Nat Trichotomy and Real Asymptotic Proof
-- ============================================================

private lemma sum_product_nat_trichotomy {q : ℕ} [Fact q.Prime]
    {A : Finset (ZMod q)} (hA : A.Nonempty) (h0 : (0 : ZMod q) ∉ A) :
    let L := Nat.log 2 A.card + 1
    let M := max (A + A).card (A * A).card
    A.card ^ 2 ≤ 2 * L * M ∨
    A.card ^ 19 ≤ 2 ^ 19 * L ^ 6 * M ^ 18 ∨
    q * A.card ^ 11 ≤ 2 ^ 13 * L ^ 4 * M ^ 12 := by
  intro L M
  obtain ⟨b0, N, A1, hb0, hN1, hNA, hA1A, hNcap, hdyad⟩ := exists_dyadic_mul_slice hA h0
  have hMadd : (A + A).card ≤ M := le_max_left _ _
  have hMmul : (A * A).card ≤ M := le_max_right _ _
  have hA1_le : A1.card ≤ A.card := Finset.card_le_card hA1A
  have hN_bound : A.card ^ 2 ≤ 2 * L * N * M := by
    have h1 : A.card * A.card ^ 2 ≤ A.card * (2 * L * N * M) := by
      calc A.card * A.card ^ 2 = A.card ^ 3 := by ring
        _ ≤ 2 * L * N * A1.card * (A * A).card := hdyad
        _ ≤ 2 * L * N * A.card * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1_le) hMmul
        _ = A.card * (2 * L * N * M) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hA.card_pos
  by_cases hsmall1 : A1.card ≤ 1
  · left
    have h1 : A.card * A.card ^ 2 ≤ A.card * (2 * L * M) := by
      calc A.card * A.card ^ 2 = A.card ^ 3 := by ring
        _ ≤ 2 * L * N * A1.card * (A * A).card := hdyad
        _ ≤ 2 * L * A.card * 1 * M :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hNA) hsmall1) hMmul
        _ = A.card * (2 * L * M) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hA.card_pos
  · have hA1_ge2 : 2 ≤ A1.card := by omega
    by_cases hlt : A1.card ^ 2 < q
    · right; left
      obtain ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, -, hGK⟩ := glibichuk_konyagin_small hA1_ge2 hlt
      set B := dil a1 A ∪ dil (-a2) A ∪ dil b1 A ∪ dil (-b2) A
      have hPR6 := pluennecke_four_dilates hA h0 hb0 (hA1A ha1) (hA1A ha2) (hA1A hb1) (hA1A hb2)
        (hNcap a1 ha1) (hNcap a2 ha2) (hNcap b1 hb1) (hNcap b2 hb2) 6 (by norm_num)
      have hsub6 : dil (a1 - a2) A1 + dil (a1 - a2) A1 + dil (b1 - b2) A1 ⊆ 6 • B := by
        have hB1 : dil a1 A ⊆ B := Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hB2 : dil (-a2) A ⊆ B := Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hB3 : dil b1 A ⊆ B := Finset.subset_union_right.trans Finset.subset_union_left
        have hB4 : dil (-b2) A ⊆ B := Finset.subset_union_right
        have h12 : dil (a1 - a2) A1 ⊆ B + B := by
          calc dil (a1 - a2) A1 ⊆ dil (a1 - a2) A := Finset.image_subset_image hA1A
            _ ⊆ dil a1 A + dil (-a2) A := dil_sub_subset a1 a2 A
            _ ⊆ B + B := Finset.add_subset_add hB1 hB2
        have h34 : dil (b1 - b2) A1 ⊆ B + B := by
          calc dil (b1 - b2) A1 ⊆ dil (b1 - b2) A := Finset.image_subset_image hA1A
            _ ⊆ dil b1 A + dil (-b2) A := dil_sub_subset b1 b2 A
            _ ⊆ B + B := Finset.add_subset_add hB3 hB4
        have h6eq : (6 • B : Finset (ZMod q)) = (B + B) + (B + B) + (B + B) := by
          simp only [succ_nsmul, zero_nsmul, zero_add]; abel
        rw [h6eq]
        exact Finset.add_subset_add (Finset.add_subset_add h12 h12) h34
      have hGK' : A1.card ^ 2 ≤ 2 * (6 • B).card := le_trans hGK (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub6))
      have hcore : A1.card ^ 2 * N ^ 6 * A.card ^ 5 ≤ 2 ^ 13 * M ^ 12 := by
        calc A1.card ^ 2 * N ^ 6 * A.card ^ 5
            ≤ (2 * (6 • B).card) * N ^ 6 * A.card ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGK')
          _ = 2 * ((6 • B).card * N ^ 6 * A.card ^ (6 - 1)) := by ring
          _ ≤ 2 * (4 * (A + A).card ^ 2) ^ 6 := Nat.mul_le_mul_left 2 hPR6
          _ ≤ 2 * (4 * M ^ 2) ^ 6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
                (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hMadd 2)) 6)
          _ = 2 ^ 13 * M ^ 12 := by ring
      have hdyad_M : A.card ^ 3 ≤ 2 * L * N * A1.card * M :=
        le_trans hdyad (Nat.mul_le_mul_left _ hMmul)
      calc A.card ^ 19
          = (A.card ^ 3) ^ 2 * (A.card ^ 2) ^ 4 * A.card ^ 5 := by ring
        _ ≤ (2 * L * N * A1.card * M) ^ 2 * (2 * L * N * M) ^ 4 * A.card ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hdyad_M 2)
              (Nat.pow_le_pow_left hN_bound 4))
        _ = (2 ^ 6 * L ^ 6 * M ^ 6) * (A1.card ^ 2 * N ^ 6 * A.card ^ 5) := by ring
        _ ≤ (2 ^ 6 * L ^ 6 * M ^ 6) * (2 ^ 13 * M ^ 12) := Nat.mul_le_mul_left _ hcore
        _ = 2 ^ 19 * L ^ 6 * M ^ 18 := by ring
    · right; right
      have hge : q ≤ A1.card ^ 2 := by omega
      obtain ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, -, hGK⟩ := glibichuk_konyagin_large hge
      set B := dil a1 A ∪ dil (-a2) A ∪ dil b1 A ∪ dil (-b2) A
      have hPR4 := pluennecke_four_dilates hA h0 hb0 (hA1A ha1) (hA1A ha2) (hA1A hb1) (hA1A hb2)
        (hNcap a1 ha1) (hNcap a2 ha2) (hNcap b1 hb1) (hNcap b2 hb2) 4 (by norm_num)
      have hsub4 : dil (a1 - a2) A1 + dil (b1 - b2) A1 ⊆ 4 • B := by
        have hB1 : dil a1 A ⊆ B := Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hB2 : dil (-a2) A ⊆ B := Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hB3 : dil b1 A ⊆ B := Finset.subset_union_right.trans Finset.subset_union_left
        have hB4 : dil (-b2) A ⊆ B := Finset.subset_union_right
        have h12 : dil (a1 - a2) A1 ⊆ B + B := by
          calc dil (a1 - a2) A1 ⊆ dil (a1 - a2) A := Finset.image_subset_image hA1A
            _ ⊆ dil a1 A + dil (-a2) A := dil_sub_subset a1 a2 A
            _ ⊆ B + B := Finset.add_subset_add hB1 hB2
        have h34 : dil (b1 - b2) A1 ⊆ B + B := by
          calc dil (b1 - b2) A1 ⊆ dil (b1 - b2) A := Finset.image_subset_image hA1A
            _ ⊆ dil b1 A + dil (-b2) A := dil_sub_subset b1 b2 A
            _ ⊆ B + B := Finset.add_subset_add hB3 hB4
        have h4eq : (4 • B : Finset (ZMod q)) = (B + B) + (B + B) := by
          simp only [succ_nsmul, zero_nsmul, zero_add]; abel
        rw [h4eq]
        exact Finset.add_subset_add h12 h34
      have hGK' : q ≤ 2 * (4 • B).card := le_trans hGK (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub4))
      have hcore : q * N ^ 4 * A.card ^ 3 ≤ 2 ^ 9 * M ^ 8 := by
        calc q * N ^ 4 * A.card ^ 3
            ≤ (2 * (4 • B).card) * N ^ 4 * A.card ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGK')
          _ = 2 * ((4 • B).card * N ^ 4 * A.card ^ (4 - 1)) := by ring
          _ ≤ 2 * (4 * (A + A).card ^ 2) ^ 4 := Nat.mul_le_mul_left 2 hPR4
          _ ≤ 2 * (4 * M ^ 2) ^ 4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
                (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hMadd 2)) 4)
          _ = 2 ^ 9 * M ^ 8 := by ring
      calc q * A.card ^ 11
          = q * (A.card ^ 2) ^ 4 * A.card ^ 3 := by ring
        _ ≤ q * (2 * L * N * M) ^ 4 * A.card ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (Nat.pow_le_pow_left hN_bound 4))
        _ = (2 ^ 4 * L ^ 4 * M ^ 4) * (q * N ^ 4 * A.card ^ 3) := by ring
        _ ≤ (2 ^ 4 * L ^ 4 * M ^ 4) * (2 ^ 9 * M ^ 8) := Nat.mul_le_mul_left _ hcore
        _ = 2 ^ 13 * L ^ 4 * M ^ 12 := by ring

private lemma nat_log_add_one_le_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ α / (α * Real.log 2)) * (n : ℝ) ^ α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < α * Real.log 2 := mul_pos hα hlog2
  set k := Nat.log 2 n
  have h2k : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hexp : α * Real.log 2 * ((k + 1 : ℕ) : ℝ) ≤ Real.exp (α * Real.log 2 * ((k + 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (α * Real.log 2 * ((k + 1 : ℕ) : ℝ))]
  have hpow : Real.exp (α * Real.log 2 * ((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α := by
    have e1 : α * Real.log 2 * ((k + 1 : ℕ) : ℝ) = Real.log 2 * (α + α * (k : ℝ)) := by
      push_cast; ring
    rw [e1, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [mul_comm α (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_cast
  have hrpow_le : ((2 ^ k : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) h2k hα.le
  have h1 : α * Real.log 2 * ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
    calc α * Real.log 2 * ((k + 1 : ℕ) : ℝ)
        ≤ Real.exp (α * Real.log 2 * ((k + 1 : ℕ) : ℝ)) := hexp
      _ = (2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α := hpow
      _ ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  linarith

theorem solution : Audit.A3749.claim_1 := by
  intro δ hδ
  by_cases hδhalf : (1 : ℝ) / 2 ≤ δ
  · -- Vacuous when δ ≥ 1/2 since q^δ ≥ q^(1 - δ) for prime q ≥ 2
    refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro q _ A hlo hhi
    exfalso
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_le
    have hmono : (q : ℝ) ^ (1 - δ) ≤ (q : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    linarith
  · push Not at hδhalf
    set ε : ℝ := min ((1 : ℝ) / 36) (δ / 24)
    set α : ℝ := min ((1 : ℝ) / 12) (δ / 8)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
    have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
    have hε_le1 : ε ≤ 1 / 36 := min_le_left _ _
    have hε_le2 : ε ≤ δ / 24 := min_le_right _ _
    have hα_le1 : α ≤ 1 / 12 := min_le_left _ _
    have hα_le2 : α ≤ δ / 8 := min_le_right _ _
    set CL : ℝ := (2 : ℝ) ^ α / (α * Real.log 2)
    have hCL_pos : 0 < CL := div_pos (by positivity) (mul_pos hα_pos (Real.log_pos (by norm_num)))
    set c0 : ℝ := (4 : ℝ) ^ (-(1 + ε))
    set c1 : ℝ := (2 : ℝ) ^ (-(1 + ε)) / (2 * CL)
    set c2 : ℝ := ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 18) * (2 : ℝ) ^ (-(1 + ε))
    set c3 : ℝ := ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) ^ ((1 : ℝ) / 12)
    set c : ℝ := min (min c0 c1) (min c2 c3)
    have hc0_pos : 0 < c0 := by positivity
    have hc1_pos : 0 < c1 := by positivity
    have hc2_pos : 0 < c2 := by positivity
    have hc3_pos : 0 < c3 := by positivity
    have hc_pos : 0 < c := lt_min (lt_min hc0_pos hc1_pos) (lt_min hc2_pos hc3_pos)
    refine ⟨ε, hε_pos, c, hc_pos, ?_⟩
    intro q _ A hlo hhi
    rw [auditAdd_eq_add, auditMul_eq_mul]
    set M_real : ℝ := max ((A + A).card : ℝ) ((A * A).card : ℝ)
    have hq_ge2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hqδ_gt1 : (1 : ℝ) < (q : ℝ) ^ δ := Real.one_lt_rpow hq_gt1 hδ
    have hA_ge2 : 2 ≤ A.card := by
      have h1 : (1 : ℝ) < (A.card : ℝ) := lt_trans hqδ_gt1 hlo
      have h2 : 1 < A.card := by exact_mod_cast h1
      omega
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hsmall : A.card < 4
    · -- Small |A| ∈ {2, 3}: M_real ≥ 1 ≥ c0 * |A|^(1 + ε)
      have hM_ge1 : (1 : ℝ) ≤ M_real := by
        have h1 : 1 ≤ (A + A).card := by
          have := card_add_ge_left A A hAne; omega
        have h1r : (1 : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast h1
        exact le_trans h1r (le_max_left _ _)
      have hA_le4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : A.card ≤ 4)
      have hpow : (A.card : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow hA_pos.le hA_le4 (by linarith)
      have hc_le : c ≤ c0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hc0_mul : c0 * (4 : ℝ) ^ (1 + ε) = 1 := by
        simp only [c0]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero]
      calc c * (A.card : ℝ) ^ (1 + ε)
          ≤ c0 * (4 : ℝ) ^ (1 + ε) := mul_le_mul hc_le hpow (by positivity) hc0_pos.le
        _ = 1 := hc0_mul
        _ ≤ M_real := hM_ge1
    · -- Main case: |A| ≥ 4
      have hA_ge4 : 4 ≤ A.card := by omega
      set A' : Finset (ZMod q) := A.erase 0
      have h0not : (0 : ZMod q) ∉ A' := Finset.notMem_erase 0 A
      have hA'sub : A' ⊆ A := Finset.erase_subset 0 A
      have hA'card_ge : A.card ≤ 2 * A'.card := by
        have h1 : A.card - 1 ≤ A'.card := Finset.pred_card_le_card_erase
        omega
      have hA'ge2 : 2 ≤ A'.card := by omega
      have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast (by omega : 0 < A'.card)
      have hA'ge1 : (1 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A'.card)
      have hA'_half : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
        have hcast : (A.card : ℝ) ≤ 2 * (A'.card : ℝ) := by exact_mod_cast hA'card_ge
        linarith
      have hA'_leA : (A'.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA'sub
      set L := Nat.log 2 A'.card + 1
      set M' := max (A' + A').card (A' * A').card
      have hM'_le : (M' : ℝ) ≤ M_real := by
        have h1 : (A' + A').card ≤ (A + A).card := Finset.card_le_card (Finset.add_subset_add hA'sub hA'sub)
        have h2 : (A' * A').card ≤ (A * A).card := Finset.card_le_card (Finset.mul_subset_mul hA'sub hA'sub)
        have h1r : ((A' + A').card : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast h1
        have h2r : ((A' * A').card : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast h2
        simp only [M', M_real, Nat.cast_max]
        exact max_le_max h1r h2r
      have hM'_pos : (0 : ℝ) ≤ (M' : ℝ) := by positivity
      have hL_bound : (L : ℝ) ≤ CL * (A'.card : ℝ) ^ α :=
        nat_log_add_one_le_rpow (by omega) hα_pos
      have hhalf_pow : (2 : ℝ) ^ (-(1 + ε)) * (A.card : ℝ) ^ (1 + ε) ≤ (A'.card : ℝ) ^ (1 + ε) := by
        have h1 : ((A.card : ℝ) / 2) ^ (1 + ε) ≤ (A'.card : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hA'_half (by linarith)
        rw [Real.div_rpow hA_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h1
        exact h1
      rcases sum_product_nat_trichotomy hA'ne h0not with htri1 | htri2 | htri3
      · -- Branch 1: |A'|^2 ≤ 2 * L * M'
        have h1r : (A'.card : ℝ) ^ (2 : ℝ) ≤ 2 * (L : ℝ) * (M' : ℝ) := by
          have hcast : ((A'.card ^ 2 : ℕ) : ℝ) ≤ ((2 * L * M' : ℕ) : ℝ) := by exact_mod_cast htri1
          rw [Real.rpow_two]; simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
        have h2r : (A'.card : ℝ) ^ (2 : ℝ) ≤ 2 * CL * (A'.card : ℝ) ^ α * (M' : ℝ) := by
          calc (A'.card : ℝ) ^ (2 : ℝ)
              ≤ 2 * (L : ℝ) * (M' : ℝ) := h1r
            _ ≤ 2 * (CL * (A'.card : ℝ) ^ α) * (M' : ℝ) := by gcongr
            _ = 2 * CL * (A'.card : ℝ) ^ α * (M' : ℝ) := by ring
        have h3r : (A'.card : ℝ) ^ (2 - α) ≤ 2 * CL * (M' : ℝ) := by
          have hmul : (A'.card : ℝ) ^ (2 - α) * (A'.card : ℝ) ^ α ≤ (2 * CL * (M' : ℝ)) * (A'.card : ℝ) ^ α := by
            rw [← Real.rpow_add hA'pos, sub_add_cancel]
            linarith
          exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hA'pos α)
        have hexp : 1 + ε ≤ 2 - α := by linarith
        have h4r : (A'.card : ℝ) ^ (1 + ε) ≤ 2 * CL * (M' : ℝ) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le hA'ge1 hexp) h3r
        have hc_le : c ≤ c1 := le_trans (min_le_left _ _) (min_le_right _ _)
        calc c * (A.card : ℝ) ^ (1 + ε)
            ≤ c1 * (A.card : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ = ((2 : ℝ) ^ (-(1 + ε)) * (A.card : ℝ) ^ (1 + ε)) / (2 * CL) := by simp only [c1]; ring
          _ ≤ (A'.card : ℝ) ^ (1 + ε) / (2 * CL) := div_le_div_of_nonneg_right hhalf_pow (by positivity)
          _ ≤ (M' : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
          _ ≤ M_real := hM'_le
      · -- Branch 2: |A'|^19 ≤ 2^19 * L^6 * M'^18
        have h1r : (A'.card : ℝ) ^ (19 : ℝ) ≤ (2 : ℝ) ^ (19 : ℝ) * (L : ℝ) ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ) := by
          have hcast : ((A'.card ^ 19 : ℕ) : ℝ) ≤ ((2 ^ 19 * L ^ 6 * M' ^ 18 : ℕ) : ℝ) := by exact_mod_cast htri2
          have e1 : (A'.card : ℝ) ^ (19 : ℝ) = ((A'.card ^ 19 : ℕ) : ℝ) := by
            rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e2 : (2 : ℝ) ^ (19 : ℝ) = ((2 ^ 19 : ℕ) : ℝ) := by
            rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e3 : (L : ℝ) ^ (6 : ℝ) = ((L ^ 6 : ℕ) : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e4 : (M' : ℝ) ^ (18 : ℝ) = ((M' ^ 18 : ℕ) : ℝ) := by
            rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          rw [e1, e2, e3, e4]
          simpa only [Nat.cast_mul] using hcast
        have hL6 : (L : ℝ) ^ (6 : ℝ) ≤ CL ^ (6 : ℝ) * (A'.card : ℝ) ^ (6 * α) := by
          calc (L : ℝ) ^ (6 : ℝ)
              ≤ (CL * (A'.card : ℝ) ^ α) ^ (6 : ℝ) := Real.rpow_le_rpow (by positivity) hL_bound (by norm_num)
            _ = CL ^ (6 : ℝ) * ((A'.card : ℝ) ^ α) ^ (6 : ℝ) := Real.mul_rpow hCL_pos.le (by positivity)
            _ = CL ^ (6 : ℝ) * (A'.card : ℝ) ^ (6 * α) := by rw [← Real.rpow_mul hA'pos.le, mul_comm α 6]
        have h2r : (A'.card : ℝ) ^ (19 - 6 * α) ≤ (2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ) := by
          have hmul : (A'.card : ℝ) ^ (19 - 6 * α) * (A'.card : ℝ) ^ (6 * α) ≤
              ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ)) * (A'.card : ℝ) ^ (6 * α) := by
            rw [← Real.rpow_add hA'pos, sub_add_cancel]
            calc (A'.card : ℝ) ^ (19 : ℝ)
                ≤ (2 : ℝ) ^ (19 : ℝ) * (L : ℝ) ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ) := h1r
              _ ≤ (2 : ℝ) ^ (19 : ℝ) * (CL ^ (6 : ℝ) * (A'.card : ℝ) ^ (6 * α)) * (M' : ℝ) ^ (18 : ℝ) := by gcongr
              _ = ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ)) * (A'.card : ℝ) ^ (6 * α) := by ring
          exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hA'pos _)
        have hexp : 18 * (1 + ε) ≤ 19 - 6 * α := by linarith
        have h3r : (A'.card : ℝ) ^ (18 * (1 + ε)) ≤ (2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le hA'ge1 hexp) h2r
        have h4r : ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * (A'.card : ℝ) ^ (18 * (1 + ε)) ≤ (M' : ℝ) ^ (18 : ℝ) := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) := by positivity
          have hinv : ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ)) = 1 := by
            rw [show ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ)) =
              ((2 : ℝ) ^ (-(19 : ℝ)) * (2 : ℝ) ^ (19 : ℝ)) * (CL ^ (-(6 : ℝ)) * CL ^ (6 : ℝ)) by ring,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add hCL_pos]
            simp
          calc ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * (A'.card : ℝ) ^ (18 * (1 + ε))
              ≤ ((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ) * (M' : ℝ) ^ (18 : ℝ)) :=
                mul_le_mul_of_nonneg_left h3r (by positivity)
            _ = (((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) * ((2 : ℝ) ^ (19 : ℝ) * CL ^ (6 : ℝ))) * (M' : ℝ) ^ (18 : ℝ) := by ring
            _ = (M' : ℝ) ^ (18 : ℝ) := by rw [hinv, one_mul]
        have h5r : (((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 18)) * (A'.card : ℝ) ^ (1 + ε) ≤ (M' : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) h4r (by norm_num : (0 : ℝ) ≤ 1 / 18)
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hA'pos.le, ← Real.rpow_mul hM'_pos] at hr
          have e1 : 18 * (1 + ε) * ((1 : ℝ) / 18) = 1 + ε := by ring
          have e2 : (18 : ℝ) * ((1 : ℝ) / 18) = 1 := by norm_num
          rw [e1, e2, Real.rpow_one] at hr
          exact hr
        have hc_le : c ≤ c2 := le_trans (min_le_right _ _) (min_le_left _ _)
        calc c * (A.card : ℝ) ^ (1 + ε)
            ≤ c2 * (A.card : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ = (((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 18)) *
              ((2 : ℝ) ^ (-(1 + ε)) * (A.card : ℝ) ^ (1 + ε)) := by simp only [c2]; ring
          _ ≤ (((2 : ℝ) ^ (-(19 : ℝ)) * CL ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 18)) * (A'.card : ℝ) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_left hhalf_pow (by positivity)
          _ ≤ (M' : ℝ) := h5r
          _ ≤ M_real := hM'_le
      · -- Branch 3: q * |A'|^11 ≤ 2^13 * L^4 * M'^12
        have h1r : (q : ℝ) * (A'.card : ℝ) ^ (11 : ℝ) ≤ (2 : ℝ) ^ (13 : ℝ) * (L : ℝ) ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ) := by
          have hcast : ((q * A'.card ^ 11 : ℕ) : ℝ) ≤ ((2 ^ 13 * L ^ 4 * M' ^ 12 : ℕ) : ℝ) := by exact_mod_cast htri3
          have e1 : (A'.card : ℝ) ^ (11 : ℝ) = ((A'.card ^ 11 : ℕ) : ℝ) := by
            rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e2 : (2 : ℝ) ^ (13 : ℝ) = ((2 ^ 13 : ℕ) : ℝ) := by
            rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e3 : (L : ℝ) ^ (4 : ℝ) = ((L ^ 4 : ℕ) : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          have e4 : (M' : ℝ) ^ (12 : ℝ) = ((M' ^ 12 : ℕ) : ℝ) := by
            rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
          rw [e1, e2, e3, e4]
          simpa only [Nat.cast_mul] using hcast
        have hq_lb : (A.card : ℝ) ^ (1 + δ) ≤ (q : ℝ) := by
          have h1 : (A.card : ℝ) ^ (1 + δ) ≤ ((q : ℝ) ^ (1 - δ)) ^ (1 + δ) :=
            Real.rpow_le_rpow hA_pos.le hhi.le (by linarith)
          rw [← Real.rpow_mul (by positivity)] at h1
          have hexp : (1 - δ) * (1 + δ) ≤ 1 := by nlinarith
          have h2 : (q : ℝ) ^ ((1 - δ) * (1 + δ)) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
          rw [Real.rpow_one] at h2
          exact le_trans h1 h2
        have hA'11 : (2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (11 : ℝ) ≤ (A'.card : ℝ) ^ (11 : ℝ) := by
          have h1 : ((A.card : ℝ) / 2) ^ (11 : ℝ) ≤ (A'.card : ℝ) ^ (11 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hA'_half (by norm_num)
          rw [Real.div_rpow hA_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h1
          exact h1
        have hL4 : (L : ℝ) ^ (4 : ℝ) ≤ CL ^ (4 : ℝ) * (A.card : ℝ) ^ (4 * α) := by
          calc (L : ℝ) ^ (4 : ℝ)
              ≤ (CL * (A'.card : ℝ) ^ α) ^ (4 : ℝ) := Real.rpow_le_rpow (by positivity) hL_bound (by norm_num)
            _ = CL ^ (4 : ℝ) * ((A'.card : ℝ) ^ α) ^ (4 : ℝ) := Real.mul_rpow hCL_pos.le (by positivity)
            _ = CL ^ (4 : ℝ) * (A'.card : ℝ) ^ (4 * α) := by rw [← Real.rpow_mul hA'pos.le, mul_comm α 4]
            _ ≤ CL ^ (4 : ℝ) * (A.card : ℝ) ^ (4 * α) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA'pos.le hA'_leA (by linarith)) (by positivity)
        have hLHS_lb : (2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (12 + δ) ≤ (q : ℝ) * (A'.card : ℝ) ^ (11 : ℝ) := by
          have h1 : (A.card : ℝ) ^ (1 + δ) * ((2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (11 : ℝ)) ≤
              (q : ℝ) * (A'.card : ℝ) ^ (11 : ℝ) :=
            mul_le_mul hq_lb hA'11 (by positivity) (by positivity)
          have h2 : (A.card : ℝ) ^ (1 + δ) * ((2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (11 : ℝ)) =
              (2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (12 + δ) := by
            rw [mul_left_comm, ← Real.rpow_add hA_pos]
            congr 2; ring
          linarith
        have h2r : (A.card : ℝ) ^ (12 + δ - 4 * α) ≤ (2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ) := by
          have h24 : (2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (13 : ℝ) = (2 : ℝ) ^ (24 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
          have h11cancel : (2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (-(11 : ℝ)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
          have hmul : (A.card : ℝ) ^ (12 + δ - 4 * α) * (A.card : ℝ) ^ (4 * α) ≤
              ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ)) * (A.card : ℝ) ^ (4 * α) := by
            rw [← Real.rpow_add hA_pos, sub_add_cancel]
            calc (A.card : ℝ) ^ (12 + δ)
                = (2 : ℝ) ^ (11 : ℝ) * ((2 : ℝ) ^ (-(11 : ℝ)) * (A.card : ℝ) ^ (12 + δ)) := by
                  rw [← mul_assoc, h11cancel, one_mul]
              _ ≤ (2 : ℝ) ^ (11 : ℝ) * ((q : ℝ) * (A'.card : ℝ) ^ (11 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hLHS_lb (by positivity)
              _ ≤ (2 : ℝ) ^ (11 : ℝ) * ((2 : ℝ) ^ (13 : ℝ) * (L : ℝ) ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1r (by positivity)
              _ ≤ (2 : ℝ) ^ (11 : ℝ) * ((2 : ℝ) ^ (13 : ℝ) * (CL ^ (4 : ℝ) * (A.card : ℝ) ^ (4 * α)) * (M' : ℝ) ^ (12 : ℝ)) := by
                  gcongr
              _ = (((2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (13 : ℝ)) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ)) * (A.card : ℝ) ^ (4 * α) := by ring
              _ = ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ)) * (A.card : ℝ) ^ (4 * α) := by rw [h24]
          exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hA_pos _)
        have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
        have hexp : 12 * (1 + ε) ≤ 12 + δ - 4 * α := by linarith
        have h3r : (A.card : ℝ) ^ (12 * (1 + ε)) ≤ (2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le hA_ge1 hexp) h2r
        have h4r : ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * (A.card : ℝ) ^ (12 * (1 + ε)) ≤ (M' : ℝ) ^ (12 : ℝ) := by
          have hinv : ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ)) = 1 := by
            rw [show ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ)) =
              ((2 : ℝ) ^ (-(24 : ℝ)) * (2 : ℝ) ^ (24 : ℝ)) * (CL ^ (-(4 : ℝ)) * CL ^ (4 : ℝ)) by ring,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add hCL_pos]
            simp
          calc ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * (A.card : ℝ) ^ (12 * (1 + ε))
              ≤ ((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ) * (M' : ℝ) ^ (12 : ℝ)) :=
                mul_le_mul_of_nonneg_left h3r (by positivity)
            _ = (((2 : ℝ) ^ (-(24 : ℝ)) * CL ^ (-(4 : ℝ))) * ((2 : ℝ) ^ (24 : ℝ) * CL ^ (4 : ℝ))) * (M' : ℝ) ^ (12 : ℝ) := by ring
            _ = (M' : ℝ) ^ (12 : ℝ) := by rw [hinv, one_mul]
        have h5r : c3 * (A.card : ℝ) ^ (1 + ε) ≤ (M' : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) h4r (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hM'_pos] at hr
          have e1 : 12 * (1 + ε) * ((1 : ℝ) / 12) = 1 + ε := by ring
          have e2 : (12 : ℝ) * ((1 : ℝ) / 12) = 1 := by norm_num
          rw [e1, e2, Real.rpow_one] at hr
          exact hr
        have hc_le : c ≤ c3 := le_trans (min_le_right _ _) (min_le_right _ _)
        calc c * (A.card : ℝ) ^ (1 + ε)
            ≤ c3 * (A.card : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ ≤ (M' : ℝ) := h5r
          _ ≤ M_real := hM'_le

end Sub.S6285
