import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10975

open Audit.A4247 Finset
open scoped Pointwise

theorem ktOverlap {ι α : Type} [DecidableEq α] (S : Finset ι) (U : Finset α)
    (D : ι → Finset α) (sub : ∀ a ∈ S, D a ⊆ U) :
    (∑ a ∈ S, ((D a).card : ℝ))^2 ≤
      U.card * ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
  let f (a : ι) (x : α) : ℝ := if x ∈ D a then 1 else 0
  let g (x : α) : ℝ := ∑ a ∈ S, f a x
  have mass : ∑ x ∈ U, g x = ∑ a ∈ S, ((D a).card : ℝ) := by
    unfold g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a ha
    unfold f
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub a ha)]
  have energy : ∑ x ∈ U, g x ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ((D a ∩ D b).card : ℝ) := by
    unfold g
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro b _
    have prod (x : α) : f a x * f b x = if x ∈ D a ∩ D b then 1 else 0 := by
      unfold f
      by_cases h : x ∈ D a <;> simp [h]
    simp_rw [prod]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (sub a ha))]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mass, energy] at cs
  exact cs

theorem ktAnchor {F : Type} [Field F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (hn : 2 ≤ A.card) (hk : 1 ≤ K) (hp : ((A*A).card : ℝ) ≤ K*A.card) :
    ∃ a ∈ A, a ≠ 0 ∧ ∃ B ⊆ A, (A.card : ℝ) ≤ 8*K*B.card ∧
      ∀ b ∈ B, b ≠ 0 ∧ (A.card:ℝ) ≤ 8*K*((auditDilate A a ∩ auditDilate A b).card:ℝ) := by
  let S := A.erase 0
  have hs : A.card ≤ 2 * S.card := by
    unfold S
    by_cases h : 0 ∈ A
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  have hs₀ : 0 < S.card := by omega
  have ps : (0:ℝ) < S.card := by exact_mod_cast hs₀
  have pn : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have pk : 0 < K := by linarith
  have sub (a) (ha : a ∈ S) : auditDilate A a ⊆ A*A := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mul_mem_mul (Finset.mem_erase.mp ha).2 hb
  have card (a) (ha : a ∈ S) : (auditDilate A a).card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (Finset.mem_erase.mp ha).1 h)
  let d (a b : F) : ℝ := (auditDilate A a ∩ auditDilate A b).card
  let row (a : F) : ℝ := ∑ b ∈ S, d a b
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S row (Finset.card_pos.mp hs₀)
  have row₀ (b : F) : 0 ≤ row b := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have total : (S.card : ℝ) * A.card ≤ K * row a := by
    have mass : (∑ b ∈ S, ((auditDilate A b).card : ℝ)) = (S.card:ℝ)*A.card := by
      rw [Finset.sum_congr rfl (fun b hb => congrArg Nat.cast (card b hb)),
        Finset.sum_const, nsmul_eq_mul]
    have cs := ktOverlap S (A*A) (auditDilate A) sub
    rw [mass] at cs
    have mx : (∑ b ∈ S, row b) ≤ S.card * row a := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmax
    apply le_of_mul_le_mul_left _ (mul_pos ps pn)
    calc
      _ = ((S.card:ℝ)*A.card)^2 := by ring
      _ ≤ ((A*A).card : ℝ) * ∑ b ∈ S, row b := cs
      _ ≤ (K*A.card)*(S.card * row a) :=
        mul_le_mul hp mx (Finset.sum_nonneg fun b _ => row₀ b) (by positivity)
      _ = _ := by ring
  let B := S.filter (fun b => (A.card:ℝ) ≤ 8*K*d a b)
  refine ⟨a, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1, B,
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
  · have point (b) (_ : b ∈ S) : 8*K*d a b ≤ (A.card:ℝ) +
        (if (A.card:ℝ) ≤ 8*K*d a b then 8*K*A.card else 0) := by
      split
      · have hb : d a b ≤ (A.card : ℝ) := by
          unfold d
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq (card a ha)
        exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*K)).trans
          (le_add_of_nonneg_left pn.le)
      · linarith
    have cut : 8*K*row a ≤ (S.card:ℝ)*A.card + B.card*(8*K*A.card) := by
      unfold row
      rw [Finset.mul_sum]
      have bound := Finset.sum_le_sum point
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at bound
      exact bound
    have hs' : (A.card:ℝ) ≤ 2 * S.card := by exact_mod_cast hs
    apply le_of_mul_le_mul_right _ pn
    linarith only [mul_le_mul_of_nonneg_right hs' pn.le, total, cut, mul_pos ps pn]
  · intro b hb
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1,
      (Finset.mem_filter.mp hb).2⟩

theorem ktBest {F : Type} [Field F] [DecidableEq F] (S T : Finset F) (L : ℝ) (hl : 0 ≤ L) :
    ∃ X : Finset F, (X.card : ℝ) * T.card ≤ L * S.card ∧
      ∀ d : F, L * (((S \ (X + (T-T))).filter (fun u => u-d ∈ T)).card : ℝ) ≤ T.card := by
  let R (Y : Finset F) := S \ (Y + (T-T))
  let cost (Y : Finset F) := (Y.card : ℝ) * T.card + L * (R Y).card
  obtain ⟨X, hx, hmin⟩ := Finset.exists_min_image S.powerset cost (Finset.powerset_nonempty S)
  refine ⟨X, ?_, ?_⟩
  · have hemp := hmin ∅ (Finset.mem_powerset.mpr (Finset.empty_subset S))
    have hle : ((R ∅).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card (show R ∅ ⊆ S from Finset.sdiff_subset)
    unfold cost at hemp
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at hemp
    exact (le_add_of_nonneg_right (by positivity)).trans
      (hemp.trans (mul_le_mul_of_nonneg_left hle hl))
  intro d
  let B := (R X).filter (fun u => u-d ∈ T)
  change L * (B.card : ℝ) ≤ T.card
  by_cases he : B = ∅
  · rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨x, hxb⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hxr := Finset.mem_filter.mp hxb
  have hxs : x ∈ S := (Finset.mem_sdiff.mp hxr.1).1
  have hmin' := hmin (insert x X) (Finset.mem_powerset.mpr
    (Finset.insert_subset hxs (Finset.mem_powerset.mp hx)))
  have hr : R (insert x X) ⊆ R X \ B := by
    intro u hu
    obtain ⟨hus, hnot⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hus, ?_⟩, ?_⟩
    · exact fun h => hnot (Finset.add_subset_add (Finset.subset_insert x X)
        (Finset.Subset.refl (T-T)) h)
    intro hub
    exact hnot (Finset.mem_add.mpr ⟨x, Finset.mem_insert_self x X, (u-d)-(x-d),
      Finset.mem_sub.mpr ⟨u-d, (Finset.mem_filter.mp hub).2, x-d, hxr.2, rfl⟩, by ring⟩)
  have hcard : ((R (insert x X)).card : ℝ) + B.card ≤ (R X).card := by
    have hm : B ⊆ R X := Finset.filter_subset _ _
    exact_mod_cast (Nat.add_le_add_right (Finset.card_le_card hr) B.card).trans_eq
      (Finset.card_sdiff_add_card_eq_card hm)
  have hi : ((insert x X).card : ℝ) ≤ X.card + (1 : ℝ) := by
    exact_mod_cast Finset.card_insert_le x X
  unfold cost at hmin'
  linarith only [hmin', mul_le_mul_of_nonneg_left hcard hl,
    mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) T.card)]

theorem ktPairs {F : Type} [Field F] [DecidableEq F] (U R W T : Finset F)
    (hR : U ⊆ R) (hW : U ⊆ W) (ht : T.Nonempty) (L : ℝ) (hl : 0 ≤ L)
    (hsmall : ∀ d : F, L * ((R.filter (fun u => u-d ∈ T)).card : ℝ) ≤ T.card) :
    L * (U.card : ℝ) ≤ (W-T).card := by
  let B (d : F) := R.filter (fun u => u-d ∈ T)
  let P (d : F) := (B d).image (fun u => (u, u-d))
  have hs : U ×ˢ T ⊆ (W-T).biUnion P := by
    rintro ⟨u, t⟩ h
    obtain ⟨hu, ht'⟩ := Finset.mem_product.mp h
    change u ∈ U at hu
    change t ∈ T at ht'
    refine Finset.mem_biUnion.mpr ⟨u-t, Finset.mem_sub.mpr ⟨u, hW hu, t, ht', rfl⟩, ?_⟩
    have he : u - (u-t) = t := by ring
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hR hu, he.symm ▸ ht'⟩,
      Prod.ext rfl he⟩
  have hc : U.card * T.card ≤ ∑ d ∈ W-T, (B d).card := by
    rw [← Finset.card_product]
    exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun d _ => Finset.card_image_le))
  have hc' : (U.card : ℝ) * T.card ≤ ∑ d ∈ W-T, ((B d).card : ℝ) := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (show 0 < (T.card : ℝ) by exact_mod_cast Finset.card_pos.mpr ht)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hc' hl).trans
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun d _ => hsmall d

theorem ktDense {F : Type} [Field F] [DecidableEq F] (S T : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K) (hs : (S.card:ℝ) ≤ K*T.card) :
    ∃ X : Finset F, (X.card:ℝ) ≤ 1024*K^6 ∧
      ∀ W ⊆ S, ((W-T).card:ℝ) ≤ 8*K^3*T.card →
        128*K^2*((W \ (X+(T-T))).card:ℝ) ≤ T.card := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hL : 0 ≤ 1024*K^5 := by positivity
  obtain ⟨X, hx, hsmall⟩ := ktBest S T (1024*K^5) hL
  refine ⟨X, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (T.card : ℝ) by exact_mod_cast Finset.card_pos.mpr ht)
    apply (hx.trans (mul_le_mul_of_nonneg_left hs hL)).trans_eq
    ring
  intro W hw hd
  have hr : W \ (X+(T-T)) ⊆ S \ (X+(T-T)) := by
    intro u hu
    obtain ⟨hu', hno⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨hw hu', hno⟩
  have hu := ktPairs _ _ W T hr Finset.sdiff_subset ht (1024*K^5) hL hsmall
  apply le_of_mul_le_mul_left _ (show 0 < 8*K^3 by positivity)
  apply le_trans _ (hu.trans hd)
  exact le_of_eq (by ring)

theorem ktPop {F : Type} [Field F] [DecidableEq F] (A B : Finset F) (K : ℝ)
    (hn : 2 ≤ A.card) (hk : 1 ≤ K) (ha : ((A+A).card : ℝ) ≤ K*A.card)
    (hB : B ⊆ A) (hb : (A.card:ℝ) ≤ 8*K*B.card) :
    ∃ C ⊆ B, (A.card:ℝ) ≤ 16*K*C.card ∧ ∀ U ⊆ A,
      128*K^2*((A \ U).card:ℝ) ≤ A.card → C ⊆ U+U-U := by
  classical
  have hK : 0 < K := by linarith
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  let R (s : F) := A.filter (fun b => s-b ∈ A)
  let D := (A+A).filter (fun s => 32*K^2*((R s).card:ℝ) < A.card)
  let bad (b : F) := A.filter (fun a => b+a ∈ D)
  let C := B.filter (fun b => 2*(bad b).card < A.card)
  let P := (A ×ˢ A).filter (fun p => p.1+p.2 ∈ D)
  have hC : C ⊆ B := Finset.filter_subset _ _
  have hP : P.card ≤ ∑ s ∈ D, (R s).card := by
    unfold P
    rw [← Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) D
      (fun p : F × F => p.1 + p.2)]
    apply Finset.sum_le_sum
    intro s _
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpA, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpA
      exact Finset.mem_filter.mpr ⟨hp1, by rw [← he, add_sub_cancel_left]; exact hp2⟩
    · intro p hp q hq eq
      apply Prod.ext eq
      have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      rw [eq] at h
      exact add_left_cancel h
  have hup : 32*K^2*(P.card:ℝ) ≤ K * A.card * A.card := by
    calc
      _ ≤ 32*K^2*∑ s ∈ D, ((R s).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (by positivity)
      _ = ∑ s ∈ D, 32*K^2*((R s).card : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ _s ∈ D, (A.card : ℝ) :=
        Finset.sum_le_sum (fun _ hs => (Finset.mem_filter.mp hs).2.le)
      _ = (D.card : ℝ)*A.card := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * A.card * A.card := by
        apply mul_le_mul_of_nonneg_right _ hA.le
        exact le_trans (by exact_mod_cast (Finset.card_le_card
          (show D ⊆ A+A from Finset.filter_subset _ _))) ha
  have hlow : (B \ C).card * A.card ≤ 2 * P.card := by
    have hrow (b : F) (hb' : b ∈ B \ C) : A.card ≤ 2*(bad b).card := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hb'
      exact le_of_not_gt (fun h => h2 (Finset.mem_filter.mpr ⟨h1,h⟩))
    have hsum : (∑ b ∈ A, (bad b).card) = P.card := by
      unfold P bad
      simp_rw [Finset.card_filter]
      rw [Finset.sum_product]
    calc
      _ = ∑ _b ∈ B \ C, A.card := by simp
      _ ≤ ∑ b ∈ B \ C, 2*(bad b).card := Finset.sum_le_sum hrow
      _ ≤ ∑ b ∈ A, 2*(bad b).card :=
        Finset.sum_le_sum_of_subset (Finset.sdiff_subset.trans hB)
      _ = _ := by rw [← Finset.mul_sum, hsum]
  have hbad : 16*K*((B \ C).card:ℝ) ≤ A.card := by
    have H : ((B \ C).card:ℝ) * A.card ≤ 2*(P.card:ℝ) := by exact_mod_cast hlow
    apply le_of_mul_le_mul_right _ (mul_pos hK hA)
    linarith only [hup, mul_le_mul_of_nonneg_left H (sq_nonneg K)]
  refine ⟨C, hC, ?_, ?_⟩
  · have hcard : ((B \ C).card:ℝ) + C.card = B.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hC
    rw [← hcard] at hb
    linarith
  · intro U hu hsmall b hbC
    obtain ⟨hbB, hfew⟩ := Finset.mem_filter.mp hbC
    by_contra hnot
    have hmany : U ⊆ bad b := by
      intro a haU
      refine Finset.mem_filter.mpr ⟨hu haU, Finset.mem_filter.mpr
        ⟨Finset.add_mem_add (hB hbB) (hu haU), ?_⟩⟩
      have hsub : R (b+a) ⊆ (A \ U) ∪ ((A \ U).image (fun t => b+a-t)) := by
        intro t ht
        obtain ⟨htA, hsA⟩ := Finset.mem_filter.mp ht
        by_cases htU : t ∈ U
        · have hsU : b+a-t ∉ U := by
            intro hs
            apply hnot
            exact Finset.mem_sub.mpr ⟨t+(b+a-t), Finset.add_mem_add htU hs, a, haU, by ring⟩
          exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
            ⟨b+a-t, Finset.mem_sdiff.mpr ⟨hsA, hsU⟩, by ring⟩))
        · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨htA, htU⟩))
      have hc : (R (b+a)).card ≤ (A \ U).card + (A \ U).card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_image_le _))
      have hc' : ((R (b+a)).card:ℝ) ≤ ((A \ U).card:ℝ) + (A \ U).card := by exact_mod_cast hc
      linarith only [hsmall, hA, mul_le_mul_of_nonneg_left hc' (sq_nonneg K)]
    have hhalf : 2*((A \ U).card:ℝ) ≤ A.card := by
      have hh : 2 ≤ 128 * K^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hsmall
    have hhalf' : 2*(A \ U).card ≤ A.card := by exact_mod_cast hhalf
    have htotal := Finset.card_sdiff_add_card_eq_card hu
    have hc := Finset.card_le_card hmany
    omega

theorem ktPack {F : Type} [Field F] [DecidableEq F] (X T : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K) (hd : ((T+T).card:ℝ) ≤ K*T.card)
    (hx : (X.card:ℝ) ≤ 1024*K^6) :
    let L := X+(T-T)
    (((L+L-L)-(L+L-L)).card:ℝ) ≤ (2:ℝ)^60 * K^48 * T.card := by
  intro L
  have three (U : Finset F) : (3:ℕ) • U = U+U+U := by
    rw [show (3:ℕ) = 2+1 by rfl,succ_nsmul,two_nsmul]
  have he : (L+L-L)-(L+L-L) =
      ((3:ℕ) • X - (3:ℕ) • X) + ((6:ℕ) • T - (6:ℕ) • T) := by
    rw [show (6:ℕ) = 3+3 by rfl,add_nsmul]
    simp only [three,L,sub_eq_add_neg,neg_add,neg_neg]
    ac_rfl
  have hX : ((((3:ℕ) • X) - (3:ℕ) • X).card:ℝ) ≤ (X.card:ℝ)^3 * X.card^3 := by
    exact_mod_cast Finset.card_sub_le.trans
      (Nat.mul_le_mul (Finset.card_nsmul_le (n := 3) (s := X))
        (Finset.card_nsmul_le (n := 3) (s := X)))
  have hT := NNRat.cast_mono (K := ℝ)
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ht T 6 6)
  simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow,
    show (6:ℕ)+6=12 from rfl] at hT
  have hpos : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hratio := (div_le_iff₀ hpos).mpr hd
  have hK : 0 < K := by linarith
  rw [he]
  refine (show ((((3:ℕ) • X - (3:ℕ) • X) + ((6:ℕ) • T - (6:ℕ) • T)).card:ℝ) ≤
      (((3:ℕ) • X - (3:ℕ) • X).card:ℝ) * (((6:ℕ) • T - (6:ℕ) • T).card:ℝ) by
      exact_mod_cast Finset.card_add_le).trans ?_
  calc
    _ ≤ ((X.card:ℝ)^3 * X.card^3) * ((((T+T).card:ℝ) / T.card)^12 * T.card) :=
      mul_le_mul hX hT (by positivity) (by positivity)
    _ ≤ ((1024*K^6)^3 * (1024*K^6)^3) * (K^12 * T.card) := by gcongr
    _ = _ := by ring

theorem ktScale {F : Type} [Field F] [DecidableEq F] (A : Finset F) (x : F)
    (hx : x ≠ 0) (K : ℝ) (ha : ((A+A).card:ℝ) ≤ K*A.card) :
    (auditDilate A x).card = A.card ∧
      ((auditDilate A x + auditDilate A x).card:ℝ) ≤ K*A.card := by
  have hs : auditDilate A x + auditDilate A x ⊆ auditDilate (A+A) x := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨p+q,Finset.mem_add.mpr ⟨p,hp,q,hq,rfl⟩,mul_add x p q⟩
  exact ⟨Finset.card_image_of_injective A (mul_right_injective₀ hx),
    (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)).trans ha⟩

theorem ktCompare {F : Type} [Field F] [DecidableEq F] (T W : Finset F) (K : ℝ)
    (ht : T.Nonempty) (hk : 1 ≤ K)
    (hd : ((T+T).card:ℝ) ≤ K*T.card) (hw : ((W+W).card:ℝ) ≤ K*T.card)
    (hi : (T.card:ℝ) ≤ 8*K*((T ∩ W).card:ℝ)) :
    ((W-T).card:ℝ) ≤ 8*K^3*T.card := by
  have hK : 0 < K := by linarith
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have htri := Finset.ruzsa_triangle_inequality_sub_add_add W (T ∩ W) T
  have h1 := htri.trans (Nat.mul_le_mul
    (Finset.card_le_card (Finset.add_subset_add_left (Finset.inter_subset_right : T ∩ W ⊆ W)))
    (Finset.card_le_card (Finset.add_subset_add_left (Finset.inter_subset_left : T ∩ W ⊆ T))))
  have h2 : ((W-T).card:ℝ)*(T ∩ W).card ≤ ((W+W).card:ℝ)*(T+T).card := by exact_mod_cast h1
  apply le_of_mul_le_mul_right _ ht'
  calc
    _ ≤ ((W-T).card:ℝ)*(8*K*(T ∩ W).card) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 8*K*(((W-T).card:ℝ)*(T ∩ W).card) := by ring
    _ ≤ 8*K*((K*T.card)*(K*T.card)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul hw hd (by positivity) (by positivity))) (by positivity)
    _ = _ := by ring

theorem ktGrowing {F : Type} [Field F] [DecidableEq F] (A : Finset F) (K : ℝ)
    (hn : 2 ≤ A.card) (hk : 1 ≤ K) (ha : ((A+A).card:ℝ) ≤ K*A.card)
    (hm : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ C ⊆ A, (A.card:ℝ) ≤ 16*K*C.card ∧
      (((C*C)-(C*C)).card:ℝ) ≤ (2:ℝ)^60*K^48*A.card := by
  obtain ⟨a,_,ha0,B,hBA,hB,hinter⟩ := ktAnchor A K hn hk hm
  obtain ⟨C,hCB,hC,hclose⟩ := ktPop A B K hn hk ha hBA hB
  let T := auditDilate A a
  obtain ⟨teq,td⟩ := ktScale A a ha0 K ha
  have tn : T.Nonempty := Finset.card_pos.mp (by rw [show T.card = A.card from teq];omega)
  have td' : ((T+T).card:ℝ) ≤ K*T.card := by rw [show T.card = A.card from teq];exact td
  have hK : 0 < K := by linarith
  obtain ⟨X,hx,hcover⟩ := ktDense (A*A) T K tn hk
    (by rw [show T.card = A.card from teq]; exact hm)
  let L := X+(T-T)
  have hsub : C*C ⊆ L+L-L := by
    intro z hz
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨hb0,hbi⟩ := hinter b (hCB hb)
    let W := auditDilate A b
    have hW : W ⊆ A*A := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_mul.mpr ⟨b,hBA (hCB hb),u,hu,rfl⟩
    have hdel := hcover W hW (ktCompare T W K tn hk td'
      (by rw [show T.card = A.card from teq];exact (ktScale A b hb0 K ha).2)
      (by rw [show T.card = A.card from teq];exact hbi))
    let U := A.filter (fun t => b*t ∈ L)
    have hcard : (A \ U).card ≤ (W \ L).card := by
      apply Finset.card_le_card_of_injOn (fun t => b*t)
      · intro t ht
        obtain ⟨ht1,ht2⟩ := Finset.mem_sdiff.mp ht
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ht1,
          fun he => ht2 (Finset.mem_filter.mpr ⟨ht1,he⟩)⟩
      · exact (mul_right_injective₀ hb0).injOn
    have hU : 128*K^2*((A \ U).card:ℝ) ≤ A.card := by
      rw [← teq]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans hdel
    obtain ⟨x,hx',y,hy,rfl⟩ := Finset.mem_sub.mp
      (hclose U (Finset.filter_subset _ _) hU hc)
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hx'
    refine Finset.mem_sub.mpr ⟨b*u+b*v, Finset.mem_add.mpr
      ⟨_,(Finset.mem_filter.mp hu).2,_,(Finset.mem_filter.mp hv).2,rfl⟩,b*y,
      (Finset.mem_filter.mp hy).2,?_⟩
    ring
  refine ⟨C,hCB.trans hBA,hC,?_⟩
  rw [← teq]
  exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub hsub hsub))).trans
    (ktPack X T K tn hk td' hx)

-- [REPAIR] L264-L269: give a direct dense-cover proof independent of the preceding six-term representation statement. We allow zero in A throughout and handle singleton sets separately.
theorem prove_claim_7 : claim_7 := by
  obtain ⟨D,hD64,hd⟩ : ∃ D : ℝ, D = 2^64 ∧ 49 ≤ D := ⟨2^64,rfl,by norm_num⟩
  refine ⟨1/16,D,by norm_num,by linarith only [hd],?_⟩
  intro q hq A K hn ha hm
  change ((A+A).card:ℝ) ≤ K*A.card at ha
  change ((A*A).card:ℝ) ≤ K*A.card at hm
  have hn' : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hk : 1 ≤ K := by
    apply le_of_mul_le_mul_right _ hn'
    rw [one_mul]
    exact (Nat.cast_le.mpr (Finset.card_le_card_add_right hn)).trans ha
  have hK : 0 < K := by linarith
  have hl : K ≤ K^D := by
    conv => lhs;rw [← Real.rpow_one K]
    exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have hkD : 0 < K^D := by positivity
  have head (C : Finset (ZMod q)) (hc : (A.card:ℝ) ≤ 16*K*C.card) :
      1/16*K^(-D)*(A.card:ℝ) ≤ C.card := by
    rw [Real.rpow_neg hK.le]
    have haux : (A.card:ℝ) ≤ 16*K^D*C.card := hc.trans (by gcongr)
    rw [show 1/16*(K^D)⁻¹*(A.card:ℝ) = (A.card:ℝ)/(16*K^D) by field_simp]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  by_cases h2 : 2 ≤ A.card
  · obtain ⟨C,hc,hcard,hprod⟩ := ktGrowing A K h2 hk ha hm
    refine ⟨C,hc,head C hcard,?_⟩
    refine hprod.trans ?_
    calc
      _ ≤ (2:ℝ)^60 * K^48 * (16*K*C.card) := by gcongr
      _ = D*K^(49:ℕ)*C.card := by rw [hD64];ring
      _ ≤ _ := by
        have h49 : K^(49:ℕ) ≤ K^D := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num <;> exact hd)
        have hD : 0 ≤ D := by linarith
        gcongr
  · have he : A.card = 1 := by have := Finset.card_pos.mpr hn;omega
    refine ⟨A,Finset.Subset.refl _,head A (by rw [he];norm_num;linarith),?_⟩
    have h1 : (A*A).card ≤ 1 := Finset.card_mul_le.trans (by simp [he])
    have h2 : (A*A-(A*A)).card ≤ 1 := Finset.card_sub_le.trans
      ((Nat.mul_le_mul h1 h1).trans (by decide))
    refine (show (((A*A)-(A*A)).card:ℝ) ≤ 1 by exact_mod_cast h2).trans ?_
    rw [he,Nat.cast_one,mul_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (hk.trans hl)

end Sub.S10975
