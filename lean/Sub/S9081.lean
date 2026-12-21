import Mathlib
import Audit.A6945

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9081

open scoped BigOperators

private lemma bsg_popular_sums (A : Finset ℤ) (c : ℝ) (hc : 0 < c) (hAne : A.Nonempty)
    (hE : c * (A.card : ℝ) ^ 3 ≤ (Audit.A6945.energyCount A : ℝ)) :
    let N : ℝ := (A.card : ℝ)
    let α : ℝ := c / 2
    let rep : ℤ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
    let sumset : Finset ℤ := (A ×ˢ A).image (fun p => p.1 + p.2)
    let S : Finset ℤ := sumset.filter (fun s => α * N ≤ (rep s : ℝ))
    α * N ^ 2 ≤ ∑ s ∈ S, (rep s : ℝ) ∧ (S.card : ℝ) ≤ (2 / c) * N := by
  classical
  dsimp only
  set N : ℝ := (A.card : ℝ) with hN_def
  set α : ℝ := c / 2 with hα_def
  set rep : ℤ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card with hrep_def
  set sumset : Finset ℤ := (A ×ˢ A).image (fun p => p.1 + p.2) with hsumset_def
  set S : Finset ℤ := sumset.filter (fun s => α * N ≤ (rep s : ℝ)) with hS_def
  have hN_pos : 0 < N := by rw [hN_def]; exact Nat.cast_pos.mpr hAne.card_pos
  have hα_pos : 0 < α := by linarith
  have hrep_sum : ∑ s ∈ sumset, rep s = A.card ^ 2 := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) sumset (fun p : ℤ × ℤ => p.1 + p.2)
    have h2 : (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 ∈ sumset) = A ×ˢ A := by
      rw [Finset.filter_eq_self]
      intro p hp
      exact Finset.mem_image_of_mem _ hp
    rw [h2, Finset.card_product, ← sq] at h1
    exact h1
  have hrep_sq_sum : ∑ s ∈ sumset, (rep s) ^ 2 = Audit.A6945.energyCount A := by
    unfold Audit.A6945.energyCount
    have h1 : ∀ s ∈ sumset,
        (rep s) ^ 2 =
          (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s))).card := by
      intro s _
      rw [Finset.card_product, sq]
    rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, hsumset_def,
        Finset.mem_image]
      constructor
      · rintro ⟨s, _, ⟨hz1, h1s⟩, ⟨hz2, h2s⟩⟩
        exact ⟨⟨hz1, hz2⟩, by omega⟩
      · rintro ⟨⟨hz1, hz2⟩, heq⟩
        exact ⟨z.1.1 + z.1.2, ⟨z.1, hz1, rfl⟩, ⟨hz1, rfl⟩, ⟨hz2, heq.symm⟩⟩
    · intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_product, Finset.mem_filter] at hz1 hz2
      exact hne (hz1.1.2.symm.trans hz2.1.2)
  have hrep_le : ∀ s : ℤ, rep s ≤ A.card := by
    intro s
    have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1)
        ↑((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h1 := hp₁.2
      have h2 := hp₂.2
      dsimp only at hfst
      exact Prod.ext hfst (by omega)
    have hsub : ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image (fun p => p.1) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    calc rep s
        = (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image (fun p => p.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hS_sub : S ⊆ sumset := Finset.filter_subset _ _
  have hS_sum_sq : α * N ^ 3 ≤ ∑ s ∈ S, (rep s : ℝ) ^ 2 := by
    have hsplit : (∑ s ∈ S, (rep s : ℝ) ^ 2) + (∑ s ∈ sumset \ S, (rep s : ℝ) ^ 2) =
        ∑ s ∈ sumset, (rep s : ℝ) ^ 2 := by
      rw [add_comm]
      exact Finset.sum_sdiff hS_sub
    have htot : ∑ s ∈ sumset, (rep s : ℝ) ^ 2 = (Audit.A6945.energyCount A : ℝ) := by
      rw [← hrep_sq_sum]
      push_cast
      rfl
    have hrest : ∑ s ∈ sumset \ S, (rep s : ℝ) ^ 2 ≤ α * N ^ 3 := by
      have h1 : ∑ s ∈ sumset \ S, (rep s : ℝ) ^ 2 ≤
          ∑ s ∈ sumset \ S, (α * N) * (rep s : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hns : ¬ (α * N ≤ (rep s : ℝ)) := by
          intro hle
          exact (Finset.mem_sdiff.mp hs).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, hle⟩)
        have hlt : (rep s : ℝ) < α * N := lt_of_not_ge hns
        have hnn : (0 : ℝ) ≤ (rep s : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : ∑ s ∈ sumset \ S, (rep s : ℝ) ≤ N ^ 2 := by
        calc ∑ s ∈ sumset \ S, (rep s : ℝ)
            ≤ ∑ s ∈ sumset, (rep s : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                (fun _ _ _ => Nat.cast_nonneg _)
          _ = N ^ 2 := by rw [hN_def]; exact_mod_cast hrep_sum
      calc ∑ s ∈ sumset \ S, (rep s : ℝ) ^ 2
          ≤ ∑ s ∈ sumset \ S, (α * N) * (rep s : ℝ) := h1
        _ = (α * N) * ∑ s ∈ sumset \ S, (rep s : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (α * N) * N ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = α * N ^ 3 := by ring
    have hαN3 : c * N ^ 3 = 2 * (α * N ^ 3) := by rw [hα_def]; ring
    linarith [hE]
  have hS_sum : α * N ^ 2 ≤ ∑ s ∈ S, (rep s : ℝ) := by
    have h1 : ∑ s ∈ S, (rep s : ℝ) ^ 2 ≤ N * ∑ s ∈ S, (rep s : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      have hle : (rep s : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast hrep_le s
      have hnn : (0 : ℝ) ≤ (rep s : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  have hS_card : (S.card : ℝ) ≤ (2 / c) * N := by
    have h1 : α * N * (S.card : ℝ) ≤ ∑ s ∈ S, (rep s : ℝ) := by
      calc α * N * (S.card : ℝ)
          = ∑ _s ∈ S, (α * N) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ S, (rep s : ℝ) := by
            apply Finset.sum_le_sum
            intro s hs
            exact (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ S, (rep s : ℝ) ≤ N ^ 2 := by
      calc ∑ s ∈ S, (rep s : ℝ)
          ≤ ∑ s ∈ sumset, (rep s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.cast_nonneg _)
        _ = N ^ 2 := by rw [hN_def]; exact_mod_cast hrep_sum
    have h3 : α * N * (S.card : ℝ) ≤ N ^ 2 := le_trans h1 h2
    rw [hα_def] at h3
    have h4 : (c / 2) * (S.card : ℝ) ≤ N := by nlinarith [h3, hN_pos]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  exact ⟨hS_sum, hS_card⟩

private lemma bsg_good_subset (A S : Finset ℤ) (α : ℝ) (hα_pos : 0 < α) (hAne : A.Nonempty)
    (hG : α * (A.card : ℝ) ^ 2 ≤ ∑ s ∈ S, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card : ℝ)) :
    let N : ℝ := (A.card : ℝ)
    let ε : ℝ := α ^ 2 / 64
    let Nb : ℤ → Finset ℤ := fun a => A.filter (fun v => a + v ∈ S)
    ∃ U0 B : Finset ℤ,
      B ⊆ U0 ∧ U0 ⊆ A ∧
      (α / 2) * N ≤ (U0.card : ℝ) ∧
      (3 * α / 8) * N ≤ (B.card : ℝ) ∧
      ∀ a ∈ B, ((U0.filter (fun x => ((Nb a ∩ Nb x).card : ℝ) < ε * N)).card : ℝ) ≤
        (U0.card : ℝ) / 4 := by
  classical
  dsimp only
  set N : ℝ := (A.card : ℝ) with hN_def
  set ε : ℝ := α ^ 2 / 64 with hε_def
  set U : ℤ → Finset ℤ := fun v => A.filter (fun a => a + v ∈ S) with hU_def
  set Nb : ℤ → Finset ℤ := fun a => A.filter (fun v => a + v ∈ S) with hNb_def
  have hN_pos : 0 < N := by rw [hN_def]; exact Nat.cast_pos.mpr hAne.card_pos
  have hε_pos : 0 < ε := by positivity
  have hU_sum_nat : ∑ v ∈ A, (U v).card =
      ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
    have hL : ∑ v ∈ A, (U v).card = ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)) A (fun p : ℤ × ℤ => p.2)
      have hself : ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).filter (fun p => p.2 ∈ A) =
          (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S) := by
        rw [Finset.filter_eq_self]
        intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      rw [hself] at hfib
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro v hv
      have hinj : Set.InjOn (fun a : ℤ => (a, v)) ↑(U v) := by
        intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, hU_def]
      constructor
      · rintro ⟨a, ⟨ha, hav⟩, rfl⟩
        exact ⟨⟨⟨ha, hv⟩, hav⟩, rfl⟩
      · rintro ⟨⟨⟨hp1, _⟩, hps⟩, rfl⟩
        exact ⟨p.1, ⟨hp1, hps⟩, rfl⟩
    have hR : ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card =
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).card :=
      Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) S (fun p : ℤ × ℤ => p.1 + p.2)
    rw [hL, hR]
  have hU_sum : α * N ^ 2 ≤ ∑ v ∈ A, ((U v).card : ℝ) := by
    have hcast : ∑ v ∈ A, ((U v).card : ℝ) =
        ∑ s ∈ S, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card : ℝ) := by
      exact_mod_cast hU_sum_nat
    rw [hcast]
    exact hG
  have hU_sq_sum : α ^ 2 * N ^ 3 ≤ ∑ v ∈ A, ((U v).card : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun v => ((U v).card : ℝ))
    have hsq : (α * N ^ 2) ^ 2 ≤ (∑ v ∈ A, ((U v).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hU_sum 2
    have hle : α ^ 2 * N ^ 4 ≤ N * ∑ v ∈ A, ((U v).card : ℝ) ^ 2 := by nlinarith [hcs, hsq]
    nlinarith
  set bad : ℤ → ℤ → Prop := fun a a' => ((Nb a ∩ Nb a').card : ℝ) < ε * N with hbad_def
  set BadU : ℤ → Finset (ℤ × ℤ) :=
    fun v => (U v ×ˢ U v).filter (fun p => bad p.1 p.2) with hBadU_def
  have hBadU_sum_nat : ∑ v ∈ A, (BadU v).card =
      ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (Nb p.1 ∩ Nb p.2).card := by
    set T := (A ×ˢ (A ×ˢ A)).filter (fun t => t.2.1 ∈ U t.1 ∧ t.2.2 ∈ U t.1 ∧ bad t.2.1 t.2.2)
    have hL : ∑ v ∈ A, (BadU v).card = T.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter T A (fun t : ℤ × ℤ × ℤ => t.1)
      have hself : T.filter (fun t => t.1 ∈ A) = T := by
        rw [Finset.filter_eq_self]
        intro t ht
        exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
      rw [hself] at hfib
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro v hv
      have hinj : Set.InjOn (fun p : ℤ × ℤ => (v, p)) ↑(BadU v) := by
        intro p₁ _ p₂ _ h; exact (Prod.mk.inj h).2
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, hBadU_def, T, hU_def]
      constructor
      · rintro ⟨p, ⟨⟨⟨hp1, hp1S⟩, ⟨hp2, hp2S⟩⟩, hbp⟩, rfl⟩
        exact ⟨⟨⟨hv, hp1, hp2⟩, ⟨hp1, hp1S⟩, ⟨hp2, hp2S⟩, hbp⟩, rfl⟩
      · rintro ⟨⟨⟨_, ht1, ht2⟩, ⟨_, ht1S⟩, ⟨_, ht2S⟩, hbt⟩, rfl⟩
        exact ⟨t.2, ⟨⟨⟨ht1, ht1S⟩, ⟨ht2, ht2S⟩⟩, hbt⟩, rfl⟩
    have hR : ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (Nb p.1 ∩ Nb p.2).card = T.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter T
        ((A ×ˢ A).filter (fun p => bad p.1 p.2)) (fun t : ℤ × ℤ × ℤ => t.2)
      have hself : T.filter (fun t => t.2 ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2)) = T := by
        rw [Finset.filter_eq_self]
        intro t ht
        have hmem := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem.1).2, hmem.2.2.2⟩
      rw [hself] at hfib
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpA := Finset.mem_product.mp hp'.1
      have hinj : Set.InjOn (fun v : ℤ => (v, p)) ↑(Nb p.1 ∩ Nb p.2) := by
        intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).1
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext t
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
        T, hU_def, hNb_def]
      constructor
      · rintro ⟨v, ⟨⟨hvA, hv1⟩, ⟨_, hv2⟩⟩, rfl⟩
        exact ⟨⟨⟨hvA, hpA.1, hpA.2⟩, ⟨hpA.1, hv1⟩, ⟨hpA.2, hv2⟩, hp'.2⟩, rfl⟩
      · rintro ⟨⟨⟨hvA, _, _⟩, ⟨_, hv1⟩, ⟨_, hv2⟩, _⟩, rfl⟩
        exact ⟨t.1, ⟨⟨hvA, hv1⟩, ⟨hvA, hv2⟩⟩, rfl⟩
    rw [hL, hR]
  have hBadU_sum : ∑ v ∈ A, ((BadU v).card : ℝ) ≤ ε * N ^ 3 := by
    have hcast : ∑ v ∈ A, ((BadU v).card : ℝ) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((Nb p.1 ∩ Nb p.2).card : ℝ) := by
      exact_mod_cast hBadU_sum_nat
    rw [hcast]
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((Nb p.1 ∩ Nb p.2).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (ε * N) := by
          apply Finset.sum_le_sum
          intro p hp
          exact le_of_lt (Finset.mem_filter.mp hp).2
      _ = (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) * (ε * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * (ε * N) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_filter_le _ _
      _ = ε * N ^ 3 := by
          rw [Finset.card_product]
          push_cast
          rw [← hN_def]
          ring
  have hex_v : ∃ v ∈ A,
      (α / 2) * N ≤ ((U v).card : ℝ) ∧ 16 * ((BadU v).card : ℝ) < ((U v).card : ℝ) ^ 2 := by
    have hscore_sum :
        (α ^ 2 / 2) * N ^ 3 ≤
          ∑ v ∈ A, (((U v).card : ℝ) ^ 2 - (α ^ 2 / 4) * N ^ 2 - 16 * ((BadU v).card : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← hN_def]
      have hN3 : N * (α ^ 2 / 4 * N ^ 2) = α ^ 2 / 4 * N ^ 3 := by ring
      have h16εN : 16 * (ε * N ^ 3) = α ^ 2 / 4 * N ^ 3 := by rw [hε_def]; ring
      linarith [hU_sq_sum, hBadU_sum, hN3, h16εN]
    have hpos_sum :
        (0 : ℝ) < ∑ v ∈ A, (((U v).card : ℝ) ^ 2 - (α ^ 2 / 4) * N ^ 2 - 16 * ((BadU v).card : ℝ)) :=
      lt_of_lt_of_le (by positivity) hscore_sum
    have hex : ∃ v ∈ A,
        (0 : ℝ) < ((U v).card : ℝ) ^ 2 - (α ^ 2 / 4) * N ^ 2 - 16 * ((BadU v).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ v ∈ A, (((U v).card : ℝ) ^ 2 - (α ^ 2 / 4) * N ^ 2 - 16 * ((BadU v).card : ℝ)) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    rcases hex with ⟨v, hvA, hfv⟩
    have hnn_u : (0 : ℝ) ≤ ((U v).card : ℝ) := Nat.cast_nonneg _
    have hnn_b : (0 : ℝ) ≤ ((BadU v).card : ℝ) := Nat.cast_nonneg _
    refine ⟨v, hvA, ?_, ?_⟩
    · nlinarith
    · nlinarith [show (0 : ℝ) < (α ^ 2 / 4) * N ^ 2 by positivity]
  rcases hex_v with ⟨v, _, hU_lb, hBad_ub⟩
  set U0 : Finset ℤ := U v with hU0_def
  have hU0_sub : U0 ⊆ A := Finset.filter_subset _ _
  have hU0_pos : (0 : ℝ) < (U0.card : ℝ) := lt_of_lt_of_le (by positivity) hU_lb
  set badDeg : ℤ → ℕ := fun a => (U0.filter (fun x => bad a x)).card with hbadDeg_def
  have hbadDeg_sum : ∑ a ∈ U0, badDeg a = (BadU v).card := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (BadU v) U0 (fun p : ℤ × ℤ => p.1)
    have hself : (BadU v).filter (fun p => p.1 ∈ U0) = BadU v := by
      rw [Finset.filter_eq_self]
      intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hself] at hfib
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro a ha
    dsimp only [badDeg]
    have hinj : Set.InjOn (fun x : ℤ => (a, x)) ↑(U0.filter (fun x => bad a x)) := by
      intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).2
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, hBadU_def, hU0_def]
    constructor
    · rintro ⟨x, ⟨hx, hbx⟩, rfl⟩
      exact ⟨⟨⟨ha, hx⟩, hbx⟩, rfl⟩
    · rintro ⟨⟨⟨_, hp2⟩, hbp⟩, rfl⟩
      exact ⟨p.2, ⟨hp2, hbp⟩, rfl⟩
  set B : Finset ℤ := U0.filter (fun a => (badDeg a : ℝ) ≤ (U0.card : ℝ) / 4) with hB_def
  have hB_sub_U0 : B ⊆ U0 := Finset.filter_subset _ _
  have hB_card : (3 * α / 8) * N ≤ (B.card : ℝ) := by
    have hrem : ((U0 \ B).card : ℝ) * ((U0.card : ℝ) / 4) ≤ ((BadU v).card : ℝ) := by
      calc ((U0 \ B).card : ℝ) * ((U0.card : ℝ) / 4)
          = ∑ _a ∈ U0 \ B, ((U0.card : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ U0 \ B, (badDeg a : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            have hna : ¬ ((badDeg a : ℝ) ≤ (U0.card : ℝ) / 4) := by
              intro hle
              exact (Finset.mem_sdiff.mp ha).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hle⟩)
            exact le_of_lt (lt_of_not_ge hna)
        _ ≤ ∑ a ∈ U0, (badDeg a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = ((BadU v).card : ℝ) := by exact_mod_cast hbadDeg_sum
    have hrem_lt : ((U0 \ B).card : ℝ) < (U0.card : ℝ) / 4 := by
      nlinarith [hrem, hBad_ub, hU0_pos]
    have hcard_add : ((U0 \ B).card : ℝ) + (B.card : ℝ) = (U0.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hB_sub_U0
    nlinarith [hrem_lt, hcard_add, hU_lb]
  refine ⟨U0, B, hB_sub_U0, hU0_sub, hU_lb, hB_card, ?_⟩
  intro a ha
  exact (Finset.mem_filter.mp ha).2

private lemma bsg_diff_bound (A S U0 B : Finset ℤ) (c : ℝ) (hc : 0 < c) (hAne : A.Nonempty)
    (hS_card : (S.card : ℝ) ≤ (2 / c) * (A.card : ℝ))
    (hU_lb : ((c / 2) / 2) * (A.card : ℝ) ≤ (U0.card : ℝ))
    (hB_deg : ∀ a ∈ B,
      ((U0.filter (fun x =>
        ((A.filter (fun v => a + v ∈ S) ∩ A.filter (fun v => x + v ∈ S)).card : ℝ) <
          ((c / 2) ^ 2 / 64) * (A.card : ℝ))).card : ℝ) ≤ (U0.card : ℝ) / 4) :
    ((Audit.A6945.differences B).card : ℝ) ≤
      (64 / (c ^ 4 * (c / 2) * ((c / 2) ^ 2 / 64) ^ 2)) * (A.card : ℝ) := by
  classical
  set N : ℝ := (A.card : ℝ) with hN_def
  set α : ℝ := c / 2 with hα_def
  set ε : ℝ := α ^ 2 / 64 with hε_def
  set Nb : ℤ → Finset ℤ := fun a => A.filter (fun v => a + v ∈ S) with hNb_def
  set bad : ℤ → ℤ → Prop := fun a a' => ((Nb a ∩ Nb a').card : ℝ) < ε * N with hbad_def
  have hN_pos : 0 < N := by rw [hN_def]; exact Nat.cast_pos.mpr hAne.card_pos
  have hα_pos : 0 < α := by positivity
  have hε_pos : 0 < ε := by positivity
  have hbad_symm : ∀ a b : ℤ, bad a b ↔ bad b a := by
    intro a b
    dsimp only [bad]
    rw [Finset.inter_comm]
  have hdiff_witness : ∀ d ∈ Audit.A6945.differences B,
      ∃ (T : Finset (ℤ × ℤ × ℤ × ℤ)),
        T ⊆ S ×ˢ S ×ˢ S ×ˢ S ∧
        (∀ q ∈ T, q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d) ∧
        (α * ε ^ 2 / 4) * N ^ 3 ≤ (T.card : ℝ) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨ab, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨haB, hbB⟩
    set a := ab.1
    set b := ab.2
    have haDeg : ((U0.filter (fun x => bad a x)).card : ℝ) ≤ (U0.card : ℝ) / 4 := hB_deg a haB
    have hbDeg : ((U0.filter (fun x => bad b x)).card : ℝ) ≤ (U0.card : ℝ) / 4 := hB_deg b hbB
    set X : Finset ℤ := U0.filter (fun x => ¬ bad a x ∧ ¬ bad x b)
    have hX_card : (α / 4) * N ≤ (X.card : ℝ) := by
      have hsub : U0 \ X ⊆ (U0.filter (fun x => bad a x)) ∪ (U0.filter (fun x => bad b x)) := by
        intro x hx
        have hxU : x ∈ U0 := (Finset.mem_sdiff.mp hx).1
        have hnx : ¬ (¬ bad a x ∧ ¬ bad x b) := by
          intro hgood
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxU, hgood⟩)
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h1 : bad a x
        · exact Or.inl ⟨hxU, h1⟩
        · have h2 : bad x b := by tauto
          exact Or.inr ⟨hxU, (hbad_symm x b).mp h2⟩
      have hle_nat : (U0 \ X).card ≤
          (U0.filter (fun x => bad a x)).card + (U0.filter (fun x => bad b x)).card := by
        calc (U0 \ X).card
            ≤ ((U0.filter (fun x => bad a x)) ∪ (U0.filter (fun x => bad b x))).card :=
              Finset.card_le_card hsub
          _ ≤ (U0.filter (fun x => bad a x)).card + (U0.filter (fun x => bad b x)).card :=
              Finset.card_union_le _ _
      have hle_real : ((U0 \ X).card : ℝ) ≤ (U0.card : ℝ) / 2 := by
        have : ((U0 \ X).card : ℝ) ≤
            ((U0.filter (fun x => bad a x)).card : ℝ) +
            ((U0.filter (fun x => bad b x)).card : ℝ) := by exact_mod_cast hle_nat
        linarith
      have hadd : ((U0 \ X).card : ℝ) + (X.card : ℝ) = (U0.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      linarith [hU_lb]
    set P : Finset (ℤ × ℤ × ℤ) :=
      X.biUnion (fun x => ((Nb a ∩ Nb x) ×ˢ (Nb x ∩ Nb b)).image (fun yz => (x, yz.1, yz.2)))
    have hP_card : (α * ε ^ 2 / 4) * N ^ 3 ≤ (P.card : ℝ) := by
      have hP_eq : P.card = ∑ x ∈ X, (Nb a ∩ Nb x).card * (Nb x ∩ Nb b).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro x _
          have hinj : Set.InjOn (fun yz : ℤ × ℤ => (x, yz.1, yz.2))
              ↑((Nb a ∩ Nb x) ×ˢ (Nb x ∩ Nb b)) := by
            intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq, true_and] at h
            exact Prod.ext h.1 h.2
          rw [Finset.card_image_of_injOn hinj, Finset.card_product]
        · intro x₁ _ x₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht1 ht2
          rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hcast : (P.card : ℝ) =
          ∑ x ∈ X, ((Nb a ∩ Nb x).card : ℝ) * ((Nb x ∩ Nb b).card : ℝ) := by
        rw [hP_eq]
        push_cast
        rfl
      rw [hcast]
      have hterm : ∀ x ∈ X, (ε * N) ^ 2 ≤
          ((Nb a ∩ Nb x).card : ℝ) * ((Nb x ∩ Nb b).card : ℝ) := by
        intro x hx
        have hgood := (Finset.mem_filter.mp hx).2
        have h1 : ε * N ≤ ((Nb a ∩ Nb x).card : ℝ) := not_lt.mp hgood.1
        have h2 : ε * N ≤ ((Nb x ∩ Nb b).card : ℝ) := not_lt.mp hgood.2
        have hnn : 0 ≤ ε * N := by positivity
        nlinarith
      calc (α * ε ^ 2 / 4) * N ^ 3
          = ((α / 4) * N) * (ε * N) ^ 2 := by ring
        _ ≤ (X.card : ℝ) * (ε * N) ^ 2 := mul_le_mul_of_nonneg_right hX_card (by positivity)
        _ = ∑ _x ∈ X, (ε * N) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X, ((Nb a ∩ Nb x).card : ℝ) * ((Nb x ∩ Nb b).card : ℝ) :=
            Finset.sum_le_sum hterm
    set φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ :=
      fun t => (a + t.2.1, t.1 + t.2.1, t.1 + t.2.2, b + t.2.2)
    refine ⟨P.image φ, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      rcases Finset.mem_biUnion.mp ht with ⟨x, _, htx⟩
      rcases Finset.mem_image.mp htx with ⟨yz, hyz, rfl⟩
      rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
      rcases Finset.mem_inter.mp hy with ⟨hya, hyx⟩
      rcases Finset.mem_inter.mp hz with ⟨hzx, hzb⟩
      have h1 : a + yz.1 ∈ S := (Finset.mem_filter.mp hya).2
      have h2 : x + yz.1 ∈ S := (Finset.mem_filter.mp hyx).2
      have h3 : x + yz.2 ∈ S := (Finset.mem_filter.mp hzx).2
      have h4 : b + yz.2 ∈ S := (Finset.mem_filter.mp hzb).2
      exact Finset.mem_product.mpr
        ⟨h1, Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h3, h4⟩⟩⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, _, rfl⟩
      simp only [φ]
      ring
    · have hinj : Set.InjOn φ ↑P := by
        intro t₁ _ t₂ _ heq
        rcases t₁ with ⟨x₁, y₁, z₁⟩
        rcases t₂ with ⟨x₂, y₂, z₂⟩
        simp only [φ, Prod.mk.injEq] at heq ⊢
        rcases heq with ⟨h1, h2, h3, h4⟩
        omega
      rw [Finset.card_image_of_injOn hinj]
      exact hP_card
  choose T hT_sub hT_eq hT_card using hdiff_witness
  have hdisj : Set.PairwiseDisjoint (↑(Audit.A6945.differences B) : Set ℤ)
      (fun d => if hd : d ∈ Audit.A6945.differences B then T d hd else ∅) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_coe] at hd₁ hd₂
    rw [dite_eq_left hd₁] at hq1
    rw [dite_eq_left hd₂] at hq2
    have h1 := hT_eq d₁ hd₁ q hq1
    have h2 := hT_eq d₂ hd₂ q hq2
    exact hne (h1.symm.trans h2)
  have hbiUnion_sub :
      (Audit.A6945.differences B).biUnion
        (fun d => if hd : d ∈ Audit.A6945.differences B then T d hd else ∅) ⊆
      S ×ˢ S ×ˢ S ×ˢ S := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨d, hd, hqd⟩
    rw [dite_eq_left hd] at hqd
    exact hT_sub d hd hqd
  have hsum_le_S4 :
      (∑ d ∈ Audit.A6945.differences B,
        ((if hd : d ∈ Audit.A6945.differences B then T d hd else ∅).card : ℝ)) ≤
      (S.card : ℝ) ^ 4 := by
    have hnat :
        (∑ d ∈ Audit.A6945.differences B,
          (if hd : d ∈ Audit.A6945.differences B then T d hd else ∅).card) ≤ S.card ^ 4 := by
      rw [← Finset.card_biUnion hdisj]
      calc ((Audit.A6945.differences B).biUnion _).card
          ≤ (S ×ˢ S ×ˢ S ×ˢ S).card := Finset.card_le_card hbiUnion_sub
        _ = S.card ^ 4 := by
            simp only [Finset.card_product]
            ring
    exact_mod_cast hnat
  have hdiff_mul_le :
      ((Audit.A6945.differences B).card : ℝ) * ((α * ε ^ 2 / 4) * N ^ 3) ≤
        ((2 / c) * N) ^ 4 := by
    calc ((Audit.A6945.differences B).card : ℝ) * ((α * ε ^ 2 / 4) * N ^ 3)
        = ∑ _d ∈ Audit.A6945.differences B, ((α * ε ^ 2 / 4) * N ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Audit.A6945.differences B,
            ((if hd : d ∈ Audit.A6945.differences B then T d hd else ∅).card : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [dite_eq_left hd]
          exact hT_card d hd
      _ ≤ (S.card : ℝ) ^ 4 := hsum_le_S4
      _ ≤ ((2 / c) * N) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS_card 4
  have hdenom_pos : 0 < c ^ 4 * α * ε ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  have hrhs : ((2 / c) * N) ^ 4 = (16 / c ^ 4) * N ^ 4 := by ring
  rw [hrhs] at hdiff_mul_le
  have h1 : ((Audit.A6945.differences B).card : ℝ) * ((α * ε ^ 2 / 4) * N ^ 3) * c ^ 4 ≤
      (16 / c ^ 4) * N ^ 4 * c ^ 4 :=
    mul_le_mul_of_nonneg_right hdiff_mul_le (by positivity)
  have h2 : (16 / c ^ 4) * N ^ 4 * c ^ 4 = 16 * N ^ 4 := by field_simp
  rw [h2] at h1
  have hN3_pos : 0 < N ^ 3 := by positivity
  nlinarith

theorem prove_claim_1 : Audit.A6945.claim_1 := by
  classical
  intro c hc
  set α : ℝ := c / 2
  set ε : ℝ := α ^ 2 / 64
  have hα_pos : 0 < α := by positivity
  have hε_pos : 0 < ε := by positivity
  refine ⟨3 * c / 16, 64 / (c ^ 4 * α * ε ^ 2), by positivity, by positivity, ?_⟩
  intro A hE
  by_cases hA : A = ∅
  · subst hA
    refine ⟨∅, Finset.Subset.refl _, by simp, by simp [Audit.A6945.differences]⟩
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨hS_sum, hS_card⟩ := bsg_popular_sums A c hc hAne hE
  set S : Finset ℤ :=
    ((A ×ˢ A).image (fun p => p.1 + p.2)).filter
      (fun s => (c / 2) * (A.card : ℝ) ≤
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card : ℝ))
  obtain ⟨U0, B, hB_sub_U0, hU0_sub_A, hU_lb, hB_card, hB_deg⟩ :=
    bsg_good_subset A S (c / 2) hα_pos hAne hS_sum
  have hdiff := bsg_diff_bound A S U0 B c hc hAne hS_card hU_lb hB_deg
  refine ⟨B, Finset.Subset.trans hB_sub_U0 hU0_sub_A, ?_, hdiff⟩
  linarith

end Sub.S9081
