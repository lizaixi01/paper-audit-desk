import Mathlib
import Audit.A7377

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8529

open Audit.A7377
open scoped BigOperators

theorem w40_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem w40_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem w40_css_apply {n : ℕ} (a b : gcBinaryWord n) (i : Fin n) :
    gcCSSWord a b i = (b i, a i + b i) := by
  apply Prod.ext <;> simp [gcCSSWord, gcMul, gcOmega, gcOmega2]

theorem w40_css_inj {n : ℕ} :
    Function.Injective
      (fun p : gcBinaryWord n × gcBinaryWord n => gcCSSWord p.1 p.2) := by
  intro p q h
  have hcoord : ∀ i : Fin n, p.2 i = q.2 i ∧ p.1 i + p.2 i = q.1 i + q.2 i := by
    intro i
    have hi := congrFun h i
    dsimp only at hi
    rw [w40_css_apply, w40_css_apply] at hi
    exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  apply Prod.ext
  · funext i
    have h2 := (hcoord i).1
    have h1 := (hcoord i).2
    rw [h2] at h1
    have := congrArg (fun x : ZMod 2 => x + q.2 i) h1
    simp only [add_assoc, w40_add_self, add_zero] at this
    exact this
  · funext i
    exact (hcoord i).1

theorem w40_dot_comm {n : ℕ} (u v : gcBinaryWord n) :
    gcBinaryDot u v = gcBinaryDot v u := by
  unfold gcBinaryDot
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem w40_dot_add_left {n : ℕ} (u v w : gcBinaryWord n) :
    gcBinaryDot (u + v) w = gcBinaryDot u w + gcBinaryDot v w := by
  unfold gcBinaryDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply, add_mul]

def w40Sub {n : ℕ} (C : Finset (gcBinaryWord n))
    (h : gcBinaryAdditive (gcAsSet C)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := gcAsSet C
  add_mem' := fun ha hb => h.2 _ ha _ hb
  zero_mem' := h.1
  smul_mem' := by
    intro c x hx
    rcases w40_cases c with rfl | rfl
    · simp only [zero_smul]
      exact h.1
    · simp only [one_smul]
      exact hx

def w40B (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  Matrix.toBilin' 1

theorem w40B_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    w40B n x y = gcBinaryDot x y := by
  unfold w40B gcBinaryDot
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply_ne (fun hh : i = j => hji hh.symm)]
  · simp

theorem w40B_nondeg (n : ℕ) : (w40B n).Nondegenerate := by
  unfold w40B
  rw [Matrix.nondegenerate_toBilin'_iff]
  apply Matrix.Nondegenerate.of_det_ne_zero
  simp

theorem w40B_refl (n : ℕ) : (w40B n).IsRefl := by
  intro x y h
  rw [w40B_apply, w40_dot_comm, ← w40B_apply]
  exact h

def w40DualFin {n : ℕ} (C : Finset (gcBinaryWord n)) :
    Finset (gcBinaryWord n) :=
  Finset.univ.filter fun u => ∀ v ∈ C, gcBinaryDot u v = 0

theorem w40_mem_dualFin {n : ℕ} (C : Finset (gcBinaryWord n))
    (u : gcBinaryWord n) :
    u ∈ w40DualFin C ↔ u ∈ gcBinaryDual (gcAsSet C) := by
  simp [w40DualFin, gcBinaryDual, gcAsSet]

theorem w40_card_submodule {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  haveI : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_congr
    (Module.finBasis (ZMod 2) W).equivFun.toEquiv
  rw [h]
  simp [Fintype.card_pi]

theorem w40_mem_orth_iff {n : ℕ} {C : Finset (gcBinaryWord n)}
    (hadd : gcBinaryAdditive (gcAsSet C)) (u : gcBinaryWord n) :
    u ∈ (w40B n).orthogonal (w40Sub C hadd) ↔
      u ∈ gcBinaryDual (gcAsSet C) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h v hv
    have hv2 := h v hv
    rw [w40B_apply, w40_dot_comm] at hv2
    exact hv2
  · intro h v hv
    rw [w40B_apply, w40_dot_comm]
    exact h v hv

theorem w40_double_dual {n : ℕ} {C : Finset (gcBinaryWord n)}
    (hadd : gcBinaryAdditive (gcAsSet C)) (a : gcBinaryWord n)
    (ha : a ∈ gcBinaryDual (gcBinaryDual (gcAsSet C))) :
    a ∈ gcAsSet C := by
  have haorth : a ∈ (w40B n).orthogonal
      ((w40B n).orthogonal (w40Sub C hadd)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    rw [w40B_apply, w40_dot_comm]
    apply ha v
    rw [← w40_mem_orth_iff hadd v]
    exact hv
  rw [LinearMap.BilinForm.orthogonal_orthogonal (w40B_nondeg n)
    (w40B_refl n)] at haorth
  exact haorth

theorem w40_dual_card {n k : ℕ} {C : Finset (gcBinaryWord n)}
    (hadd : gcBinaryAdditive (gcAsSet C)) (hcard : C.card = 2 ^ k) :
    (w40DualFin C).card = 2 ^ (n - k) ∧ k ≤ n := by
  have hcardW : Nat.card (w40Sub C hadd) = 2 ^ k := by
    haveI : Fintype (w40Sub C hadd) := Fintype.ofFinite _
    have h1 : Nat.card (w40Sub C hadd) = C.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro u
      simp [w40Sub, gcAsSet]
    rw [h1, hcard]
  have hfin : Module.finrank (ZMod 2) (w40Sub C hadd) = k := by
    have h2 := w40_card_submodule (w40Sub C hadd)
    rw [hcardW] at h2
    exact (Nat.pow_right_injective (by norm_num) h2).symm
  have hkn : k ≤ n := by
    have hle : C.card ≤ 2 ^ n := by
      calc C.card ≤ Fintype.card (gcBinaryWord n) := Finset.card_le_univ C
        _ = 2 ^ n := by simp [Fintype.card_pi]
    rw [hcard] at hle
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  refine ⟨?_, hkn⟩
  have hdualcard : (w40DualFin C).card =
      Nat.card ((w40B n).orthogonal (w40Sub C hadd)) := by
    haveI : Fintype ((w40B n).orthogonal (w40Sub C hadd)) :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (w40DualFin C)]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro u
    rw [w40_mem_dualFin, ← w40_mem_orth_iff hadd u]
  rw [hdualcard, w40_card_submodule,
    LinearMap.BilinForm.finrank_orthogonal (w40B_nondeg n), hfin]
  simp [Module.finrank_pi]

theorem w40_trace_css {n : ℕ} (a b a' b' : gcBinaryWord n) :
    gcTraceDot (gcCSSWord a b) (gcCSSWord a' b') =
      gcBinaryDot b a' + gcBinaryDot a b' := by
  unfold gcTraceDot gcBinaryDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [w40_css_apply, w40_css_apply]
  unfold gcTracePair
  dsimp only
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination (b i * b' i) * h2

theorem w40_css_add {n : ℕ} (a b a' b' : gcBinaryWord n) :
    gcCSSWord a b + gcCSSWord a' b' = gcCSSWord (a + a') (b + b') := by
  funext i
  rw [Pi.add_apply, w40_css_apply, w40_css_apply, w40_css_apply]
  apply Prod.ext <;> simp [Pi.add_apply] <;> ring

theorem w40_css_zero {n : ℕ} :
    gcCSSWord (0 : gcBinaryWord n) 0 = 0 := by
  funext i
  rw [w40_css_apply]
  simp

theorem w40_weight_fst_le {n : ℕ} (a b : gcBinaryWord n) :
    gcBinaryWeight b ≤ gcWeight (gcCSSWord a b) := by
  unfold gcBinaryWeight gcWeight gcSupport
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro h0
  apply hi
  have h1 := congrArg Prod.fst h0
  rw [w40_css_apply] at h1
  simpa using h1

theorem w40_weight_snd_le {n : ℕ} (a b : gcBinaryWord n) :
    gcBinaryWeight a ≤ gcWeight (gcCSSWord a b) := by
  unfold gcBinaryWeight gcWeight gcSupport
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro h0
  apply hi
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  rw [w40_css_apply] at h1 h2
  simp only [Prod.fst_zero] at h1
  simp only [Prod.snd_zero, h1, add_zero] at h2
  exact h2

theorem prove_claim_9 : Audit.A7377.claim_9 := by
  intro n k1 k2 C1 C2 hadd1 hadd2 hsub hcard1 hcard2 hdiff1 hdiff2
  obtain ⟨hdual2card, hk2n⟩ := w40_dual_card hadd2 hcard2
  have hk12 : k1 ≤ k2 := by
    have hle : C1.card ≤ C2.card := Finset.card_le_card hsub
    rw [hcard1, hcard2] at hle
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  have hzD2 : (0 : gcBinaryWord n) ∈ w40DualFin C2 := by
    rw [w40_mem_dualFin]
    intro v _
    simp [gcBinaryDot]
  have hCmem : ∀ u : GcWord (Fin n),
      u ∈ (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2) ↔
        ∃ a ∈ C1, ∃ b ∈ w40DualFin C2, u = gcCSSWord a b := by
    intro u
    simp only [Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
      exact ⟨a, ha, b, hb, h.symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  obtain ⟨w0, hw0mem, hw0min⟩ :=
    ((C2 \ C1) ∪ (w40DualFin C1 \ w40DualFin C2)).exists_min_image
      gcBinaryWeight (by
        obtain ⟨a, ha⟩ := hdiff1
        refine ⟨a, ?_⟩
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact Or.inl ⟨ha.1, ha.2⟩)
  have hmin1 : ∀ a ∈ C2, a ∉ C1 →
      gcBinaryWeight w0 ≤ gcBinaryWeight a := by
    intro a ha2 ha1
    apply hw0min
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact Or.inl ⟨ha2, ha1⟩
  have hmin2 : ∀ a ∈ w40DualFin C1, a ∉ w40DualFin C2 →
      gcBinaryWeight w0 ≤ gcBinaryWeight a := by
    intro a ha1 ha2
    apply hw0min
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact Or.inr ⟨ha1, ha2⟩
  refine ⟨gcBinaryWeight w0,
    (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2), ?_, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      have hu2 : u ∈ (C1 ×ˢ w40DualFin C2).image
          (fun p => gcCSSWord p.1 p.2) := hu
      rw [hCmem] at hu2
      obtain ⟨a, ha, b, hb, h⟩ := hu2
      exact ⟨a, ha, b, (w40_mem_dualFin C2 b).mp hb, h⟩
    · intro hu
      obtain ⟨a, ha, b, hb, h⟩ := hu
      have hu2 : u ∈ (C1 ×ˢ w40DualFin C2).image
          (fun p => gcCSSWord p.1 p.2) := by
        rw [hCmem]
        exact ⟨a, ha, b, (w40_mem_dualFin C2 b).mpr hb, h⟩
      exact hu2
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact hmin1 a ha.1 ha.2
    · intro a ha
      apply hmin2 a
      · rw [w40_mem_dualFin]
        exact ha.1
      · rw [w40_mem_dualFin]
        exact ha.2
    · rcases Finset.mem_union.mp hw0mem with h | h
      · rw [Finset.mem_sdiff] at h
        exact ⟨w0, Or.inl ⟨h.1, h.2⟩, rfl⟩
      · rw [Finset.mem_sdiff] at h
        refine ⟨w0, Or.inr ⟨?_, ?_⟩, rfl⟩
        · rw [← w40_mem_dualFin]
          exact h.1
        · rw [← w40_mem_dualFin]
          exact h.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      omega
    · refine ⟨?_, ?_⟩
      · have h0 : (0 : GcWord (Fin n)) ∈
            (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2) := by
          rw [hCmem]
          exact ⟨0, hadd1.1, 0, hzD2, w40_css_zero.symm⟩
        exact h0
      · intro u hu v hv
        have hu2 : u ∈ (C1 ×ˢ w40DualFin C2).image
            (fun p => gcCSSWord p.1 p.2) := hu
        have hv2 : v ∈ (C1 ×ˢ w40DualFin C2).image
            (fun p => gcCSSWord p.1 p.2) := hv
        rw [hCmem] at hu2 hv2
        obtain ⟨a, ha, b, hb, rfl⟩ := hu2
        obtain ⟨a', ha', b', hb', rfl⟩ := hv2
        have hsum : gcCSSWord a b + gcCSSWord a' b' ∈
            (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2) := by
          rw [hCmem]
          refine ⟨a + a', hadd1.2 a ha a' ha', b + b', ?_,
            w40_css_add a b a' b'⟩
          have hb2 := (w40_mem_dualFin C2 b).mp hb
          have hb2' := (w40_mem_dualFin C2 b').mp hb'
          rw [w40_mem_dualFin]
          intro x hx
          rw [w40_dot_add_left, hb2 x hx, hb2' x hx, add_zero]
        exact hsum
    · intro u hu
      have hu2 : u ∈ (C1 ×ˢ w40DualFin C2).image
          (fun p => gcCSSWord p.1 p.2) := hu
      rw [hCmem] at hu2
      obtain ⟨a, ha, b, hb, rfl⟩ := hu2
      intro v hv
      have hv2 : v ∈ (C1 ×ˢ w40DualFin C2).image
          (fun p => gcCSSWord p.1 p.2) := hv
      rw [hCmem] at hv2
      obtain ⟨a', ha', b', hb', rfl⟩ := hv2
      rw [w40_trace_css]
      have hb2 := (w40_mem_dualFin C2 b).mp hb
      have hb2' := (w40_mem_dualFin C2 b').mp hb'
      rw [hb2 a' (hsub ha'), w40_dot_comm a b', hb2' a (hsub ha), zero_add]
    · rw [Finset.card_image_of_injective _ w40_css_inj, Finset.card_product,
        hcard1, hdual2card, ← pow_add]
      congr 1
      simp only [Fintype.card_fin]
      omega
    · intro u huDual huNot
      set b : gcBinaryWord n := fun i => (u i).1 with hbdef
      set a : gcBinaryWord n := fun i => (u i).1 + (u i).2 with hadef
      have hu_eq : u = gcCSSWord a b := by
        funext i
        rw [w40_css_apply]
        apply Prod.ext
        · simp only [hbdef]
        · simp only [hadef, hbdef]
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination (-(u i).1) * h2
      have hbdual1 : b ∈ gcBinaryDual (gcAsSet C1) := by
        intro a' ha'
        have hv : gcCSSWord a' 0 ∈ gcAsSet
            ((C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2)) := by
          have hv2 : gcCSSWord a' 0 ∈
              (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2) := by
            rw [hCmem]
            exact ⟨a', ha', 0, hzD2, rfl⟩
          exact hv2
        have htr := huDual _ hv
        rw [hu_eq, w40_trace_css] at htr
        simpa [gcBinaryDot] using htr
      have hadualdual : a ∈ gcBinaryDual (gcBinaryDual (gcAsSet C2)) := by
        intro b' hb'
        have hb'fin : b' ∈ w40DualFin C2 := (w40_mem_dualFin C2 b').mpr hb'
        have hv : gcCSSWord 0 b' ∈ gcAsSet
            ((C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2)) := by
          have hv2 : gcCSSWord 0 b' ∈
              (C1 ×ˢ w40DualFin C2).image (fun p => gcCSSWord p.1 p.2) := by
            rw [hCmem]
            exact ⟨0, hadd1.1, b', hb'fin, rfl⟩
          exact hv2
        have htr := huDual _ hv
        rw [hu_eq, w40_trace_css] at htr
        simpa [gcBinaryDot] using htr
      have haC2 : a ∈ gcAsSet C2 := w40_double_dual hadd2 a hadualdual
      by_cases haC1 : a ∈ C1
      · by_cases hbD2 : b ∈ w40DualFin C2
        · exfalso
          apply huNot
          rw [hCmem]
          exact ⟨a, haC1, b, hbD2, hu_eq⟩
        · have hbD1 : b ∈ w40DualFin C1 := (w40_mem_dualFin C1 b).mpr hbdual1
          have hle1 := hmin2 b hbD1 hbD2
          have hle2 := w40_weight_fst_le a b
          rw [hu_eq]
          exact le_trans hle1 hle2
      · have hle1 := hmin1 a haC2 haC1
        have hle2 := w40_weight_snd_le a b
        rw [hu_eq]
        exact le_trans hle1 hle2
    · intro hk0
      exfalso
      have hkk : k1 = k2 := by omega
      have hCeq : C1 = C2 := Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard1, hcard2, hkk])
      obtain ⟨a, ha⟩ := hdiff1
      apply ha.2
      rw [hCeq]
      exact ha.1

end Sub.S8529
