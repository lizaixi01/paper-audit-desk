import Mathlib
import Audit.A1674
import Audit.A1674s1

set_option autoImplicit false

namespace Sub.S1674s1

lemma isBmax_iff_isGreatest {D δ : ℕ} {b : ℤ} :
    Audit.A1674s1.IsBmax D δ b ↔
      IsGreatest {x : ℤ | ∃ c q : ℕ, (D - 2) * c + D * q ≤ δ ∧ x = 2 * (c : ℤ) + 3 * (q : ℤ) - 1} b := by
  constructor
  · intro h
    obtain ⟨⟨c, q, hfeas, hb⟩, hmax⟩ := h
    refine ⟨⟨c, q, hfeas, hb⟩, ?_⟩
    intro y hy
    obtain ⟨c', q', hfeas', hy'⟩ := hy
    rw [hy']
    exact hmax c' q' hfeas'
  · intro h
    obtain ⟨hmem, hupper⟩ := h
    obtain ⟨c, q, hfeas, hb⟩ := hmem
    refine ⟨⟨c, q, hfeas, hb⟩, ?_⟩
    intro c' q' hfeas'
    apply hupper
    exact ⟨c', q', hfeas', rfl⟩

lemma isBmax_unique {D δ : ℕ} {b1 b2 : ℤ}
    (h1 : Audit.A1674s1.IsBmax D δ b1) (h2 : Audit.A1674s1.IsBmax D δ b2) : b1 = b2 := by
  obtain ⟨⟨c1, q1, hfeas1, hb1⟩, hmax1⟩ := h1
  obtain ⟨⟨c2, q2, hfeas2, hb2⟩, hmax2⟩ := h2
  apply le_antisymm
  · rw [hb1]
    exact hmax2 c1 q1 hfeas1
  · rw [hb2]
    exact hmax1 c2 q2 hfeas2

lemma exists_isBmax {D δ : ℕ} (hD : 3 ≤ D) : ∃ b : ℤ, Audit.A1674s1.IsBmax D δ b := by
  set s : Finset (ℕ × ℕ) :=
    (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).filter
      (fun p : ℕ × ℕ => (D - 2) * p.1 + D * p.2 ≤ δ) with hs
  have h00 : (0, 0) ∈ s := by
    rw [hs]
    simp
  set t : Finset ℤ := s.image (fun p : ℕ × ℕ => Audit.A1674s1.BValue p.1 p.2) with ht
  have htne : t.Nonempty := by
    refine ⟨Audit.A1674s1.BValue 0 0, ?_⟩
    rw [ht]
    exact Finset.mem_image.mpr ⟨(0, 0), h00, rfl⟩
  obtain ⟨⟨c, q⟩, hp, hb⟩ := Finset.mem_image.mp (Finset.max'_mem t htne)
  have hfeas : (D - 2) * c + D * q ≤ δ := by
    have hp2 := hp
    rw [hs] at hp2
    exact (Finset.mem_filter.mp hp2).2
  refine ⟨t.max' htne, ⟨⟨c, q, hfeas, hb.symm⟩, ?_⟩⟩
  intro c' q' hfeas'
  have hfeas'' : (D - 2) * c' + D * q' ≤ δ := hfeas'
  have hc1 : c' ≤ (D - 2) * c' := by
    apply Nat.le_mul_of_pos_left
    omega
  have hq1 : q' ≤ D * q' := by
    apply Nat.le_mul_of_pos_left
    omega
  have hcbound : c' ≤ δ := by omega
  have hqbound : q' ≤ δ := by omega
  have hmemt : Audit.A1674s1.BValue c' q' ∈ t := by
    rw [ht]
    refine Finset.mem_image.mpr ⟨(c', q'), ?_, rfl⟩
    rw [hs]
    refine Finset.mem_filter.mpr ⟨?_, hfeas'⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  apply Finset.le_max'
  exact hmemt

lemma cast_rat_div (b : ℤ) (δ : ℕ) :
    (((b : ℚ) / (δ : ℚ) : ℚ) : ℝ) = (b : ℝ) / (δ : ℝ) := by
  simp

lemma rat_eq_iff_real_eq (b : ℤ) (δ : ℕ) (r : ℚ) :
    ((b : ℚ) / (δ : ℚ) = r) ↔ ((b : ℝ) / (δ : ℝ) = (r : ℝ)) := by
  constructor
  · intro h
    rw [← cast_rat_div]
    rw [h]
  · intro h
    rw [← cast_rat_div] at h
    exact_mod_cast h

lemma attains_iff_rat {D δ : ℕ} {Mq : ℚ} {Mr : ℝ}
    (hcast : (Mq : ℝ) = Mr) {b : ℤ}
    (hb : Audit.A1674s1.IsBmax D δ b) :
    Audit.A1674s1.AttainsRatio D δ Mr ↔ (b : ℚ) / (δ : ℚ) = Mq := by
  have hreal : Audit.A1674s1.AttainsRatio D δ Mr ↔ (b : ℝ) / (δ : ℝ) = Mr := by
    constructor
    · intro h
      obtain ⟨b', hb', hr⟩ := h
      have hbb : b' = b := isBmax_unique hb' hb
      rw [hbb] at hr
      exact hr
    · intro hr
      exact ⟨b, hb, hr⟩
  rw [hreal]
  constructor
  · intro hr
    rw [← hcast] at hr
    exact (rat_eq_iff_real_eq b δ Mq).mpr hr
  · intro hr
    rw [← hcast]
    exact (rat_eq_iff_real_eq b δ Mq).mp hr

lemma isMaxRatio_iff_isGreatest {D : ℕ} {B : ℕ → ℤ} {Mq : ℚ} {Mr : ℝ}
    (hcast : (Mq : ℝ) = Mr)
    (hB : ∀ δ : ℕ, 1 ≤ δ → Audit.A1674s1.IsBmax D δ (B δ)) :
    Audit.A1674s1.IsMaxRatio D Mr ↔
      IsGreatest {r : ℚ | ∃ δ : ℕ, 1 ≤ δ ∧ r = (B δ : ℚ) / (δ : ℚ)} Mq := by
  constructor
  · intro hmax
    obtain ⟨⟨δ0, hδ0, hatt⟩, hupper⟩ := hmax
    refine ⟨?_, ?_⟩
    · have hrat := (attains_iff_rat hcast (hB δ0 hδ0)).mp hatt
      exact ⟨δ0, hδ0, hrat.symm⟩
    · intro r hr
      obtain ⟨δ, hδ, hrEq⟩ := hr
      rw [hrEq]
      have hleR : (B δ : ℝ) / (δ : ℝ) ≤ Mr := hupper δ hδ (B δ) (hB δ hδ)
      rw [← hcast] at hleR
      rw [← cast_rat_div] at hleR
      exact_mod_cast hleR
  · intro hgreat
    obtain ⟨hmem, hupper⟩ := hgreat
    obtain ⟨δ0, hδ0, hδeq⟩ := hmem
    refine ⟨⟨δ0, hδ0, ?_⟩, ?_⟩
    · exact (attains_iff_rat hcast (hB δ0 hδ0)).mpr hδeq.symm
    · intro δ hδ b hb
      have hbb : b = B δ := isBmax_unique hb (hB δ hδ)
      rw [hbb, ← hcast, ← cast_rat_div]
      have hle : (B δ : ℚ) / (δ : ℚ) ≤ Mq := hupper ⟨δ, hδ, rfl⟩
      exact_mod_cast hle

lemma dvd_iff_exists_eq_mul {a δ : ℕ} : a ∣ δ ↔ ∃ n : ℕ, δ = n * a := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [hn, Nat.mul_comm]⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [hn, Nat.mul_comm]⟩

theorem solution : Audit.A1674.claim_1 ↔ Audit.A1674s1.claim_1 := by
  constructor
  · intro h1 D hD
    have hex : ∀ δ : ℕ, ∃ b : ℤ, Audit.A1674s1.IsBmax D δ b := fun δ => exists_isBmax hD
    choose B hB using hex
    have hBgreat : ∀ δ : ℕ, 1 ≤ δ →
        IsGreatest {b : ℤ | ∃ c q : ℕ, (D - 2) * c + D * q ≤ δ ∧ b = 2 * (c : ℤ) + 3 * (q : ℤ) - 1} (B δ) := by
      intro δ hδ
      exact isBmax_iff_isGreatest.mp (hB δ)
    obtain ⟨hcase35, hcase6, hcase7⟩ := h1 D hD B hBgreat
    refine ⟨?_, ?_, ?_⟩
    · intro hD35
      obtain ⟨hGreat, hChar⟩ := hcase35 hD35
      have hcast : ((2 / ((D : ℚ) - 2) : ℚ) : ℝ) = 2 / ((D : ℝ) - 2) := by simp
      have hmax := (isMaxRatio_iff_isGreatest hcast (fun δ _ => hB δ)).mpr hGreat
      refine ⟨hmax, ?_⟩
      intro δ hδ
      rw [attains_iff_rat hcast (hB δ)]
      rw [hChar δ hδ]
      exact dvd_iff_exists_eq_mul
    · intro hD6
      obtain ⟨hGreat, hChar⟩ := hcase6 hD6
      have hcast : ((2 / ((D : ℚ) - 2) : ℚ) : ℝ) = 2 / ((D : ℝ) - 2) := by simp
      have hmax := (isMaxRatio_iff_isGreatest hcast (fun δ _ => hB δ)).mpr hGreat
      refine ⟨hmax, ?_, ?_⟩
      · rw [hD6]
        norm_num
      · intro δ hδ
        rw [attains_iff_rat hcast (hB δ)]
        exact hChar δ hδ
    · intro hD7
      obtain ⟨hGreat, hChar⟩ := hcase7 hD7
      have hcast : ((3 / (D : ℚ) : ℚ) : ℝ) = 3 / (D : ℝ) := by simp
      have hmax := (isMaxRatio_iff_isGreatest hcast (fun δ _ => hB δ)).mpr hGreat
      refine ⟨hmax, ?_⟩
      intro δ hδ
      rw [attains_iff_rat hcast (hB δ)]
      rw [hChar δ hδ]
      exact dvd_iff_exists_eq_mul
  · intro h2 D hD B hBgreat
    have hB : ∀ δ : ℕ, 1 ≤ δ → Audit.A1674s1.IsBmax D δ (B δ) :=
      fun δ hδ => isBmax_iff_isGreatest.mpr (hBgreat δ hδ)
    obtain ⟨hcase35, hcase6, hcase7⟩ := h2 D hD
    refine ⟨?_, ?_, ?_⟩
    · intro hD35
      obtain ⟨hmax, hChar⟩ := hcase35 hD35
      have hcast : ((2 / ((D : ℚ) - 2) : ℚ) : ℝ) = 2 / ((D : ℝ) - 2) := by simp
      have hGreat := (isMaxRatio_iff_isGreatest hcast hB).mp hmax
      refine ⟨hGreat, ?_⟩
      intro δ hδ
      rw [← attains_iff_rat hcast (hB δ hδ)]
      rw [hChar δ hδ]
      exact dvd_iff_exists_eq_mul.symm
    · intro hD6
      obtain ⟨hmax, _heq, hChar⟩ := hcase6 hD6
      have hcast : ((2 / ((D : ℚ) - 2) : ℚ) : ℝ) = 2 / ((D : ℝ) - 2) := by simp
      have hGreat := (isMaxRatio_iff_isGreatest hcast hB).mp hmax
      refine ⟨hGreat, ?_⟩
      intro δ hδ
      rw [← attains_iff_rat hcast (hB δ hδ)]
      exact hChar δ hδ
    · intro hD7
      obtain ⟨hmax, hChar⟩ := hcase7 hD7
      have hcast : ((3 / (D : ℚ) : ℚ) : ℝ) = 3 / (D : ℝ) := by simp
      have hGreat := (isMaxRatio_iff_isGreatest hcast hB).mp hmax
      refine ⟨hGreat, ?_⟩
      intro δ hδ
      rw [← attains_iff_rat hcast (hB δ hδ)]
      rw [hChar δ hδ]
      exact dvd_iff_exists_eq_mul.symm

end Sub.S1674s1
