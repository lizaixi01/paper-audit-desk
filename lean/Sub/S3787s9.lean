import Mathlib
import Audit.A3787
import Audit.A3787s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3787s9

private lemma xi_eq (q : ℕ) (a : ZMod q) :
    Audit.A3787.xi q a = Audit.A3787s9.xi q ^ a.val := by
  unfold Audit.A3787.xi Audit.A3787s9.xi
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma div_pow_eq {m n r c : ℕ} (hn : n ≤ m) (hc : c < 2 ^ (m - n)) :
    (r * 2 ^ (m - n) + c) / 2 ^ m = r / 2 ^ n := by
  have hm' : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hm', mul_comm (2 ^ n) (2 ^ (m - n)), ← Nat.div_div_eq_div_mul,
    add_comm (r * 2 ^ (m - n)) c, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hc, zero_add]

private lemma mod_pow_eq {m n r c : ℕ} (hn : n ≤ m) (hc : c < 2 ^ (m - n)) :
    (r * 2 ^ (m - n) + c) % 2 ^ m = (r % 2 ^ n) * 2 ^ (m - n) + c := by
  have hm' : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hlt : (r % 2 ^ n) * 2 ^ (m - n) + c < 2 ^ m := by
    rw [hm']
    have hmod : r % 2 ^ n < 2 ^ n := Nat.mod_lt r (by positivity)
    nlinarith
  conv_lhs => rw [← Nat.div_add_mod r (2 ^ n)]
  have heq : (2 ^ n * (r / 2 ^ n) + r % 2 ^ n) * 2 ^ (m - n) + c =
      (r % 2 ^ n * 2 ^ (m - n) + c) + 2 ^ m * (r / 2 ^ n) := by
    rw [hm']; ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma fThm2_eq (q m : ℕ) (hm : 1 ≤ m) (vv : ℕ → ZMod q)
    (π₁ : ℕ → ℕ) (π₂ : Equiv.Perm (Fin m))
    (hπ : ∀ l ∈ Finset.Icc 1 m, π₁ l = Audit.A3787.permAt π₂ l)
    (x y : ℕ → ℕ) :
    Audit.A3787.fThm2 q m π₂ vv x y = Audit.A3787s9.fThm2 q m vv π₁ x y := by
  have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  have hsum : (∑ l ∈ Finset.Icc 1 (m - 1), (y (Audit.A3787.permAt π₂ l) : ZMod q) *
      (y (Audit.A3787.permAt π₂ (l + 1)) : ZMod q)) =
      ((∑ l ∈ Finset.Icc 1 (m - 1), y (π₁ l) * y (π₁ (l + 1)) : ℕ) : ZMod q) := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hl1 : l ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hl.1, by omega⟩
    have hl2 : l + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hπ l hl1, hπ (l + 1) hl2]
  unfold Audit.A3787.fThm2 Audit.A3787s9.fThm2 Audit.A3787.half
  rw [hsum, hπ m hm_mem]
  push_cast
  ring

private lemma aacf2_eq (L₁ L₂ : ℕ) (C₁ : Fin L₁ → Fin L₂ → ℂ) (C₂ : ℕ → ℕ → ℂ)
    (hC : ∀ (r : ℕ) (hr : r < L₁) (c : ℕ) (hc : c < L₂), C₁ ⟨r, hr⟩ ⟨c, hc⟩ = C₂ r c) (u₁ u₂ : ℤ) :
    Audit.A3787.aacf2 L₁ L₂ C₁ u₁ u₂ = Audit.A3787s9.aacf2 L₁ L₂ C₂ u₁ u₂ := by
  unfold Audit.A3787.aacf2 Audit.A3787s9.aacf2 Audit.A3787s9.accf2
  split_ifs with h1 h2 h3 h4
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hi hg
    have hi1 : i + u₁.toNat < L₁ := by omega
    have hg1 : g + u₂.toNat < L₂ := by omega
    have hi0 : i < L₁ := by omega
    have hg0 : g < L₂ := by omega
    simp [Audit.A3787.arrAt, hi1, hg1, hi0, hg0, hC]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hi hg
    have hi1 : i + u₁.toNat < L₁ := by omega
    have hg1 : g + (-u₂).toNat < L₂ := by omega
    have hi0 : i < L₁ := by omega
    have hg0 : g < L₂ := by omega
    simp [Audit.A3787.arrAt, hi1, hg1, hi0, hg0, hC]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hi hg
    have hi1 : i + (-u₁).toNat < L₁ := by omega
    have hg1 : g + u₂.toNat < L₂ := by omega
    have hi0 : i < L₁ := by omega
    have hg0 : g < L₂ := by omega
    simp [Audit.A3787.arrAt, hi1, hg1, hi0, hg0, hC]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hi hg
    have hi1 : i + (-u₁).toNat < L₁ := by omega
    have hg1 : g + (-u₂).toNat < L₂ := by omega
    have hi0 : i < L₁ := by omega
    have hg0 : g < L₂ := by omega
    simp [Audit.A3787.arrAt, hi1, hg1, hi0, hg0, hC]
  · rfl

private lemma isZCAP_iff (L₁ L₂ Z₁ Z₂ : ℕ) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    (C₁ D₁ : Fin L₁ → Fin L₂ → ℂ) (C₂ D₂ : ℕ → ℕ → ℂ)
    (hC : ∀ (r : ℕ) (hr : r < L₁) (c : ℕ) (hc : c < L₂), C₁ ⟨r, hr⟩ ⟨c, hc⟩ = C₂ r c)
    (hD : ∀ (r : ℕ) (hr : r < L₁) (c : ℕ) (hc : c < L₂), D₁ ⟨r, hr⟩ ⟨c, hc⟩ = D₂ r c) :
    Audit.A3787.IsZCAP L₁ L₂ Z₁ Z₂ C₁ D₁ ↔ Audit.A3787s9.IsZCAP L₁ L₂ Z₁ Z₂ C₂ D₂ := by
  unfold Audit.A3787.IsZCAP Audit.A3787s9.IsZCAP
  constructor
  · rintro ⟨h0, hne⟩ u₁ u₂ ⟨h1, h2, h3, h4⟩
    rw [← aacf2_eq L₁ L₂ C₁ C₂ hC, ← aacf2_eq L₁ L₂ D₁ D₂ hD]
    split_ifs with h00
    · rcases h00 with ⟨rfl, rfl⟩; rw [← mul_assoc]; exact h0
    · exact hne u₁ u₂ (abs_lt.mpr ⟨h1, h2⟩) (abs_lt.mpr ⟨h3, h4⟩) (fun h => h00 (Prod.mk.inj h))
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 0 ⟨by omega, by omega, by omega, by omega⟩
      simp only [and_self, ↓reduceIte] at h0
      rw [aacf2_eq L₁ L₂ C₁ C₂ hC, aacf2_eq L₁ L₂ D₁ D₂ hD, mul_assoc]
      exact h0
    · intro u₁ u₂ hu₁ hu₂ hne
      rw [abs_lt] at hu₁ hu₂
      have hu := h u₁ u₂ ⟨hu₁.1, hu₁.2, hu₂.1, hu₂.2⟩
      have hne' : ¬ (u₁ = 0 ∧ u₂ = 0) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp only [hne', ↓reduceIte] at hu
      rw [aacf2_eq L₁ L₂ C₁ C₂ hC, aacf2_eq L₁ L₂ D₁ D₂ hD]
      exact hu

private lemma accf_eq (L : ℕ) (A₁ : Fin L → ℂ) (A₂ : ℕ → ℂ)
    (hA : ∀ (i : ℕ) (hi : i < L), A₁ ⟨i, hi⟩ = A₂ i) (u : ℤ) :
    Audit.A3787.accf L A₁ A₁ u = Audit.A3787s9.aacf1 L A₂ u := by
  unfold Audit.A3787.accf Audit.A3787s9.aacf1 Audit.A3787s9.accf1
  split_ifs with h1 h2
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi1 : i + u.toNat < L := by omega
    have hi0 : i < L := by omega
    simp [Audit.A3787.seqAt, hi1, hi0, hA]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi1 : i + (-u).toNat < L := by omega
    have hi0 : i < L := by omega
    simp [Audit.A3787.seqAt, hi1, hi0, hA]
  · rfl

private lemma isZCP_iff (L Z : ℕ) (hZ : 0 < Z)
    (A₁ B₁ : Fin L → ℂ) (A₂ B₂ : ℕ → ℂ)
    (hA : ∀ (i : ℕ) (hi : i < L), A₁ ⟨i, hi⟩ = A₂ i)
    (hB : ∀ (i : ℕ) (hi : i < L), B₁ ⟨i, hi⟩ = B₂ i) :
    Audit.A3787.IsZCP L Z A₁ B₁ ↔ Audit.A3787s9.IsZCP L Z A₂ B₂ := by
  unfold Audit.A3787.IsZCP Audit.A3787s9.IsZCP
  constructor
  · rintro ⟨hZL, h0, hne⟩
    refine ⟨hZL, fun u ⟨hu1, hu2⟩ => ?_⟩
    rw [← accf_eq L A₁ A₂ hA, ← accf_eq L B₁ B₂ hB]
    split_ifs with hu0
    · subst hu0; exact h0
    · exact hne u hu1 hu2 hu0
  · rintro ⟨hZL, h⟩
    refine ⟨hZL, ?_, ?_⟩
    · have h0 := h 0 ⟨by omega, by omega⟩
      simp only [↓reduceIte] at h0
      rw [accf_eq L A₁ A₂ hA, accf_eq L B₁ B₂ hB]
      exact h0
    · intro u hu1 hu2 hne
      have hu := h u ⟨hu1, hu2⟩
      simp only [hne, ↓reduceIte] at hu
      rw [accf_eq L A₁ A₂ hA, accf_eq L B₁ B₂ hB]
      exact hu

private lemma sArr_eq (q m n : ℕ) (hm : 1 ≤ m) (hn : n ≤ m) (vv : ℕ → ZMod q)
    (π₁ : ℕ → ℕ) (π₂ : Equiv.Perm (Fin m))
    (hπ : ∀ l ∈ Finset.Icc 1 m, π₁ l = Audit.A3787.permAt π₂ l)
    (r c : ℕ) (hc : c < 2 ^ (m - n)) :
    Audit.A3787.fFlat q m π₂ vv (r * 2 ^ (m - n) + c) = Audit.A3787s9.sArr q m n vv π₁ r c := by
  unfold Audit.A3787.fFlat Audit.A3787s9.sArr
  rw [div_pow_eq hn hc, mod_pow_eq hn hc]
  exact fThm2_eq q m hm vv π₁ π₂ hπ _ _

private lemma tArr_eq (q m n : ℕ) (hm : 1 ≤ m) (hn : n ≤ m) (vv : ℕ → ZMod q)
    (π₁ : ℕ → ℕ) (π₂ : Equiv.Perm (Fin m))
    (hπ : ∀ l ∈ Finset.Icc 1 m, π₁ l = Audit.A3787.permAt π₂ l)
    (r c : ℕ) (hc : c < 2 ^ (m - n)) :
    Audit.A3787.tFlat q m π₂ vv (r * 2 ^ (m - n) + c) = Audit.A3787s9.tArr q m n vv π₁ r c := by
  unfold Audit.A3787.tFlat Audit.A3787s9.tArr Audit.A3787.half
  rw [sArr_eq q m n hm hn vv π₁ π₂ hπ r c hc, mod_pow_eq hn hc,
    hπ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]
  rfl

theorem solution : Audit.A3787.claim_9 ↔ Audit.A3787s9.claim_1 := by
  constructor
  · intro H q hq hqe m hm π hπ hπinj v k hk n hn
    let f : Fin m → Fin m := fun l =>
      ⟨π (l.val + 1) - 1, by
        have := hπ (l.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [Finset.mem_Icc] at this
        omega⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hab' : π (a.val + 1) - 1 = π (b.val + 1) - 1 := congrArg Fin.val hab
      have ha := hπ (a.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hb := hπ (b.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Finset.mem_Icc] at ha hb
      have heq : π (a.val + 1) = π (b.val + 1) := by omega
      have hidx := hπinj (a.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (b.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) heq
      exact Fin.ext (by omega)
    let π₂ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hπeq : ∀ l ∈ Finset.Icc 1 m, π l = Audit.A3787.permAt π₂ l := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      unfold Audit.A3787.permAt
      have hl' : l - 1 < m := by omega
      simp only [hl', ↓reduceDIte]
      have hval : (π₂ ⟨l - 1, hl'⟩).val = π (l - 1 + 1) - 1 := rfl
      have hl_mem := hπ l (Finset.mem_Icc.mpr hl)
      rw [Finset.mem_Icc] at hl_mem
      have hl1 : l - 1 + 1 = l := by omega
      rw [hval, hl1]
      omega
    obtain ⟨hzcap, hzcp⟩ := H q m hq hqe hm π₂ v
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · refine (isZCAP_iff (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
        (by positivity) (by positivity) _ _ _ _ ?_ ?_).mp (hzcap n hn)
      · intro r _ c hc
        rw [xi_eq, Audit.A3787s9.zarray, sArr_eq q m n hm hn v π π₂ hπeq r c hc]
      · intro r _ c hc
        rw [xi_eq, Audit.A3787s9.zarray, tArr_eq q m n hm hn v π π₂ hπeq r c hc]
    · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    · have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
      have h2mn : (2 : ℚ) ^ (m - n) ≠ 0 := by positivity
      field_simp
      norm_num
    · intro hnm
      subst hnm
      refine (isZCP_iff (14 * 2 ^ n) (12 * 2 ^ n) (by positivity) _ _ _ _ ?_ ?_).mp hzcp
      · intro i _
        have hs := sArr_eq q n n hm le_rfl v π π₂ hπeq i 0 (by simp)
        simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at hs
        rw [xi_eq, Audit.A3787s9.zseq, hs]
      · intro i _
        have ht := tArr_eq q n n hm le_rfl v π π₂ hπeq i 0 (by simp)
        simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at ht
        rw [xi_eq, Audit.A3787s9.zseq, ht]
  · intro H q m hq hqe hm π vv
    let π₁ : ℕ → ℕ := fun l => Audit.A3787.permAt π l
    have hπ : ∀ l ∈ Finset.Icc 1 m, π₁ l ∈ Finset.Icc 1 m := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      unfold π₁ Audit.A3787.permAt
      have hl' : l - 1 < m := by omega
      simp only [hl', ↓reduceDIte, Finset.mem_Icc]
      exact ⟨by omega, (π ⟨l - 1, hl'⟩).isLt⟩
    have hπinj : ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, π₁ a = π₁ b → a = b := by
      intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      unfold π₁ Audit.A3787.permAt at hab
      have ha' : a - 1 < m := by omega
      have hb' : b - 1 < m := by omega
      simp only [ha', hb', ↓reduceDIte] at hab
      have hval : (π ⟨a - 1, ha'⟩).val = (π ⟨b - 1, hb'⟩).val := by omega
      have hfin : (⟨a - 1, ha'⟩ : Fin m) = ⟨b - 1, hb'⟩ := π.injective (Fin.ext hval)
      have hsub : a - 1 = b - 1 := congrArg Fin.val hfin
      omega
    have hπeq : ∀ l ∈ Finset.Icc 1 m, π₁ l = Audit.A3787.permAt π l := fun _ _ => rfl
    constructor
    · intro n hn
      obtain ⟨hzcap, _, _, _, _, _⟩ := H q hq hqe m hm π₁ hπ hπinj vv 1 ⟨le_rfl, by norm_num⟩ n hn
      refine (isZCAP_iff (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
        (by positivity) (by positivity) _ _ _ _ ?_ ?_).mpr hzcap
      · intro r _ c hc
        rw [xi_eq, Audit.A3787s9.zarray, sArr_eq q m n hm hn vv π₁ π hπeq r c hc]
      · intro r _ c hc
        rw [xi_eq, Audit.A3787s9.zarray, tArr_eq q m n hm hn vv π₁ π hπeq r c hc]
    · obtain ⟨_, _, _, _, _, hzcp⟩ := H q hq hqe m hm π₁ hπ hπinj vv 1 ⟨le_rfl, by norm_num⟩ m le_rfl
      refine (isZCP_iff (14 * 2 ^ m) (12 * 2 ^ m) (by positivity) _ _ _ _ ?_ ?_).mpr (hzcp rfl)
      · intro i _
        have hs := sArr_eq q m m hm le_rfl vv π₁ π hπeq i 0 (by simp)
        simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at hs
        rw [xi_eq, Audit.A3787s9.zseq, hs]
      · intro i _
        have ht := tArr_eq q m m hm le_rfl vv π₁ π hπeq i 0 (by simp)
        simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at ht
        rw [xi_eq, Audit.A3787s9.zseq, ht]

end Sub.S3787s9
