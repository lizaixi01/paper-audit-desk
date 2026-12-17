import Mathlib
import Audit.A1633
import Audit.A1633s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1633s3

private theorem uniform_agrees {K : Type} [Field K] [Fintype K] (f : K → K) :
    Audit.A1633s3.diff_uniformity f = Audit.A1633.diffUniformity f := by
  classical
  unfold Audit.A1633s3.diff_uniformity Audit.A1633.diffUniformity
  rw [Finset.sup_product_left]
  rfl

private theorem count_agrees {K : Type} [Field K] [Fintype K] (f : K → K) (i : ℕ) :
    Audit.A1633s3.omega_bar f i = Audit.A1633.diffSpecPowerCount f i := rfl

private theorem half_sub (q a : ℕ) (ha : a ≤ q) (he : q % 2 = a % 2) :
    (((q - a) / 2 : ℕ) : ℚ) = ((q : ℚ) - a) / 2 := by
  have hn : q = a + 2 * ((q - a) / 2) := by omega
  have hq : (q : ℚ) = (a : ℚ) + 2 * (((q - a) / 2 : ℕ) : ℚ) := by exact_mod_cast hn
  linarith

private theorem half_add (q : ℕ) (ho : q % 2 = 1) :
    (((q + 1) / 2 : ℕ) : ℚ) = ((q : ℚ) + 1) / 2 := by
  have hn : q + 1 = 2 * ((q + 1) / 2) := by omega
  have hq : (q : ℚ) + 1 = 2 * (((q + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hn
  linarith

private theorem list_three {K : Type} [Field K] [Fintype K] (f : K → K) (n : ℕ)
    (hq : 3 ≤ 3 ^ n) (hu : Audit.A1633.diffUniformity f = 3) :
    Audit.A1633s3.diff_spectrum_power f = [(3 ^ n - 1) / 2, 0, (3 ^ n - 3) / 2, 1] ↔
    (Audit.A1633.diffSpecPowerCount f 0 : ℚ) = ((3 ^ n : ℚ) - 1) / 2 ∧
      Audit.A1633.diffSpecPowerCount f 1 = 0 ∧
      (Audit.A1633.diffSpecPowerCount f 2 : ℚ) = ((3 ^ n : ℚ) - 3) / 2 ∧
      Audit.A1633.diffSpecPowerCount f 3 = 1 := by
  have ho : (3 ^ n : ℕ) % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow)
  have H1 : (((3 ^ n - 1) / 2 : ℕ) : ℚ) = ((3 ^ n : ℚ) - 1) / 2 := by
    simpa using half_sub (3 ^ n) 1 (by omega) ho
  have H3 : (((3 ^ n - 3) / 2 : ℕ) : ℚ) = ((3 ^ n : ℚ) - 3) / 2 := by
    simpa using half_sub (3 ^ n) 3 hq ho
  rw [← H1, ← H3]
  unfold Audit.A1633s3.diff_spectrum_power
  rw [uniform_agrees, hu]
  change [Audit.A1633s3.omega_bar f 0, Audit.A1633s3.omega_bar f 1,
    Audit.A1633s3.omega_bar f 2, Audit.A1633s3.omega_bar f 3] = _ ↔ _
  simp only [count_agrees, List.cons.injEq, Nat.cast_inj, and_true]

private theorem list_two {K : Type} [Field K] [Fintype K] (f : K → K) (q : ℕ)
    (hq : 3 ≤ q) (ho : q % 2 = 1) (hu : Audit.A1633.diffUniformity f = 2) :
    Audit.A1633s3.diff_spectrum_power f = [(q - 1) / 2, 1, (q - 1) / 2] ↔
    (Audit.A1633.diffSpecPowerCount f 0 : ℚ) = ((q : ℚ) - 1) / 2 ∧
      Audit.A1633.diffSpecPowerCount f 1 = 1 ∧
      (Audit.A1633.diffSpecPowerCount f 2 : ℚ) = ((q : ℚ) - 1) / 2 := by
  have H : (((q - 1) / 2 : ℕ) : ℚ) = ((q : ℚ) - 1) / 2 := by
    simpa using half_sub q 1 (by omega) ho
  rw [← H]
  unfold Audit.A1633s3.diff_spectrum_power
  rw [uniform_agrees, hu]
  change [Audit.A1633s3.omega_bar f 0, Audit.A1633s3.omega_bar f 1, Audit.A1633s3.omega_bar f 2] =
    _ ↔ _
  simp only [count_agrees, List.cons.injEq, Nat.cast_inj, and_true]

private theorem list_four {K : Type} [Field K] [Fintype K] (f : K → K) (q : ℕ)
    (hq : 5 ≤ q) (ho : q % 2 = 1) (hu : Audit.A1633.diffUniformity f = 4) :
    Audit.A1633s3.diff_spectrum_power f = [(q + 1) / 2, 1, (q - 5) / 2, 0, 1] ↔
    (Audit.A1633.diffSpecPowerCount f 0 : ℚ) = ((q : ℚ) + 1) / 2 ∧
      Audit.A1633.diffSpecPowerCount f 1 = 1 ∧
      (Audit.A1633.diffSpecPowerCount f 2 : ℚ) = ((q : ℚ) - 5) / 2 ∧
      Audit.A1633.diffSpecPowerCount f 3 = 0 ∧ Audit.A1633.diffSpecPowerCount f 4 = 1 := by
  have H : (((q - 5) / 2 : ℕ) : ℚ) = ((q : ℚ) - 5) / 2 := by
    simpa using half_sub q 5 hq ho
  rw [← half_add q ho, ← H]
  unfold Audit.A1633s3.diff_spectrum_power
  rw [uniform_agrees, hu]
  change [Audit.A1633s3.omega_bar f 0, Audit.A1633s3.omega_bar f 1,
    Audit.A1633s3.omega_bar f 2, Audit.A1633s3.omega_bar f 3, Audit.A1633s3.omega_bar f 4] = _ ↔ _
  simp only [count_agrees, List.cons.injEq, Nat.cast_inj, and_true]

private theorem pow_ge_three {p n : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hn : 0 < n) :
    3 ≤ p ^ n := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have hm : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  simpa using hp3.trans (show p ≤ p ^ n by simpa using hm)

theorem solution : Audit.A1633.claim_3 ↔ Audit.A1633s3.claim_1 := by
  unfold Audit.A1633.claim_3 Audit.A1633s3.claim_1
  constructor
  · intro h p n hp ho hn K hK hfin hcard
    let f : K → K := fun x => x ^ (p ^ n - 2)
    have hq := pow_ge_three hp ho hn
    have hodd : p ^ n % 2 = 1 := Nat.odd_iff.mp ho.pow
    obtain ⟨h3, h2, h4⟩ := h K p n hp ho hn hcard
    refine ⟨fun z => (uniform_agrees f).trans (h3 z).1,
      fun z => (uniform_agrees f).trans (h2 z).1,
      fun z => (uniform_agrees f).trans (h4 z).1, ?_, ?_, ?_⟩
    · intro z
      subst p
      exact (list_three f n hq (h3 rfl).1).2 (h3 rfl).2
    · intro z
      exact (list_two f (p ^ n) hq hodd (h2 z).1).2 (by simpa only [Nat.cast_pow] using (h2 z).2)
    · intro z
      exact (list_four f (p ^ n) (by omega) hodd (h4 z).1).2 (by simpa only [Nat.cast_pow] using (h4 z).2)
  · intro h K hK hfin p n hp ho hn hcard
    let f : K → K := fun x => x ^ (p ^ n - 2)
    have hq := pow_ge_three hp ho hn
    have hodd : p ^ n % 2 = 1 := Nat.odd_iff.mp ho.pow
    obtain ⟨u3, u2, u4, h3, h2, h4⟩ := h p n hp ho hn K hcard
    refine ⟨?_, ?_, ?_⟩
    · intro z
      subst p
      have hu := (uniform_agrees f).symm.trans (u3 rfl)
      exact ⟨hu, (list_three f n hq hu).1 (h3 rfl)⟩
    · intro z
      have hu := (uniform_agrees f).symm.trans (u2 z)
      refine ⟨hu, ?_⟩
      simpa only [Nat.cast_pow] using (list_two f (p ^ n) hq hodd hu).1 (h2 z)
    · intro z
      have hu := (uniform_agrees f).symm.trans (u4 z)
      refine ⟨hu, ?_⟩
      simpa only [Nat.cast_pow] using (list_four f (p ^ n) (by omega) hodd hu).1 (h4 z)

end Sub.S1633s3
