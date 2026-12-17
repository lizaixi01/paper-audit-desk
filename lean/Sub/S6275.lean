import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6275

open Audit.A4247

theorem prove_claim_5 : Audit.A4247.claim_5 := by
  intro n
  refine ⟨3 * (n : ℝ) + 1, by positivity, ?_⟩
  intro G _ _ A B K hA hB hK s
  classical
  letI := Finset.addCommMonoid (α := G)
  letI := Finset.sub (α := G)
  change ((A + B).card : ℝ) ≤ K * min (A.card : ℝ) (B.card : ℝ) at hK
  have hAc : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hA)
  have hBc : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hB)
  obtain ⟨b0, hb0⟩ := hB
  have hAsub : A.image (fun a => a + b0) ⊆ auditAdd A B := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact Finset.mem_image.mpr ⟨(a, b0), Finset.mem_product.mpr ⟨ha, hb0⟩, rfl⟩
  have hAcard_le : A.card ≤ (auditAdd A B).card := by
    calc A.card = (A.image (fun a => a + b0)).card :=
          (Finset.card_image_of_injective A (add_left_injective b0)).symm
      _ ≤ (auditAdd A B).card := Finset.card_le_card hAsub
  have hAle : (A.card : ℝ) ≤ ((auditAdd A B).card : ℝ) := by exact_mod_cast hAcard_le
  have hA_le_AB : (A.card : ℝ) ≤ ((A + B).card : ℝ) := by
    change (A.card : ℝ) ≤ ((auditAdd A B).card : ℝ)
    exact hAle
  have hminpos : 0 < min (A.card : ℝ) (B.card : ℝ) := lt_min hAc hBc
  have hKpos : 0 < K := by
    by_contra h
    push_neg at h
    have hprod : 0 < K * min (A.card : ℝ) (B.card : ℝ) := lt_of_lt_of_le hAc (le_trans hA_le_AB hK)
    have hnonpos : K * min (A.card : ℝ) (B.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hminpos)
    linarith
  have hAleKA : (A.card : ℝ) ≤ K * (A.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (min_le_left (A.card : ℝ) (B.card : ℝ)) (le_of_lt hKpos)
    linarith
  have hK1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) * (A.card : ℝ) ≤ K * (A.card : ℝ) := by linarith
    simpa using le_of_mul_le_mul_right h1 hAc
  have hAleKB : (A.card : ℝ) ≤ K * (B.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right (A.card : ℝ) (B.card : ℝ)) (le_of_lt hKpos)
    linarith
  have hABK : ((A + B).card : ℝ) ≤ K * (A.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (min_le_left (A.card : ℝ) (B.card : ℝ)) (le_of_lt hKpos)
    linarith
  have hRuz : ((A + A).card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) * ((B + A).card : ℝ) := by
    exact_mod_cast Finset.ruzsa_triangle_inequality_add_add_add A B A
  have hBA : ((B + A).card : ℝ) = ((A + B).card : ℝ) := by rw [add_comm]
  have hRuz' : ((A + A).card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) * ((A + B).card : ℝ) := by
    rw [hBA] at hRuz
    exact hRuz
  have hsq : ((A + B).card : ℝ) * ((A + B).card : ℝ) ≤
      (K * (A.card : ℝ)) * (K * (A.card : ℝ)) := by
    exact mul_le_mul hABK hABK (by positivity) (by positivity)
  have hAAaux : ((A + A).card : ℝ) * (B.card : ℝ) ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
    le_trans hRuz' hsq
  have hKey : (K * (A.card : ℝ)) * (K * (A.card : ℝ)) ≤ (K ^ 3 * (A.card : ℝ)) * (B.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hAleKB (by positivity : (0 : ℝ) ≤ K ^ 2 * (A.card : ℝ))
    have hL : (K * (A.card : ℝ)) * (K * (A.card : ℝ)) = (K ^ 2 * (A.card : ℝ)) * (A.card : ℝ) := by ring
    have hR : (K ^ 3 * (A.card : ℝ)) * (B.card : ℝ) = (K ^ 2 * (A.card : ℝ)) * (K * (B.card : ℝ)) := by ring
    rw [hL, hR]
    exact hm
  have hAA : ((A + A).card : ℝ) ≤ K ^ 3 * (A.card : ℝ) := by
    have hcomb : ((A + A).card : ℝ) * (B.card : ℝ) ≤ (K ^ 3 * (A.card : ℝ)) * (B.card : ℝ) :=
      le_trans hAAaux hKey
    exact le_of_mul_le_mul_right hcomb hBc
  let t : Finset (Fin n) := Finset.univ.filter (fun i => s i = true)
  let u : Finset (Fin n) := Finset.univ.filter (fun i => s i = false)
  let p : ℕ := t.card
  let q : ℕ := u.card
  have hu_eq : Finset.univ.filter (fun i : Fin n => ¬ (s i = true)) = u := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
    cases s i <;> simp
  have hpq : p + q = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => s i = true)
    rw [hu_eq] at h
    simpa [p, q, t] using h
  have hmem : ∀ (r : Finset (Fin n)) (g : Fin n → G), (∀ i ∈ r, g i ∈ A) →
      ∑ i ∈ r, g i ∈ r.card • A := by
    intro r
    induction r using Finset.induction_on with
    | empty =>
        intro g hg
        simp [zero_nsmul]
    | insert a r ha ih =>
        intro g hg
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have hga : g a ∈ A := hg a (Finset.mem_insert_self a r)
        have hgr : ∑ i ∈ r, g i ∈ r.card • A :=
          ih g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        rw [succ_nsmul]
        have hm : ∑ i ∈ r, g i + g a ∈ r.card • A + A :=
          Finset.mem_add.mpr ⟨∑ i ∈ r, g i, hgr, g a, hga, rfl⟩
        rw [add_comm (g a)]
        exact hm
  have hsubset : auditAddComb A n s ⊆ p • A - q • A := by
    intro y hy
    rw [auditAddComb, Finset.mem_image] at hy
    obtain ⟨f, hf, rfl⟩ := hy
    rw [Fintype.mem_piFinset] at hf
    have hfA : ∀ i, f i ∈ A := fun i => hf i
    have hx : ∑ i ∈ t, f i ∈ p • A := hmem t f (fun i _ => hfA i)
    have hz : ∑ i ∈ u, f i ∈ q • A := hmem u f (fun i _ => hfA i)
    have hsum_eq : (∑ i : Fin n, if s i then f i else -f i) = (∑ i ∈ t, f i) - (∑ i ∈ u, f i) := by
      have hite := Finset.sum_ite (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => s i = true) (f := f) (g := fun i => -f i)
      rw [hu_eq, Finset.sum_neg_distrib] at hite
      simpa [t, sub_eq_add_neg] using hite
    exact Finset.mem_sub.mpr ⟨∑ i ∈ t, f i, hx, ∑ i ∈ u, f i, hz, hsum_eq.symm⟩
  have hcard_le : (auditAddComb A n s).card ≤ (p • A - q • A).card :=
    Finset.card_le_card hsubset
  have hcard_leR : ((auditAddComb A n s).card : ℝ) ≤ ((p • A - q • A).card : ℝ) := by
    exact_mod_cast hcard_le
  have hPR := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add (A := A) hA (B := A) p q
  have hPRr : ((p • A - q • A).card : ℝ) ≤
      (((A + A).card : ℝ) / (A.card : ℝ)) ^ (p + q) * (A.card : ℝ) := by
    have hPR' : (((p • A - q • A).card : ℚ≥0) : ℝ) ≤
        (((((A + A).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (p + q) * (A.card : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast hPR
    push_cast at hPR'
    exact hPR'
  have hratio : ((A + A).card : ℝ) / (A.card : ℝ) ≤ K ^ 3 := by
    exact (div_le_iff₀ hAc).mpr hAA
  have hr_nonneg : 0 ≤ ((A + A).card : ℝ) / (A.card : ℝ) := by positivity
  have hpow : (((A + A).card : ℝ) / (A.card : ℝ)) ^ (p + q) ≤ (K ^ 3) ^ n := by
    rw [hpq]
    exact pow_le_pow_left₀ hr_nonneg hratio n
  have hPRn : ((p • A - q • A).card : ℝ) ≤ (K ^ 3) ^ n * (A.card : ℝ) := by
    calc
      ((p • A - q • A).card : ℝ) ≤ (((A + A).card : ℝ) / (A.card : ℝ)) ^ (p + q) * (A.card : ℝ) := hPRr
      _ ≤ (K ^ 3) ^ n * (A.card : ℝ) := mul_le_mul_of_nonneg_right hpow (le_of_lt hAc)
  have hle1 : ((auditAddComb A n s).card : ℝ) ≤ (K ^ 3) ^ n * (A.card : ℝ) :=
    le_trans hcard_leR hPRn
  have hKnonneg : 0 ≤ K := le_of_lt hKpos
  have hnat : (K ^ 3) ^ n = K ^ (3 * (n : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  have hC1 : (3 * (n : ℝ)) ≤ 3 * (n : ℝ) + 1 := by linarith
  have hrpow_le : K ^ (3 * (n : ℝ)) ≤ K ^ (3 * (n : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_le hK1 hC1
  have hCge1 : (1 : ℝ) ≤ 3 * (n : ℝ) + 1 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hKrpos : 0 < K ^ (3 * (n : ℝ) + 1) := Real.rpow_pos_of_pos hKpos _
  have hmult : K ^ (3 * (n : ℝ)) ≤ (3 * (n : ℝ) + 1) * K ^ (3 * (n : ℝ) + 1) := by
    have hm := mul_le_mul_of_nonneg_right hCge1 (le_of_lt hKrpos)
    have hm' : (1 : ℝ) * K ^ (3 * (n : ℝ) + 1) ≤ (3 * (n : ℝ) + 1) * K ^ (3 * (n : ℝ) + 1) := hm
    rw [one_mul] at hm'
    exact le_trans hrpow_le hm'
  calc
    ((auditAddComb A n s).card : ℝ) ≤ (K ^ 3) ^ n * (A.card : ℝ) := hle1
    _ = K ^ (3 * (n : ℝ)) * (A.card : ℝ) := by rw [hnat]
    _ ≤ ((3 * (n : ℝ) + 1) * K ^ (3 * (n : ℝ) + 1)) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hmult (le_of_lt hAc)
    _ = (3 * (n : ℝ) + 1) * K ^ (3 * (n : ℝ) + 1) * (A.card : ℝ) := by ring

end Sub.S6275
