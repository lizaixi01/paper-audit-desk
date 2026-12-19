import Mathlib
import Audit.A7099

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7867

open Audit.A7099
open scoped Classical

lemma p1803_wt_eq_sum {F : Type} [Field F] {n : ℕ} (v : Fin n → F) :
    vecWt v = ∑ i : Fin n, if v i = 0 then 0 else 1 := by
  unfold vecWt
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i = 0 <;> simp [h]

lemma p1803_sum_indicator {F : Type} [Field F] [Fintype F] (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∑ c ∈ (Finset.univ.erase (0 : F)), (if x + c * y = 0 then (0 : ℤ) else 1)
      = (Fintype.card F : ℤ) - 2 := by
  have hsol : ∀ c : F, x + c * y = 0 ↔ c = -(x * y⁻¹) := by
    intro c
    constructor
    · intro hc
      have h1 : c * y = -x := by linear_combination hc
      have h2 := congrArg (fun z => z * y⁻¹) h1
      simp only [mul_assoc, mul_inv_cancel₀ hy, mul_one] at h2
      simpa only [neg_mul] using h2
    · rintro rfl
      field_simp
      ring
  have hne : -(x * y⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hx (inv_ne_zero hy))
  have hcard : ((Finset.univ.erase (0 : F)).filter (fun c => x + c * y = 0)).card = 1 := by
    have hset : (Finset.univ.erase (0 : F)).filter (fun c => x + c * y = 0) = {-(x * y⁻¹)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hc⟩
        exact (hsol c).mp hc
      · intro hc
        refine ⟨⟨?_, trivial⟩, (hsol c).mpr hc⟩
        rw [hc]
        exact hne
    rw [hset, Finset.card_singleton]
  have h1 : ∑ c ∈ (Finset.univ.erase (0 : F)), (if x + c * y = 0 then (0 : ℤ) else 1)
      = ∑ c ∈ (Finset.univ.erase (0 : F)), (1 - (if x + c * y = 0 then (1 : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : x + c * y = 0 <;> simp [h]
  rw [h1, Finset.sum_sub_distrib]
  have h2 : ∑ c ∈ (Finset.univ.erase (0 : F)), (if x + c * y = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_boole, hcard]
    norm_num
  have h3 : ∑ c ∈ (Finset.univ.erase (0 : F)), (1 : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    have hq : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
    simp only [Int.nsmul_eq_mul, Nat.cast_one, mul_one, Nat.cast_sub hq]
  rw [h2, h3]
  ring

lemma p1803_sum_erase_wt {F : Type} [Field F] [Fintype F] {n : ℕ} (a b : Fin n → F)
    (hsub : ∀ i, b i ≠ 0 → a i ≠ 0) :
    ∑ c ∈ (Finset.univ.erase (0 : F)), ((vecWt (a + c • b) : ℕ) : ℤ)
      = ((Fintype.card F : ℤ) - 1) * ((vecWt a : ℕ) : ℤ) - ((vecWt b : ℕ) : ℤ) := by
  have hQ : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
  calc ∑ c ∈ (Finset.univ.erase (0 : F)), ((vecWt (a + c • b) : ℕ) : ℤ)
      = ∑ c ∈ (Finset.univ.erase (0 : F)), ∑ i : Fin n,
          (if (a + c • b) i = 0 then (0 : ℤ) else 1) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [p1803_wt_eq_sum]
        push_cast
        rfl
    _ = ∑ i : Fin n, ∑ c ∈ (Finset.univ.erase (0 : F)),
          (if (a + c • b) i = 0 then (0 : ℤ) else 1) := Finset.sum_comm
    _ = ∑ i : Fin n, (((if a i = 0 then (0 : ℤ) else 1) * ((Fintype.card F : ℤ) - 1))
          - (if b i = 0 then (0 : ℤ) else 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hb : b i = 0
        · have hconst : ∀ c : F, (if (a + c • b) i = 0 then (0 : ℤ) else 1)
              = (if a i = 0 then (0 : ℤ) else 1) := by
            intro c
            have h0 : (a + c • b) i = a i := by simp [hb]
            rw [h0]
          rw [Finset.sum_congr rfl (fun c _ => hconst c), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
          have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
            rw [Nat.cast_sub hQ, Nat.cast_one]
          rw [Int.nsmul_eq_mul, hcast, hb]
          by_cases ha : a i = 0 <;> simp [ha]
        · have hx : a i ≠ 0 := hsub i hb
          have h0 : ∀ c : F, (a + c • b) i = a i + c * b i := by
            intro c
            simp
          rw [Finset.sum_congr rfl (fun c _ => by rw [h0 c]), p1803_sum_indicator (a i) (b i) hx hb]
          rw [if_neg hb]
          have h1 : (if a i = 0 then (0 : ℤ) else 1) = 1 := by simp [hx]
          rw [h1]
          ring
    _ = ((Fintype.card F : ℤ) - 1) * ((vecWt a : ℕ) : ℤ) - ((vecWt b : ℕ) : ℤ) := by
        rw [Finset.sum_sub_distrib]
        have hA : ∑ i : Fin n, (if a i = 0 then (0 : ℤ) else 1) = ((vecWt a : ℕ) : ℤ) := by
          rw [p1803_wt_eq_sum]
          push_cast
          rfl
        have hB : ∑ i : Fin n, (if b i = 0 then (0 : ℤ) else 1) = ((vecWt b : ℕ) : ℤ) := by
          rw [p1803_wt_eq_sum]
          push_cast
          rfl
        have hF : ∑ i : Fin n, (if a i = 0 then (0 : ℤ) else 1) * ((Fintype.card F : ℤ) - 1)
            = ((vecWt a : ℕ) : ℤ) * ((Fintype.card F : ℤ) - 1) := by
          rw [← Finset.sum_mul, hA]
        rw [hF, hB]
        ring

lemma p1803_wt_pos {F : Type} [Field F] {n : ℕ} {v : Fin n → F} (hv : v ≠ 0) : 0 < vecWt v := by
  unfold vecWt
  rw [Finset.card_pos]
  have h : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simp [hi]⟩

theorem prove_claim_1 : Audit.A7099.claim_1 := by
  rw [Audit.A7099.claim_1]
  intro F _ _ n C wmin wmax hmin hmax hratio u hu v hv hcover
  rw [IsMinWeight] at hmin
  rw [IsMaxWeight] at hmax
  obtain ⟨⟨c0, hc0, hc0ne, hc0wt⟩, hminle⟩ := hmin
  obtain ⟨⟨d0, hd0, hd0ne, hd0wt⟩, hmaxle⟩ := hmax
  have hwmax : 0 < wmax := by
    rw [← hd0wt]
    exact p1803_wt_pos hd0ne
  have hQ : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
  by_cases hv0 : v = 0
  · exact ⟨0, by rw [hv0, zero_smul]⟩
  by_cases hu0 : u = 0
  · exfalso
    have hvz : v = 0 := by
      ext i
      by_contra hi
      have h := hcover i hi
      rw [hu0] at h
      exact h rfl
    exact hv0 hvz
  by_cases hmul : ∃ a : F, v = a • u
  · exact hmul
  exfalso
  have hsum := p1803_sum_erase_wt u v hcover
  have hterm : ∀ c ∈ Finset.univ.erase (0 : F), (wmin : ℤ) ≤ ((vecWt (u + c • v) : ℕ) : ℤ) := by
    intro c hc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    have hne : u + c • v ≠ 0 := by
      intro hzero
      apply hmul
      have h2 : (-c) • v = u := by
        rw [neg_smul]
        exact (eq_neg_of_add_eq_zero_left hzero).symm
      refine ⟨-c⁻¹, ?_⟩
      calc v = (-c)⁻¹ • ((-c) • v) := by
              rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul]
        _ = (-c)⁻¹ • u := by rw [h2]
        _ = -c⁻¹ • u := by rw [neg_inv]
    have hle := hminle (u + c • v) (C.add_mem hu (C.smul_mem c hv)) hne
    exact_mod_cast hle
  have hlow : ((Fintype.card F : ℤ) - 1) * (wmin : ℤ)
      ≤ ∑ c ∈ Finset.univ.erase (0 : F), ((vecWt (u + c • v) : ℕ) : ℤ) := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
      Int.nsmul_eq_mul, Nat.cast_sub hQ, Nat.cast_one] at h
    exact h
  have hu_le : ((vecWt u : ℕ) : ℤ) ≤ (wmax : ℤ) := by exact_mod_cast hmaxle u hu hu0
  have hv_ge : (wmin : ℤ) ≤ ((vecWt v : ℕ) : ℤ) := by exact_mod_cast hminle v hv hv0
  have hkey : (Fintype.card F : ℤ) * (wmin : ℤ) ≤ ((Fintype.card F : ℤ) - 1) * (wmax : ℤ) := by
    have hq1 : (0 : ℤ) ≤ (Fintype.card F : ℤ) - 1 := by
      have h1 : (1 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hQ
      linarith
    have hstep := mul_le_mul_of_nonneg_left hu_le hq1
    calc (Fintype.card F : ℤ) * (wmin : ℤ)
        = ((Fintype.card F : ℤ) - 1) * (wmin : ℤ) + (wmin : ℤ) := by ring
      _ ≤ (∑ c ∈ Finset.univ.erase (0 : F), ((vecWt (u + c • v) : ℕ) : ℤ)) + (wmin : ℤ) := by linarith
      _ = ((Fintype.card F : ℤ) - 1) * ((vecWt u : ℕ) : ℤ) - ((vecWt v : ℕ) : ℤ) + (wmin : ℤ) := by
            rw [hsum]
      _ ≤ ((Fintype.card F : ℤ) - 1) * (wmax : ℤ) - (wmin : ℤ) + (wmin : ℤ) := by linarith
      _ = ((Fintype.card F : ℤ) - 1) * (wmax : ℤ) := by ring
  have hstrict : ((Fintype.card F : ℤ) - 1) * (wmax : ℤ) < (Fintype.card F : ℤ) * (wmin : ℤ) := by
    have hq0 : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast hQ
    have hw0 : (0 : ℚ) < (wmax : ℚ) := by exact_mod_cast hwmax
    have h2 : ((Fintype.card F : ℚ) - 1) / (Fintype.card F : ℚ) < (wmin : ℚ) / (wmax : ℚ) := hratio
    rw [Rat.div_lt_iff hq0] at h2
    have h3 := mul_lt_mul_of_pos_right h2 hw0
    have h4 : ((wmin : ℚ) / (wmax : ℚ) * (Fintype.card F : ℚ)) * (wmax : ℚ)
        = (wmin : ℚ) * (Fintype.card F : ℚ) := by
      field_simp
    rw [h4] at h3
    have h5 : ((Fintype.card F : ℤ) - 1) * (wmax : ℤ) < (wmin : ℤ) * (Fintype.card F : ℤ) := by
      exact_mod_cast h3
    linarith [h5]
  linarith

lemma p1803_add_smul_ne_zero {F : Type} [Field F] {n : ℕ} {u v : Fin n → F}
    (hmul : ¬ ∃ a : F, v = a • u) {c : F} (hc : c ≠ 0) : u + c • v ≠ 0 := by
  intro hzero
  apply hmul
  have h2 : (-c) • v = u := by
    rw [neg_smul]
    exact (eq_neg_of_add_eq_zero_left hzero).symm
  refine ⟨-c⁻¹, ?_⟩
  calc v = (-c)⁻¹ • ((-c) • v) := by
          rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc), one_smul]
    _ = (-c)⁻¹ • u := by rw [h2]
    _ = -c⁻¹ • u := by rw [neg_inv]

theorem prove_claim_3 : Audit.A7099.claim_3 := by
  rw [Audit.A7099.claim_3]
  intro F _ _ n C w1 w2 hw1 h12 h2n hall hocc1 hocc2 hj u hu v hv hcover
  have hQ : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
  by_cases hv0 : v = 0
  · exact ⟨0, by rw [hv0, zero_smul]⟩
  by_cases hu0 : u = 0
  · exfalso
    have hvz : v = 0 := by
      ext i
      by_contra hi
      have h := hcover i hi
      rw [hu0] at h
      exact h rfl
    exact hv0 hvz
  by_cases hmul : ∃ a : F, v = a • u
  · exact hmul
  exfalso
  have hsum := p1803_sum_erase_wt u v hcover
  have hterm : ∀ c ∈ Finset.univ.erase (0 : F), vecWt (u + c • v) = w1 ∨ vecWt (u + c • v) = w2 := by
    intro c hc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    exact hall (u + c • v) (C.add_mem hu (C.smul_mem c hv)) (p1803_add_smul_ne_zero hmul hc0)
  have hcard_s : ((Finset.univ.erase (0 : F)).card : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, Nat.cast_sub hQ,
      Nat.cast_one]
  set j : ℕ := ((Finset.univ.erase (0 : F)).filter (fun c => vecWt (u + c • v) = w1)).card with hjdef
  have hjle_nat : j ≤ (Finset.univ.erase (0 : F)).card := by
    rw [hjdef]
    exact Finset.card_filter_le _ _
  have hjle : (j : ℤ) ≤ (Fintype.card F : ℤ) - 1 := by
    calc (j : ℤ) ≤ ((Finset.univ.erase (0 : F)).card : ℤ) := by exact_mod_cast hjle_nat
      _ = (Fintype.card F : ℤ) - 1 := hcard_s
  have hsplit : ∑ c ∈ Finset.univ.erase (0 : F), ((vecWt (u + c • v) : ℕ) : ℤ)
      = (j : ℤ) * (w1 : ℤ) + (((Fintype.card F : ℤ) - 1) - (j : ℤ)) * (w2 : ℤ) := by
    have h1 : ∑ c ∈ Finset.univ.erase (0 : F), ((vecWt (u + c • v) : ℕ) : ℤ)
        = ∑ c ∈ Finset.univ.erase (0 : F),
            (if vecWt (u + c • v) = w1 then (w1 : ℤ) else (w2 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro c hc
      rcases hterm c hc with h | h <;> simp [h]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase (0 : F))
      (p := fun c => vecWt (u + c • v) = w1)
      (f := fun c => if vecWt (u + c • v) = w1 then (w1 : ℤ) else (w2 : ℤ))]
    have h2 : ∑ c ∈ (Finset.univ.erase (0 : F)).filter (fun c => vecWt (u + c • v) = w1),
        (if vecWt (u + c • v) = w1 then (w1 : ℤ) else (w2 : ℤ)) = (j : ℤ) * (w1 : ℤ) := by
      rw [Finset.sum_congr rfl (fun c hc => by rw [if_pos (Finset.mem_filter.mp hc).2])]
      rw [Finset.sum_const, Int.nsmul_eq_mul, ← hjdef]
    have h3 : ∑ c ∈ (Finset.univ.erase (0 : F)).filter (fun c => ¬ (vecWt (u + c • v) = w1)),
        (if vecWt (u + c • v) = w1 then (w1 : ℤ) else (w2 : ℤ))
        = (((Fintype.card F : ℤ) - 1) - (j : ℤ)) * (w2 : ℤ) := by
      rw [Finset.sum_congr rfl (fun c hc => by
        rw [if_neg (Finset.mem_filter.mp hc).2])]
      rw [Finset.sum_const, Int.nsmul_eq_mul]
      congr 1
      have h4 : ((Finset.univ.erase (0 : F)).filter (fun c => ¬ (vecWt (u + c • v) = w1))).card
          = (Finset.univ.erase (0 : F)).card - j := by
        have h5 := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.erase (0 : F)) (p := fun c => vecWt (u + c • v) = w1)
        rw [← hjdef] at h5
        omega
      rw [h4, Nat.cast_sub hjle_nat, hcard_s]
    rw [h2, h3]
  have hsum' : (j : ℤ) * (w1 : ℤ) + (((Fintype.card F : ℤ) - 1) - (j : ℤ)) * (w2 : ℤ)
      = ((Fintype.card F : ℤ) - 1) * ((vecWt u : ℕ) : ℤ) - ((vecWt v : ℕ) : ℤ) := by
    rw [← hsplit, hsum]
  have huW : vecWt u = w1 ∨ vecWt u = w2 := hall u hu hu0
  have hvW : vecWt v = w1 ∨ vecWt v = w2 := hall v hv hv0
  have hwv : (1 : ℤ) ≤ ((vecWt v : ℕ) : ℤ) := by
    have h := p1803_wt_pos hv0
    exact_mod_cast h
  have hw1pos : (1 : ℤ) ≤ (w1 : ℤ) := by exact_mod_cast hw1
  have hlt : (w1 : ℤ) < (w2 : ℤ) := by exact_mod_cast h12
  rcases huW with huW | huW
  · rw [huW] at hsum'
    nlinarith [hjle, hlt, hw1pos, hwv, hsum']
  · rw [huW] at hsum'
    have hveq : ((vecWt v : ℕ) : ℤ) = (j : ℤ) * ((w2 : ℤ) - (w1 : ℤ)) := by linarith
    rcases hvW with hvW | hvW
    · rw [hvW] at hveq
      have hj1 : 1 ≤ j := by nlinarith
      have hJ2 : 2 ≤ j + 1 := by omega
      have hJq : j + 1 ≤ Fintype.card F := by omega
      have hcontra := hj (j + 1) hJ2 hJq
      apply hcontra
      have h1 : ((j : ℤ) + 1) * (w1 : ℤ) = (j : ℤ) * (w2 : ℤ) := by linarith
      have h2 : (j + 1) * w1 = ((j + 1) - 1) * w2 := by
        have h3 : ((j + 1) - 1) = j := by omega
        rw [h3]
        exact_mod_cast h1
      exact h2
    · rw [hvW] at hveq
      have hj2 : 2 ≤ j := by nlinarith
      have hjq : j ≤ Fintype.card F := by omega
      have hcontra := hj j hj2 hjq
      apply hcontra
      have h1 : ((j : ℤ) - 1) * (w2 : ℤ) = (j : ℤ) * (w1 : ℤ) := by linarith
      have h2 : j * w1 = (j - 1) * w2 := by
        refine Nat.cast_injective (R := ℤ) ?_
        push_cast
        have h3 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
          omega
        rw [h3]
        linarith
      exact h2

end Sub.S7867
