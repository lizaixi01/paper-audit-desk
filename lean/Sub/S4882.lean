import Audit.A2697
import Audit.A2697s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4882

/-! ## Nilpotency of strictly upper triangular matrices (general ring) -/

theorem aux_pow_apply_eq_zero {R : Type*} [Ring R] {n : ℕ} {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j hj
      have hij : i ≠ j := by
        intro h
        rw [h] at hj
        omega
      rw [pow_zero, Matrix.one_apply]
      simp [hij]
  | succ k ih =>
      intro i j hj
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < i.val + k
      · rw [ih i l hl, zero_mul]
      · have hle : j ≤ l := by
          rw [Fin.le_def]
          have h1 : i.val + k ≤ l.val := by omega
          have h2 : j.val < i.val + (k + 1) := hj
          omega
        rw [hN l j hle, mul_zero]

theorem aux_strictUT_pow {R : Type*} [Ring R] {n : ℕ} {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : N ^ n = 0 := by
  ext i j
  rw [aux_pow_apply_eq_zero hN n i j (by have := j.isLt; omega)]
  rfl

/-! ## Extracting binomial coefficients mod p from the unipotent case -/

/-- The superdiagonal shift matrix over `ZMod p`. -/
def auxShift (p n : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => if j.val = i.val + 1 then 1 else 0

theorem auxShift_strict (p n : ℕ) : ∀ i j : Fin n, ¬ i < j → auxShift p n i j = 0 := by
  intro i j h
  rw [Fin.lt_def] at h
  simp only [auxShift]
  have h2 : j.val ≠ i.val + 1 := by omega
  simp [h2]

theorem auxShift_pow_row0 {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k : ℕ) (j : Fin p), (auxShift p p ^ k) ⟨0, by omega⟩ j = if j.val = k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
      intro j
      rw [pow_zero, Matrix.one_apply]
      by_cases h : j.val = 0
      · have h' : (⟨0, by omega⟩ : Fin p) = j := Fin.ext (by simpa using h.symm)
        simp [h, h']
      · have h' : (⟨0, by omega⟩ : Fin p) ≠ j := by
          intro hh
          exact h (by simpa using (congrArg Fin.val hh).symm)
        simp [h, h']
  | succ k ih =>
      intro j
      rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ l : Fin p, (auxShift p p ^ k) ⟨0, by omega⟩ l * auxShift p p l j =
          if l.val = k then (if j.val = k + 1 then 1 else 0) else 0 := by
        intro l
        rw [ih l]
        show (if l.val = k then 1 else 0) * (if j.val = l.val + 1 then 1 else 0) =
          if l.val = k then (if j.val = k + 1 then 1 else 0) else 0
        by_cases hl : l.val = k
        · rw [if_pos hl, if_pos hl, one_mul]
          have hiff : (j.val = l.val + 1) ↔ (j.val = k + 1) := by rw [hl]
          by_cases h2 : j.val = l.val + 1
          · rw [if_pos h2, if_pos (hiff.mp h2)]
          · rw [if_neg h2, if_neg (fun h => h2 (hiff.mpr h))]
        · rw [if_neg hl, if_neg hl, zero_mul]
      calc ∑ l : Fin p, (auxShift p p ^ k) ⟨0, by omega⟩ l * auxShift p p l j
          = ∑ l : Fin p, if l.val = k then (if j.val = k + 1 then 1 else 0) else 0 :=
            Finset.sum_congr rfl (fun l _ => hterm l)
        _ = if j.val = k + 1 then 1 else 0 := by
            by_cases hk : k < p
            · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin p)]
              · simp
              · intro b _ hb
                rw [if_neg]
                intro h
                exact hb (Fin.ext h)
              · intro h
                exact absurd (Finset.mem_univ _) h
            · have hzero : ∀ l : Fin p, l.val ≠ k := fun l h => hk (h ▸ l.isLt)
              rw [Finset.sum_eq_zero (fun l _ => by rw [if_neg (hzero l)])]
              have : j.val ≠ k + 1 := by have := j.isLt; omega
              simp [this]

/-- The unipotent case for the `p × p` shift forces all binomial coefficients `C(p,k)` (0 < k < p) to vanish mod p. -/
theorem aux_binom_eq_zero (hP : Audit.A2697.claim_12) {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) : ((p.choose k : ℕ) : ZMod p) = 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hJ : (1 + auxShift p p) ^ p = 1 := by
    have h := hP p (p - 1) hp (by omega) (auxShift p (p - 1 + 1)) (auxShift_strict p (p - 1 + 1))
    rwa [hp1] at h
  have hexp : (1 + auxShift p p) ^ p =
      ∑ m ∈ Finset.range (p + 1), ((p.choose m : ℕ) : ZMod p) • (auxShift p p ^ m) := by
    rw [add_comm (1 : Matrix (Fin p) (Fin p) (ZMod p)) (auxShift p p), (Commute.one_right _).add_pow]
    apply Finset.sum_congr rfl
    intro m _
    rw [one_pow, mul_one]
    rw [show ((p.choose m : ℕ) : Matrix (Fin p) (Fin p) (ZMod p)) = ((p.choose m : ℕ) : ZMod p) • 1 by
      ext i j
      rw [Matrix.natCast_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]]
    rw [Matrix.mul_smul, mul_one]
  have hentry :
      (∑ m ∈ Finset.range (p + 1), ((p.choose m : ℕ) : ZMod p) • (auxShift p p ^ m)) ⟨0, by omega⟩ ⟨k, hkp⟩ =
        ((p.choose k : ℕ) : ZMod p) := by
    rw [Matrix.sum_apply]
    have hterm : ∀ m : ℕ, (((p.choose m : ℕ) : ZMod p) • (auxShift p p ^ m)) ⟨0, by omega⟩ ⟨k, hkp⟩ =
        ((p.choose m : ℕ) : ZMod p) * (if k = m then 1 else 0) := by
      intro m
      rw [Matrix.smul_apply, auxShift_pow_row0 hp2 m ⟨k, hkp⟩, smul_eq_mul]
    calc ∑ m ∈ Finset.range (p + 1), (((p.choose m : ℕ) : ZMod p) • (auxShift p p ^ m)) ⟨0, by omega⟩ ⟨k, hkp⟩
        = ∑ m ∈ Finset.range (p + 1), ((p.choose m : ℕ) : ZMod p) * (if k = m then 1 else 0) :=
          Finset.sum_congr rfl (fun m _ => hterm m)
      _ = ((p.choose k : ℕ) : ZMod p) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb
            rw [if_neg (fun h => hb h.symm), mul_zero]
          · intro h
            exact absurd (Finset.mem_range.mpr (by omega)) h
  have hmain :
      (∑ m ∈ Finset.range (p + 1), ((p.choose m : ℕ) : ZMod p) • (auxShift p p ^ m)) ⟨0, by omega⟩ ⟨k, hkp⟩ =
        (1 : Matrix (Fin p) (Fin p) (ZMod p)) ⟨0, by omega⟩ ⟨k, hkp⟩ := by
    rw [← hexp, hJ]
  rw [hentry, Matrix.one_apply] at hmain
  have hne : (⟨0, by omega⟩ : Fin p) ≠ ⟨k, hkp⟩ := by
    intro h
    have : k = 0 := by
      have hv : (0 : ℕ) = k := congrArg Fin.val h
      exact hv.symm
    exact hk0 this
  rwa [if_neg hne] at hmain

/-! ## Freshman's dream from the vanishing binomial coefficients -/

theorem aux_freshman_binom {p : ℕ} (hp : Nat.Prime p)
    (hC : ∀ k : ℕ, k ≠ 0 → k < p → ((p.choose k : ℕ) : ZMod p) = 0)
    {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod p)) : (1 + N) ^ p = 1 + N ^ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hexp : (1 + N) ^ p =
      ∑ k ∈ Finset.range (p + 1), N ^ k * ((p.choose k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) := by
    rw [add_comm (1 : Matrix (Fin n) (Fin n) (ZMod p)) N, (Commute.one_right N).add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one]
  have hterm : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ p →
      N ^ k * ((p.choose k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
    intro k hk hk0 hkp
    have hklt : k < p := by
      rw [Finset.mem_range] at hk
      omega
    have hc : ((p.choose k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
      ext i j
      rw [Matrix.natCast_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · rw [if_pos hij]
        exact hC k hk0 hklt
      · rw [if_neg hij]
        exact Nat.cast_zero
    rw [hc, mul_zero]
  rw [hexp]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hmid : ∑ k ∈ Finset.range (p - 1), N ^ (k + 1) * ((p.choose (k + 1) : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    exact hterm (k + 1) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  calc ∑ k ∈ Finset.range (p + 1), N ^ k * ((p.choose k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p))
      = ∑ k ∈ Finset.range p, N ^ k * ((p.choose k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) +
          N ^ p * ((p.choose p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) := Finset.sum_range_succ _ _
    _ = (∑ k ∈ Finset.range (p - 1), N ^ (k + 1) * ((p.choose (k + 1) : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) +
          N ^ 0 * ((p.choose 0 : ℕ) : Matrix (Fin n) (Fin n) (ZMod p))) +
          N ^ p * ((p.choose p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p)) := by
        rw [show Finset.range p = Finset.range (p - 1 + 1) from by rw [hp1], Finset.sum_range_succ']
    _ = 1 + N ^ p := by
        rw [hmid, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
        simp

theorem solution : Audit.A2697.claim_12 ↔ Audit.A2697s12.claim_1 := by
  constructor
  · intro hP
    intro p m hp N
    exact aux_freshman_binom hp (fun k hk0 hkp => aux_binom_eq_zero hP hp hk0 hkp) N
  · intro hQ
    intro p m hp hm N hN
    have hQ' := hQ p m hp N
    have hN0 : N ^ (m + 1) = 0 :=
      aux_strictUT_pow (n := m + 1) (fun i j hji => hN i j (not_lt_of_ge hji))
    have hnp : N ^ p = 0 := by
      have heq : N ^ p = N ^ (m + 1) * N ^ (p - (m + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [heq, hN0, zero_mul]
    rw [hQ', hnp, add_zero]

end Sub.S4882
