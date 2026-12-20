import Mathlib
import Audit.A8798
import Audit.A8798s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8926

open Classical

private lemma closure_iff_ok (P : Set ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) (hn : 0 < n) : n ∈ Submonoid.closure P ↔ Audit.A8798.okP P n := by
  constructor
  · intro hc
    refine Submonoid.closure_induction ?_ ?_ ?_ hc
    · intro x hx q hq hdiv
      have hp : Nat.Prime x := hP x hx
      have hxq : x = q := (hp.dvd_iff_eq hq.ne_one).mp hdiv
      rw [← hxq]; exact hx
    · intro q hq hdiv
      have hq1 : q = 1 := Nat.dvd_one.mp hdiv
      exact (hq.ne_one hq1).elim
    · intro x y hx hy ihx ihy q hq hdiv
      rcases hq.dvd_mul.mp hdiv with hqx | hqy
      · exact ihx q hq hqx
      · exact ihy q hq hqy
  · intro hok
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst n; exact Submonoid.one_mem _
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        have hpP := hok p hp hpd
        have hq : Audit.A8798.okP P (n / p) := by
          intro q hq hqd
          have hqp : q ∣ n / p * p := dvd_mul_of_dvd_left hqd p
          apply hok q hq
          simpa [Nat.mul_comm, Nat.mul_div_cancel' hpd] using hqp
        have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
        have hnq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
        have hc := ih (n / p) hlt hnq hq
        have hpc : p ∈ Submonoid.closure P := Submonoid.subset_closure hpP
        have hm := Submonoid.mul_mem _ hpc hc
        rw [Nat.mul_div_cancel' hpd] at hm
        exact hm

private theorem partial28_eq_closure_sum (P : Set ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    Audit.A8798.partial28 P N = ∑ n ∈ Finset.Icc 1 N, (if n ∈ Submonoid.closure P then (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) else 0) := by
  classical
  unfold Audit.A8798.partial28
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1
  have heq := closure_iff_ok P hP n hnpos
  by_cases hc : n ∈ Submonoid.closure P
  · have hok := heq.mp hc
    simp [Audit.A8798.valP, hok, hc]
  · have hnok : ¬ Audit.A8798.okP P n := fun hh => hc (heq.mpr hh)
    simp [Audit.A8798.valP, hnok, hc]

theorem solution : Audit.A8798.claim_1 ↔ Audit.A8798s1.claim_1 := by
  constructor
  · intro h P hP x
    have hs := partial28_eq_closure_sum P hP x
    simpa [Audit.A8798.claim_1, Audit.A8798s1.claim_1, hs] using h P x
  · intro h P N
    let Q : Set ℕ := {p | Nat.Prime p ∧ p ∈ P}
    have hQ : ∀ p ∈ Q, Nat.Prime p := by
      intro p hp; exact hp.1
    have hs := partial28_eq_closure_sum Q hQ N
    have hok : ∀ n, Audit.A8798.okP P n ↔ Audit.A8798.okP Q n := by
      intro n; constructor
      · intro hq p hp hpd; exact ⟨hp, hq p hp hpd⟩
      · intro hq p hp hpd; exact (hq p hp hpd).2
    have heq : Audit.A8798.partial28 P N = Audit.A8798.partial28 Q N := by
      classical
      unfold Audit.A8798.partial28
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Audit.A8798.valP]
      rw [hok n]
    have hbound := h Q hQ N
    rw [heq, hs]
    exact hbound

end Sub.S8926
