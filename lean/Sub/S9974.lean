import Audit.A2687
import Audit.A2687s11
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9974

open Finset
open Audit.A2687s11

def factorsD (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter (fun a => (∏ i, a i) = n)

theorem factorTest {k n : ℕ} (hn : 0 < n) (a : Fin k → ℕ) :
    a ∈ factorsD k n ↔ (∏ i, a i) = n := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro ha
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,ha⟩
    intro i
    have hu : a i ∣ n := ha ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hu hn,Nat.le_of_dvd hn hu⟩

theorem factorStep (k n : ℕ) (hn : 0 < n) :
    (factorsD (k+1) n).card = ∑ d ∈ n.divisors, (factorsD k (n/d)).card := by
  have hmap : Set.MapsTo (fun a : Fin (k+1) → ℕ => a 0)
      (↑(factorsD (k+1) n)) (↑n.divisors) := by
    intro a ha
    have hv := (factorTest hn a).mp ha
    rw [Fin.prod_univ_succ] at hv
    exact Nat.mem_divisors.mpr ⟨⟨_,hv.symm⟩,hn.ne'⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hp := Nat.pos_of_dvd_of_pos hdn hn
  have hdiv : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hdn) hp
  refine Finset.card_bij' (fun a _ (i : Fin k) => a i.succ) (fun v _ => Fin.cons (α := fun _ => ℕ) d v) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp ha
    have hv := (factorTest hn a).mp hf
    change a 0 = d at he
    rw [Fin.prod_univ_succ,he] at hv
    apply (factorTest hdiv _).mpr
    apply Nat.eq_of_mul_eq_mul_left hp
    exact hv.trans (Nat.mul_div_cancel' hdn).symm
  · intro v hv
    refine Finset.mem_filter.mpr ⟨(factorTest hn _).mpr ?_,Fin.cons_zero _ _⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,(factorTest hdiv v).mp hv,Nat.mul_div_cancel' hdn]
  · intro a ha
    have he : a 0 = d := (Finset.mem_filter.mp ha).2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Fin.cons_zero _ _).trans he.symm
    · exact Fin.cons_succ _ _ _
  · intro v _
    funext i
    exact Fin.cons_succ _ _ _

theorem sameDivisor : ∀ k n : ℕ, 0 < n → Audit.A2687.tauK k n = Audit.A2687s11.tauK k n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    change (factorsD 0 n).card = _
    rw [Audit.A2687s11.tauK]
    by_cases h : n = 1
    · rw [if_pos h, Finset.card_eq_one]
      refine ⟨0,?_⟩
      ext a
      rw [factorTest hn, Finset.mem_singleton]
      exact iff_of_true (by simp [h]) (Subsingleton.elim _ _)
    · rw [if_neg h, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a
      rw [factorTest hn]
      simpa using Ne.symm h
  | succ k ih =>
    intro n hn
    change (factorsD (k+1) n).card = _
    rw [factorStep k n hn]
    cases n with
    | zero => omega
    | succ n =>
      rw [Audit.A2687s11.tauK]
      all_goals try omega
      apply Finset.sum_congr rfl
      intro d hd
      have hv := (Nat.mem_divisors.mp hd).1
      exact ih _ (Nat.div_pos (Nat.le_of_dvd hn hv) (Nat.pos_of_dvd_of_pos hv hn))

theorem primeLimits (x : ℝ) :
    (Audit.A2687.xy 1 x).filter Nat.Prime = (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [Audit.A2687.xy, Nat.ceil_one, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩⟩
theorem solution : Audit.A2687.claim_11 ↔ Audit.A2687s11.claim_1 := by
  constructor
  · intro old k hk
    obtain ⟨C,hC,g⟩ := old k hk
    refine ⟨C,hC,?_⟩
    intro f hf hbound x hx
    have z := g f hf.1 hf.2 (fun n hn => by rw [sameDivisor k n hn]; exact hbound n hn)
      x (by linarith)
    rw [primeLimits, mul_assoc] at z
    simpa only [Audit.A2687.xy,Nat.ceil_one] using z
  · intro alt k hk
    obtain ⟨C,hC,g⟩ := alt k hk
    refine ⟨C,hC,?_⟩
    intro f hf hm hbound x hx
    rw [primeLimits, mul_assoc]
    by_cases ha : 1 ≤ x
    · have z := g f ⟨hf,hm⟩ (fun n hn => by rw [← sameDivisor k n hn]; exact hbound n hn) x ha
      simpa only [Audit.A2687.xy,Nat.ceil_one] using z
    · have lo : ⌊x⌋₊ < 1 := (Nat.floor_lt hx).mpr (by simpa using lt_of_not_ge ha)
      have emp : Audit.A2687.xy 1 x = ∅ := by
        simp only [Audit.A2687.xy, Nat.ceil_one]
        exact Finset.Icc_eq_empty_of_lt lo
      rw [emp,Finset.sum_empty,abs_zero]
      positivity

end Sub.S9974
