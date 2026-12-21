import Audit.A2892
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Ideal.GoingUp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9160

open scoped Matrix



private noncomputable abbrev O := integralClosure ℤ ℂ

private theorem reduceSum {p e : ℕ} (hp : p.Prime)
    {K : Type} [CommRing K] [IsDomain K] [CharP K p]
    (q : O →+* K) (s : Multiset ℂ) (h : ∀ x ∈ s, x ^ (p ^ e) = 1) :
    ∃ y : O, (y : ℂ) = s.sum ∧ q y = (s.card : K) := by
  let : Fact p.Prime := ⟨hp⟩
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self x s)
    have hi : IsIntegral ℤ x := by
      apply IsIntegral.of_pow (pow_pos hp.pos e)
      rw [hx]
      exact isIntegral_one
    let a : O := ⟨x, hi⟩
    have ha : a ^ (p ^ e) = 1 := by
      apply Subtype.ext
      simpa only [Subalgebra.coe_pow, Subalgebra.coe_one] using
        (show (a : ℂ) ^ (p ^ e) = 1 from hx)
    have hq : q a = 1 := by
      apply iterateFrobenius_inj K p e
      rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ha, map_one, one_pow]
    obtain ⟨b, hb, hqb⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    refine ⟨a + b, ?_, ?_⟩
    · rw [Subalgebra.coe_add, hb, Multiset.sum_cons]
    · rw [map_add, hq, hqb, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

private theorem sum_dvd {p e : ℕ} (hp : p.Prime) (s : Multiset ℂ)
    (h : ∀ x ∈ s, x ^ (p ^ e) = 1) (z : ℤ) (hz : (z : ℂ) = s.sum) :
    (p : ℤ) ∣ z - (s.card : ℤ) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := O) P (by rw [CharP.ker_intAlgebraMap_eq_span (R := O) 0]; simp)
  let q := Ideal.Quotient.mk Q
  have hm : (p : ℤ) ∈ Q.under ℤ := by
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpm : (p : O) ∈ Q := by
    change algebraMap ℤ O (p : ℤ) ∈ Q at hm
    simpa using hm
  let : CharP (O ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
  obtain ⟨y, hy, hqy⟩ := reduceSum hp q s h
  have hzy : (z : O) = y := by
    apply Subtype.ext
    simpa using hz.trans hy.symm
  apply (CharP.intCast_eq_zero_iff (O ⧸ Q) p _).mp
  rw [Int.cast_sub, Int.cast_natCast, ← map_intCast q, hzy, hqy, sub_self]

theorem traceResult :
    ∀ (G : Type) [Group G] [Fintype G] (d : ℕ) (f : G →* Matrix (Fin d) (Fin d) ℂ)
      (χ : G → ℤ), (∀ g, (χ g : ℂ) = (f g).trace) →
      ∀ (p e : ℕ) (g : G), Nat.Prime p → orderOf g = p^e → (p : ℤ) ∣ χ g - χ 1 := by
  intro G _ _ d f χ hχ p e g hp hg
  have ht : (χ 1 : ℂ) = d := by rw [hχ, map_one, Matrix.trace_one, Fintype.card_fin]
  have h1 : χ 1 = (d : ℤ) := by exact_mod_cast ht
  rw [h1]
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · have hz : χ g = (d : ℤ) := by
      have hgt : (χ g : ℂ) = d := by
        have heq : f g = f 1 := by ext i; exact isEmptyElim i
        exact (hχ g).trans ((congrArg Matrix.trace heq).trans ((hχ 1).symm.trans ht))
      exact_mod_cast hgt
    rw [hz, sub_self]
    exact dvd_zero _
  have hf : f g ^ (p ^ e) = 1 := by
    rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hc : (f g).charpoly.roots.card = d := by
    rw [← (IsAlgClosed.splits (f g).charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hs : ∀ x ∈ (f g).charpoly.roots, x ^ (p ^ e) = 1 := by
    intro x hx
    have hx' := Matrix.mem_spectrum_of_isRoot_charpoly
      ((Polynomial.mem_roots (f g).charpoly_monic.ne_zero).mp hx)
    have hx'' := spectrum.pow_mem_pow (f g) (p ^ e) hx'
    rw [hf, spectrum.one_eq] at hx''
    exact hx''
  simpa only [hc] using sum_dvd hp _ hs (χ g)
    ((hχ g).trans (Matrix.trace_eq_sum_roots_charpoly (f g)))

theorem solution : Audit.A2892.claim_52 := traceResult

end Sub.S9160
