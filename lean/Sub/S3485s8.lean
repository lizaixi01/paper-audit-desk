import Mathlib
import Audit.A3485
import Audit.A3485s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s8

theorem solution : Audit.A3485.claim_8 ↔ Audit.A3485s8.claim_1 := by
  have h_ioc : ∀ n : ℕ, Finset.Ioc 0 n = Finset.Icc (1 : ℕ) n := by
    intro n
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have h_finGcd : ∀ (k : ℕ) (f : Fin k → ℕ),
      Finset.univ.gcd f = Audit.A3485s8.finGcd k f := by
    intro k f
    have h_dvd : ∀ d : ℕ, d ∣ Finset.univ.gcd f ↔ d ∣ Audit.A3485s8.finGcd k f := by
      intro d
      rw [Finset.dvd_gcd_iff]
      revert f
      induction k with
      | zero =>
        intro f
        simp only [Audit.A3485s8.finGcd, dvd_zero, iff_true]
        exact fun x _ => Fin.elim0 x
      | succ r ih =>
        intro f
        simp only [Audit.A3485s8.finGcd, Nat.dvd_gcd_iff, Finset.mem_univ, forall_true_left]
        rw [Fin.forall_fin_succ]
        have ih' := ih (fun i => f i.succ)
        simp only [Finset.mem_univ, forall_true_left] at ih'
        exact and_congr_right fun _ => ih'
    exact Nat.dvd_antisymm ((h_dvd _).mp dvd_rfl) ((h_dvd _).mpr dvd_rfl)
  have h_add : ∀ (n : ℕ) (w : ℤ) (b : ℕ),
      Audit.A3485.additive n w b =
        Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ)) := by
    intro n w b
    unfold Audit.A3485.additive
    push_cast
    rfl
  have h_eq : ∀ (n k : ℕ) (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ),
      (Audit.A3485.oneTotal χ w = (n.totient : ℂ) * Audit.A3485.powerSum k
        ((n / χ.conductor).gcd (Finset.univ.gcd fun l => (w l).natAbs))) ↔
      (Finset.sum (Finset.Icc (1 : ℕ) n) (fun a =>
        Finset.sum (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) n)) (fun b =>
          ((n.gcd (Nat.gcd (a - 1) (Audit.A3485s8.finGcd k b)) : ℕ) : ℂ) *
          χ (a : ZMod n) *
          Finset.prod (Finset.univ : Finset (Fin k)) (fun l =>
            Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ))))) =
      ((Nat.totient n *
        Finset.sum
          (Nat.divisors ((n / DirichletCharacter.conductor χ).gcd (Audit.A3485s8.finGcd k (fun l => (w l).natAbs))))
          (fun e => e ^ k) : ℕ) : ℂ)) := by
    intro n k χ w
    have h_lhs : Audit.A3485.oneTotal χ w =
        Finset.sum (Finset.Icc (1 : ℕ) n) (fun a =>
          Finset.sum (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) n)) (fun b =>
            ((n.gcd (Nat.gcd (a - 1) (Audit.A3485s8.finGcd k b)) : ℕ) : ℂ) *
            χ (a : ZMod n) *
            Finset.prod (Finset.univ : Finset (Fin k)) (fun l =>
              Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ))))) := by
      unfold Audit.A3485.oneTotal Audit.A3485.box
      rw [h_ioc n]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have h_sub : (((a : ℕ) : ℤ) - 1).natAbs = a - 1 := by omega
      refine Finset.sum_congr rfl fun b _ => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [h_sub, h_finGcd k b]
      · exact Finset.prod_congr rfl fun l _ => h_add n (w l) (b l)
    have h_rhs : (n.totient : ℂ) * Audit.A3485.powerSum k
        ((n / χ.conductor).gcd (Finset.univ.gcd fun l => (w l).natAbs)) =
      ((Nat.totient n *
        Finset.sum
          (Nat.divisors ((n / DirichletCharacter.conductor χ).gcd (Audit.A3485s8.finGcd k (fun l => (w l).natAbs))))
          (fun e => e ^ k) : ℕ) : ℂ) := by
      unfold Audit.A3485.powerSum
      rw [h_finGcd k (fun l => (w l).natAbs)]
      push_cast
      rfl
    constructor
    · intro h
      exact (h_lhs.symm.trans h).trans h_rhs
    · intro h
      exact (h_lhs.trans h).trans h_rhs.symm
  constructor
  · intro h n hn k χ w
    exact (h_eq n k χ w).mp (h n k (Nat.pos_of_ne_zero hn.out) χ w)
  · intro h n k hn χ w
    haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact (h_eq n k χ w).mpr (h n k χ w)

end Sub.S3485s8
