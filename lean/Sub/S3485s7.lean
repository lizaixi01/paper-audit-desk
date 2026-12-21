import Mathlib
import Audit.A3485
import Audit.A3485s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s7

theorem solution : Audit.A3485.claim_7 ↔ Audit.A3485s7.claim_1 := by
  have hfinGcd_dvd : ∀ (r : ℕ) (f : Fin r → ℕ) (d : ℕ),
      d ∣ Audit.A3485s7.finGcd r f ↔ ∀ i : Fin r, d ∣ f i := by
    intro r
    induction r with
    | zero =>
      intro f d
      exact ⟨fun _ i => Fin.elim0 i, fun _ => dvd_zero d⟩
    | succ r ih =>
      intro f d
      change d ∣ Nat.gcd (f ⟨0, Nat.zero_lt_succ r⟩)
          (Audit.A3485s7.finGcd r (fun i => f i.succ)) ↔ _
      rw [Nat.dvd_gcd_iff, ih]
      constructor
      · rintro ⟨h0, hs⟩ ⟨i, hi⟩
        cases i with
        | zero => exact h0
        | succ j => exact hs ⟨j, Nat.lt_of_succ_lt_succ hi⟩
      · intro h
        exact ⟨h ⟨0, Nat.zero_lt_succ r⟩, fun i => h i.succ⟩
  have hfinGcd_eq : ∀ (r : ℕ) (f : Fin r → ℕ),
      Audit.A3485s7.finGcd r f = (Finset.univ : Finset (Fin r)).gcd f := by
    intro r f
    have h : ∀ d : ℕ, d ∣ Audit.A3485s7.finGcd r f ↔
        d ∣ (Finset.univ : Finset (Fin r)).gcd f := fun d => by
      rw [hfinGcd_dvd, Finset.dvd_gcd_iff]
      exact ⟨fun hd i _ => hd i, fun hd i => hd i (Finset.mem_univ i)⟩
    exact Nat.dvd_antisymm ((h _).mp dvd_rfl) ((h _).mpr dvd_rfl)
  have hioc : ∀ n : ℕ, Finset.Ioc (0 : ℕ) n = Finset.Icc (1 : ℕ) n := by
    intro n
    ext x
    rw [Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.succ_le_of_lt h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨Nat.lt_of_succ_le h1, h2⟩⟩
  have hbox : ∀ n r : ℕ,
      Fintype.piFinset (fun _ : Fin r => Finset.Ioc (0 : ℕ) n) =
      Fintype.piFinset (fun _ : Fin r => Finset.Icc (1 : ℕ) n) := by
    intro n r
    ext f
    rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact forall_congr' fun _ => by rw [hioc n]
  have hadd : ∀ (n : ℕ) (w : ℤ) (b : ℕ),
      Audit.A3485.additive n w b =
      Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ)) := by
    intro n w b
    unfold Audit.A3485.additive
    first | rfl | (push_cast; rfl)
  have hgcd_int : ∀ (x : ℤ) (y : ℕ), Int.gcd x (y : ℤ) = x.natAbs.gcd y := by
    intro x y
    first | rfl | (rw [Int.gcd, Int.natAbs_natCast])
  have hsum : ∀ (n m k : ℕ) (F : ℕ → ℂ) (s : Fin m → ℤ)
      (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ),
      Audit.A3485.total F s χ w =
      Finset.sum (Fintype.piFinset (fun _ : Fin m => Finset.Icc (1 : ℕ) n)) (fun a =>
        Finset.sum (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) n)) (fun b =>
          F (n.gcd (Nat.gcd
            (Audit.A3485s7.finGcd m (fun j => ((a j : ℤ) - s j).natAbs))
            (Audit.A3485s7.finGcd k b))) *
          Finset.prod (Finset.univ : Finset (Fin m)) (fun j => χ j (a j : ZMod n)) *
          Finset.prod (Finset.univ : Finset (Fin k)) (fun l =>
            Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ))))) := by
    intro n m k F s χ w
    unfold Audit.A3485.total Audit.A3485.box Audit.A3485.joint
    rw [hbox n m, hbox n k]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hfinGcd_eq m (fun j => ((a j : ℤ) - s j).natAbs), hfinGcd_eq k b]
    exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun l _ => hadd n (w l) (b l))
  constructor
  · intro h n hn_nz m k F s w χ hex
    have hn : 0 < n := Nat.pos_of_ne_zero hn_nz.out
    have hm : 0 < m := by
      rcases hex with ⟨j, _⟩
      exact Nat.zero_lt_of_lt j.isLt
    rw [← hsum n m k F s χ w]
    exact h n m k hn hm F s χ w (by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, by rw [← hgcd_int]; exact hj⟩)
  · intro h n m k hn _hm F s χ w hex
    haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [hsum n m k F s χ w]
    exact h n m k F s w χ (by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, by rw [hgcd_int]; exact hj⟩)

end Sub.S3485s7
