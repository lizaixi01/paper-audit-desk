import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5816

open Polynomial

abbrev CycR (p a n : ℕ) : Type :=
  Polynomial (ZMod (p ^ a)) ⧸ Ideal.span ({X ^ n - 1} : Set (Polynomial (ZMod (p ^ a))))

abbrev CycRinf (p n : ℕ) [Fact p.Prime] : Type :=
  Polynomial (PadicInt p) ⧸ Ideal.span ({X ^ n - 1} : Set (Polynomial (PadicInt p)))

/-- 定理 2.1：R = Z_q[X]/(X^n - 1) 的素理想，q = p^a 或 p 进情形。
左侧按论文约定把 (0) 与 (1) 也算作素理想。 -/
def claim_1 : Prop :=
  (∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrime) ↔
        I = ⊥ ∨ I = ⊤ ∨
          ∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : ZMod (p ^ a)))}) ∧
  (∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrime) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : PadicInt p))})

/-- 定理 4.1：R = Z_q[X]/(X^n - 1) 的准素理想。
左侧按论文约定把 (0) 与 (1) 也算作准素理想。 -/
def claim_2 : Prop :=
  (∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrimary) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (ZMod (p ^ a))) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧ i < a ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : ZMod (p ^ a)) ^ i))}) ∧
  (∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrimary) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (PadicInt p)) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : PadicInt p) ^ i))})

/-- Theorem 2.1 with the trivial ideals (0) and (1) excluded, as the paper's list of
prime ideals intends them. -/
def claim_3 : Prop :=
  (∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      I ≠ ⊥ → I ≠ ⊤ →
      (I.IsPrime ↔
        ∃ π : Polynomial (ZMod (p ^ a)),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : ZMod (p ^ a))) })) ∧
  (∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      I ≠ ⊥ → I ≠ ⊤ →
      (I.IsPrime ↔
        (∃ π : Polynomial (PadicInt p),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
        ∃ π : Polynomial (PadicInt p),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : PadicInt p))}))

end Audit.A5816
