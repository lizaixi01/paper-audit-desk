import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s16

noncomputable def trMap {p m : ℕ} [Fact p.Prime] (x : GaloisField p m) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p m) x

noncomputable def Qfun {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) (x : GaloisField p m) : ZMod p :=
  ∑ i ∈ Finset.range (m / 2 + 1), trMap (c i * x ^ (p ^ i + 1))

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def IsBent {p m : ℕ} [Fact p.Prime] [NeZero p] (c : ℕ → GaloisField p m) : Prop :=
  letI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  ∀ lam : GaloisField p m,
    ‖∑ x : GaloisField p m, (omegaP p) ^ ((Qfun c x - trMap (lam * x)).val)‖
      = (p : ℝ) ^ ((m : ℝ) / 2)

def DQset {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) : Set (GaloisField p m) :=
  {x | x ≠ 0 ∧ Qfun c x = 0}

noncomputable def cword {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) (b : GaloisField p m) :
    DQset c → ZMod p :=
  fun d => trMap (b * d.val)

noncomputable def codeSub {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) :
    Submodule (ZMod p) (DQset c → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (cword c))

noncomputable def hwt {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) (v : DQset c → ZMod p) : ℕ :=
  Nat.card {d : DQset c // v d ≠ 0}

noncomputable def acount {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) (w : ℕ) : ℕ :=
  Nat.card {v : codeSub c // hwt c v.val = w}

noncomputable def nzCard {p m : ℕ} [Fact p.Prime] (c : ℕ → GaloisField p m) : ℕ :=
  Nat.card {w : ℕ // ∃ v : codeSub c, hwt c v.val = w ∧ w ≠ 0}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] [NeZero p], p.Prime → Odd p → 0 < m →
    ∀ c : ℕ → GaloisField p m, IsBent c →
      (Odd m →
        Nat.card (DQset c) = p ^ (m - 1) - 1 ∧
        Module.finrank (ZMod p) (codeSub c) = m ∧
        nzCard c = 3 ∧
        acount c 0 = 1 ∧
        acount c ((p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)))
          = ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
        acount c ((p - 1) * p ^ (m - 2)) = p ^ (m - 1) - 1 ∧
        acount c ((p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2)))
          = ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2))) ∧
      (Even m →
        ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
          ((Nat.card (DQset c) : ℤ)
            = (p : ℤ) ^ (m - 1) + eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
          Module.finrank (ZMod p) (codeSub c) = m ∧
          nzCard c = 2 ∧
          acount c 0 = 1 ∧
          ((acount c ((p - 1) * p ^ (m - 2)) : ℤ)
            = (p : ℤ) ^ (m - 1) + eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
          (eps = 1 →
            acount c ((p - 1) * (p ^ (m - 2) + p ^ ((m - 2) / 2)))
              = (p - 1) * (p ^ (m - 1) - p ^ ((m - 2) / 2))) ∧
          (eps = -1 →
            acount c ((p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2)))
              = (p - 1) * (p ^ (m - 1) + p ^ ((m - 2) / 2))))

end Audit.A3140s16
