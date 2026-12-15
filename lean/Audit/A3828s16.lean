import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s16

open Matrix

noncomputable def Tmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if (b : ℕ) = ((a : ℕ) + 1) % d then 1 else 0

noncomputable def Rmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a = b then Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) / d) else 0

noncomputable def Umat (d : ℕ) (j k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  (Tmat d) ^ (j : ℕ) * (Rmat d) ^ (k : ℕ)

noncomputable def entState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (d : ℂ)⁻¹ else 0

noncomputable def kron {m n p q : Type} (M : Matrix m n ℂ) (N : Matrix p q ℂ) :
    Matrix (m × p) (n × q) ℂ :=
  fun i j => M i.1 j.1 * N i.2 j.2

def claim_1 : Prop :=
  ∀ (dout : ℕ) (d : ℕ) (ι : Type) [Fintype ι] (A : ι → Matrix (Fin dout) (Fin d) ℂ),
    (∑ i, (A i)ᴴ * A i) = 1 →
    let ident : Matrix (Fin d) (Fin d) ℂ := 1
    let ρ : Matrix (Fin d) (Fin d) ℂ := (d : ℂ)⁻¹ • 1
    (∑ j : Fin d, ∑ k : Fin d,
        ∑ i,
          kron (A i) ident
            * kron (Umat d j k) ident
            * entState d
            * (kron (Umat d j k) ident)ᴴ
            * (kron (A i) ident)ᴴ)
      = kron (∑ i, A i * ρ * (A i)ᴴ) ρ

end Audit.A3828s16
