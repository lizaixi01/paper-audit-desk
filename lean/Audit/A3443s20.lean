import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s20

noncomputable def cwMap (p s m N : ℕ) (F : Type) [Field F]
    [Algebra (ZMod p) F] [Fintype F] (α : F) :
    F →ₗ[ZMod p] (Fin ((p ^ (s * m) - 1) / N) → ZMod p) :=
  LinearMap.pi (fun i =>
    (Algebra.trace (ZMod p) F).comp
      ((LinearMap.lsmul F F ((α ^ N) ^ (i : ℕ))).restrictScalars (ZMod p)))

noncomputable def codeSet (p s m N : ℕ) (F : Type) [Field F]
    [Algebra (ZMod p) F] [Fintype F] (α : F) :
    Finset (Fin ((p ^ (s * m) - 1) / N) → ZMod p) :=
  Finset.univ.image (fun β => cwMap p s m N F α β)

noncomputable def codeSubmodule (p s m N : ℕ) (F : Type) [Field F]
    [Algebra (ZMod p) F] [Fintype F] (α : F) :
    Submodule (ZMod p) (Fin ((p ^ (s * m) - 1) / N) → ZMod p) :=
  (cwMap p s m N F α).range

noncomputable def hammingW {n : ℕ} {p : ℕ} (c : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def Acoef {n : ℕ} {p : ℕ}
    (C : Finset (Fin n → ZMod p)) (i : ℕ) : ℕ :=
  (C.filter (fun c => hammingW c = i)).card

noncomputable def wEnum {n : ℕ} {p : ℕ}
    (C : Finset (Fin n → ZMod p)) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (Acoef C i)

noncomputable def minDist {n : ℕ} {p : ℕ}
    (C : Finset (Fin n → ZMod p)) : ℕ :=
  sInf (hammingW '' {c | c ∈ C ∧ c ≠ 0})

def claim_1 : Prop :=
  ∀ (p s m N : ℕ) (_ : p.Prime) (_ : 0 < s) (_ : 0 < m)
    (F : Type) (_ : Field F) (_ : Algebra (ZMod p) F) (_ : Fintype F)
    (_ : Fintype.card F = p ^ (s * m))
    (_ : N ∣ p ^ (s * m) - 1)
    (_ : Nat.gcd ((p ^ (s * m) - 1) / (p ^ s - 1)) N = 3)
    (_ : p % 3 = 2),
    ((s * m) % 4 = 0 →
      ∀ α : F, IsPrimitiveRoot α (p ^ (s * m) - 1) →
        Module.finrank (ZMod p) (codeSubmodule p s m N F α) = s * m ∧
        minDist (codeSet p s m N F α) =
          (p ^ s - 1) * (p ^ (s * m) - Nat.sqrt (p ^ (s * m))) / (N * p ^ s) ∧
        wEnum (codeSet p s m N F α) =
          1 + Polynomial.C (2 * (p ^ (s * m) - 1) / 3) *
              Polynomial.X ^ ((p ^ s - 1) *
                (p ^ (s * m) - Nat.sqrt (p ^ (s * m))) / (N * p ^ s)) +
            Polynomial.C ((p ^ (s * m) - 1) / 3) *
              Polynomial.X ^ ((p ^ s - 1) *
                (p ^ (s * m) + 2 * Nat.sqrt (p ^ (s * m))) / (N * p ^ s))) ∧
    ((s * m) % 4 = 2 →
      ∀ α : F, IsPrimitiveRoot α (p ^ (s * m) - 1) →
        Module.finrank (ZMod p) (codeSubmodule p s m N F α) = s * m ∧
        minDist (codeSet p s m N F α) =
          (p ^ s - 1) * (p ^ (s * m) - 2 * Nat.sqrt (p ^ (s * m))) / (N * p ^ s) ∧
        wEnum (codeSet p s m N F α) =
          1 + Polynomial.C ((p ^ (s * m) - 1) / 3) *
              Polynomial.X ^ ((p ^ s - 1) *
                (p ^ (s * m) - 2 * Nat.sqrt (p ^ (s * m))) / (N * p ^ s)) +
            Polynomial.C (2 * (p ^ (s * m) - 1) / 3) *
              Polynomial.X ^ ((p ^ s - 1) *
                (p ^ (s * m) + Nat.sqrt (p ^ (s * m))) / (N * p ^ s)))

end Audit.A3443s20
