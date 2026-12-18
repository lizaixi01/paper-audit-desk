import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s20

open scoped BigOperators Classical

noncomputable def codeMap (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F]
    (α : Fˣ) (N : ℕ) : F →ₗ[K] (Fin ((Fintype.card F-1)/N) → K) :=
  LinearMap.pi (fun j => (Algebra.trace K F).comp
    (LinearMap.mulRight K (((α:F)^N)^(j:ℕ))))

noncomputable def code (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F]
    (α : Fˣ) (N : ℕ) : Submodule K (Fin ((Fintype.card F-1)/N) → K) :=
  LinearMap.range (codeMap K F α N)

def weight {K : Type} [Zero K] [DecidableEq K] {n : ℕ} (v : Fin n → K) :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def enumerator {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Polynomial ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => v ∈ C), Polynomial.X^(weight v)

def minimumWeight {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ weight v = d


set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p s m N : ℕ), p.Prime → 0 < s → 0 < m → 1 < N → N ∣ (p^s)^m-1 →
    Nat.gcd (((p^s)^m-1)/(p^s-1)) N = 3 → p%3=2 →
    ∀ (K F : Type) [Field K] [Fintype K] [DecidableEq K]
      [Field F] [Fintype F] [DecidableEq F] [Algebra K F],
      Fintype.card K = p^s → Fintype.card F = (p^s)^m →
      ∀ α : Fˣ, (∀ u, u ∈ Subgroup.zpowers α) →
      let C := code K F α N
      let q := p^s
      let r := q^m
      let z := Nat.sqrt r
      ((s*m)%4=2 →
        let d := (q-1)*(r-2*z)/(N*q)
        let e := (q-1)*(r+z)/(N*q)
        minimumWeight C d ∧ enumerator C =
          1 + Polynomial.C ((r-1)/3)*Polynomial.X^d +
            Polynomial.C (2*(r-1)/3)*Polynomial.X^e ∧ Module.finrank K C = m) ∧
      ((s*m)%4=0 →
        let d := (q-1)*(r-z)/(N*q)
        let e := (q-1)*(r+2*z)/(N*q)
        minimumWeight C d ∧ enumerator C =
          1 + Polynomial.C (2*(r-1)/3)*Polynomial.X^d +
            Polynomial.C ((r-1)/3)*Polynomial.X^e ∧ Module.finrank K C = m)

end Audit.A3443s20
