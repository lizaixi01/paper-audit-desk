import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s24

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


set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p s m N : ℕ), p.Prime → 0 < s → 0 < m → 0 < N → N ∣ (p^s)^m-1 →
    ∀ (K F : Type) [Field K] [Fintype K] [DecidableEq K]
      [Field F] [Fintype F] [DecidableEq F] [Algebra K F],
      Fintype.card K = p^s → Fintype.card F = (p^s)^m →
      ∀ α : Fˣ, (∀ u, u ∈ Subgroup.zpowers α) →
      let q := p^s
      let r := q^m
      let n := (r-1)/N
      let N₁ := Nat.gcd ((r-1)/(q-1)) N
      let m₀ := orderOf (q : ZMod n)
      let delta := (⌊((N₁-1:ℕ):ℝ)*Real.sqrt (r:ℝ)⌋:ℤ)
      (N₁*(N₁-1)<r → m₀=m) ∧ Module.finrank K (code K F α N) = m₀ ∧
      ∀ v ∈ code K F α N, v ≠ 0 →
        ((q-1:ℕ):ℤ)*⌈((r:ℝ)-(delta:ℝ))/((q*N:ℕ):ℝ)⌉ ≤ (weight v:ℤ) ∧
        (weight v:ℤ) ≤ ((q-1:ℕ):ℤ)*⌊((r:ℝ)+(delta:ℝ))/((q*N:ℕ):ℝ)⌋

end Audit.A3443s24
