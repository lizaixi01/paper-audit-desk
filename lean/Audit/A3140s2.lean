import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s2

noncomputable def tr1m (p m : ℕ) (F : Type*) [Field F] [CharP F p] [Algebra (ZMod p) F]
    (x : F) : ZMod p :=
  Function.invFun (algebraMap (ZMod p) F) (∑ i ∈ Finset.range m, x ^ (p ^ i))

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

def IsQuadraticFormP (p m : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop :=
  ∃ (b : Module.Basis (Fin m) (ZMod p) F) (a : Fin m → Fin m → ZMod p),
    ∀ x : F, Q x =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
        a i j * b.repr x i * b.repr x j

def quadRadicalP (p : ℕ) (F : Type*) [Field F] (Q : F → ZMod p) : Set F :=
  {y : F | ∀ x : F, Q (x + y) - Q x - Q y = 0}

def claim_1 : Prop :=
  ∀ (p m : ℕ) (hp : p.Prime) (hpodd : Odd p) (hm : 0 < m)
    (F : Type*) [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m)
    (Q : F → ZMod p) (hQ : IsQuadraticFormP p m F Q)
    (hrank : Set.ncard (quadRadicalP p F Q) = 1)
    (lam : F),
    ‖∑ x : F, omegaP p ^ (ZMod.val (Q x - tr1m p m F (lam * x)))‖
      = (p : ℝ) ^ ((m : ℝ) / 2)

end Audit.A3140s2
