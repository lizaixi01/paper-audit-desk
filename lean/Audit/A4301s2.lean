import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301s2

/-- Degree of a vertex in a graph on a finite type (classical decidability). -/
noncomputable def degOf {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) (v : ι) : ℕ :=
  letI : DecidablePred (fun u => G.Adj v u) := Classical.decPred _
  (Finset.univ.filter (fun u => G.Adj v u)).card

/-- The smaller endpoint degree of an edge `e = s(u, v)`. -/
noncomputable def edgeMinDeg {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) : Sym2 ι → ℕ :=
  Sym2.lift ⟨fun u v => min (degOf G u) (degOf G v), fun _a _b => min_comm _ _⟩

/-- The larger endpoint degree of an edge `e = s(u, v)`. -/
noncomputable def edgeMaxDeg {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) : Sym2 ι → ℕ :=
  Sym2.lift ⟨fun u v => max (degOf G u) (degOf G v), fun _a _b => max_comm _ _⟩

def isEdgeOf {ι : Type*} (G : SimpleGraph ι) (e : Sym2 ι) : Prop :=
  ∃ u v, e = s(u, v) ∧ G.Adj u v

noncomputable def edgeFinsetOf {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) : Finset (Sym2 ι) :=
  letI : DecidablePred (isEdgeOf G) := Classical.decPred _
  Finset.univ.filter (isEdgeOf G)

noncomputable def edgeExp {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) (e : Sym2 ι) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (edgeMinDeg G e) + Finsupp.single 1 (edgeMaxDeg G e)

/-- The `M`-polynomial `M(G; x, y) = ∑_{i ≤ j} m_{ij}(G) x^i y^j`, written as a
sum over the edges of `G` of `x^{min deg} y^{max deg}`. -/
noncomputable def mPoly {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) : MvPolynomial (Fin 2) ℝ :=
  ∑ e ∈ edgeFinsetOf G, MvPolynomial.monomial (edgeExp G e) 1

/-- The operator `D_x(f) = x ∂f/∂x` on polynomials in two variables, acting on a
monomial `x^a y^b` as multiplication by `a`. -/
noncomputable def DxOp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s ((s 0 : ℝ) * AddMonoidAlgebra.coeff p s)

/-- The operator `D_y(f) = y ∂f/∂y`, acting on `x^a y^b` as multiplication by `b`. -/
noncomputable def DyOp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s ((s 1 : ℝ) * AddMonoidAlgebra.coeff p s)

/-- `f(D_x, D_y)` applied to `p`: expand `f = ∑_{r,s} α_{r,s} x^r y^s` and apply
`D_x^r D_y^s` to `p` with coefficient `α_{r,s}`. -/
noncomputable def applyFD (f p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ f.support, MvPolynomial.C (AddMonoidAlgebra.coeff f s) * DxOp^[s 0] (DyOp^[s 1] p)


/-- The operator `S_x(f) = ∫₀ˣ f(t,y)/t dt`, acting on a monomial `x^a y^b`
as multiplication by `a⁻¹` (with `0⁻¹ = 0`). -/
noncomputable def SxOp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (((s 0 : ℝ))⁻¹ * AddMonoidAlgebra.coeff p s)

/-- The operator `S_y`, acting on `x^a y^b` as multiplication by `b⁻¹`. -/
noncomputable def SyOp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (((s 1 : ℝ))⁻¹ * AddMonoidAlgebra.coeff p s)

/-- The `x`-operator for an integer exponent: `D_x^k` for `k ≥ 0` and `S_x^(-k)`
for `k < 0`. -/
noncomputable def opX (k : ℤ) (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  if 0 ≤ k then DxOp^[k.toNat] p else SxOp^[(-k).toNat] p

noncomputable def opY (k : ℤ) (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  if 0 ≤ k then DyOp^[k.toNat] p else SyOp^[(-k).toNat] p

/-- Theorem 2.2 (arXiv:1407.1592): for a graph `G` and
`f(x, y) = ∑_{i,j ∈ ℤ} α_{ij} x^i y^j`, the degree-based index
`I(G) = ∑_{e=uv∈E} f(d_u, d_v)` can be obtained from `M(G; x, y)` using the
operators `D_x, D_y, S_x, S_y`: applied to each monomial of `M(G; x, y)` and
evaluated at `x = y = 1`, the operator for `x^i y^j` contributes
`α_{ij} (min deg)^i (max deg)^j` per edge. Here (α, S) ranges over coefficient
functions `α : ℤ → ℤ → ℝ` and finite sets `S` of exponent pairs. -/
def claim_1 : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (α : ℤ → ℤ → ℝ) (S : Finset (ℤ × ℤ)),
    (∑ e ∈ edgeFinsetOf G, ∑ x ∈ S, α x.1 x.2 * (edgeMinDeg G e : ℝ) ^ x.1 *
      (edgeMaxDeg G e : ℝ) ^ x.2)
    = ∑ x ∈ S, α x.1 x.2 *
      MvPolynomial.eval (fun _ => (1 : ℝ)) (opX x.1 (opY x.2 (mPoly G)))

end Audit.A4301s2
