import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301s1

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

/-- Theorem 2.1 (arXiv:1407.1592): for a graph `G` and a polynomial `f` in two
variables, the degree-based index `I(G) = ∑_{e=uv∈E} f(d_u, d_v)` (with the
endpoint degrees taken in increasing order, as in the paper's equation (2))
equals `f(D_x, D_y)(M(G; x, y))` evaluated at `x = y = 1`. -/
def claim_1 : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (f : MvPolynomial (Fin 2) ℝ),
    (∑ e ∈ edgeFinsetOf G,
      MvPolynomial.eval (fun i => if i = 0 then (edgeMinDeg G e : ℝ) else (edgeMaxDeg G e : ℝ)) f)
    = MvPolynomial.eval (fun _ => (1 : ℝ)) (applyFD f (mPoly G))

end Audit.A4301s1
