import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301s3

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


/-- The operator `J(f(x,y)) = f(x,x)`: a monomial `x^a y^b` is sent to
`x^(a+b)`. -/
noncomputable def JOp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (s 0 + s 1))
    (AddMonoidAlgebra.coeff p s)

/-- The combined operator `S_x^k Q_α` on monomials, where
`Q_α(f) = x^α f` for `α ∈ ℤ` and `S_x` is integration against `dt/t`:
on a monomial with `x`-exponent `m` it multiplies the coefficient by
(m + α)^(-k) (as a real zpow), which is the value at `x = 1` of
`S_x^k Q_α` applied to that monomial. -/
noncomputable def postJQOp (α : ℤ) (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s
    ((((s 0 : ℝ) + (α : ℝ)) ^ (-(k : ℤ))) * AddMonoidAlgebra.coeff p s)

/-- Proposition 2.3 (arXiv:1407.1592): for a graph `G` and
`f(x, y) = x^r y^s / (x + y + α)^k` with `r, s ≥ 0` and `α ∈ ℤ`, the
degree-based index `I(G) = ∑_{e=uv∈E} f(d_u, d_v)` equals
`S_x^k Q_α J D_x^r D_y^s (M(G; x, y))` evaluated at `x = 1`. -/
def claim_1 : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (r s k : ℕ) (α : ℤ),
    (∑ e ∈ edgeFinsetOf G, (edgeMinDeg G e : ℝ) ^ r * (edgeMaxDeg G e : ℝ) ^ s /
      ((edgeMinDeg G e : ℝ) + (edgeMaxDeg G e : ℝ) + (α : ℝ)) ^ k)
    = MvPolynomial.eval (fun _ => (1 : ℝ))
      (postJQOp α k (JOp (DxOp^[r] (DyOp^[s] (mPoly G)))))

end Audit.A4301s3
