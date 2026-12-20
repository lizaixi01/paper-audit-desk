import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s2

open scoped BigOperators
structure FigureAssignment where
  a : Fin 4 → ℝ
  b : Fin 4 → ℝ
  c : Fin 4 → ℝ
  d : Fin 4 → ℝ
  u : ℝ
  w : Fin 18 → ℝ
def nonzero (p : FigureAssignment) : Prop :=
  p.a≠0 ∨ p.b≠0 ∨ p.c≠0 ∨ p.d≠0 ∨ p.u≠0 ∨ p.w≠0
def vertex (p : FigureAssignment) (i : Fin 4) : Prop :=
  p.a i*p.c i-p.b i*p.d i-p.u^2=0 ∧ p.b i*p.c i+p.a i*p.d i=0 ∧
  p.c i*p.u-p.a i^2+p.b i^2=0 ∧ p.d i*p.u-2*p.a i*p.b i=0 ∧
  p.a i*p.u-p.c i^2+p.d i^2=0 ∧ p.b i*p.u-2*p.d i*p.c i=0
def edges : List (Fin 4×Fin 4) := [(0,2),(0,3),(0,1),(1,2),(2,3)]
def realEdge (p : FigureAssignment) (i j : Fin 4) : ℝ :=
  p.a i^2-p.b i^2+p.a i*p.a j-p.b i*p.b j+p.a j^2-p.b j^2
def imagEdge (p : FigureAssignment) (i j : Fin 4) : ℝ :=
  2*p.a i*p.b i+p.a i*p.b j+p.a j*p.b i+2*p.a j*p.b j
def printedEdge (p : FigureAssignment) : ℝ :=
  2*p.a 0*p.b 0+p.a 0*p.b 2+p.a 1*p.b 0+2*p.a 2*p.b 2
def isLeft (p : FigureAssignment) : Prop :=
  (∀ i,vertex p i) ∧ (∀ ij∈edges,realEdge p ij.1 ij.2=0) ∧
  imagEdge p 0 1=0 ∧ imagEdge p 1 2=0 ∧ printedEdge p=0 ∧
  imagEdge p 0 3=0 ∧ imagEdge p 2 3=0 ∧ (∑ i,p.w i^2)=0
def isRight (p : FigureAssignment) : Prop :=
  isLeft p ∧ realEdge p 1 3=0 ∧ imagEdge p 1 3=0
def normalized (p : FigureAssignment) : Prop := isLeft p ∧ p.u=1 ∧ p.w=0
def colors (p : FigureAssignment) : Prop :=
  (∀ i,(Complex.mk (p.a i) (p.b i))^3=1) ∧
  (∀ ij∈edges,(p.a ij.1,p.b ij.1)≠(p.a ij.2,p.b ij.2))
noncomputable def claimedRe : Fin 4 → ℝ := ![-(1/2),1,-(1/2),1]
noncomputable def claimedIm : Fin 4 → ℝ := ![-Real.sqrt 3/2,0,Real.sqrt 3/2,0]
def claim_1 : Prop :=
  Nat.card {p : FigureAssignment // normalized p}=6 ∧
  (∀ p,normalized p → colors p) ∧
  (∃ p,normalized p ∧ p.a=claimedRe ∧ p.b=claimedIm) ∧
  ¬ ∃ p,nonzero p ∧ isRight p

end Audit.A3816s2
