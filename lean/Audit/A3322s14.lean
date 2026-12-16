import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s14

inductive VX (n : ℕ) : Type
  | T : Fin n → VX n
  | F : Fin n → VX n
  | a1 : Fin n → VX n
  | a2 : Fin n → VX n
  | b1 : Fin n → VX n
  | b2 : Fin n → VX n
  deriving DecidableEq, Fintype

inductive VY (m : ℕ) : Type
  | c : Fin m → Fin 10 → VY m
  deriving DecidableEq, Fintype

def Vrt (n m : ℕ) : Type := VX n ⊕ VY m

def litPos (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool) (i : Fin n) (j : Fin m) : Prop :=
  ∃ k : Fin 3, y j k = (i, true)

def litNeg (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool) (i : Fin n) (j : Fin m) : Prop :=
  ∃ k : Fin 3, y j k = (i, false)

def edgeRel (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool) : Vrt n m → Vrt n m → Prop :=
  fun u v =>
    (∃ i : Fin n,
      (u = Sum.inl (VX.T i) ∧ v = Sum.inl (VX.a1 i)) ∨
      (u = Sum.inl (VX.T i) ∧ v = Sum.inl (VX.a2 i)) ∨
      (u = Sum.inl (VX.b1 i) ∧ v = Sum.inl (VX.a1 i)) ∨
      (u = Sum.inl (VX.b2 i) ∧ v = Sum.inl (VX.a2 i)) ∨
      (u = Sum.inl (VX.F i) ∧ v = Sum.inl (VX.b1 i)) ∨
      (u = Sum.inl (VX.F i) ∧ v = Sum.inl (VX.b2 i))) ∨
    (∃ j : Fin m,
      (u = Sum.inr (VY.c j 0) ∧ v = Sum.inr (VY.c j 1)) ∨
      (u = Sum.inr (VY.c j 0) ∧ v = Sum.inr (VY.c j 2)) ∨
      (u = Sum.inr (VY.c j 3) ∧ v = Sum.inr (VY.c j 1)) ∨
      (u = Sum.inr (VY.c j 3) ∧ v = Sum.inr (VY.c j 2)) ∨
      (u = Sum.inr (VY.c j 1) ∧ v = Sum.inr (VY.c j 4)) ∨
      (u = Sum.inr (VY.c j 4) ∧ v = Sum.inr (VY.c j 5)) ∨
      (u = Sum.inr (VY.c j 4) ∧ v = Sum.inr (VY.c j 6)) ∨
      (u = Sum.inr (VY.c j 2) ∧ v = Sum.inr (VY.c j 7)) ∨
      (u = Sum.inr (VY.c j 7) ∧ v = Sum.inr (VY.c j 8)) ∨
      (u = Sum.inr (VY.c j 7) ∧ v = Sum.inr (VY.c j 9))) ∨
    (∃ i : Fin n, ∃ j : Fin m,
      (litPos n m y i j ∧ u = Sum.inl (VX.T i) ∧ v = Sum.inr (VY.c j 0)) ∨
      (litPos n m y i j ∧ u = Sum.inl (VX.F i) ∧ v = Sum.inr (VY.c j 1)) ∨
      (litNeg n m y i j ∧ u = Sum.inl (VX.T i) ∧ v = Sum.inr (VY.c j 1)) ∨
      (litNeg n m y i j ∧ u = Sum.inl (VX.F i) ∧ v = Sum.inr (VY.c j 0))) ∨
    (∃ k : Fin n, ∃ j : Fin m,
      ¬ litPos n m y k j ∧ ¬ litNeg n m y k j ∧
        u = Sum.inl (VX.T k) ∧ v = Sum.inr (VY.c j 1)) ∨
    (∃ j : Fin m, ∃ k : Fin m, j ≠ k ∧
      u = Sum.inr (VY.c j 1) ∧ v = Sum.inr (VY.c k 1))

def graphG (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool) : SimpleGraph (Vrt n m) :=
  SimpleGraph.fromRel (edgeRel n m y)

noncomputable def edgeDist (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool)
    (w : Vrt n m) (e : Sym2 (Vrt n m)) : ℕ :=
  Sym2.lift ⟨fun u v => min ((graphG n m y).dist u w) ((graphG n m y).dist v w),
    fun u v => min_comm _ _⟩ e

def IsEdgeMetricGenerator (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool)
    (S : Set (Vrt n m)) : Prop :=
  ∀ e ∈ (graphG n m y).edgeSet, ∀ f ∈ (graphG n m y).edgeSet, e ≠ f →
    ∃ w ∈ S, edgeDist n m y w e ≠ edgeDist n m y w f

noncomputable def edim (n m : ℕ) (y : Fin m → Fin 3 → Fin n × Bool) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Vrt n m), S.card = k ∧ IsEdgeMetricGenerator n m y (S : Set (Vrt n m))}

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (y : Fin m → Fin 3 → Fin n × Bool),
      edim n m y ≥ 2 * m + n

end Audit.A3322s14
