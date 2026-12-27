import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s14

structure PaperGraph (n m : ℕ) where
  e1 : Fin m → Fin n
  e2 : Fin m → Fin n

def IsSimple {n m : ℕ} (G : PaperGraph n m) : Prop :=
  (∀ e : Fin m, G.e1 e ≠ G.e2 e) ∧
  (∀ e f : Fin m,
    ((G.e1 e = G.e1 f ∧ G.e2 e = G.e2 f) ∨
      (G.e1 e = G.e2 f ∧ G.e2 e = G.e1 f)) → e = f)

def FullAdj {n m : ℕ} (G : PaperGraph n m) (v w : Fin n) : Prop :=
  ∃ e : Fin m, (G.e1 e = v ∧ G.e2 e = w) ∨ (G.e1 e = w ∧ G.e2 e = v)

def IsConnected {n m : ℕ} (G : PaperGraph n m) : Prop :=
  ∀ v w : Fin n, Relation.ReflTransGen (FullAdj G) v w

def Adj {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (v w : Fin n) : Prop :=
  ∃ e : Fin m, e ∈ S ∧
    ((G.e1 e = v ∧ G.e2 e = w) ∨ (G.e1 e = w ∧ G.e2 e = v))

def Reach {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (v w : Fin n) : Prop :=
  Relation.ReflTransGen (Adj G S) v w

def Comp {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (v : Fin n) : Set (Fin n) :=
  {w : Fin n | Reach G S v w}

def IsBipartiteSet {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (C : Set (Fin n)) : Prop :=
  ∃ color : Fin n → Bool,
    ∀ e : Fin m, e ∈ S → G.e1 e ∈ C → G.e2 e ∈ C →
      color (G.e1 e) ≠ color (G.e2 e)

noncomputable def VertexCount {n : ℕ} (C : Set (Fin n)) : ℕ :=
  Nat.card {v : Fin n // v ∈ C}

noncomputable def EdgeCount {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (C : Set (Fin n)) : ℕ :=
  Nat.card {e : Fin m // e ∈ S ∧ G.e1 e ∈ C ∧ G.e2 e ∈ C}

noncomputable def IsTreeComp {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (v : Fin n) : Prop :=
  EdgeCount G S (Comp G S v) + 1 = VertexCount (Comp G S v)

noncomputable def IsOddUnicyclicComp {n m : ℕ} (G : PaperGraph n m)
    (S : Finset (Fin m)) (v : Fin n) : Prop :=
  EdgeCount G S (Comp G S v) = VertexCount (Comp G S v) ∧
    ¬ IsBipartiteSet G S (Comp G S v)

noncomputable def IsTU {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ v : Fin n, IsTreeComp G S v ∨ IsOddUnicyclicComp G S v

noncomputable def IsOddUnicyclicSet {n m : ℕ} (G : PaperGraph n m)
    (S : Finset (Fin m)) (C : Set (Fin n)) : Prop :=
  ∃ v : Fin n, C = Comp G S v ∧ IsOddUnicyclicComp G S v

noncomputable def IsTreeSet {n m : ℕ} (G : PaperGraph n m) (S : Finset (Fin m))
    (C : Set (Fin n)) : Prop :=
  ∃ v : Fin n, C = Comp G S v ∧ IsTreeComp G S v

noncomputable def OddUnicyclicCount {n m : ℕ} (G : PaperGraph n m)
    (S : Finset (Fin m)) : ℕ :=
  Nat.card {C : Set (Fin n) // IsOddUnicyclicSet G S C}

noncomputable def TreeCount {n m : ℕ} (G : PaperGraph n m)
    (S : Finset (Fin m)) : ℕ :=
  Nat.card {C : Set (Fin n) // IsTreeSet G S C}

def incidenceMatrix {n m : ℕ} (G : PaperGraph n m) :
    Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of (fun v e =>
    if G.e1 e = v ∨ G.e2 e = v then (1 : ℤ) else 0)

noncomputable def incidenceMinor {n m : ℕ} (G : PaperGraph n m)
    (i : Fin n) (S : Finset (Fin m)) (hS : S.card = n - 1) : ℤ :=
  let rho : {e : Fin m // e ∈ S} ≃
      {v : Fin n // v ∈ Finset.univ.erase i} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hS])
  Matrix.det (Matrix.of
    (fun (r c : {v : Fin n // v ∈ Finset.univ.erase i}) =>
      incidenceMatrix G r.1 (rho.symm c).1))

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → ∀ (G : PaperGraph n m),
    IsSimple G → IsConnected G →
    ∀ (i : Fin n) (S : Finset (Fin m)) (hS : S.card = n - 1)
      (c : ℕ),
      (¬ IsTU G S → incidenceMinor G i S hS = 0) ∧
      ((IsTU G S ∧ OddUnicyclicCount G S = c ∧ TreeCount G S = 1) →
        ((IsOddUnicyclicComp G S i → incidenceMinor G i S hS = 0) ∧
         (IsTreeComp G S i →
            incidenceMinor G i S hS = (2 : ℤ) ^ c ∨
            incidenceMinor G i S hS = -((2 : ℤ) ^ c))))

end Audit.A3111s14
