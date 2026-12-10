import Mathlib

set_option autoImplicit false

namespace Audit.A1682

noncomputable def charVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

noncomputable def unitVec {n : ℕ} (u : Fin n) : Fin n → ℝ :=
  fun i => if i = u then 1 else 0

noncomputable def walkMat {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (y : V → ℝ) : Matrix V V ℝ :=
  fun i j => Matrix.mulVec (A ^ (Fintype.equivFin V j).val) y i

def isControllableMat {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (y : V → ℝ) : Prop :=
  (walkMat A y).det ≠ 0

def isControllablePair {n : ℕ} (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (S : Finset (Fin n)) : Prop :=
  isControllableMat (X.adjMatrix ℝ) (charVec S)

noncomputable def transFunSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    RatFunc ℝ :=
  dotProduct
    (fun i => algebraMap ℝ (RatFunc ℝ) (z i))
    (Matrix.mulVec
      (Matrix.diagonal (fun _ => (RatFunc.X : RatFunc ℝ)) -
        A.map (algebraMap ℝ (RatFunc ℝ)))⁻¹
      (fun i => algebraMap ℝ (RatFunc ℝ) (z i)))

noncomputable def transFunMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    RatFunc ℝ :=
  dotProduct
    (fun i => algebraMap ℝ (RatFunc ℝ) (y i))
    (Matrix.mulVec
      (1 - (RatFunc.X : RatFunc ℝ) • A.map (algebraMap ℝ (RatFunc ℝ)))⁻¹
      (fun i => algebraMap ℝ (RatFunc ℝ) (y i)))

def isPairIsom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Prop :=
  ∃ L : Matrix (Fin n) (Fin n) ℝ,
    L * L.transpose = 1 ∧
    L * A * L.transpose = B ∧
    Matrix.mulVec L y = z

def isSimilarMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ P * A * P⁻¹ = B

noncomputable def dualDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℕ :=
  Set.ncard {μ : ℝ | ∃ v ∈ Module.End.eigenspace (Matrix.toLin' A) μ, dotProduct v y ≠ 0} - 1

def coneGraph {n : ℕ} (X : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel (fun a b =>
    match a, b with
    | none, some i => i ∈ S
    | some i, none => i ∈ S
    | some i, some j => X.Adj i j
    | none, none => False)

def pathAttachGraph {n k : ℕ} (X : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin k ⊕ Fin n) :=
  SimpleGraph.fromRel (fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inr u, Sum.inr v => X.Adj u v
    | Sum.inl i, Sum.inr u => i.val + 1 = k ∧ u ∈ S
    | Sum.inr u, Sum.inl i => i.val + 1 = k ∧ u ∈ S)

noncomputable def aCyclicMod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (fun r : ℕ => Matrix.mulVec (A ^ r) v))

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)),
    isControllablePair X S →
    ∀ σ : X ≃g X, (∀ v : Fin n, σ v ∈ S ↔ v ∈ S) → ∀ v : Fin n, σ v = v

def claim_2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)),
    isControllablePair X S ↔
    (transFunSub (X.adjMatrix ℝ) (charVec S)).denom.roots.toFinset.card = n

def claim_3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)),
    let A := X.adjMatrix ℝ
    let z := charVec S
    let zzT : Matrix (Fin n) (Fin n) ℝ := fun i j => z i * z j
    (isControllablePair X S ↔ Algebra.adjoin ℝ ({A, zzT} : Set (Matrix (Fin n) (Fin n) ℝ)) = ⊤) ∧
    (Algebra.adjoin ℝ ({A, zzT} : Set (Matrix (Fin n) (Fin n) ℝ)) = ⊤ ↔
      LinearIndependent ℝ (fun p : Fin n × Fin n => A ^ p.1.val * zzT * A ^ p.2.val) ∧
      Submodule.span ℝ (Set.range (fun p : Fin n × Fin n => A ^ p.1.val * zzT * A ^ p.2.val)) = ⊤)

def claim_4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X Y : SimpleGraph (Fin n)) [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (y z : Fin n → ℝ),
    let A := X.adjMatrix ℝ
    let B := Y.adjMatrix ℝ
    isPairIsom A y B z ↔ (isSimilarMat A B ∧ transFunMul A y = transFunMul B z)

def claim_5 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X Y : SimpleGraph (Fin n)) [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (y z : Fin n → ℝ),
    let A := X.adjMatrix ℝ
    let B := Y.adjMatrix ℝ
    isControllableMat A y →
    isControllableMat B y →
    transFunMul A y = transFunMul B z →
    isPairIsom A y B z

def claim_6 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)) (r : ℕ),
    IsLeast {k : ℕ | ∀ v : Fin n, ∃ s ∈ S, X.Reachable v s ∧ X.dist v s ≤ k} r →
    r ≤ dualDeg (X.adjMatrix ℝ) (charVec S)

def claim_7 : Prop :=
  ∀ (n : ℕ), 2 < n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj],
    (∀ u v : Fin n, ∃ σ : X ≃g X, σ u = v) →
    ∀ S : Finset (Fin n), ¬ isControllablePair X S

def claim_8 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X Y : SimpleGraph (Fin n)) [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (S T : Finset (Fin n)),
    isPairIsom (X.adjMatrix ℝ) (charVec S) (Y.adjMatrix ℝ) (charVec T) ↔
    ((X.adjMatrix ℝ).charpoly = (Y.adjMatrix ℝ).charpoly ∧
     letI := Classical.decRel (coneGraph X S).Adj
     letI := Classical.decRel (coneGraph Y T).Adj
     ((coneGraph X S).adjMatrix ℝ).charpoly = ((coneGraph Y T).adjMatrix ℝ).charpoly)

def claim_9 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)),
    let C := coneGraph X S
    letI := Classical.decRel C.Adj
    isControllablePair X S ↔
    isControllableMat (C.adjMatrix ℝ) (fun a : Option (Fin n) => if a = none then 1 else 0)

def claim_10 : Prop :=
  ∀ (n k : ℕ) (hk : 1 ≤ k), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S : Finset (Fin n)),
    let Yk : SimpleGraph (Fin k ⊕ Fin n) := pathAttachGraph X S
    letI := Classical.decRel Yk.Adj
    isControllablePair X S →
    isControllableMat (Yk.adjMatrix ℝ)
      (fun a : Fin k ⊕ Fin n => if a = Sum.inl ⟨0, hk⟩ then 1 else 0)

def claim_11 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X Y : SimpleGraph (Fin n)) [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (S T : Finset (Fin n)),
    isPairIsom (X.adjMatrix ℝ) (charVec S) (Y.adjMatrix ℝ) (charVec T) →
    isControllablePair X S →
    isControllablePair Y T →
    let WS := walkMat (X.adjMatrix ℝ) (charVec S)
    let WT := walkMat (Y.adjMatrix ℝ) (charVec T)
    let Q := WT * WS⁻¹
    Q * Q.transpose = 1 ∧
    Q * (X.adjMatrix ℝ) * Q⁻¹ = Y.adjMatrix ℝ ∧
    Matrix.mulVec Q (charVec S) = charVec T

def claim_12 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (S T : Finset (Fin n)),
    isPairIsom (X.adjMatrix ℝ) (charVec S) (X.adjMatrix ℝ) (charVec T) →
    isControllablePair X S →
    isControllablePair X T →
    let WS := walkMat (X.adjMatrix ℝ) (charVec S)
    let WT := walkMat (X.adjMatrix ℝ) (charVec T)
    let Q := WT * WS⁻¹
    Q * X.adjMatrix ℝ = X.adjMatrix ℝ * Q ∧ Q ^ 2 = 1

def claim_13 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (u v : Fin n),
    (letI := Classical.decRel (X.induce {w : Fin n | w ≠ u}).Adj
     letI := Classical.decRel (X.induce {w : Fin n | w ≠ v}).Adj
     ((X.induce {w : Fin n | w ≠ u}).adjMatrix ℝ).charpoly =
       ((X.induce {w : Fin n | w ≠ v}).adjMatrix ℝ).charpoly) →
    let A := X.adjMatrix ℝ
    let M₁ := aCyclicMod A (unitVec u + unitVec v)
    let M₂ := aCyclicMod A (unitVec u - unitVec v)
    (∀ x ∈ M₁, ∀ y ∈ M₂, dotProduct x y = 0) ∧
    (Submodule.span ℝ (Set.range (fun r : ℕ => Matrix.mulVec (A ^ r) (unitVec u))) ⊔
     Submodule.span ℝ (Set.range (fun r : ℕ => Matrix.mulVec (A ^ r) (unitVec v))) = ⊤ →
     IsCompl M₁ M₂)

def claim_14 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (u : Fin n),
    letI := Classical.decRel (X.induce {w : Fin n | w ≠ u}).Adj
    isControllablePair X ({u} : Finset (Fin n)) ↔
    IsCoprime
      ((X.induce {w : Fin n | w ≠ u}).adjMatrix ℝ).charpoly
      (X.adjMatrix ℝ).charpoly

def claim_15 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (X : SimpleGraph (Fin n)) [DecidableRel X.Adj],
    Irreducible (X.adjMatrix ℚ).charpoly →
    isControllablePair X Finset.univ ∧
    ∀ u : Fin n, isControllablePair X ({u} : Finset (Fin n))

end Audit.A1682
