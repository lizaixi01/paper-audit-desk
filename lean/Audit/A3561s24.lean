import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s24

open MvPolynomial

noncomputable def monoTerm {n : ℕ} {K : Type*} [Field K] (m : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) K := MvPolynomial.monomial m 1

noncomputable def genDegBound {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ S : Finset (Fin n →₀ ℕ),
    I = Ideal.span (monoTerm '' (S : Set (Fin n →₀ ℕ))) ∧
    ∀ m ∈ S, m.sum (fun _ e => e) ≤ 2

noncomputable def edgeRel {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (i j : Fin n) : Prop :=
  (X i * X j : MvPolynomial (Fin n) K) ∈ I

noncomputable def nbrs {n : ℕ} (adj : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun y => y ≠ x ∧ adj x y) (Classical.decPred _) Finset.univ

noncomputable def IsLeafV {n : ℕ} (adj : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ∃ y, nbrs adj x = {y}

noncomputable def IsConn {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen adj i j

noncomputable def IsCycleSeq {n : ℕ} (adj : Fin n → Fin n → Prop) (ℓ : ℕ)
    (v : ℤ → Fin n) : Prop :=
  (ℓ = 1 ∨ 3 ≤ ℓ) ∧
  (∀ i : ℤ, 0 ≤ i → i < ℓ → ∀ j : ℤ, 0 ≤ j → j < ℓ → v i = v j → i = j) ∧
  (∀ i : ℤ, 0 ≤ i → i < ℓ → adj (v i) (v (i + 1))) ∧
  v ℓ = v 0

noncomputable def HasOddCycleLen {n : ℕ} (adj : Fin n → Fin n → Prop) (ℓ : ℕ) : Prop :=
  Odd ℓ ∧ ∃ v : ℤ → Fin n, IsCycleSeq adj ℓ v

noncomputable def OddCycleVerts {n : ℕ} (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)) :
    Prop :=
  ∃ (ℓ : ℕ) (v : ℤ → Fin n), Odd ℓ ∧ IsCycleSeq adj ℓ v ∧
    S = (Finset.Ico (0 : ℤ) (ℓ : ℤ)).image (fun i => v i)

noncomputable def assP {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (t : ℕ) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {p | p.IsPrime ∧ ∃ c : MvPolynomial (Fin n) K,
    (∀ r : MvPolynomial (Fin n) K, r ∈ p ↔ ∀ s ∈ Ideal.span {c}, r * s ∈ I ^ t)}

noncomputable def minP {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {p | p.IsPrime ∧ I ≤ p ∧
    ∀ q : Ideal (MvPolynomial (Fin n) K), q.IsPrime → I ≤ q → q ≤ p → q = p}

noncomputable def IsStabIndex {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (N : ℕ) : Prop :=
  IsLeast {m : ℕ | 1 ≤ m ∧ ∀ t : ℕ, m ≤ t → assP I t = assP I m} N

noncomputable def BuildStep {n : ℕ} (adj : Fin n → Fin n → Prop)
    (P Q : Finset (Fin n)) (P' Q' : Finset (Fin n)) : Prop :=
  ∃ x ∈ P,
    P' = P ∪ nbrs adj x ∧
    (∀ y ∈ Q', ∀ z ∈ Q', ¬ adj y z) ∧
    (∀ y ∉ P' ∪ Q', ∃ z ∈ Q', adj y z) ∧
    Q' ⊆ Finset.univ \ P' ∧
    P ⊆ P' ∧
    (∀ y ∈ Q', y ∉ P')

noncomputable def SeedSet {n : ℕ} (adj : Fin n → Fin n → Prop) (P : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), OddCycleVerts adj S ∧ S ⊆ P ∧
    ∀ y ∈ P, y ∈ S ∨ ∃ z ∈ S, adj z y

noncomputable def CoverRest {n : ℕ} (adj : Fin n → Fin n → Prop)
    (P Q : Finset (Fin n)) : Prop :=
  Q ⊆ Finset.univ \ P ∧
  (∀ y ∈ Q, ∀ z ∈ Q, ¬ adj y z) ∧
  (∀ y ∉ P ∪ Q, ∃ z ∈ Q, adj y z)

inductive Reach {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Finset (Fin n) → ℕ → Prop where
  | seed (P Q : Finset (Fin n)) (k : ℕ)
      (hseed : SeedSet (edgeRel I) P) (hcov : CoverRest (edgeRel I) P Q)
      (hlen : HasOddCycleLen (edgeRel I) (2 * k + 1)) :
      Reach I (P ∪ Q) (k + 1)
  | step (P Q P' Q' : Finset (Fin n)) (t : ℕ)
      (hreach : Reach I (P ∪ Q) t) (hstep : BuildStep (edgeRel I) P Q P' Q')
      (hcov : CoverRest (edgeRel I) P' Q') :
      Reach I (P' ∪ Q') (t + 1)

noncomputable def assStar {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (t : ℕ) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {p | ∃ P : Finset (Fin n), Reach I P t ∧
    p = Ideal.span ((fun i => (X i : MvPolynomial (Fin n) K)) '' (P : Set (Fin n))) ∧
    p ∉ minP I}

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin n) K)),
    genDegBound I →
    IsConn (edgeRel I) →
    (∃ ℓ, HasOddCycleLen (edgeRel I) ℓ) →
    ∀ (s : ℕ) (N : ℕ),
      s = Set.ncard {x : Fin n | IsLeafV (edgeRel I) x} →
      IsStabIndex I N →
      (assP I N = minP I ∪ assStar I N) ∧
      (∀ k : ℕ, IsLeast {ℓ : ℕ | HasOddCycleLen (edgeRel I) ℓ} (2 * k + 1) →
        (N : ℤ) ≤ (n : ℤ) - (k : ℤ) - (s : ℤ)) ∧
      ((∃! S : Finset (Fin n), OddCycleVerts (edgeRel I) S) →
        (∀ t : ℕ, assP I t = minP I ∪ assStar I t) ∧
        (∀ t : ℕ, assP I t ⊆ assP I (t + 1))) ∧
      (∀ p : Ideal (MvPolynomial (Fin n) K), p ∈ assP I N →
        ∀ N0 : ℕ, IsLeast {m : ℕ | 1 ≤ m ∧ p ∈ assStar I m} N0 →
          ∀ t : ℕ, N0 ≤ t → p ∈ assP I t)

end Audit.A3561s24
