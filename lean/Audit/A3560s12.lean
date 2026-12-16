import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s12

inductive PaperReach {n m : ℕ} (s t : Fin m → Fin n) (es : Finset (Fin m)) : Fin n → Fin n → Prop where
  | refl (a : Fin n) : PaperReach s t es a a
  | step {a b c : Fin n} (h : PaperReach s t es a b) (e : Fin m) (he : e ∈ es)
      (hb : (s e = b ∧ t e = c) ∨ (t e = b ∧ s e = c)) : PaperReach s t es a c

def outDegPaper {n m : ℕ} (s t : Fin m → Fin n) (A : Finset (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => (s e = v ∧ t e ∉ A) ∨ (t e = v ∧ s e ∉ A))).card

def QReducedPaper {n m : ℕ} (s t : Fin m → Fin n) (q : Fin n) (D : Fin n → ℤ) : Prop :=
  (∀ v : Fin n, v ≠ q → 0 ≤ D v) ∧
    ∀ A : Finset (Fin n), A.Nonempty → (∀ v ∈ A, v ≠ q) →
      ∃ v ∈ A, D v < (outDegPaper s t A v : ℤ)

def IsSpanTreePaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) : Prop :=
  (∀ a b : Fin n, PaperReach s t Sset a b) ∧ Sset.card + 1 = n

def eligiblePaper {n m : ℕ} (s t : Fin m → Fin n) (X : Finset (Fin n)) (R : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => e ∉ R ∧ ((s e ∈ X ∧ t e ∉ X) ∨ (t e ∈ X ∧ s e ∉ X)))

def step2Paper {n m : ℕ} (s t : Fin m → Fin n) (D : Fin n → ℤ)
    (st : Finset (Fin n) × Finset (Fin m) × Finset (Fin m)) :
    Finset (Fin n) × Finset (Fin m) × Finset (Fin m) :=
  let X := st.1
  let R := st.2.1
  let T := st.2.2
  let el := eligiblePaper s t X R
  if h : el.Nonempty then
    let f := el.min' h
    let v := if s f ∈ X then t f else s f
    if D v = ((R.filter (fun e => s e = v ∨ t e = v)).card : ℤ) then
      (insert v X, insert f R, insert f T)
    else
      (X, insert f R, T)
  else
    st

def run2Paper {n m : ℕ} (s t : Fin m → Fin n) (D : Fin n → ℤ) : ℕ →
    (Finset (Fin n) × Finset (Fin m) × Finset (Fin m)) →
    Finset (Fin n) × Finset (Fin m) × Finset (Fin m)
  | 0, st => st
  | k + 1, st => if st.1 = Finset.univ then st else run2Paper s t D k (step2Paper s t D st)

def step3Paper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m))
    (st : Finset (Fin n) × Finset (Fin m) × (Fin n → ℤ)) :
    Finset (Fin n) × Finset (Fin m) × (Fin n → ℤ) :=
  let X := st.1
  let R := st.2.1
  let a := st.2.2
  let el := eligiblePaper s t X R
  if h : el.Nonempty then
    let f := el.min' h
    let v := if s f ∈ X then t f else s f
    if f ∈ Sset then
      (insert v X, insert f R,
        Function.update a v ((R.filter (fun e => s e = v ∨ t e = v)).card : ℤ))
    else
      (X, insert f R, a)
  else
    st

def run3Paper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) : ℕ →
    (Finset (Fin n) × Finset (Fin m) × (Fin n → ℤ)) →
    Finset (Fin n) × Finset (Fin m) × (Fin n → ℤ)
  | 0, st => st
  | k + 1, st => if st.1 = Finset.univ then st else run3Paper s t Sset k (step3Paper s t Sset st)

def treeOf2Paper {n m : ℕ} (s t : Fin m → Fin n) (q : Fin n) (D : Fin n → ℤ) : Finset (Fin m) :=
  (run2Paper s t D (m + 1) ({q}, ∅, ∅)).2.2

def rOf2Paper {n m : ℕ} (s t : Fin m → Fin n) (q : Fin n) (D : Fin n → ℤ) : Finset (Fin m) :=
  (run2Paper s t D (m + 1) ({q}, ∅, ∅)).2.1

def rOf3Paper {n m : ℕ} (s t : Fin m → Fin n) (q : Fin n) (Sset : Finset (Fin m)) : Finset (Fin m) :=
  (run3Paper s t Sset (m + 1) ({q}, ∅, fun _ => 0)).2.1

def divisorOf3Paper {n m : ℕ} (s t : Fin m → Fin n) (q : Fin n) (d : ℤ) (Sset : Finset (Fin m)) : Fin n → ℤ :=
  let a := (run3Paper s t Sset (m + 1) ({q}, ∅, fun _ => 0)).2.2
  Function.update a q (d - ∑ v ∈ Finset.univ \ {q}, a v)

def OnPathPaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) (e : Fin m) (a b : Fin n) : Prop :=
  e ∈ Sset ∧ ¬ PaperReach s t (Sset \ {e}) a b

def IsActivePaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) (e : Fin m) : Prop :=
  e ∉ Sset ∧ ∀ e' ∈ Sset, OnPathPaper s t Sset e' (s e) (t e) → e' < e

noncomputable def activeSetPaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun e => IsActivePaper s t Sset e)

noncomputable def passiveSetPaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) : Finset (Fin m) :=
  (Finset.univ \ Sset) \ activeSetPaper s t Sset

noncomputable def exTPaper {n m : ℕ} (s t : Fin m → Fin n) (Sset : Finset (Fin m)) : ℕ :=
  (activeSetPaper s t Sset).card

noncomputable def claim_1 : Prop :=
  ∀ {n m : ℕ} (s t : Fin m → Fin n),
    (∀ e : Fin m, s e ≠ t e) →
    (∀ a b : Fin n, PaperReach s t Finset.univ a b) →
    ∀ (q : Fin n) (d : ℤ) (D : Fin n → ℤ),
      QReducedPaper s t q D →
      (∑ v : Fin n, D v) = d →
      ((IsSpanTreePaper s t (treeOf2Paper s t q D) ∧
        QReducedPaper s t q (divisorOf3Paper s t q d (treeOf2Paper s t q D)) ∧
        (∑ v : Fin n, (divisorOf3Paper s t q d (treeOf2Paper s t q D)) v) = d ∧
        treeOf2Paper s t q (divisorOf3Paper s t q d (treeOf2Paper s t q D)) = treeOf2Paper s t q D ∧
        divisorOf3Paper s t q d (treeOf2Paper s t q D) = D ∧
        rOf2Paper s t q D = rOf3Paper s t q (treeOf2Paper s t q D) ∧
        activeSetPaper s t (treeOf2Paper s t q D) = Finset.univ \ rOf2Paper s t q D ∧
        passiveSetPaper s t (treeOf2Paper s t q D) = rOf2Paper s t q D \ treeOf2Paper s t q D ∧
        (∑ v ∈ Finset.univ \ {q}, (divisorOf3Paper s t q d (treeOf2Paper s t q D)) v) =
          (m : ℤ) - (n : ℤ) + 1 - (exTPaper s t (treeOf2Paper s t q D) : ℤ) ∧
        (divisorOf3Paper s t q d (treeOf2Paper s t q D)) q =
          d - ((m : ℤ) - (n : ℤ) + 1) + (exTPaper s t (treeOf2Paper s t q D) : ℤ)) ∧
       ∀ Sset : Finset (Fin m), IsSpanTreePaper s t Sset →
        (QReducedPaper s t q (divisorOf3Paper s t q d Sset) ∧
         (∑ v : Fin n, (divisorOf3Paper s t q d Sset) v) = d ∧
         treeOf2Paper s t q (divisorOf3Paper s t q d Sset) = Sset ∧
         divisorOf3Paper s t q d (treeOf2Paper s t q (divisorOf3Paper s t q d Sset)) =
           divisorOf3Paper s t q d Sset ∧
         rOf3Paper s t q Sset = rOf2Paper s t q (divisorOf3Paper s t q d Sset) ∧
         activeSetPaper s t Sset = Finset.univ \ rOf3Paper s t q Sset ∧
         passiveSetPaper s t Sset = rOf3Paper s t q Sset \ Sset ∧
         (∑ v ∈ Finset.univ \ {q}, (divisorOf3Paper s t q d Sset) v) =
           (m : ℤ) - (n : ℤ) + 1 - (exTPaper s t Sset : ℤ) ∧
         (divisorOf3Paper s t q d Sset) q =
           d - ((m : ℤ) - (n : ℤ) + 1) + (exTPaper s t Sset : ℤ)))

end Audit.A3560s12
