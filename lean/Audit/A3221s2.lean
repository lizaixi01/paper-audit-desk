import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s2

noncomputable def adjdb {X : Type} [DecidableEq X] (d d' : Finset X) : Prop :=
  ((d \ d') ∪ (d' \ d)).card = 1

noncomputable def prEv {R : Type} (p : PMF R) (S : Set R) : ℝ :=
  ∑' o : R, S.indicator (fun x => (p x).toReal) o

noncomputable def expv {R : Type} (p : PMF R) (f : R → ℝ) : ℝ :=
  ∑' o : R, (p o).toReal * f o

noncomputable def ploss {A D R : Type} (M : A → D → PMF R) (aux : A) (d d' : D) (o : R) : ℝ :=
  Real.log ((M aux d o).toReal / (M aux d' o).toReal)

noncomputable def alphaAt {A : Type} {X : Type} [DecidableEq X] {R : Type}
    (M : A → Finset X → PMF R) (l : ℝ) (aux : A) (d d' : Finset X) : ℝ :=
  Real.log (expv (M aux d) (fun o => Real.exp (l * ploss M aux d d' o)))

noncomputable def alphaMax {A : Type} {X : Type} [DecidableEq X] {R : Type}
    (M : A → Finset X → PMF R) (l : ℝ) : ℝ :=
  ⨆ (aux : A) (d : Finset X) (d' : Finset X) (_ : adjdb d d'), alphaAt M l aux d d'

noncomputable def dp {A : Type} {X : Type} [DecidableEq X] {R : Type}
    (M : A → Finset X → PMF R) (e δ : ℝ) : Prop :=
  ∀ (aux : A) (d d' : Finset X), adjdb d d' → ∀ S : Set R,
    prEv (M aux d) S ≤ Real.exp e * prEv (M aux d') S + δ

def Hist (A : Type) (Rs : ℕ → Type) : ℕ → Type
  | 0 => A
  | i + 1 => Hist A Rs i × Rs i

def Mech (X A : Type) (Rs : ℕ → Type) (i : ℕ) : Type :=
  Hist A Rs i → Finset X → PMF (Rs i)

noncomputable def runSeq {X A : Type} [DecidableEq X] {Rs : ℕ → Type} :
    (k : ℕ) → (∀ i : ℕ, i < k → Mech X A Rs i) → A → Finset X → PMF (Hist A Rs k)
  | 0, _, a, _ => PMF.pure a
  | k + 1, Ms, a, d =>
      (runSeq k (fun i hi => Ms i (Nat.lt_succ_of_lt hi)) a d).bind
        (fun s => (Ms k (Nat.lt_succ_self k) s d).map (fun o => (s, o)))

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [DecidableEq X] (A : Type) (Rs : ℕ → Type)
    (k : ℕ) (Ms : ∀ i : ℕ, i < k → Mech X A Rs i),
    (∀ l : ℝ,
      alphaMax (runSeq k Ms) l ≤ ∑ i : Fin k, alphaMax (fun s d => Ms i.val i.isLt s d) l)
    ∧
    (∀ e : ℝ, 0 < e →
      dp (runSeq k Ms) e (⨅ l : ℝ, Real.exp (alphaMax (runSeq k Ms) l - l * e)))

end Audit.A3221s2
