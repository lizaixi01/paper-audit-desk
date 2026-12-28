import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s5

abbrev RSub (n r : ℕ) := {e : Finset (Fin n) // e.card = r}

abbrev QSub (n q : ℕ) := {Q : Finset (Fin n) // Q.card = q}

def zParam (q : ℕ) : ℕ := 2 ^ (50 * q ^ 3)

def IsCliqueIn (n r q : ℕ) (G : RSub n r → ℕ) (Q : QSub n q) : Prop :=
  ∀ e : RSub n r, e.1 ⊆ Q.1 → 0 < G e

def IsGeneric (q r p : ℕ) (M : Fin q → Fin r → ZMod p) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Fin q) (v : Fin k → Fin r),
    Function.Injective u → Function.Injective v →
      Matrix.det (fun i j : Fin k => M (u i) (v j)) ≠ 0

def MVec {q r p : ℕ} (K : Type) [CommRing K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p) (y : Fin r → K) : Fin q → K :=
  fun i => ∑ j : Fin r, algebraMap (ZMod p) K (M i j) * y j

def Nondeg {n r p : ℕ} (K : Type) [Field K] [Algebra (ZMod p) K]
    (f : Fin n → K) (e : RSub n r) : Prop :=
  LinearIndependent (ZMod p) (fun x : {x : Fin n // x ∈ e.1} => f x.1)

def IsOrdering {n q : ℕ} (φ : Fin q → Fin n) (Q : QSub n q) : Prop :=
  Function.Injective φ ∧ ∀ x : Fin n, x ∈ Q.1 ↔ ∃ i : Fin q, φ i = x

def PiCompatible {n r q : ℕ}
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (Q : QSub n q) (φ : Fin q → Fin n) : Prop :=
  ∀ (e : RSub n r), e.1 ⊆ Q.1 → ∀ (i : Fin q),
    ∀ (h : φ i ∈ e.1), pi e ⟨φ i, h⟩ = i

def InTemplatePart {q r n p z : ℕ} (K : Type)
    [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p) (G : RSub n r → ℕ)
    (f : Fin z → Fin n → K) (T : RSub n r → Fin z)
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (A : QSub n q → Bool) (j : Fin z) (Q : QSub n q) : Prop :=
  IsCliqueIn n r q G Q ∧ A Q = true ∧
  ∃ (φ : Fin q → Fin n) (y : Fin r → K),
    IsOrdering φ Q ∧
    PiCompatible pi Q φ ∧
    (∀ e : RSub n r, e.1 ⊆ Q.1 → T e = j ∧ Nondeg (p := p) K (f j) e) ∧
    (∀ i : Fin q, f j (φ i) = MVec (q := q) (r := r) (p := p) K M y i)

def InTemplate {q r n p z : ℕ} (K : Type)
    [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p) (G : RSub n r → ℕ)
    (f : Fin z → Fin n → K) (T : RSub n r → Fin z)
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (A : QSub n q → Bool) (Q : QSub n q) : Prop :=
  ∃ j : Fin z,
    InTemplatePart (q := q) (r := r) (n := n) (p := p) (z := z)
      K M G f T pi A j Q

def InTemplateGraph {q r n p z : ℕ} (K : Type)
    [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p) (G : RSub n r → ℕ)
    (f : Fin z → Fin n → K) (T : RSub n r → Fin z)
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (A : QSub n q → Bool) (e : RSub n r) : Prop :=
  ∃ (j : Fin z) (Q : QSub n q),
    InTemplatePart (q := q) (r := r) (n := n) (p := p) (z := z)
      K M G f T pi A j Q ∧
    e.1 ⊆ Q.1

def IsCliqueDecomposition {q r n p z : ℕ} (K : Type)
    [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p) (G : RSub n r → ℕ)
    (f : Fin z → Fin n → K) (T : RSub n r → Fin z)
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (A : QSub n q → Bool) : Prop :=
  ∀ e : RSub n r,
    InTemplateGraph (q := q) (r := r) (n := n) (p := p) (z := z)
        K M G f T pi A e ↔
      ∃! Q : QSub n q,
        InTemplate (q := q) (r := r) (n := n) (p := p) (z := z)
            K M G f T pi A Q ∧
          e.1 ⊆ Q.1

def claim_1 : Prop :=
  ∀ (q r n p a : ℕ) (K : Type)
    [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p)
    (G : RSub n r → ℕ)
    (f : Fin (zParam q) → Fin n → K)
    (T : RSub n r → Fin (zParam q))
    (pi : (e : RSub n r) → {x : Fin n // x ∈ e.1} → Fin q)
    (A : QSub n q → Bool),
    q > r →
    r ≥ 1 →
    Nat.Prime p →
    2 ^ (8 * q) < p →
    p < 2 ^ (9 * q) →
    Fintype.card K = p ^ a →
    p ^ (a - 2) < n →
    n ≤ p ^ (a - 1) →
    IsGeneric q r p M →
    (∀ j : Fin (zParam q), Function.Injective (f j)) →
    (∀ e : RSub n r, Function.Injective (pi e)) →
    IsCliqueDecomposition (q := q) (r := r) (n := n) (p := p)
      (z := zParam q) K M G f T pi A

end Audit.A3551s5
