import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s63

open Classical

abbrev SignedGraph (n m : ℕ) : Type :=
  { p : (Fin m → Fin n) × ((Fin m → Fin n) × (Fin m → ℝ)) //
      (∀ e : Fin m, (p.1) e ≠ (p.2.1) e) ∧
      (∀ e f : Fin m,
        (((p.1) e = (p.1) f ∧ (p.2.1) e = (p.2.1) f) ∨
         ((p.1) e = (p.2.1) f ∧ (p.2.1) e = (p.1) f)) → e = f) ∧
      (∀ e : Fin m, (p.2.2) e = 1 ∨ (p.2.2) e = -1) }

def sgTail {n m : ℕ} (g : SignedGraph n m) : Fin m → Fin n :=
  g.val.1

def sgHead {n m : ℕ} (g : SignedGraph n m) : Fin m → Fin n :=
  g.val.2.1

def sgSigma {n m : ℕ} (g : SignedGraph n m) : Fin m → ℝ :=
  g.val.2.2

def graphAdj {n m : ℕ} (g : SignedGraph n m) (u v : Fin n) : Prop :=
  ∃ e : Fin m,
    (sgTail g e = u ∧ sgHead g e = v) ∨
    (sgTail g e = v ∧ sgHead g e = u)

def Reach {n m : ℕ} (g : SignedGraph n m) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (graphAdj g) u v

def ComponentBalanced {n m : ℕ} (g : SignedGraph n m) (u : Fin n) : Prop :=
  ∃ s : Fin n → ℝ,
    (∀ v : Fin n, Reach g u v → (s v = 1 ∨ s v = -1)) ∧
    (∀ e : Fin m,
      (Reach g u (sgTail g e) ∨ Reach g u (sgHead g e)) →
      sgSigma g e = s (sgTail g e) * s (sgHead g e))

def IsComponentLeast {n m : ℕ} (g : SignedGraph n m) (u : Fin n) : Prop :=
  ∀ v : Fin n, Reach g u v → u ≤ v

noncomputable def b {n m : ℕ} (g : SignedGraph n m) : ℕ :=
  Nat.card {u : Fin n // IsComponentLeast g u ∧ ComponentBalanced g u}

def adjMatrix {n m : ℕ} (g : SignedGraph n m) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    ∑ e : Fin m,
      if (sgTail g e = i ∧ sgHead g e = j) ∨
         (sgTail g e = j ∧ sgHead g e = i)
      then sgSigma g e else 0

def vertexDegree {n m : ℕ} (g : SignedGraph n m) (i : Fin n) : ℝ :=
  ∑ e : Fin m,
    if sgTail g e = i ∨ sgHead g e = i then (1 : ℝ) else 0

def degreeMatrix {n m : ℕ} (g : SignedGraph n m) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then vertexDegree g i else 0

def laplacianMatrix {n m : ℕ} (g : SignedGraph n m) : Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix g - adjMatrix g

def incidenceMatrix {n m : ℕ} (g : SignedGraph n m) : Matrix (Fin n) (Fin m) ℝ :=
  fun i e =>
    if i = sgTail g e then 1
    else if i = sgHead g e then -sgSigma g e
    else 0

def lineAdjMatrix {n m : ℕ} (g : SignedGraph n m) : Matrix (Fin m) (Fin m) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
    Matrix.transpose (incidenceMatrix g) * incidenceMatrix g

noncomputable def spectrum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Multiset ℝ :=
  Polynomial.roots (Matrix.charpoly M)

noncomputable def energy {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Multiset.sum (Multiset.map (fun x : ℝ => |x|) (spectrum M))

def laplacianSpectrumCondition {n m : ℕ} (g : SignedGraph n m) : Prop :=
  Multiset.filter (fun x : ℝ => x = 0) (spectrum (laplacianMatrix g)) =
    Multiset.replicate (b g) (0 : ℝ) ∧
  ∀ x : ℝ, x ∈ spectrum (laplacianMatrix g) → x ≠ 0 → 0 < x

def claim_1 : Prop :=
  ∀ (n m : ℕ) (g : SignedGraph n m),
    laplacianSpectrumCondition g →
      (spectrum (lineAdjMatrix g) =
        Multiset.map (fun x : ℝ => 2 - x)
          (Multiset.filter (fun x : ℝ => 0 < x) (spectrum (laplacianMatrix g)))
        + Multiset.replicate (m + b g - n) (2 : ℝ)) ∧
      (energy (lineAdjMatrix g) =
        Multiset.sum
          (Multiset.map (fun x : ℝ => |x - 2|)
            (Multiset.filter (fun x : ℝ => 0 < x) (spectrum (laplacianMatrix g))))
        + 2 * ((m + b g - n : ℕ) : ℝ))

end Audit.A3636s63
