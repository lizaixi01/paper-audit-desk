import Mathlib

set_option autoImplicit false

namespace Audit.A1640s9

noncomputable def indFun (X : Set (ℕ → ℝ)) : (ℕ → ℝ) → ℚ :=
  Set.indicator X (fun _ => 1)

def catalanCut (a b k : ℕ) : ℕ :=
  (k / b) * (a + b) + a + (k % b) + 1

def catalanPolytope (a b n : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i, n * (a + b) ≤ i → x i = 0) ∧ (∀ i, 0 ≤ x i) ∧
    (∑ i ∈ Finset.range (n * (a + b)), x i) = ((n * b : ℕ) : ℝ) ∧
    ∀ k ∈ Finset.range (n * b), ((k + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range (catalanCut a b k), x i}

def intervalsFrom (a b : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, off => (off, p) :: intervalsFrom a b ps (off + p * (a + b))

def partsOf {n : ℕ} (f : Fin n → Fin (n + 1)) : Multiset ℕ :=
  ∑ i ∈ Finset.univ, Multiset.replicate (f i).val (i.val + 1)

def uniformPolytope (a b : ℕ) {n : ℕ} (f : Fin n → Fin (n + 1)) : Set (ℕ → ℝ) :=
  {x | (∀ i, (∑ j ∈ Finset.univ, (j.val + 1) * (f j).val) * (a + b) ≤ i → x i = 0) ∧
    (∀ i, 0 ≤ x i) ∧
    ∀ iv ∈ intervalsFrom a b ((partsOf f).sort (fun x y : ℕ => x ≥ y)) 0,
      (∑ i ∈ Finset.Ico iv.1 (iv.1 + iv.2 * (a + b)), x i) = ((iv.2 * b : ℕ) : ℝ)}

def zOf {n : ℕ} (f : Fin n → Fin (n + 1)) : ℚ :=
  ∏ i ∈ Finset.univ, (((i.val + 1 : ℕ) : ℚ) ^ (f i).val *
    ((Nat.factorial (f i).val : ℕ) : ℚ))

def omegaBar (r n : ℕ) : Set ({S : Finset (Fin n) // S.card = r} → ℝ) :=
  convexHull ℝ (insert 0 {x | ∃ i, x = Pi.single i (1 : ℝ)})

noncomputable def catalanPoint (a b n : ℕ) : ({S : Finset (Fin (n * (a + b))) // S.card = n * b} → ℝ) :=
  fun _ => (1 : ℝ) / (((Fintype.card {S : Finset (Fin (n * (a + b))) // S.card = n * b} : ℕ) : ℝ) + 1)

def claim_1 : Prop :=
  ∀ a b n : ℕ, 0 < a → 0 < b → 0 < n →
    indFun (catalanPolytope a b n) =
      (∑ f ∈ Finset.filter (fun f : Fin n → Fin (n + 1) =>
        (∑ i ∈ Finset.univ, (i.val + 1) * (f i).val) = n) Finset.univ,
        (1 / zOf f) • indFun (uniformPolytope a b f)) ∧
    catalanPoint a b n ∈ interior (omegaBar (n * b) (n * (a + b)))

end Audit.A1640s9
