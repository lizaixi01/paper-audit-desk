import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6942

noncomputable def pAvg {a : Type*} (s : Finset a) (f : a → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x

def pSj {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X)) (j : Fin k) (x : X) :
    Finset (Fin k → X) :=
  S.filter (fun s => s j = x)

def pHomogeneous {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X), (pSj S j x).card = (pSj S j y).card

def pTwoDegrees {X : Type*} {k : ℕ} (S : Finset (Fin k → X)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ i j : Fin k, i ≠ j → s i = t i → s j = t j → s = t

noncomputable def pConv {X : Type*} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (x : X) : ℝ :=
  pAvg (pSj S j x) (fun s => ∏ i ∈ Finset.univ.erase j, h i (s i))

noncomputable def pAssoc {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) (x : X) : ℝ :=
  if x ∈ U then p⁻¹ else 0

noncomputable def pCharMeas {X : Type*} [Fintype X] [DecidableEq X] (U : Finset X) (x : X) : ℝ :=
  if x ∈ U then (Fintype.card X : ℝ) / (U.card : ℝ) else 0

noncomputable def pBinomWeight {X : Type*} [Fintype X] {m : ℕ} (p : ℝ)
    (U : Fin m → Finset X) : ℝ :=
  ∏ i : Fin m, p ^ (U i).card * (1 - p) ^ (Fintype.card X - (U i).card)

noncomputable def pBinomProb {X : Type*} [Fintype X] {m : ℕ} (p : ℝ)
    (E : (Fin m → Finset X) → Prop) : ℝ :=
  open Classical in
  ∑ U : Fin m → Finset X, if E U then pBinomWeight p U else 0

def pSjZ {n : ℕ} {X : Finset (ZMod n)} {k : ℕ} (S : Finset (Fin k → X)) (j : Fin k)
    (x : ZMod n) : Finset (Fin k → X) :=
  S.filter (fun s => (s j : ZMod n) = x)

noncomputable def pConvZ {n : ℕ} {X : Finset (ZMod n)} {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (h : Fin k → X → ℝ) (x : ZMod n) : ℝ :=
  pAvg (pSjZ S j x) (fun s => ∏ i ∈ Finset.univ.erase j, h i (s i))

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Finset (ZMod n)) (k : ℕ) (S : Finset (Fin k → X)),
    pHomogeneous S → pTwoDegrees S →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (j : Fin k) (L : Finset (Fin k)), j ∉ L → L.card + 1 < k →
    ∀ x : ZMod n,
      1 - 2 * Real.exp (-(p ^ L.card * ((pSjZ S j x).card : ℝ) / 16)) ≤
        pBinomProb (m := k) p (fun U =>
          pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => 1) x ≤ 3 / 2)

def pStrictlyBalanced (r v k : ℕ) (edges : Fin k → Finset (Fin v)) : Prop :=
  r < v ∧
  (∀ i, (edges i).card = r) ∧
  Function.Injective edges ∧
  ∀ (V' : Finset (Fin v)) (E' : Finset (Fin k)),
    r < V'.card →
    (∀ i ∈ E', edges i ⊆ V') →
    (V' ≠ Finset.univ ∨ E' ≠ Finset.univ) →
    ((E'.card : ℝ) - 1) / ((V'.card : ℝ) - (r : ℝ)) <
      ((k : ℝ) - 1) / ((v : ℝ) - (r : ℝ))

noncomputable def pMR (r v k : ℕ) : ℝ := ((k : ℝ) - 1) / ((v : ℝ) - (r : ℝ))

noncomputable def pCopies (r n v k : ℕ) (edges : Fin k → Finset (Fin v))
    (hcard : ∀ i, (edges i).card = r) :
    Finset (Fin k → { e : Finset (Fin n) // e.card = r }) :=
  Finset.univ.image (fun φ : Fin v ↪ Fin n =>
    fun i : Fin k => ⟨(edges i).map φ, by rw [Finset.card_map, hcard i]⟩)

def claim_2 : Prop :=
  ∀ (r v k : ℕ) (edges : Fin k → Finset (Fin v)) (h : pStrictlyBalanced r v k edges),
    ∀ (n : ℕ) (j : Fin k) (L : Finset (Fin k)), j ∉ L → L.card + 1 < k →
    ∀ (e : { s : Finset (Fin n) // s.card = r }),
    ∀ (p : ℝ), (n : ℝ) ^ (-(1 / pMR r v k)) ≤ p → p ≤ 1 →
      ∃ (a A : ℝ), 0 < a ∧ 0 < A ∧
        1 - 2 * (n : ℝ) ^ v * Real.exp (-(A * (n : ℝ) ^ a)) ≤
          pBinomProb (m := k) p (fun U =>
            pConv (pCopies r n v k edges h.2.1) j
              (fun i => if i ∈ L then pCharMeas (U i) else fun _ => 1) e ≤ 3 / 2)

end Audit.A6942
