import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s6

def DQFinset {p : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K] (Q : K → ZMod p) : Finset K :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

def isQuadraticForm {p : ℕ} (m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∃ a : Fin m → Fin m → ZMod p,
    ∀ x : K, Q x = ∑ i : Fin m, ∑ j : Fin m,
      if i ≤ j then a i j * e x i * e x j else 0

def isBentQuadratic {p : ℕ} (m : ℕ) {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∀ lam : K, ‖∑ x : K, omegaP p ^ ((Q x - Algebra.trace (ZMod p) K (lam * x)).val)‖ =
    (p : ℝ) ^ (m / 2)

def termAt {m : ℕ} {K : Type} {p : ℕ} [Field K] [Algebra (ZMod p) K]
    (e : K → Fin m → ZMod p) (x : K) (i : ℕ) : ZMod p :=
  if h : i < m then e x ⟨i, h⟩ else 0

def pairB {m : ℕ} {K : Type} {p : ℕ} [Field K] [Algebra (ZMod p) K]
    (e : K → Fin m → ZMod p) (bound : ℕ) (x : K) : ZMod p :=
  ∑ i ∈ Finset.range bound, termAt e x (2 * i) * termAt e x (2 * i + 1)

def isTypeI {p : ℕ} (m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x : K,
    Q x = pairB (fun y i => e y i) (m / 2) x

def isTypeIII {p : ℕ} (m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∃ sz : ZMod p,
    sz ≠ 0 ∧ (∀ y : ZMod p, y ^ 2 ≠ sz) ∧
    ∀ x : K, Q x = pairB (fun y i => e y i) ((m - 2) / 2) x +
      (termAt (fun y i => e y i) x (m - 2)) ^ 2 -
      sz * (termAt (fun y i => e y i) x (m - 1)) ^ 2

noncomputable def traceCodeMap {p : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] (Q : K → ZMod p) :
    K →ₗ[ZMod p] (↥(DQFinset Q) → ZMod p) where
  toFun b := fun d => Algebra.trace (ZMod p) K (b * d.val)
  map_add' := by
    intro x y
    funext d
    simp [add_mul]
  map_smul' := by
    intro r x
    funext d
    simp [smul_mul_assoc]

def hammingWeight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ZMod p) : ℕ :=
  (Finset.univ.filter (fun d => c d ≠ 0)).card

noncomputable def codeWeightCount {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (w : ℕ) : ℕ :=
  Nat.card {c : C // hammingWeight (c : ι → ZMod p) = w}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Even m →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
  Fintype.card K = p ^ m → Module.finrank (ZMod p) K = m →
  ∀ (Q : K → ZMod p), isQuadraticForm m Q → isBentQuadratic m Q →
  ∀ ε : ℤ, (ε = 1 ∧ isTypeI m Q) ∨ (ε = -1 ∧ isTypeIII m Q) →
  let C := LinearMap.range (traceCodeMap Q)
  ((DQFinset Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
  Module.finrank (ZMod p) C = m ∧
  (Finset.filter (fun w => codeWeightCount C w ≠ 0)
    (Finset.Ioo 0 ((DQFinset Q).card + 1))).card = 2 ∧
  codeWeightCount C 0 = 1 ∧
  (codeWeightCount C ((p - 1) * p ^ (m - 2)) : ℤ) =
    (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
  (codeWeightCount C (((p - 1 : ℤ) * ((p : ℤ) ^ (m - 2) +
    ε * (p : ℤ) ^ ((m - 2) / 2))).toNat) : ℤ) =
    ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))

end Audit.A3140s6
