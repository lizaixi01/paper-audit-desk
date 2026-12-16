import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s7

def pairSumUpTo (m p r : ℕ) (v : Fin m → ZMod p) : ZMod p :=
  ∑ i : Fin m, if h : i.val < r ∧ Even i.val ∧ i.val + 1 < m then v i * v ⟨i.val + 1, h.2.2⟩ else 0
def coordVal (m p : ℕ) (v : Fin m → ZMod p) (i : ℕ) : ZMod p :=
  if h : i < m then v ⟨i, h⟩ else 0
def IsTypeI (m p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∃ φ : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x : K, Q x = pairSumUpTo m p m (φ x)
def IsTypeIII (m p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∃ ς : ZMod p, ς ≠ 0 ∧ (¬ ∃ a : ZMod p, a ≠ 0 ∧ a * a = ς) ∧
    ∃ φ : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∀ x : K,
      Q x = pairSumUpTo m p (m - 2) (φ x) + coordVal m p (φ x) (m - 2) ^ 2 - ς * coordVal m p (φ x) (m - 1) ^ 2
def IsPrimElem {K : Type} [Field K] (u : K) : Prop :=
  ∀ a : K, a ≠ 0 → ∃ i : ℕ, u ^ i = a
def PlanarListed (p m : ℕ) {K : Type} [Field K] (π : K → K) : Prop :=
  (π = fun x => x ^ 2) ∨
  (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ π = fun x => x ^ (p ^ k + 1)) ∨
  (p = 3 ∧ Odd m ∧ π = fun x => x ^ 10 - x ^ 6 - x ^ 2) ∨
  (p = 3 ∧ Odd m ∧ ∃ u : K, u ≠ 0 ∧ π = fun x => x ^ 10 - u * x ^ 6 - u ^ 2 * x ^ 2) ∨
  (∃ k s : ℕ, ∃ u : K, m = 3 * k ∧ Nat.gcd k 3 = 1 ∧ ((k : ℤ) - (s : ℤ)) % 3 = 0 ∧ s ≠ k ∧ Odd (k / Nat.gcd k s) ∧ IsPrimElem u ∧ π = fun x => x ^ (p ^ s + 1) - u ^ (p ^ k - 1) * x ^ (p ^ k + p ^ (2 * k + s)))
def PlanarAB (p m : ℕ) {K : Type} [Field K] (π : K → K) : Prop :=
  (π = fun x => x ^ 2) ∨ (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ π = fun x => x ^ (p ^ k + 1))
def DQSet (p : ℕ) {K : Type} [Field K] (Q : K → ZMod p) : Type :=
  {x : K // x ≠ 0 ∧ Q x = 0}
noncomputable def hamWt {ι : Type} {p : ℕ} (f : ι → ZMod p) : ℕ :=
  Nat.card {i : ι // f i ≠ 0}
noncomputable def codeLin (p : ℕ) {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] (Q : K → ZMod p) : K →ₗ[ZMod p] (DQSet p Q → ZMod p) where
  toFun b d := Algebra.trace (ZMod p) K (b * d.1)
  map_add' b₁ b₂ := by
    ext d
    simp [add_mul, map_add]
  map_smul' s b := by
    ext d
    have hs : (s • b) * d.1 = s • (b * d.1) := by
      simp [Algebra.smul_def, mul_assoc]
    rw [hs]
    simp [map_smul]
noncomputable def countWt (p : ℕ) {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] (Q : K → ZMod p) (w : ℕ) : ℕ :=
  Nat.card {b : K // hamWt (codeLin p Q b) = w}
def OddCase (p m : ℕ) [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  Nat.card (DQSet p Q) = p ^ (m - 1) - 1 ∧
  Module.finrank (ZMod p) (LinearMap.range (codeLin p Q)) = m ∧
  (Finset.filter (fun w => countWt p Q w ≠ 0) (Finset.range (p ^ (m - 1)))).card = 3 ∧
  ∀ w : ℕ, countWt p Q w =
    if w = 0 then 1
    else if w = (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)) then ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2))
    else if w = (p - 1) * p ^ (m - 2) then p ^ (m - 1) - 1
    else if w = (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2)) then ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2))
    else 0
def EvenCase (p m : ℕ) [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] (Q : K → ZMod p) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ((ε = 1 ∧ IsTypeI m p Q) ∨ (ε = -1 ∧ IsTypeIII m p Q)) ∧
  (Nat.card (DQSet p Q) : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
  Module.finrank (ZMod p) (LinearMap.range (codeLin p Q)) = m ∧
  (Finset.filter (fun w => countWt p Q w ≠ 0) (Finset.range (Nat.card (DQSet p Q) + 1))).card = 2 ∧
  ∀ w : ℕ, (countWt p Q w : ℤ) =
    if w = 0 then 1
    else if (w : ℤ) = ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2) then (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1
    else if (w : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2)) then ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))
    else 0
def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    p.Prime → Odd p → 0 < m → Fintype.card K = p ^ m →
    ∀ (π : K → K) (c : K), c ≠ 0 → PlanarListed p m π →
    let Q : K → ZMod p := fun x => Algebra.trace (ZMod p) K (c * π x);
    (Odd m → OddCase p m Q) ∧
    (Even m → ∃ ε : ℤ, EvenCase p m Q ε ∧
      (PlanarAB p m π →
        ((∃ a : K, a * a = c) → ε = (-1 : ℤ) ^ ((((p - 1) / 2) ^ 2) * (m / 2) + 1)) ∧
        ((¬ ∃ a : K, a * a = c) → ε = -((-1 : ℤ) ^ ((((p - 1) / 2) ^ 2) * (m / 2) + 1)))))

end Audit.A3140s7
