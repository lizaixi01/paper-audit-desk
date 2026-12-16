import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s25

def gogTrapezoid (n k : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
  (∀ i j, ¬(1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ min k (n + 1 - i)) → d i j = 0) ∧
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j + 1 ≤ min k (n + 1 - i) → d i j < d i (j + 1)) ∧
  (∀ i j, 1 ≤ i → i + 1 ≤ n → 1 ≤ j → j ≤ min k (n + 1 - (i + 1)) → d i j ≤ d (i + 1) j) ∧
  (∀ i j, 1 ≤ i → i + 1 ≤ n → 2 ≤ j → j ≤ min k (n + 1 - i) → d (i + 1) (j - 1) ≤ d i j) ∧
  (∀ j, 1 ≤ j → j ≤ k → d 1 j = j) ∧
  (∀ i, 1 ≤ i → i + k ≤ n + 1 → d i k ≤ i + k - 1)

noncomputable def M_count (k n : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.card { d : ℕ → ℕ → ℕ // gogTrapezoid n k d ∧ ∀ i, 1 ≤ i → i ≤ k → d (n - k + i) (k - i + 1) = a i }

def inLandOfGog (k n : ℕ) (a : ℕ → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
  a 1 ≤ n ∧
  (∀ i, 1 ≤ i → i < k → a (i + 1) ≤ a i) ∧
  (∀ i, 1 ≤ i → i ≤ k → k - i + 1 ≤ a i)

def inBarLandOfGog (k n : ℕ) (a : ℕ → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
  a 1 ≤ n + 1 ∧
  (∀ i, 1 ≤ i → i < k → a (i + 1) ≤ a i) ∧
  (∀ i, 1 ≤ i → i ≤ k → k - i ≤ a i) ∧
  (a 1 = n + 1 → 2 ≤ k → a 2 ≤ n) ∧
  (n = k → a 1 = k → 2 ≤ k → a 2 < k)

def tildeT (k n : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i, (i = 0 ∨ k < i) → b i = 0) ∧
  b 1 ≤ n - 1 ∧
  (∀ i, 1 ≤ i → i < k → b (i + 1) ≤ b i) ∧
  (∀ i, 1 ≤ i → i ≤ k → k - i + 1 ≤ b i ∧ b i ≤ a i)

noncomputable def tildeM : ℕ → ℕ → (ℕ → ℕ) → ℤ
  | 0, _, _ => 0
  | k' + 1, n, a =>
    let _ := Classical.propDecidable
    if inBarLandOfGog (k' + 1) n a then
      if inLandOfGog (k' + 1) n a then
        if n > k' + 1 then
          ∑ᶠ b : ℕ → ℕ, if tildeT (k' + 1) n a b then (M_count (k' + 1) (n - 1) b : ℤ) else 0
        else if k' + 1 > 1 then
          tildeM k' n (fun i => a (i + 1))
        else if a 1 = 1 then 1 else 0
      else 0
    else 0

def diffStep (i : ℕ) (G : (ℕ → ℕ) → ℤ) (x : ℕ → ℕ) : ℤ :=
  G x - G (fun j => if j = i then x j - 1 else x j)

noncomputable def applyP (k : ℕ) (a : ℕ → ℕ) (F : (ℕ → ℕ) → ℤ) (x : ℕ → ℕ) : ℤ :=
  let _ := Classical.propDecidable
  let aExt : ℕ → ℕ := fun i => if 1 ≤ i ∧ i ≤ k then a i else 0
  let S : Finset ℕ := (Finset.Icc 1 k).filter (fun i => aExt i > aExt (i + 1))
  (S.sort (· ≤ ·)).foldr diffStep F x

def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
  (∀ (n : ℕ) (a : ℕ → ℕ),
    n > k → inLandOfGog k n a →
    applyP k a (tildeM k n) a =
      tildeM k (n - 1) (fun i => if i = 1 then a 1 else min (a (i - 1) - 1) (a i))) ∧
  (∀ (n : ℕ) (a : ℕ → ℕ),
    inBarLandOfGog k n a →
    (∀ i, 1 ≤ i → i ≤ k → a i = k - i → tildeM k n a = 0) ∧
    (a 1 = n + 1 → tildeM k n a = 0) ∧
    (1 < k → tildeM k k (fun i => if i = 1 then k else a i) =
      tildeM (k - 1) k (fun i => a (i + 1))) ∧
    tildeM 1 1 (fun _ => 1) = 1)

end Audit.A3004s25
