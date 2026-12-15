import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s2

def IsAssociationScheme (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A 0 = 1 ∧
  (∀ i, A i = (A i).transpose) ∧
  (∀ i p q, A i p q = 0 ∨ A i p q = 1) ∧
  (∀ p q, (∑ k, A k) p q = 1) ∧
  (∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    ∀ i j, A i * A j = ∑ k, (p i j k : ℝ) • A k)

def BelongsToScheme (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (Adj : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c : Fin (d + 1) → ℝ, Adj = ∑ k, c k • A k

noncomputable def Umat (n : ℕ) (Adj : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, (((Complex.I * (t : ℂ)) ^ k) / (Nat.factorial k : ℂ)) •
    ((Adj.map (algebraMap ℝ ℂ)) ^ k)

def AdmitsPST (n : ℕ) (Adj : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : Prop :=
  ∃ u v : Fin n, ∃ lam : ℂ, u ≠ v ∧
    Matrix.mulVec (Umat n Adj τ) (fun j => if j = u then (1 : ℂ) else 0) =
      (fun i => if i = v then lam else 0)

def IsPermMatrix (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, T i j = 0 ∨ T i j = 1) ∧
  (∀ i, ∑ j, T i j = 1) ∧
  (∀ j, ∑ i, T i j = 1)

def IsDistanceRegular (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (Adj : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ b c : ℕ → ℝ, 0 < b 0 ∧
    (∀ i : Fin (d + 1), Adj * A i =
      ∑ k : Fin (d + 1),
        (((if k.val + 1 = i.val then b (i.val - 1) else 0) +
          (if k.val = i.val then
            (b 0 - (if i.val = 0 then 0 else c i.val) -
              (if i.val = d then 0 else b i.val)) else 0) +
          (if k.val = i.val + 1 then c (i.val + 1) else 0)) • A k))

def IsAntipodalFibresTwo (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ m : Fin n → Fin n, Function.Bijective m ∧
    (∀ x, m (m x) = x) ∧
    (∀ x, m x ≠ x) ∧
    (∀ x y, A ⟨d, by omega⟩ x y = 1 ↔ m x = y)

def claim_1 : Prop :=
  ∀ (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (Adj : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ),
    IsAssociationScheme n d A →
    BelongsToScheme n d A Adj →
    AdmitsPST n Adj τ →
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ),
      IsPermMatrix n T ∧
      (∀ i, T i i = 0) ∧
      T * T = 1 ∧
      Umat n Adj τ = lam • (T.map (algebraMap ℝ ℂ)) ∧
      (∃ i : Fin (d + 1), A i = T) ∧
      (IsDistanceRegular n d A Adj →
        IsAntipodalFibresTwo n d A ∧ T = A ⟨d, by omega⟩)

end Audit.A3528s2
