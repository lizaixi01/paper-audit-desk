import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s2

noncomputable def KL (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def rowSum (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, X i j

noncomputable def colSum (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, X i j

noncomputable def innerProd (n : ℕ) (C X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * X i j

noncomputable def fUOT (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (τ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  innerProd n C X + τ * KL n (rowSum n X) a + τ * KL n (colSum n X) b

noncomputable def Hentropy (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  - ∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1)

noncomputable def gUOT (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (τ η : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  innerProd n C X - η * Hentropy n X + τ * KL n (rowSum n X) a + τ * KL n (colSum n X) b

noncomputable def Bmat (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (u i / η) * Real.exp (-C i j / η) * Real.exp (v j / η)

noncomputable def supNormVec (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i => |x i|))

noncomputable def supNormMat (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (fun i => sSup (Set.range (fun j => |C i j|))))

noncomputable def Rquant (n : ℕ) (a b : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : ℝ :=
  max (supNormVec n (fun i => Real.log (a i))) (supNormVec n (fun i => Real.log (b i))) +
    max (Real.log (n : ℝ)) ((1 / η) * supNormMat n C - Real.log (n : ℝ))

noncomputable def Squant (n : ℕ) (α β : ℝ) : ℝ :=
  (1 / 2) * (α + β) + 1 / 2 + 1 / (4 * Real.log (n : ℝ))

noncomputable def Tquant (n : ℕ) (α β : ℝ) : ℝ :=
  ((α + β) / 2) * (Real.log ((α + β) / 2) + 2 * Real.log (n : ℝ) - 1) + Real.log (n : ℝ) + 5 / 2

noncomputable def Uquant (n : ℕ) (α β τ ε : ℝ) : ℝ :=
  max (Squant n α β + Tquant n α β)
    (max (2 * ε) (max (4 * ε * Real.log (n : ℝ) / τ) (4 * ε * (α + β) * Real.log (n : ℝ) / τ)))

noncomputable def sinkhornStep (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (τ η : ℝ) (k : ℕ) (u v : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  if k % 2 = 0 then
    ((fun i => (u i / η + Real.log (a i) - Real.log (rowSum n (Bmat n C η u v) i)) * (η * τ / (η + τ))), v)
  else
    (u, (fun j => (v j / η + Real.log (b j) - Real.log (colSum n (Bmat n C η u v) j)) * (η * τ / (η + τ))))

noncomputable def sinkhornIter (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (τ η : ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => 0, fun _ => 0)
  | (k + 1) =>
    let uv := sinkhornIter n C a b τ η k
    sinkhornStep n C a b τ η k uv.1 uv.2

noncomputable def Xk (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (τ η : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Bmat n C η (sinkhornIter n C a b τ η k).1 (sinkhornIter n C a b τ η k).2

def IsOptimalUOT (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (τ : ℝ)
    (Xh : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ Xh i j) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ X i j) → fUOT n C a b τ Xh ≤ fUOT n C a b τ X

def IsEpsApprox (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (τ ε : ℝ)
    (X Xh : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  innerProd n C X + τ * KL n (rowSum n X) a + τ * KL n (colSum n X) b ≤
    innerProd n C Xh + τ * KL n (rowSum n Xh) a + KL n (colSum n Xh) b + ε

def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (τ ε : ℝ) (k : ℕ),
    2 ≤ n →
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    0 < ∑ i : Fin n, a i → 0 < ∑ i : Fin n, b i → 0 < τ →
    (∀ i j, 0 ≤ C i j) →
    0 < ε →
    ∀ Xh : Matrix (Fin n) (Fin n) ℝ, IsOptimalUOT n C a b τ Xh →
      let α := ∑ i : Fin n, a i
      let β := ∑ i : Fin n, b i
      let U := Uquant n α β τ ε
      let η := ε / U
      let R := Rquant n a b C η
      (1 : ℝ) + (τ * U / ε + 1) * (Real.log (8 * η * R) + Real.log (τ * (τ + 1)) + 3 * Real.log (U / ε)) ≤ (k : ℝ) →
      IsEpsApprox n C a b τ ε (Xk n C a b τ η k) Xh

end Audit.A2710s2
