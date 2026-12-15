import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s11

def bipartiteDoubleAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * (if p.2 = q.2 then 0 else 1)

noncomputable def transitionMatrix {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / ((Nat.factorial k : ℕ) : ℂ)) •
    ((fun p q => ((M p q : ℝ) : ℂ)) ^ k)

noncomputable def hasPSTAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (u : Fin n) : Prop :=
  ∃ lam : ℂ, ∀ w : Fin n × Fin 2,
    Matrix.mulVec (transitionMatrix (bipartiteDoubleAdj A) t)
      (Pi.single (u, (0 : Fin 2)) (1 : ℂ)) w =
    if w = (u, (1 : Fin 2)) then lam else 0

def gcdEigen {d : ℕ} (θ : Fin (d + 1) → ℤ) : ℕ :=
  (List.ofFn θ).foldl (fun acc x => Nat.gcd acc (Int.natAbs x)) 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (θ : Fin (d + 1) → ℤ)
    (f : Fin (d + 1) → ℕ) (m : Fin (d + 1) → ℤ),
    A.IsSymm →
    (∀ p q : Fin n, A p q = 0 ∨ A p q = 1) →
    (∀ p : Fin n, A p p = 0) →
    (∀ i j : Fin (d + 1), i < j → θ j < θ i) →
    (∀ i : Fin (d + 1), ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ∀ w : Fin n, Matrix.mulVec A v w = (θ i : ℝ) * v w) →
    (∀ i : Fin (d + 1), Odd (m i)) →
    (∀ i : Fin (d + 1), θ i = (2 : ℤ) ^ (f i) * m i) →
    ∀ u : Fin n,
      (((∃ t : ℝ, hasPSTAt A t u) ↔
        ((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
         (∀ i j : Fin (d + 1), m i ≡ m j [ZMOD 4]))) ∧
       (((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
         (∀ i j : Fin (d + 1), m i ≡ m j [ZMOD 4])) →
        hasPSTAt A (Real.pi / (2 * ((gcdEigen θ : ℕ) : ℝ))) u))

end Audit.A3528s11
