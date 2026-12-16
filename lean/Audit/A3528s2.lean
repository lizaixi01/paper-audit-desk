import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s2

def adjMat {ι : Type} [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] : Matrix ι ι ℂ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℂ) else 0

def onesMat {ι : Type} [DecidableEq ι] : Matrix ι ι ℂ :=
  Matrix.of fun _ _ => (1 : ℂ)

noncomputable def quantumWalk {ι : Type} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑' k : ℕ, (((Complex.I * (t : ℂ)) ^ k) / (Nat.factorial k : ℂ)) • (A ^ k)

def ebasis {ι : Type} [DecidableEq ι] (u : ι) : ι → ℂ :=
  fun w => if w = u then (1 : ℂ) else 0

def permMat {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if σ j = i then (1 : ℂ) else 0

noncomputable def distMat {ι : Type} [DecidableEq ι] (G : SimpleGraph ι) (d : ℕ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if G.dist i j = d then (1 : ℂ) else 0

def IsAssocScheme {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℕ} (S : Fin (d + 1) → Matrix ι ι ℂ) : Prop :=
  S 0 = 1 ∧
  (∀ i x y, S i x y = 0 ∨ S i x y = 1) ∧
  (∀ i, Matrix.transpose (S i) = S i) ∧
  (∑ i, S i) = onesMat ∧
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    ∀ i j, S i * S j = ∑ k, (p i j k : ℂ) • S k

def BelongsToScheme {ι : Type} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {d : ℕ} (S : Fin (d + 1) → Matrix ι ι ℂ) : Prop :=
  ∃ c : Fin (d + 1) → ℂ, adjMat G = ∑ i, c i • S i

def AdmitsPSTAt {ι : Type} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (τ : ℝ) : Prop :=
  ∃ u v : ι, u ≠ v ∧ ∃ lam : ℂ, (quantumWalk (adjMat G) τ).mulVec (ebasis u) = lam • ebasis v

noncomputable def IsDistanceRegular {ι : Type} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  ∃ b c : ℕ → ℕ, ∀ u v i, G.dist u v = i →
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i - 1)).card = c i ∧
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i + 1)).card = b i

noncomputable def IsDiameter {ι : Type} [Fintype ι] (G : SimpleGraph ι) (d : ℕ) : Prop :=
  (∀ u v, G.dist u v ≤ d) ∧ ∃ u v, G.dist u v = d

noncomputable def IsAntipodalFibresSizeTwo {ι : Type} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) (d : ℕ) : Prop :=
  (∀ u, (Finset.univ.filter (fun v => v = u ∨ G.dist u v = d)).card = 2) ∧
  ∀ u v w, (v = u ∨ G.dist u v = d) → (w = v ∨ G.dist v w = d) → (w = u ∨ G.dist u w = d)

def claim_1 : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (d : ℕ) (S : Fin (d + 1) → Matrix ι ι ℂ),
    IsAssocScheme S →
    BelongsToScheme G S →
    ∀ τ : ℝ, AdmitsPSTAt G τ →
    ∃ (T : Matrix ι ι ℂ) (σ : Equiv.Perm ι) (lam : ℂ),
      T = permMat σ ∧
      (∀ x, σ x ≠ x) ∧
      (∀ x, σ (σ x) = x) ∧
      quantumWalk (adjMat G) τ = lam • T ∧
      (∃ i, T = S i) ∧
      ((IsDistanceRegular G ∧ IsDiameter G d) →
        IsAntipodalFibresSizeTwo G d ∧ T = distMat G d)

end Audit.A3528s2
