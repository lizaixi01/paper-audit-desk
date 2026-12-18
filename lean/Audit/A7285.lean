import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7285

open Classical

noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

abbrev Coloring (N : ℕ) : Type := Sym2 (Fin N) → Bool

noncomputable def colorGraph {N : ℕ} (G : SimpleGraph (Fin N)) (col : Coloring N)
    (q : Bool) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun u v => G.Adj u v ∧ col (s(u, v)) = q)

def InducedMonoCopyIn {n N : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (col : Coloring N) (b : Bool) : Prop :=
  ∃ f : H ↪g G, ∀ u v, H.Adj u v → col (s(f u, f v)) = b

def RamseyUniversal {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ) : Prop :=
  ∀ col : Coloring N, ∃ b : Bool, ∀ H : SimpleGraph (Fin n), InducedMonoCopyIn H G col b

def HasInducedRamsey {n : ℕ} (H : SimpleGraph (Fin n)) (N : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin N), ∀ col : Coloring N, ∃ b : Bool, InducedMonoCopyIn H G col b

noncomputable def BiDenseSubset {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N))
    (eps rho : ℝ) : Prop :=
  ∀ A B : Finset (Fin N), A ⊆ U → B ⊆ U → Disjoint A B → A.Nonempty → B.Nonempty →
    eps * (U.card : ℝ) ≤ (A.card : ℝ) → eps * (U.card : ℝ) ≤ (B.card : ℝ) →
    rho ≤ (G.edgeDensity A B : ℝ)

noncomputable def BiDenseGraph {N : ℕ} (G : SimpleGraph (Fin N)) (eps rho : ℝ) : Prop :=
  BiDenseSubset G Finset.univ eps rho

noncomputable def DenseGraph {N : ℕ} (G : SimpleGraph (Fin N)) (alpha beta rho : ℝ)
    (Delta : ℕ) : Prop :=
  ∃ (t : ℕ) (S : Fin t → Finset (Fin N)) (d : Fin t → ℕ),
    (∀ i, alpha * (N : ℝ) ≤ ((S i).card : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∑ i, d i) + t = Delta + 1 ∧
    (∀ i, BiDenseSubset G (S i) (rho ^ (2 * d i)) rho) ∧
    (∀ i j, i < j → ∀ v, v ∈ S i →
      (1 - beta) * ((S j).card : ℝ) ≤ (((G.neighborFinset v) ∩ (S j)).card : ℝ))

noncomputable def DenseColoring {N : ℕ} (G : SimpleGraph (Fin N)) (col : Coloring N)
    (alpha beta rho : ℝ) (D1 D2 : ℕ) : Prop :=
  DenseGraph (colorGraph G col true) alpha beta rho D1 ∨
  DenseGraph (colorGraph G col false) alpha beta rho D2

noncomputable def Universal (alpha beta rho : ℝ) (D1 D2 : ℕ) : Prop :=
  ∀ (N : ℕ) (col : Coloring N),
    DenseColoring (SimpleGraph.completeGraph (Fin N)) col alpha beta rho D1 D2

noncomputable def DenseColoringF {N : ℕ} (G : SimpleGraph (Fin N)) (col : Coloring N)
    (alpha beta rho : ℝ) (f : ℝ → ℕ → ℝ) (D1 D2 : ℕ) : Prop :=
  ∃ (q : Bool) (t : ℕ) (S : Fin t → Finset (Fin N)) (d : Fin t → ℕ),
    (∀ i, alpha * (N : ℝ) ≤ ((S i).card : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∑ i, d i) + t = (if q then D1 else D2) + 1 ∧
    (∀ i, BiDenseSubset (colorGraph G col q) (S i) (f rho (d i)) rho) ∧
    (∀ i j, i < j → ∀ v, v ∈ S i →
      (((colorGraph G col (!q)).neighborFinset v ∩ (S j)).card : ℝ) ≤ beta * ((S j).card : ℝ))

noncomputable def UniversalF (alpha beta rho : ℝ) (f : ℝ → ℕ → ℝ) (D1 D2 : ℕ) : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (col : Coloring N),
    DenseColoringF G col alpha beta rho f D1 D2

noncomputable def PseudoRandom {N : ℕ} (G : SimpleGraph (Fin N)) (p lam : ℝ) : Prop :=
  ∀ A B : Finset (Fin N), A.Nonempty → B.Nonempty →
    |(G.edgeDensity A B : ℝ) - p| ≤ lam / Real.sqrt ((A.card : ℝ) * (B.card : ℝ))

def Dh (h : ℕ) : ℕ := 2 ^ h - 1

noncomputable def alphaH (f : ℝ → ℕ → ℝ) (rho : ℝ) (h : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * (h : ℤ))) * (f rho 0)⁻¹ * (f rho (2 ^ h - 1))⁻¹ *
    ∏ i ∈ Finset.range (h + 1), (f rho (2 ^ i - 1)) ^ 2

noncomputable def Nmax (n Delta : ℕ) : ℕ := 2 ^ (84 * Delta + 2) * Delta ^ (32 * Delta) * n

def claim_1 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    ∃ N : ℕ, (N : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) * log2 (n : ℝ)) ∧ HasInducedRamsey H N

def claim_2 : Prop :=
  ∃ c : ℝ, ∀ (n N : ℕ) (G : SimpleGraph (Fin N)) (lam : ℝ),
    PseudoRandom G (1 / 2) lam →
    lam ≤ (2 : ℝ) ^ (-(c * (n : ℝ) * log2 (n : ℝ))) * (N : ℝ) →
    RamseyUniversal G n

def claim_3 : Prop :=
  ∀ (alpha beta rho : ℝ) (D1 D2 : ℕ),
    4 * ((D2 : ℝ) + 1) * rho ≤ beta →
    Universal alpha beta rho D1 D2 →
    Universal ((1 / 2) * rho ^ (2 * D1) * alpha) beta rho D1 (2 * D2 + 1)

def claim_4 : Prop :=
  ∀ (h : ℕ) (rho : ℝ),
    Universal ((2 : ℝ) ^ (-(2 * (h : ℤ))) * rho ^ (6 * (Dh h : ℤ) - 4 * (h : ℤ)))
      (2 * ((Dh h : ℝ) + 1) * rho) rho (Dh h) (Dh h)

def claim_5 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (eps rho : ℝ) (B : Finset (Fin n)),
    0 < n →
    BiDenseGraph G eps rho →
    1 / (n : ℝ) ≤ eps →
    2 * eps * (n : ℝ) ≤ (B.card : ℝ) →
    ((Finset.univ.filter (fun v =>
        ((G.neighborFinset v ∩ B).card : ℝ) < (rho / 2) * (B.card : ℝ))).card : ℝ) <
      3 * eps * (n : ℝ)

def claim_6 : Prop :=
  ∀ (N n Delta : ℕ) (rho alpha : ℝ) (G : SimpleGraph (Fin N)),
    rho ≤ 1 / 30 →
    4 * (2 / rho) ^ (2 * Delta) * alpha⁻¹ * (n : ℝ) ≤ (N : ℝ) →
    DenseGraph G alpha (1 / (2 * (Delta : ℝ))) rho Delta →
    ∀ H : SimpleGraph (Fin n), H.maxDegree ≤ Delta → SimpleGraph.IsContained H G

def claim_7 : Prop :=
  ∀ (n Delta : ℕ), 2 ≤ Delta →
    ∀ col : Coloring (Nmax n Delta),
      ∃ q : Bool, ∀ H : SimpleGraph (Fin n), H.maxDegree = Delta →
        SimpleGraph.IsContained H
          (colorGraph (SimpleGraph.completeGraph (Fin (Nmax n Delta))) col q)

def claim_8 : Prop :=
  ∀ (alpha beta rho : ℝ) (f : ℝ → ℕ → ℝ) (D1 D2 : ℕ),
    4 * ((D2 : ℝ) + 1) * rho ≤ beta →
    UniversalF alpha beta rho f D1 D2 →
    UniversalF ((1 / 2) * f rho D1 * alpha) beta rho f D1 (2 * D2 + 1)

def claim_9 : Prop :=
  ∀ (h : ℕ) (rho : ℝ) (f : ℝ → ℕ → ℝ),
    f rho 0 = 1 →
    UniversalF (alphaH f rho h) ((2 : ℝ) ^ (h + 1) * rho) rho f (Dh h) (Dh h)

def claim_10 : Prop :=
  ∀ (n N : ℕ) (G : SimpleGraph (Fin N)) (lam : ℝ),
    PseudoRandom G (1 / 2) lam →
    lam ≤ (2 : ℝ) ^ (-(140 * (n : ℤ))) * (n : ℝ) ^ (-(40 * (n : ℤ))) * (N : ℝ) →
    RamseyUniversal G n

end Audit.A7285
