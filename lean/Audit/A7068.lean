import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7068

structure EgGraph (V : Type) where
  adj : V → V → ℕ
  symm : ∀ i j, adj i j = adj j i

def egRegular {V : Type} [Fintype V] (X : EgGraph V) (k : ℕ) : Prop :=
  ∀ i, ∑ j, X.adj i j = k

def egBoundary {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) (Y : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ Y ∧ ∃ y ∈ Y, X.adj v y ≠ 0)

def egExpander {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) (eps : ℝ) : Prop :=
  ∀ Y : Finset V, 2 * Y.card ≤ Fintype.card V → eps * (Y.card : ℝ) ≤ ((egBoundary X Y).card : ℝ)

noncomputable def egExpansion {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) : ℝ :=
  sSup { eps : ℝ | 0 < eps ∧ egExpander X eps }

def egEdgeBetween {V : Type} [Fintype V] (X : EgGraph V) (Y1 Y2 : Finset V) : ℕ :=
  ∑ i ∈ Y1, ∑ j ∈ Y2, X.adj i j

noncomputable def egCheeger {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) : ℝ :=
  sInf { r : ℝ | ∃ Y1 Y2 : Finset V, Y1.Nonempty ∧ Y2.Nonempty ∧ Disjoint Y1 Y2 ∧ Y1 ∪ Y2 = Finset.univ ∧ r = (egEdgeBetween X Y1 Y2 : ℝ) / (min Y1.card Y2.card : ℝ) }

def egConnected {V : Type} (X : EgGraph V) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => X.adj a b ≠ 0) i j

def egBipartite {V : Type} (X : EgGraph V) : Prop :=
  ∃ c : V → Bool, ∀ i j, X.adj i j ≠ 0 → c i ≠ c j

noncomputable def egAdjR {V : Type} (X : EgGraph V) : Matrix V V ℝ := fun i j => (X.adj i j : ℝ)

lemma egAdjR_herm {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) : (egAdjR X).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [egAdjR, X.symm j i]

noncomputable def egEig {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) (i : Fin (Fintype.card V)) : ℝ :=
  (egAdjR_herm X).eigenvalues₀ i

noncomputable def egLambda {V : Type} [Fintype V] [DecidableEq V] (X : EgGraph V) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ i : Fin (Fintype.card V), r = |egEig X i| ∧ |egEig X i| ≠ (k : ℝ) }

noncomputable def egStep {V : Type} [Fintype V] (X : EgGraph V) (k : ℕ) (x : V → ℝ) : V → ℝ :=
  fun i => (∑ j, (X.adj i j : ℝ) * x j) / (k : ℝ)

noncomputable def egL2 {V : Type} [Fintype V] (x : V → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def egUniform (V : Type) [Fintype V] : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)

def egCayley {G : Type} [Group G] [DecidableEq G] (Sigma : Finset G)
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) : EgGraph G where
  adj g h := if h * g⁻¹ ∈ Sigma then 1 else 0
  symm := by
    intro g h
    have hiff : (h * g⁻¹ ∈ Sigma) ↔ (g * h⁻¹ ∈ Sigma) := by
      constructor
      · intro hh; simpa using hSigma _ hh
      · intro hh; simpa using hSigma _ hh
    by_cases hh : h * g⁻¹ ∈ Sigma
    · rw [if_pos hh, if_pos (hiff.mp hh)]
    · rw [if_neg hh, if_neg (fun hc => hh (hiff.mpr hc))]

def egFixed {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (rho : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Prop := ∀ g, rho g v = v

def egKazhdanRep {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Sigma : Finset G) (rho : G →* (H ≃ₗᵢ[ℂ] H)) (eps : ℝ) : Prop :=
  (∀ v : H, egFixed rho v → v = 0) → ∀ v : H, v ≠ 0 → ∃ s ∈ Sigma, eps * ‖v‖ ≤ ‖rho s v - v‖

def egKazhdanConst (G : Type) [Group G] (Sigma : Finset G) (eps : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : G →* (H ≃ₗᵢ[ℂ] H)), egKazhdanRep Sigma rho eps

def egHasT (G : Type) [Group G] : Prop :=
  ∃ Sigma : Finset G, (∀ s ∈ Sigma, s⁻¹ ∈ Sigma) ∧ ∃ eps : ℝ, 0 < eps ∧ egKazhdanConst G Sigma eps

noncomputable def egQuotCayley {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (Sigma : Finset G) (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) : EgGraph (G ⧸ N) := by
  classical
  exact {
    adj := fun q1 q2 => if ∃ s ∈ Sigma, q2 = q1 * (QuotientGroup.mk' N s) then 1 else 0
    symm := by
      intro q1 q2
      have hiff : (∃ s ∈ Sigma, q2 = q1 * (QuotientGroup.mk' N s)) ↔
          (∃ s ∈ Sigma, q1 = q2 * (QuotientGroup.mk' N s)) := by
        constructor
        · rintro ⟨s, hs, hq⟩
          exact ⟨s⁻¹, hSigma s hs, by rw [hq]; simp [mul_assoc]⟩
        · rintro ⟨s, hs, hq⟩
          exact ⟨s⁻¹, hSigma s hs, by rw [hq]; simp [mul_assoc]⟩
      by_cases h : ∃ s ∈ Sigma, q2 = q1 * (QuotientGroup.mk' N s)
      · have h2 : ∃ s ∈ Sigma, q1 = q2 * (QuotientGroup.mk' N s) := hiff.mp h
        rw [if_pos h, if_pos h2]
      · have h2 : ¬ ∃ s ∈ Sigma, q1 = q2 * (QuotientGroup.mk' N s) := fun hc => h (hiff.mpr hc)
        rw [if_neg h, if_neg h2]
  }

noncomputable def egHasTau (Gamma : Type) [Group Gamma] (iota : Type) (N : iota → Subgroup Gamma) : Prop :=
  ∃ Sigma : Finset Gamma, (∀ s ∈ Sigma, s⁻¹ ∈ Sigma) ∧ ∃ eps : ℝ, 0 < eps ∧
    ∀ i (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (rho : Gamma →* (H ≃ₗᵢ[ℂ] H)),
      (∀ v : H, (∀ g, rho g v = v) → v = 0) →
      (∀ g ∈ N i, rho g = 1) →
      ∀ v : H, v ≠ 0 → ∃ s ∈ Sigma, eps * ‖v‖ ≤ ‖rho s v - v‖

/-- Proposition 1.3 -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : EgGraph V) (k : ℕ),
    egRegular X k → 0 < k →
    egCheeger X / (k : ℝ) ≤ egExpansion X ∧ egExpansion X ≤ egCheeger X

/-- Proposition 1.4 -/
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : EgGraph V) (k : ℕ) (hn : 2 ≤ Fintype.card V),
    egRegular X k →
    (egConnected X ↔ (egEig X ⟨1, by omega⟩ < egEig X ⟨0, by omega⟩ ∧ egEig X ⟨0, by omega⟩ = (k : ℝ))) ∧
    (egBipartite X ↔ egEig X ⟨Fintype.card V - 1, by omega⟩ = -(k : ℝ))

/-- Proposition 1.5 -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : EgGraph V) (k : ℕ) (hn : 2 ≤ Fintype.card V),
    egRegular X k → 0 < k →
    ((k : ℝ) - egEig X ⟨1, by omega⟩) / 2 ≤ egCheeger X ∧
    egCheeger X ≤ Real.sqrt (((k : ℝ) + egEig X ⟨1, by omega⟩) * ((k : ℝ) - egEig X ⟨1, by omega⟩))

/-- Proposition 1.6 -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (X : EgGraph V) (k : ℕ),
    egRegular X k → ¬ egBipartite X → 0 < k →
    ∀ (mu : V → ℝ) (t : ℕ), 1 ≤ t → (∀ i, 0 ≤ mu i ∧ mu i ≤ 1) → (∑ i, mu i) = 1 →
    egL2 ((egStep X k)^[t] mu - egUniform V) ≤ (egLambda X k / (k : ℝ)) ^ t

/-- Proposition 1.7 -/
def claim_5 : Prop :=
  ∀ (k : ℕ) (n : ℕ → ℕ) (X : (i : ℕ) → EgGraph (Fin (n i))),
    (∀ i, egRegular (X i) k) → (∀ i, egConnected (X i)) →
    ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ i : ℕ, N ≤ n i →
      2 * Real.sqrt ((k : ℝ) - 1) - eps ≤ egLambda (X i) k

/-- Proposition 1.11 -/
def claim_6 : Prop :=
  (∀ eps' : ℝ, 0 < eps' → ∃ eps : ℝ, 0 < eps ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (Sigma : Finset G)
      (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
      Subgroup.closure (Sigma : Set G) = ⊤ →
      egKazhdanConst G Sigma eps' →
      egExpander (egCayley Sigma hSigma) eps) ∧
  (∀ (k : ℕ) (eps : ℝ), 0 < eps → ∃ eps' : ℝ, 0 < eps' ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (Sigma : Finset G)
      (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
      Sigma.card = k →
      Subgroup.closure (Sigma : Set G) = ⊤ →
      egExpander (egCayley Sigma hSigma) eps →
      egKazhdanConst G Sigma eps')

/-- Proposition 1.12 -/
def claim_7 : Prop :=
  ∀ eps' : ℝ, 0 < eps' → ∃ eps : ℝ, 0 < eps ∧
    ∀ (Gamma : Type) [Group Gamma] (Sigma : Finset Gamma)
      (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
      egKazhdanConst Gamma Sigma eps' →
      ∀ (iota : Type) (N : iota → Subgroup Gamma) (hN : ∀ i, (N i).Normal)
        (hfin : ∀ i, Finite (Gamma ⧸ N i)),
        ∀ i, @egExpander (Gamma ⧸ N i) (@Fintype.ofFinite _ (hfin i)) (Classical.decEq _)
          (@egQuotCayley Gamma _ (N i) (hN i) Sigma hSigma) eps

/-- Proposition 1.14 -/
noncomputable def claim_8 : Prop :=
  ∀ (Gamma : Type) [Group Gamma] (iota : Type) (N : iota → Subgroup Gamma)
    (hN : ∀ i, (N i).Normal) (hfin : ∀ i, Finite (Gamma ⧸ N i)),
    (egHasTau Gamma iota N ↔
      ∃ Sigma : Finset Gamma, ∃ hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma, ∃ eps : ℝ, 0 < eps ∧
        ∀ i, @egExpander (Gamma ⧸ N i) (@Fintype.ofFinite _ (hfin i)) (Classical.decEq _)
          (@egQuotCayley Gamma _ (N i) (hN i) Sigma hSigma) eps)

/-- Proposition 2.2 -/
noncomputable def claim_9 : Prop :=
  ∀ (Gamma : Type) [Group Gamma] (Sigma : Finset Gamma)
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
    Subgroup.closure (Sigma : Set Gamma) = ⊤ →
    egHasT Gamma →
    ∃ eps : ℝ, 0 < eps ∧
      ∀ (iota : Type) (N : iota → Subgroup Gamma) (hN : ∀ i, (N i).Normal)
        (hfin : ∀ i, Finite (Gamma ⧸ N i)),
        ∀ i, @egExpander (Gamma ⧸ N i) (@Fintype.ofFinite _ (hfin i)) (Classical.decEq _)
          (@egQuotCayley Gamma _ (N i) (hN i) Sigma hSigma) eps

end Audit.A7068
