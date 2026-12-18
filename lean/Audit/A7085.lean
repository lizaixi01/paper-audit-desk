import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7085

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

noncomputable def egRegFamily (n k : ℕ) : Finset (Fin n → Fin n → Fin 2) := by
  classical
  exact Finset.univ.filter (fun A => (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ (∀ i, ∑ j, (A i j : ℕ) = k))

def egGraphOf {n k : ℕ} (A : { A : Fin n → Fin n → Fin 2 // A ∈ egRegFamily n k }) : EgGraph (Fin n) where
  adj i j := (A.1 i j : ℕ)
  symm := by
    intro i j
    have h := (Finset.mem_filter.mp A.2).2.1
    exact congrArg (fun x : Fin 2 => (x : ℕ)) (h i j)

noncomputable def egProb (n k : ℕ)
    (P : { A : Fin n → Fin n → Fin 2 // A ∈ egRegFamily n k } → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Finset.univ : Finset { A : Fin n → Fin n → Fin 2 // A ∈ egRegFamily n k }).card

/-- Theorem 2.1 -/
def claim_1 : Prop :=
  ∀ (eps : ℝ) (k : ℕ), 0 < eps → 3 ≤ k →
    ∀ delta : ℝ, 0 < delta → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * k) →
      1 - delta ≤ egProb n k (fun A => egLambda (egGraphOf A) k ≤ 2 * Real.sqrt ((k : ℝ) - 1) + eps)

structure EgGroupFamily where
  Idx : Type
  Grp : Idx → Type
  grpInst : ∀ i, Group (Grp i)
  fintypeInst : ∀ i, Fintype (Grp i)
  deceqInst : ∀ i, DecidableEq (Grp i)
  gens : ∀ i, Finset (Grp i)
  symm : ∀ i, ∀ s ∈ gens i, s⁻¹ ∈ gens i

def egHomProp {F B : EgGroupFamily} {j : B.Idx} {m : ℕ} {f : Fin m → F.Idx}
    (phi : ∀ t : Fin m, F.Grp (f t) → B.Grp j) : Prop := by
  letI := B.grpInst j
  letI : ∀ t : Fin m, Group (F.Grp (f t)) := fun t => F.grpInst (f t)
  exact ∀ (t : Fin m) (a b : F.Grp (f t)), phi t (a * b) = phi t a * phi t b

def egProdProp {F B : EgGroupFamily} {j : B.Idx} {m : ℕ} {f : Fin m → F.Idx}
    (phi : ∀ t : Fin m, F.Grp (f t) → B.Grp j) (g : B.Grp j) : Prop := by
  letI := B.grpInst j
  letI : ∀ t : Fin m, Group (F.Grp (f t)) := fun t => F.grpInst (f t)
  exact ∃ xs : ∀ t : Fin m, F.Grp (f t), g = (List.ofFn (fun t => phi t (xs t))).prod

def EgUniformExpander (F : EgGroupFamily) : Prop :=
  ∃ (k : ℕ) (eps : ℝ), 0 < eps ∧ ∀ i,
    (F.gens i).card = k ∧
    @egExpander (F.Grp i) (F.fintypeInst i) (F.deceqInst i)
      (@egCayley (F.Grp i) (F.grpInst i) (F.deceqInst i) (F.gens i) (F.symm i)) eps

def EgBoundedProduct (F B : EgGroupFamily) : Prop :=
  ∃ m : ℕ, ∀ j : B.Idx, ∃ f : Fin m → F.Idx, ∃ phi : ∀ t : Fin m, F.Grp (f t) → B.Grp j,
    egHomProp phi ∧ ∀ g : B.Grp j, egProdProp phi g

/-- Lemma 2.9 -/
def claim_2 : Prop :=
  ∀ (F B : EgGroupFamily), EgUniformExpander F → EgBoundedProduct F B → EgUniformExpander B

def egSLImage {n p : ℕ} (Sigma : Finset (Matrix.SpecialLinearGroup (Fin n) ℤ)) :
    Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod p)) :=
  Sigma.image (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)))

lemma egSLImage_symm {n p : ℕ} (Sigma : Finset (Matrix.SpecialLinearGroup (Fin n) ℤ))
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma) :
    ∀ s ∈ egSLImage (p := p) Sigma, s⁻¹ ∈ egSLImage (p := p) Sigma := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨t⁻¹, hSigma t ht, by simp⟩

/-- Corollary 2.4 -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (Sigma : Finset (Matrix.SpecialLinearGroup (Fin n) ℤ))
    (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
    Subgroup.closure (Sigma : Set (Matrix.SpecialLinearGroup (Fin n) ℤ)) = ⊤ →
    ∃ eps : ℝ, 0 < eps ∧ ∀ (p : ℕ) [Fact p.Prime],
      @egExpander (Matrix.SpecialLinearGroup (Fin n) (ZMod p)) (inferInstance) (inferInstance)
        (egCayley (egSLImage (p := p) Sigma) (egSLImage_symm Sigma hSigma)) eps

/-- Corollary 2.7 -/
def claim_4 : Prop :=
  ∃ (k : ℕ) (eps : ℝ), 0 < eps ∧
    ∀ (n p r : ℕ) [Fact p.Prime], r ≠ 0 →
      letI : Fintype (GaloisField p r) := Fintype.ofFinite _
      letI : DecidableEq (Matrix.SpecialLinearGroup (Fin n) (GaloisField p r)) := Classical.decEq _
      letI : Fintype (Matrix.SpecialLinearGroup (Fin n) (GaloisField p r)) := Fintype.ofFinite _
      ∃ (Sigma : Finset (Matrix.SpecialLinearGroup (Fin n) (GaloisField p r)))
        (hSigma : ∀ s ∈ Sigma, s⁻¹ ∈ Sigma),
        Sigma.card = k ∧ Subgroup.closure (Sigma : Set (Matrix.SpecialLinearGroup (Fin n) (GaloisField p r))) = ⊤ ∧
        egExpander (egCayley Sigma hSigma) eps

end Audit.A7085
