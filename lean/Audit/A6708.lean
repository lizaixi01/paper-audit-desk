import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6708

-- ===== A2878.claim_5 : Equation (3) (eq:co2) as printed =====
def completeMultipartiteEdges {n p : ℕ} (parts : Fin n → Fin p) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun xy => xy.1.val < xy.2.val ∧ parts xy.1 ≠ parts xy.2)

def edgeCountParts {n p : ℕ} (parts : Fin n → Fin p) : ℕ :=
  (completeMultipartiteEdges parts).card

def turanEdgeMax (n p : ℕ) : ℕ :=
  Finset.sup (Finset.univ : Finset (Fin n → Fin p)) (fun parts => edgeCountParts parts)

def editDistanceParts {n p : ℕ} (parts turanParts : Fin n → Fin p) : ℕ :=
  ((completeMultipartiteEdges parts \ completeMultipartiteEdges turanParts) ∪
    (completeMultipartiteEdges turanParts \ completeMultipartiteEdges parts)).card

def claim_5 : Prop :=
  ∀ (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (t : ℝ) (ht : 0 ≤ t)
    (parts : Fin n → Fin p),
    (turanEdgeMax n p : ℝ) - 2 * t ≤ (edgeCountParts parts : ℝ) →
    ∃ turanParts : Fin n → Fin p,
      edgeCountParts turanParts = turanEdgeMax n p ∧
      (editDistanceParts parts turanParts : ℝ) ≤ (n : ℝ) * Real.sqrt (t / (p : ℝ))

-- ===== A2878.claim_6 : the deviation-square claim before Equation (3) =====
def multipartiteEdges {p : ℕ} (a : Fin p → ℕ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if i < j then (a i : ℝ) * (a j : ℝ) else 0

noncomputable def turanEdgesReal (n p : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ a : Fin p → ℕ, (∑ i, a i) = n ∧ x = multipartiteEdges a}

def claim_6 : Prop :=
  ∀ (n p : ℕ) (t : ℝ) (a : Fin p → ℕ),
    1 ≤ n → 1 ≤ p → 0 ≤ t → (∑ i, a i) = n →
    turanEdgesReal n p - 2 * t ≤ multipartiteEdges a →
    (∑ i, ((a i : ℝ) - (n : ℝ) / (p : ℝ)) ^ 2) ≤ 4 * t

-- ===== A2878.claim_11 : Turan candidate bound in the proof of Theorem 1 =====
def crossEdges {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then a i * a j else 0

noncomputable def turanEdgesNat (n p : ℕ) : ℕ :=
  sSup {e | ∃ a : Fin p → ℕ, (∑ i, a i) = n ∧ e = crossEdges a}

def claim_11 : Prop :=
  ∀ (n p s : ℕ), 1 ≤ n → 1 ≤ p → s ≤ p →
    ∀ a : Fin s → ℕ, (∑ i, a i) = n → (∀ i, 1 ≤ a i) →
    (∑ i : Fin s, a i * (∑ j : Fin s, if i < j then a j else 0)) = crossEdges a ∧
    crossEdges a ≤ turanEdgesNat n p

-- ===== A2878.claim_14 : applying Theorem 1 to H =====
noncomputable def edgeCountGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (G.edgeFinset.card : ℝ)

noncomputable def multipartiteEdgeCount {n p : ℕ} (c : Fin n → Fin p) : ℝ := by
  classical
  exact edgeCountGraph {
    Adj := fun x y => x ≠ y ∧ c x ≠ c y
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨by
      intro x h
      exact h.1 rfl⟩
  }

noncomputable def turanEdgeCount (n p : ℕ) : ℝ := by
  classical
  exact sSup (Set.range fun c : Fin n → Fin p => multipartiteEdgeCount c)

def claim_14 : Prop :=
  ∀ (n p : ℕ), 1 ≤ p →
  ∀ (α : ℝ), 0 < α →
  ∀ (H : SimpleGraph (Fin n)),
    (∀ (s : Finset (Fin n)),
      (↑(s.card) : ℝ) = p + 1 →
      ¬ H.IsClique (s : Set (Fin n))) →
    edgeCountGraph H > turanEdgeCount n p - 2 * α * (n : ℝ) ^ 2 →
    ∃ H0 : SimpleGraph (Fin n),
      H0 ≤ H ∧
      H0.Colorable p ∧
      edgeCountGraph H0 > turanEdgeCount n p - 4 * α * (n : ℝ) ^ 2

-- ===== A2738.claim_8 : homomorphism criterion as printed (chi(H)) =====
def claim_8 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (F : SimpleGraph α) (H : SimpleGraph β) (s : ℕ),
    (∃ φ : α → Fin s, ∀ u v, F.Adj u v → (⊤ : SimpleGraph (Fin s)).Adj (φ u) (φ v)) ↔ s ≥ H.chromaticNumber

-- ===== A2738.claim_10 : the step centers form a clique =====
def claim_10 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ),
    G.CliqueFree (p + 1) →
    ∀ (s : ℕ) (center : Fin s → V) (remaining : Fin (s + 1) → Finset V),
      remaining 0 = Finset.univ →
      (∀ i : Fin s, remaining i.succ = remaining i.castSucc ∩ G.neighborFinset (center i)) →
      (∀ i : Fin s, ∀ v : V, v ∈ remaining i.castSucc →
        (G.neighborFinset v ∩ remaining i.castSucc).card
          ≤ (G.neighborFinset (center i) ∩ remaining i.castSucc).card) →
      (∀ i : Fin s, center i ∈ remaining i.castSucc) →
      (∀ i : Fin s, center i ∉ remaining i.succ) →
      remaining (Fin.last s) = ∅ →
      (∀ i j : Fin s, i ≠ j → G.Adj (center i) (center j)) ∧ s ≤ p

end Audit.A6708
