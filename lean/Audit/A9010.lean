import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9010

noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact G.degree v

def degreeSequence {n : ℕ} (D : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∀ v, vertexDegree G v = D v

def degCount {n : ℕ} (D : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => D v = k)).card

def edgeCount {n : ℕ} (D : Fin n → ℕ) : ℕ :=
  (∑ v, D v) / 2

def maxDegree {n : ℕ} (D : Fin n → ℕ) : ℕ := Finset.univ.sup D

def Dstar {n : ℕ} (D : Fin n → ℕ) : ℕ :=
  ∑ t ∈ Finset.range (maxDegree D),
    min (maxDegree D) ((Finset.univ.filter (fun v => t + 1 ≤ D v)).card)

noncomputable def graphFamily {n : ℕ} (D : Fin n → ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (fun G => ∀ v, vertexDegree G v = D v)

noncomputable def eventProbability {n : ℕ} (D : Fin n → ℕ) (E : SimpleGraph (Fin n) → Prop) : ℚ := by
  classical
  exact ((graphFamily D).filter E).card / (graphFamily D).card

noncomputable def hSupport {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ w, H.Adj v w)

def hSubgraphCond {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  H ≤ G ∧ (hSupport H).card ≤ 8 ∧ ∀ v, (∃ w, H.Adj v w) → vertexDegree G v ≤ 3

noncomputable def condEdgeProbability {n : ℕ} (D : Fin n → ℕ) (H : SimpleGraph (Fin n))
    (i j : Fin n) : ℚ := by
  classical
  exact ((graphFamily D).filter (fun G => hSubgraphCond G H ∧ G.Adj i j)).card /
    ((graphFamily D).filter (fun G => hSubgraphCond G H)).card

def halfEdgeDegree {n m : ℕ} (owner : Fin (2 * m) → Fin n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun a => owner a = u)).card

def isSimpleMatching {n m : ℕ} (owner : Fin (2 * m) → Fin n)
    (partner : Fin (2 * m) → Fin (2 * m)) : Prop :=
  (∀ a, partner (partner a) = a) ∧ (∀ a, partner a ≠ a) ∧
    (∀ a, owner (partner a) ≠ owner a) ∧
    ∀ u v, (Finset.univ.filter (fun a => owner a = u ∧ owner (partner a) = v)).card ≤ 1

noncomputable def simpleMatchingFamily {n m : ℕ} (owner : Fin (2 * m) → Fin n) :
    Finset (Fin (2 * m) → Fin (2 * m)) := by
  classical
  exact Finset.univ.filter (isSimpleMatching owner)

def containsSubmatching {m : ℕ} (np p : Fin (2 * m) → Fin (2 * m)) : Prop :=
  ∀ a, np a ≠ a → p a = np a

noncomputable def conditionalMatchingProbability {n m : ℕ} (owner : Fin (2 * m) → Fin n)
    (np : Fin (2 * m) → Fin (2 * m)) (E : (Fin (2 * m) → Fin (2 * m)) → Prop) : ℚ := by
  classical
  exact ((simpleMatchingFamily owner).filter (fun p => containsSubmatching np p ∧ E p)).card /
    ((simpleMatchingFamily owner).filter (containsSubmatching np)).card

def nbDegreeSum {n m : ℕ} (owner : Fin (2 * m) → Fin n)
    (partner : Fin (2 * m) → Fin (2 * m)) (v : Fin n) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a => owner a = v),
    halfEdgeDegree owner (owner (partner a))

def claim_1 : Prop :=
  ∀ (n m : ℕ) (D : Fin n → ℕ) (owner : Fin (2 * m) → Fin n),
    0 < m → (∀ u, 0 < D u) → (∀ u, halfEdgeDegree owner u = D u) →
    ∀ (np : Fin (2 * m) → Fin (2 * m)),
      (∀ a, np (np a) = a) →
      (Finset.univ.filter (fun a => np a ≠ a)).card / 2 ≤ m / 8 →
      (∃ p ∈ simpleMatchingFamily owner, containsSubmatching np p) →
      ∀ (hv hw : Fin (2 * m)) (v w : Fin n),
        owner hv = v → owner hw = w → v ≠ w → np hv = hv → np hw = hw →
        ((D w : ℝ) ≤ Real.sqrt m / 10 ∨ (Dstar D : ℝ) ≤ (m : ℝ) / 100) →
        conditionalMatchingProbability owner np (fun p => p hv = hw ∧
          (nbDegreeSum owner p v : ℝ) < (m : ℝ) / 100) ≤ 4 / (3 * (m : ℚ))

def claim_2 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    degreeSequence D → (∀ v, 0 < D v) → M ≤ edgeCount D →
    (degCount D 1 : ℝ) ≤ (n : ℝ) * (1 - Real.log (edgeCount D)) →
    ∀ u v : Fin n, (Real.log (edgeCount D)) ^ 4 ≤ (D u : ℝ) →
      (Real.log (edgeCount D)) ^ 4 ≤ (D v : ℝ) →
      (edgeCount D : ℝ) * (Real.log (edgeCount D)) ^ 4 ≤ (D u : ℝ) * (D v : ℝ) →
      (eventProbability D (fun G => ¬ G.Reachable u v) : ℝ) ≤
        (edgeCount D : ℝ) ^ (-9 * Real.log (Real.log (edgeCount D)))

def claim_3 : Prop :=
  ∀ (n : ℕ → ℕ) (D : ∀ t, Fin (n t) → ℕ),
    (∀ t, degreeSequence (D t)) → (∀ t v, 0 < D t v) →
    Filter.Tendsto (fun t => (edgeCount (D t) : ℝ)) Filter.atTop Filter.atTop →
    (∀ᶠ t in Filter.atTop, (degCount (D t) 1 : ℝ) ≤
      (n t : ℝ) * (1 - Real.log (edgeCount (D t)))) →
    (∀ᶠ t in Filter.atTop, Real.sqrt (edgeCount (D t)) *
      (Real.log (edgeCount (D t))) ^ 6 ≤ (maxDegree (D t) : ℝ)) →
    Filter.Tendsto
      (fun t => (eventProbability (D t) (fun G => ¬ ∀ u v : Fin (n t),
          Real.sqrt (edgeCount (D t)) / (Real.log (edgeCount (D t))) ^ 2 ≤ (D t u : ℝ) →
          Real.sqrt (edgeCount (D t)) / (Real.log (edgeCount (D t))) ^ 2 ≤ (D t v : ℝ) →
          G.Reachable u v) : ℝ) /
        (edgeCount (D t) : ℝ) ^ (-8 * Real.log (Real.log (edgeCount (D t)))))
      Filter.atTop (nhds 0)

def claim_4 : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    degreeSequence D → (∀ v, 0 < D v) → M ≤ edgeCount D →
    (Dstar D : ℚ) ≤ (edgeCount D : ℚ) / 3 →
    ∀ (H : SimpleGraph (Fin n)) (i j : Fin n),
      i ≠ j → ¬ H.Adj i j → (hSupport H).card ≤ 8 →
      (∃ G : SimpleGraph (Fin n), (∀ v, vertexDegree G v = D v) ∧ hSubgraphCond G H) →
      vertexDegree H i < D i → D i < 10 → vertexDegree H j < D j → D j < 10 →
      c / (edgeCount D : ℚ) ≤ condEdgeProbability D H i j

end Audit.A9010
