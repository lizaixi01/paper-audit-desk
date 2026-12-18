import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7292

noncomputable def graphSpectrum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Multiset ℝ := by
  classical
  exact Finset.univ.val.map (Matrix.IsHermitian.eigenvalues
    (Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_adjMatrix (α := ℝ) (G := G))))

noncomputable def spectralExceptions {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℝ := by
  classical
  exact (graphSpectrum G).filter (fun x => x ≠ 1 ∧ x ≠ -1)

def HasTwoExceptions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ r s : ℝ, r > 1 ∧ s < -1 ∧ spectralExceptions G = r ::ₘ s ::ₘ 0

def InG {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ HasTwoExceptions G

def AtMostTwoExceptions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (spectralExceptions G).card ≤ 2

noncomputable def vertexDegree {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

def charVectorMatrix {V : Type} {m : ℕ} (f : V → Fin m) : Matrix V (Fin m) ℝ :=
  fun v i => if f v = i then 1 else 0

def EquitableBlockSums {V : Type} [Fintype V] {m : ℕ} (A : Matrix V V ℝ) (f : V → Fin m)
    (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (i j : Fin m) (v : V), f v = i → (∑ w : V, if f w = j then A v w else 0) = Q i j

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (m : ℕ) (f : V → Fin m)
      (Q : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm →
    (∀ i : Fin m, ∃ v : V, f v = i) →
    EquitableBlockSums A f Q →
    (∀ (μ : ℝ) (y : Fin m → ℝ), y ≠ 0 → Matrix.mulVec Q y = μ • y →
      Matrix.mulVec A (Matrix.mulVec (charVectorMatrix f) y) =
          μ • (Matrix.mulVec (charVectorMatrix f) y) ∧
        Matrix.mulVec (charVectorMatrix f) y ≠ 0) ∧
    (∀ (x : V → ℝ) (μ : ℝ), x ≠ 0 → (∃ y : Fin m → ℝ, x = Matrix.mulVec (charVectorMatrix f) y) →
      Matrix.mulVec A x = μ • x →
      ∃ y : Fin m → ℝ, y ≠ 0 ∧ x = Matrix.mulVec (charVectorMatrix f) y ∧
        Matrix.mulVec Q y = μ • y) ∧
    (∀ (B : Matrix V V ℝ),
      (∀ (i j : Fin m), ∃ c : ℝ, ∀ (v w : V), f v = i → f w = j → B v w = A v w + c) →
      ∀ (x : V → ℝ) (μ : ℝ), x ≠ 0 →
        (∀ i : Fin m, ∑ v : V, (if f v = i then (1 : ℝ) else 0) * x v = 0) →
        Matrix.mulVec A x = μ • x → Matrix.mulVec B x = μ • x)
def kCopiesK2 (k : ℕ) : SimpleGraph (Fin k × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2

def IsK2Component {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2))

def claim_2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (spectralExceptions G = 0 → Nonempty (G ≃g kCopiesK2 (Fintype.card V / 2))) ∧
    ((∃ t : ℝ, spectralExceptions G = t ::ₘ 0) →
      (∀ C : G.ConnectedComponent, C.toSimpleGraph = ⊤) ∧
      (∃ C₀ : G.ConnectedComponent, ∀ C : G.ConnectedComponent,
        ¬ IsK2Component G C ↔ C = C₀)) ∧
    (∀ r s : ℝ, r ≥ s → spectralExceptions G = r ::ₘ s ::ₘ 0 →
      (r > 1 ∧ s < -1) ∨
      ((∀ C : G.ConnectedComponent, C.toSimpleGraph = ⊤) ∧
       (∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ ∧ ∀ C : G.ConnectedComponent,
         ¬ IsK2Component G C ↔ C = C₁ ∨ C = C₂)))
def claim_3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    HasTwoExceptions G →
    (∃ C : G.ConnectedComponent,
        (∀ v : V, v ∈ C → 2 ≤ vertexDegree G v) ∧
        (∀ C' : G.ConnectedComponent, C' ≠ C → IsK2Component G C')) ∧
    (∀ u v : V, u ≠ v → (∀ w : V, G.Adj u w → G.Adj v w) →
        vertexDegree G u + 3 ≤ vertexDegree G v)
def graphFromEdges (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  es.foldl (fun g e => g ⊔ SimpleGraph.edge e.1 e.2) ⊥

def forbiddenA : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,1),(0,2),(1,3),(2,4),(3,4)]
def forbiddenB : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,1),(0,2),(1,3),(2,3),(2,4),(3,4)]
def forbiddenC : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,2),(1,3),(2,3),(2,4),(3,4)]
def forbiddenD : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,2),(0,3),(1,3),(2,3),(2,4),(3,4)]
def forbiddenE : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,4)]
def forbiddenF : SimpleGraph (Fin 5) := graphFromEdges 5 [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(3,4)]
def forbiddenG : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,4),(1,5),(2,4),(3,4),(3,5)]
def forbiddenH : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,3),(1,4),(1,5),(2,4),(3,4),(3,5)]
def forbiddenJ : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,3),(1,4),(1,5),(2,4),(3,4),(3,5),(4,5)]
def forbiddenK : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,3),(1,5),(2,4),(3,5),(4,5)]
def forbiddenL : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,5),(2,4),(3,5),(4,5)]
def forbiddenM : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,4),(1,5),(2,4),(3,5)]
def forbiddenN : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(1,4),(1,5),(2,4),(3,5)]
def forbiddenP : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,3),(1,5),(2,4),(3,5)]
def forbiddenQ : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,2),(0,4),(1,5),(2,4),(3,5)]
def forbiddenR : SimpleGraph (Fin 6) := graphFromEdges 6 [(0,4),(1,5),(2,4),(3,5)]
def forbiddenS : SimpleGraph (Fin 7) := graphFromEdges 7 [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),(2,6),(3,4),(3,5)]
def forbiddenT : SimpleGraph (Fin 7) := graphFromEdges 7 [(0,2),(0,3),(0,6),(1,3),(2,3),(2,6),(3,4),(3,5)]

def HasInducedCopy {V : Type} {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i j : Fin n, G.Adj (f i) (f j) ↔ H.Adj i j

def claim_4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    InG G →
      ¬ (HasInducedCopy G forbiddenA ∨
        HasInducedCopy G forbiddenB ∨
        HasInducedCopy G forbiddenC ∨
        HasInducedCopy G forbiddenD ∨
        HasInducedCopy G forbiddenE ∨
        HasInducedCopy G forbiddenF ∨
        HasInducedCopy G forbiddenG ∨
        HasInducedCopy G forbiddenH ∨
        HasInducedCopy G forbiddenJ ∨
        HasInducedCopy G forbiddenK ∨
        HasInducedCopy G forbiddenL ∨
        HasInducedCopy G forbiddenM ∨
        HasInducedCopy G forbiddenN ∨
        HasInducedCopy G forbiddenP ∨
        HasInducedCopy G forbiddenQ ∨
        HasInducedCopy G forbiddenR ∨
        HasInducedCopy G forbiddenS ∨
        HasInducedCopy G forbiddenT)
def typeIGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inr b => a ≠ b
    | Sum.inr b, Sum.inl a => a ≠ b
    | _, _ => False

def typeIIGraph (a k : ℕ) : SimpleGraph (Fin a ⊕ (Fin k × Fin 2)) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => u ≠ v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p.2 ≠ q.2

def typeIIIGraph (l m : ℕ) : SimpleGraph ((Fin l × Fin 2) ⊕ (Fin m × Fin 2)) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inl q => p.1 = q.1 ∧ p.2 ≠ q.2
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True

def typeIVaGraph : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i = 0 ∨ j = 0 ∨ i = j
    | Sum.inr j, Sum.inl i => i = 0 ∨ j = 0 ∨ i = j
    | _, _ => False

def typeIVbBiadj (x y : Fin 3 ⊕ Fin 3) : Prop := match x, y with
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr i, Sum.inr j => i ≠ j

def typeIVbGraph : SimpleGraph ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inr q => typeIVbBiadj p q
    | Sum.inr q, Sum.inl p => typeIVbBiadj p q
    | _, _ => False

def typeVGraph (a b : ℕ) : SimpleGraph ((Fin a ⊕ Fin b) ⊕ Fin 1) where
  Adj x y := match x, y with
    | Sum.inl (Sum.inl u), Sum.inl (Sum.inl v) => u ≠ v
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => True
    | Sum.inl (Sum.inl _), Sum.inr _ => True
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => True
    | Sum.inl (Sum.inr u), Sum.inl (Sum.inr v) => u ≠ v
    | Sum.inl (Sum.inr _), Sum.inr _ => False
    | Sum.inr _, Sum.inl (Sum.inl _) => True
    | Sum.inr _, Sum.inl (Sum.inr _) => False
    | Sum.inr _, Sum.inr _ => False

def typeVIGraph (a m : ℕ) : SimpleGraph ((Fin a ⊕ Fin m) ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl (Sum.inl u), Sum.inl (Sum.inl v) => u ≠ v
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => True
    | Sum.inl (Sum.inl _), Sum.inr _ => False
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => True
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inr _) => False
    | Sum.inl (Sum.inr u), Sum.inr v => u ≠ v
    | Sum.inr _, Sum.inl (Sum.inl _) => False
    | Sum.inr v, Sum.inl (Sum.inr u) => u ≠ v
    | Sum.inr _, Sum.inr _ => False
def IsTypeI {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ Nonempty (G ≃g typeIGraph m)

def IsTypeII {V : Type} (G : SimpleGraph V) (a k : ℕ) : Prop :=
  1 ≤ a ∧ 2 ≤ k ∧ Nonempty (G ≃g typeIIGraph a k)

def IsTypeIII {V : Type} (G : SimpleGraph V) (l m : ℕ) : Prop :=
  2 ≤ m ∧ m ≤ l ∧ Nonempty (G ≃g typeIIIGraph l m)

def IsTypeIVa {V : Type} (G : SimpleGraph V) : Prop := Nonempty (G ≃g typeIVaGraph)

def IsTypeIVb {V : Type} (G : SimpleGraph V) : Prop := Nonempty (G ≃g typeIVbGraph)

def IsTypeIV {V : Type} (G : SimpleGraph V) : Prop := IsTypeIVa G ∨ IsTypeIVb G

def IsTypeV {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ((a = 6 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 3 ∧ b = 8)) ∧
    Nonempty (G ≃g typeVGraph a b)

def IsTypeVI {V : Type} (G : SimpleGraph V) (a m : ℕ) : Prop :=
  ((a = 3 ∧ m = 5) ∨ (a = 4 ∧ m = 4)) ∧ Nonempty (G ≃g typeVIGraph a m)

def claim_5 : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    InG G ↔
      ((∃ m : ℕ, IsTypeI G m) ∨ (∃ a k : ℕ, IsTypeII G a k) ∨
       (∃ l m : ℕ, IsTypeIII G l m) ∨ IsTypeIV G ∨
       (∃ a b : ℕ, IsTypeV G a b) ∨ (∃ a m : ℕ, IsTypeVI G a m))) ∧
  (∀ m : ℕ, 3 ≤ m → graphSpectrum (typeIGraph m) =
    Multiset.replicate 1 ((m : ℝ) - 1) + Multiset.replicate 1 (-((m : ℝ) - 1)) +
      Multiset.replicate (m - 1) 1 + Multiset.replicate (m - 1) (-1)) ∧
  (∀ a k : ℕ, 1 ≤ a → 2 ≤ k → graphSpectrum (typeIIGraph a k) =
    Multiset.replicate 1 ((a : ℝ) / 2 +
        Real.sqrt ((a : ℝ) ^ 2 + 8 * (a : ℝ) * (k : ℝ) - 4 * (a : ℝ) + 4) / 2) +
      Multiset.replicate 1 ((a : ℝ) / 2 -
        Real.sqrt ((a : ℝ) ^ 2 + 8 * (a : ℝ) * (k : ℝ) - 4 * (a : ℝ) + 4) / 2) +
      Multiset.replicate (k - 1) 1 + Multiset.replicate (a + k - 1) (-1)) ∧
  (∀ l m : ℕ, 2 ≤ m → m ≤ l → graphSpectrum (typeIIIGraph l m) =
    Multiset.replicate 1 (1 + 2 * Real.sqrt ((l : ℝ) * (m : ℝ))) +
      Multiset.replicate 1 (1 - 2 * Real.sqrt ((l : ℝ) * (m : ℝ))) +
      Multiset.replicate (l + m - 2) 1 + Multiset.replicate (l + m) (-1)) ∧
  graphSpectrum typeIVaGraph =
    Multiset.replicate 1 3 + Multiset.replicate 1 (-3) +
      Multiset.replicate 4 1 + Multiset.replicate 4 (-1) ∧
  graphSpectrum typeIVbGraph =
    Multiset.replicate 1 4 + Multiset.replicate 1 (-4) +
      Multiset.replicate 5 1 + Multiset.replicate 5 (-1) ∧
  graphSpectrum (typeVGraph 6 5) =
    Multiset.replicate 1 (4 + 2 * Real.sqrt 10) + Multiset.replicate 1 (4 - 2 * Real.sqrt 10) +
      Multiset.replicate 1 1 + Multiset.replicate 9 (-1) ∧
  graphSpectrum (typeVGraph 4 6) =
    Multiset.replicate 1 ((7 + Real.sqrt 129) / 2) +
      Multiset.replicate 1 ((7 - Real.sqrt 129) / 2) +
      Multiset.replicate 1 1 + Multiset.replicate 8 (-1) ∧
  graphSpectrum (typeVGraph 3 8) =
    Multiset.replicate 1 (4 + Real.sqrt 37) + Multiset.replicate 1 (4 - Real.sqrt 37) +
      Multiset.replicate 1 1 + Multiset.replicate 9 (-1) ∧
  graphSpectrum (typeVIGraph 3 5) =
    Multiset.replicate 1 ((1 + Real.sqrt 129) / 2) +
      Multiset.replicate 1 ((1 - Real.sqrt 129) / 2) +
      Multiset.replicate 5 1 + Multiset.replicate 6 (-1) ∧
  graphSpectrum (typeVIGraph 4 4) =
    Multiset.replicate 1 (1 + 2 * Real.sqrt 7) + Multiset.replicate 1 (1 - 2 * Real.sqrt 7) +
      Multiset.replicate 4 1 + Multiset.replicate 6 (-1)
def Cospectral {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  graphSpectrum G = graphSpectrum H

def claim_6 : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
    InG G → InG H → Cospectral G H → Nonempty (G ≃g H)

def claim_7 : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (G' : SimpleGraph W),
    ¬ Nonempty (G ≃g G') → Cospectral G G' →
    AtMostTwoExceptions G → AtMostTwoExceptions G' →
    ∃ (α α' : ℕ) (S : Finset V) (S' : Finset W) (H : SimpleGraph S) (H' : SimpleGraph S'),
      Nonempty (G ≃g H ⊕g kCopiesK2 α) ∧
      Nonempty (G' ≃g H' ⊕g kCopiesK2 α') ∧
      InG H ∧ InG H' ∧
      ((∃ l m l' m' : ℕ, IsTypeIII H l m ∧ IsTypeIII H' l' m' ∧ l * m = l' * m') ∨
       (∃ l m : ℕ, IsTypeIII H l m ∧ IsTypeII H' 2 (l * m)) ∨
       (∃ l m : ℕ, IsTypeIII H' l m ∧ IsTypeII H 2 (l * m)) ∨
       (IsTypeIVa H ∧ IsTypeI H' 4) ∨ (IsTypeIVb H ∧ IsTypeI H' 5) ∨
       (IsTypeIVa H' ∧ IsTypeI H 4) ∨ (IsTypeIVb H' ∧ IsTypeI H 5) ∨
       (IsTypeII H 1 16 ∧ IsTypeVI H' 3 5) ∨ (IsTypeII H 2 7 ∧ IsTypeVI H' 4 4) ∨
       (IsTypeII H' 1 16 ∧ IsTypeVI H 3 5) ∨ (IsTypeII H' 2 7 ∧ IsTypeVI H 4 4))

def DeterminedBySpectrum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    graphSpectrum H = graphSpectrum G → Nonempty (G ≃g H)

def claim_8 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    InG G →
      DeterminedBySpectrum G ∨
      (∃ a k : ℕ, IsTypeII G a k ∧ ((a = 1 ∧ k = 16) ∨ (a = 2 ∧ k = 7))) ∨
      (∃ a k : ℕ, IsTypeII G a k ∧ a = 2 ∧ ¬ Nat.Prime k) ∨
      (∃ l m : ℕ, IsTypeIII G l m ∧
        ∃ d : ℕ, d ∣ l * m ∧ ((m < d ∧ d < l) ∨ (l < d ∧ d < m))) ∨
      IsTypeIV G

def claim_9 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V),
    InG G → ¬ G.IsBipartite → G.IsMaximumClique C →
      ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y = C ∧ Disjoint X Y ∧
        ∀ v : V, v ∉ C →
          (G.neighborSet v ∩ (C : Set V) = (X : Set V)) ∨
          (G.neighborSet v ∩ (C : Set V) = (Y : Set V)) ∨
          (G.neighborSet v ∩ (C : Set V) = ∅)

end Audit.A7292
