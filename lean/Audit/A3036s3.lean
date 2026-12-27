import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s3

structure FinGraph where
  V : Type
  fintype : Fintype V
  decEq : DecidableEq V
  adj : V → V → Prop

abbrev EdgeType (H : FinGraph) : Type :=
  {s : Finset H.V // s.card = 2 ∧ ∃ a b : H.V, a ∈ s ∧ b ∈ s ∧ H.adj a b}

def triAdj (H : FinGraph) : H.V ⊕ EdgeType H → H.V ⊕ EdgeType H → Prop
  | Sum.inl u, Sum.inl v => H.adj u v
  | Sum.inl u, Sum.inr e => u ∈ e.1
  | Sum.inr e, Sum.inl u => u ∈ e.1
  | Sum.inr _, Sum.inr _ => False

noncomputable def triGraph (H : FinGraph) : FinGraph :=
  letI := H.fintype
  letI := H.decEq
  letI : DecidablePred (fun s : Finset H.V => s.card = 2 ∧ ∃ a b : H.V, a ∈ s ∧ b ∈ s ∧ H.adj a b) :=
    Classical.decPred _
  { V := H.V ⊕ EdgeType H
    fintype := inferInstance
    decEq := inferInstance
    adj := triAdj H }

noncomputable def iterGraph (G : FinGraph) : ℕ → FinGraph
  | 0 => G
  | n + 1 => triGraph (iterGraph G n)

noncomputable def vertexCount (G : FinGraph) (n : ℕ) : ℕ :=
  let H := iterGraph G n
  letI := H.fintype
  Fintype.card H.V

noncomputable def edgeCount (G : FinGraph) (n : ℕ) : ℕ :=
  let H := iterGraph G n
  letI := H.fintype
  letI := H.decEq
  letI : DecidablePred (fun s : Finset H.V => s.card = 2 ∧ ∃ a b : H.V, a ∈ s ∧ b ∈ s ∧ H.adj a b) :=
    Classical.decPred _
  Fintype.card (EdgeType H)

noncomputable def degree (H : FinGraph) (v : H.V) : ℕ :=
  letI := H.fintype
  letI : DecidablePred (fun u : H.V => H.adj v u) := Classical.decPred _
  Fintype.card {u : H.V // H.adj v u}

noncomputable def adjMat (H : FinGraph) : Matrix H.V H.V ℝ :=
  letI := Classical.propDecidable
  fun v w => if H.adj v w then (1 : ℝ) else 0

noncomputable def probMat (H : FinGraph) : Matrix H.V H.V ℝ :=
  letI := Classical.propDecidable
  fun v w =>
    adjMat H v w / (Real.sqrt (degree H v : ℝ) * Real.sqrt (degree H w : ℝ))

noncomputable def normLap (H : FinGraph) : Matrix H.V H.V ℝ :=
  letI := H.decEq
  letI := Classical.propDecidable
  fun v w => (if v = w then (1 : ℝ) else 0) - probMat H v w

noncomputable def spectrum (H : FinGraph) : Multiset ℝ :=
  letI := H.fintype
  letI := H.decEq
  letI := Classical.propDecidable
  (Matrix.charpoly (normLap H)).roots

noncomputable def sigma (G : FinGraph) (n : ℕ) : Multiset ℝ :=
  spectrum (iterGraph G n)

noncomputable def mult (s : Multiset ℝ) (x : ℝ) : ℕ :=
  letI := Classical.propDecidable
  s.count x

noncomputable def removeTwo (s : Multiset ℝ) : Multiset ℝ :=
  letI := Classical.propDecidable
  s.filter (fun x : ℝ => x ≠ (2 : ℝ))

noncomputable def Rinv (s : Multiset ℝ) : Multiset ℝ :=
  s.map (fun x : ℝ => x / (2 : ℝ))

noncomputable def r (G : FinGraph) (n : ℕ) : ℤ :=
  let c : ℕ := ((3 ^ (n - 1) + 1) / 2) * edgeCount G 0
  (c : ℤ) - (vertexCount G 0 : ℤ)

noncomputable def onesFirst (G : FinGraph) : ℕ :=
  Int.toNat (r G 1 + (mult (sigma G 0) (2 : ℝ) : ℤ))

def claim_1 : Prop :=
  ∀ (G : FinGraph),
    2 ≤ vertexCount G 0 →
    (∀ v : G.V, ¬ G.adj v v) →
    (∀ u v : G.V, G.adj u v → G.adj v u) →
    (∀ u v : G.V, Relation.ReflTransGen G.adj u v) →
    ((sigma G 1 =
        Rinv (removeTwo (sigma G 0)) +
          Multiset.replicate (vertexCount G 0) ((3 : ℝ) / 2) +
          Multiset.replicate (onesFirst G) (1 : ℝ)) ∧
      (∀ n : ℕ, 1 < n →
        sigma G n =
          Rinv (sigma G (n - 1)) +
            Multiset.replicate (vertexCount G (n - 1)) ((3 : ℝ) / 2) +
            Multiset.replicate (Int.toNat (r G n)) (1 : ℝ)))

end Audit.A3036s3
