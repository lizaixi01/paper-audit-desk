import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1892s2

inductive GraphPath {V : Type} (edge : V → V → Bool) : V → V → Prop
  | refl (x : V) : GraphPath edge x x
  | step {x y z : V} : edge x y = true → GraphPath edge y z → GraphPath edge x z

structure PaperGraph where
  Vertex : Type
  verts : Finset Vertex
  edge : Vertex → Vertex → Bool
  edge_symm : ∀ x y : Vertex, edge x y = edge y x
  edge_irrefl : ∀ x : Vertex, edge x x = false
  connected : ∀ {x y : Vertex}, x ∈ verts → y ∈ verts → GraphPath edge x y

noncomputable def PaperGraph.degree (G : PaperGraph) (v : G.Vertex) : ℕ :=
  (G.verts.filter (fun w => G.edge v w = true)).card

noncomputable def multiplicativeZagreb1 (G : PaperGraph) (c : ℝ) : ℝ :=
  G.verts.prod fun v => ((G.degree v : ℝ) ^ c)

def starEdge (n k : ℕ) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ (x.val < k ∨ y.val < k))

def kStar (n k : ℕ) (hk : 0 < k) (hn : k < n) : PaperGraph where
  Vertex := Fin n
  verts := Finset.univ
  edge := starEdge n k
  edge_symm := by
    intro x y
    unfold starEdge
    congr 1
    exact propext ⟨fun h => ⟨Ne.symm h.1, Or.symm h.2⟩, fun h => ⟨Ne.symm h.1, Or.symm h.2⟩⟩
  edge_irrefl := by
    intro x
    simp [starEdge]
  connected := by
    intro x y _ _
    by_cases hxy : x = y
    · subst hxy
      exact GraphPath.refl x
    · by_cases hx : x.val < k
      · exact GraphPath.step (by simp [starEdge, hxy, hx]) (GraphPath.refl y)
      · by_cases hy : y.val < k
        · exact GraphPath.step (by simp [starEdge, hxy, hy]) (GraphPath.refl y)
        · let c : Fin n := ⟨0, by omega⟩
          have hc : c.val < k := hk
          have hxc : x ≠ c := by
            intro h
            have hv := congrArg Fin.val h
            simp only [c] at hv
            omega
          have hcy : c ≠ y := by
            intro h
            have hv := congrArg Fin.val h
            simp only [c] at hv
            omega
          have h1 : starEdge n k x c = true := by
            simp [starEdge, hxc, hc]
          have h2 : starEdge n k c y = true := by
            simp [starEdge, hcy, hc]
          exact GraphPath.step h1 (GraphPath.step h2 (GraphPath.refl y))

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (hk : 0 < k) (hn : k < n),
    multiplicativeZagreb1 (kStar n k hk hn) 1 =
      (((n - k : ℕ) : ℝ) ^ ((1 : ℝ) * (k : ℝ))) *
        ((k : ℝ) ^ ((1 : ℝ) * ((n - k : ℕ) : ℝ)))

end Audit.A1892s2
