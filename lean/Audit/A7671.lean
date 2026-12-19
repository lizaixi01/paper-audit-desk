import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7671

open SimpleGraph Sym2

abbrev paEdge := Nat × Nat
abbrev paFace := Nat × Nat × Nat

def paInsert (i : Nat) (es : List paEdge) (fs : List paFace) : List paFace →
    Nat × List paEdge × List paFace
  | [] => (i, es, fs)
  | (a, b, c) :: rest =>
      paInsert (i + 1) ([(a, i), (b, i), (c, i)] ++ es)
        ([(a, b, i), (b, c, i), (a, c, i)] ++ fs) rest

def paGen : Nat → Nat × List paEdge × List paFace
  | 0 => (3, [(0, 1), (0, 2), (1, 2)], [(0, 1, 2)])
  | n + 1 =>
    let st := paGen n
    paInsert st.1 st.2.1 [] st.2.2

def paV (n : Nat) : Nat := (paGen n).1
def paEdges (n : Nat) : List paEdge := (paGen n).2.1
def paFaces (n : Nat) : List paFace := (paGen n).2.2

lemma paInsert_v (fcs : List paFace) (i : Nat) (es : List paEdge) (fs : List paFace) :
    (paInsert i es fs fcs).1 = i + fcs.length := by
  induction fcs generalizing i es fs with
  | nil => simp [paInsert]
  | cons f rest ih =>
      obtain ⟨a, b, c⟩ := f
      simp only [paInsert, List.length_cons, ih]
      omega

lemma paV_succ (n : Nat) : paV (n + 1) = paV n + (paFaces n).length := by
  simpa [paV, paFaces, paGen] using
    paInsert_v (paGen n).2.2 (paGen n).1 (paGen n).2.1 []

lemma paThreeLe : ∀ n : Nat, 3 ≤ paV n
  | 0 => by simp [paV, paGen]
  | n + 1 => by
      have ih := paThreeLe n
      rw [paV_succ]
      omega

def paHub (n : Nat) (i : Fin 3) : Fin (paV n) := Fin.castLE (paThreeLe n) i

def paApollonian (n : Nat) : SimpleGraph (Fin (paV n)) where
  Adj i j := i ≠ j ∧ (min i.val j.val, max i.val j.val) ∈ paEdges n
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by simpa [Nat.min_comm, Nat.max_comm] using h.2⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

lemma paApollonian_zero : paApollonian 0 = ⊤ := by
  ext i j
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [paEdges, paGen] at h ⊢

def paClassA (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧ H.IsAcyclic ∧
    ¬ H.Reachable (paHub n 0) (paHub n 1) ∧
    ¬ H.Reachable (paHub n 0) (paHub n 2) ∧
    ¬ H.Reachable (paHub n 1) (paHub n 2) ∧
    (∀ v : Fin (paV n), v = paHub n 0 ∨ v = paHub n 1 ∨ v = paHub n 2 ∨
      H.Reachable (paHub n 0) v ∨ H.Reachable (paHub n 1) v ∨ H.Reachable (paHub n 2) v)

def paClassB (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧ H.IsAcyclic ∧
    H.Reachable (paHub n 0) (paHub n 1) ∧
    ¬ H.Reachable (paHub n 0) (paHub n 2) ∧
    (∀ v : Fin (paV n), v = paHub n 0 ∨ v = paHub n 1 ∨ v = paHub n 2 ∨
      H.Reachable (paHub n 0) v ∨ H.Reachable (paHub n 2) v) ∧
    s(paHub n 0, paHub n 1) ∉ H.edgeSet ∧
    s(paHub n 0, paHub n 2) ∉ H.edgeSet ∧
    s(paHub n 1, paHub n 2) ∉ H.edgeSet

def paClassC (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧ H.IsTree ∧
    s(paHub n 0, paHub n 1) ∉ H.edgeSet ∧
    s(paHub n 0, paHub n 2) ∉ H.edgeSet ∧
    s(paHub n 1, paHub n 2) ∉ H.edgeSet

def paDpair (n : Nat) (H : SimpleGraph (Fin (paV n))) (i j k : Fin 3) : Prop :=
  s(paHub n i, paHub n j) ∈ H.edgeSet ∧
    ¬ H.Reachable (paHub n i) (paHub n k) ∧
    (∀ v : Fin (paV n), v = paHub n i ∨ v = paHub n j ∨ v = paHub n k ∨
      H.Reachable (paHub n i) v ∨ H.Reachable (paHub n k) v)

def paClassD (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧ H.IsAcyclic ∧
    (paDpair n H 0 1 2 ∨ paDpair n H 0 2 1 ∨ paDpair n H 1 2 0)

def paClassE (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧ H.IsAcyclic ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      s(paHub n i, paHub n j) ∈ H.edgeSet ∧
      s(paHub n i, paHub n k) ∉ H.edgeSet ∧
      s(paHub n j, paHub n k) ∉ H.edgeSet ∧
      (H.Reachable (paHub n k) (paHub n i) ∨ H.Reachable (paHub n k) (paHub n j))

def paClassF (n : Nat) (H : SimpleGraph (Fin (paV n))) : Prop :=
  H ≤ paApollonian n ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      s(paHub n i, paHub n j) ∈ H.edgeSet ∧
      s(paHub n j, paHub n k) ∈ H.edgeSet

noncomputable def paA (n : Nat) : Nat := by
  classical
  exact Fintype.card {H : SimpleGraph (Fin (paV n)) // paClassA n H}

noncomputable def paB (n : Nat) : Nat := by
  classical
  exact Fintype.card {H : SimpleGraph (Fin (paV n)) // paClassB n H}

noncomputable def paD (n : Nat) : Nat := by
  classical
  exact Fintype.card {H : SimpleGraph (Fin (paV n)) // paClassD n H}

noncomputable def paE (n : Nat) : Nat := by
  classical
  exact Fintype.card {H : SimpleGraph (Fin (paV n)) // paClassE n H}

noncomputable def paF (n : Nat) : Nat := by
  classical
  exact Fintype.card {H : SimpleGraph (Fin (paV n)) // paClassF n H}

def claim_1 : Prop :=
  (∀ n : Nat, paD n = paA n) ∧ (∀ n : Nat, paE n = paB n) ∧ (∀ n : Nat, paF n = paA n)

lemma paHub_zero_inj : Function.Injective (paHub 0) := by
  intro i j h
  have hv : i.val = j.val := by
    simpa [paHub] using congrArg Fin.val h
  exact Fin.ext hv

lemma paHub_zero_ne {i j : Fin 3} (h : i ≠ j) : paHub 0 i ≠ paHub 0 j :=
  fun hij => h (paHub_zero_inj hij)

lemma paHub_zero_cover (v : Fin (paV 0)) :
    v = paHub 0 0 ∨ v = paHub 0 1 ∨ v = paHub 0 2 := by
  have hlt : v.val < 3 := by
    have := v.isLt
    simpa [paV, paGen] using this
  have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases hv with h | h | h
  · left
    ext
    simpa [paHub] using h
  · right; left
    ext
    simpa [paHub] using h
  · right; right
    ext
    simpa [paHub] using h

lemma paClassA_zero_iff (H : SimpleGraph (Fin (paV 0))) :
    paClassA 0 H ↔ H = ⊥ := by
  constructor
  · intro h
    obtain ⟨hle, hacyc, h01, h02, h12, hcov⟩ := h
    have h10 : ¬ H.Reachable (paHub 0 1) (paHub 0 0) := fun hh => h01 hh.symm
    have h20 : ¬ H.Reachable (paHub 0 2) (paHub 0 0) := fun hh => h02 hh.symm
    have h21 : ¬ H.Reachable (paHub 0 2) (paHub 0 1) := fun hh => h12 hh.symm
    have hno : ∀ x y : Fin (paV 0), ¬ H.Adj x y := by
      intro x y hxy
      have hne : x ≠ y := hxy.ne
      have hreach : H.Reachable x y := hxy.reachable
      rcases paHub_zero_cover x with rfl | rfl | rfl <;>
        rcases paHub_zero_cover y with rfl | rfl | rfl <;>
        simp_all [h01, h02, h12, h10, h20, h21]
    ext x y
    simp only [bot_adj, iff_false]
    exact hno x y
  · intro h
    rw [h]
    refine ⟨bot_le, isAcyclic_bot, ?_, ?_, ?_, ?_⟩
    · rw [reachable_bot]; exact paHub_zero_ne (by decide)
    · rw [reachable_bot]; exact paHub_zero_ne (by decide)
    · rw [reachable_bot]; exact paHub_zero_ne (by decide)
    · intro v
      rcases paHub_zero_cover v with rfl | rfl | rfl <;> simp

lemma paA_zero : paA 0 = 1 := by
  classical
  unfold paA
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨⊥, (paClassA_zero_iff ⊥).2 rfl⟩, ?_⟩
  rintro ⟨H, hH⟩
  exact Subtype.ext ((paClassA_zero_iff H).1 hH)

lemma paEdge_acyclic {a b : Fin (paV 0)} (hab : a ≠ b) :
    (SimpleGraph.edge a b).IsAcyclic := by
  have hreach : ¬ (⊥ : SimpleGraph (Fin (paV 0))).Reachable a b := by
    simpa [reachable_bot] using hab
  have h := (isAcyclic_bot (V := Fin (paV 0))).sup_edge_of_not_reachable
    (u := a) (v := b) hreach
  simpa using h

lemma paEdge_not_reachable_of_end {a b x y : Fin (paV 0)}
    (hxy : x ≠ y) (hya : y ≠ a) (hyb : y ≠ b) :
    ¬ (SimpleGraph.edge a b).Reachable x y := by
  rintro ⟨p⟩
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hxy
  have hmem : y ∈ (SimpleGraph.edge a b).support :=
    mem_support_of_mem_walk_support p hp p.end_mem_support
  obtain ⟨z, hz⟩ := (mem_support _).mp hmem
  have hh := (edge_adj a b y z).mp hz
  rcases hh.1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact hya h
  · exact hyb h

lemma paEdge_mem_self {a b : Fin (paV 0)} (hab : a ≠ b) :
    s(a, b) ∈ (SimpleGraph.edge a b).edgeSet := by
  rw [mem_edgeSet]
  exact (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩

lemma paEdge_ne_of_adj {a b c d : Fin (paV 0)} {x y : Fin (paV 0)}
    (h1 : (SimpleGraph.edge a b).Adj x y) (h2 : ¬ (SimpleGraph.edge c d).Adj x y) :
    SimpleGraph.edge a b ≠ SimpleGraph.edge c d := by
  intro h
  exact h2 (h ▸ h1)

lemma paD_zero_ge : 3 ≤ paD 0 := by
  classical
  have h01 : paHub 0 0 ≠ paHub 0 1 := paHub_zero_ne (by decide)
  have h02 : paHub 0 0 ≠ paHub 0 2 := paHub_zero_ne (by decide)
  have h12 : paHub 0 1 ≠ paHub 0 2 := paHub_zero_ne (by decide)
  let e01 : SimpleGraph (Fin (paV 0)) := SimpleGraph.edge (paHub 0 0) (paHub 0 1)
  let e12 : SimpleGraph (Fin (paV 0)) := SimpleGraph.edge (paHub 0 1) (paHub 0 2)
  let e02 : SimpleGraph (Fin (paV 0)) := SimpleGraph.edge (paHub 0 0) (paHub 0 2)
  have hD01 : paClassD 0 e01 := by
    refine ⟨?_, paEdge_acyclic h01, Or.inl ?_⟩
    · rw [paApollonian_zero]; exact le_top
    · refine ⟨paEdge_mem_self h01, ?_, ?_⟩
      · exact paEdge_not_reachable_of_end h02 h02.symm h12.symm
      · intro v
        rcases paHub_zero_cover v with rfl | rfl | rfl <;>
          simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hD12 : paClassD 0 e12 := by
    refine ⟨?_, paEdge_acyclic h12, Or.inr (Or.inr ?_)⟩
    · rw [paApollonian_zero]; exact le_top
    · refine ⟨paEdge_mem_self h12, ?_, ?_⟩
      · exact paEdge_not_reachable_of_end h01.symm h01 h02
      · intro v
        rcases paHub_zero_cover v with rfl | rfl | rfl <;>
          simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hD02 : paClassD 0 e02 := by
    refine ⟨?_, paEdge_acyclic h02, Or.inr (Or.inl ?_)⟩
    · rw [paApollonian_zero]; exact le_top
    · refine ⟨paEdge_mem_self h02, ?_, ?_⟩
      · exact paEdge_not_reachable_of_end h01 h01.symm h12
      · intro v
        rcases paHub_zero_cover v with rfl | rfl | rfl <;>
          simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hadj01 : e01.Adj (paHub 0 0) (paHub 0 1) :=
    (edge_adj (paHub 0 0) (paHub 0 1) (paHub 0 0) (paHub 0 1)).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, h01⟩
  have hadj12 : e12.Adj (paHub 0 1) (paHub 0 2) :=
    (edge_adj (paHub 0 1) (paHub 0 2) (paHub 0 1) (paHub 0 2)).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, h12⟩
  have hnot01_12 : ¬ e12.Adj (paHub 0 0) (paHub 0 1) := by
    simp [e12, edge_adj, h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hnot01_02 : ¬ e02.Adj (paHub 0 0) (paHub 0 1) := by
    simp [e02, edge_adj, h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hnot12_02 : ¬ e02.Adj (paHub 0 1) (paHub 0 2) := by
    simp [e02, edge_adj, h01, h01.symm, h02, h02.symm, h12, h12.symm]
  have hne01_12 : e01 ≠ e12 := paEdge_ne_of_adj hadj01 hnot01_12
  have hne01_02 : e01 ≠ e02 := paEdge_ne_of_adj hadj01 hnot01_02
  have hne12_02 : e12 ≠ e02 := paEdge_ne_of_adj hadj12 hnot12_02
  let A : {H : SimpleGraph (Fin (paV 0)) // paClassD 0 H} := ⟨e01, hD01⟩
  let B : {H : SimpleGraph (Fin (paV 0)) // paClassD 0 H} := ⟨e12, hD12⟩
  let C : {H : SimpleGraph (Fin (paV 0)) // paClassD 0 H} := ⟨e02, hD02⟩
  have hAB : A ≠ B := fun h => hne01_12 (congrArg Subtype.val h)
  have hAC : A ≠ C := fun h => hne01_02 (congrArg Subtype.val h)
  have hBC : B ≠ C := fun h => hne12_02 (congrArg Subtype.val h)
  let S : Finset {H : SimpleGraph (Fin (paV 0)) // paClassD 0 H} := {A, B, C}
  have hS : S.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  unfold paD
  have hle : 3 ≤ Fintype.card {H : SimpleGraph (Fin (paV 0)) // paClassD 0 H} := by
    rw [← hS]
    simpa using Finset.card_le_card (Finset.subset_univ S)
  exact hle

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hD : paD 0 = paA 0 := h.1 0
  have h3 := paD_zero_ge
  have h1 := paA_zero
  omega

end Audit.A7671
