import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9844

open Finset
open scoped Classical

variable {V X Y C : Type} (G : SimpleGraph V)
noncomputable def nb (S : Finset V) (i : V) := S.filter (G.Adj i)

noncomputable def deg (S : Finset V) (i : V) := (nb G S i).card

theorem nb_mem {S : Finset V} {i j : V} : j ∈ nb G S i ↔ j ∈ S ∧ G.Adj i j := Finset.mem_filter

def regularOn (S : Finset V) (d : ℕ) := ∀ i ∈ S, deg G S i = d

def crossG (R : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj a b := match a, b with
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

def cover (G : SimpleGraph X) := crossG G.Adj

def properH (x y : C) : Prop := x ≠ y

def homRule (H : C → C → Prop) (f : V → C) := ∀ i j, G.Adj i j → H (f i) (f j)

def smallTri := (⊤ : SimpleGraph (Fin 3))

theorem tri_regular : regularOn smallTri univ 2 := by
  intro i _
  have he : nb smallTri univ i = univ.erase i := by
    ext j
    rw [nb_mem,mem_erase]
    simp [smallTri,ne_comm]
  rw [deg,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def swappingProperty {C : Type} (f g : V → C) : Prop :=
  ∃ side : V → Bool, ∀ i j, G.Adj i j →
    (f i = g j ∨ g i = f j) → side i ≠ side j

theorem coloring_swap_iff {q : ℕ} (f g : V → Fin q)
    (hf : homRule G properH f) (hg : homRule G properH g) :
    (∃ s : V → Bool, homRule (cover G) properH
      (Sum.elim (fun i => if s i then g i else f i) (fun i => if s i then f i else g i))) ↔
    swappingProperty G f g := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,?_⟩
    intro i j hij bad he
    have h1 := hs (.inl i) (.inr j) hij
    have h2 := hs (.inl j) (.inr i) hij.symm
    cases h : s j <;> simp [properH,he,h] at h1 h2 <;> exact bad.elim (by grind) (by grind)
  rintro ⟨s,hs⟩
  have aux (i j : V) (h : G.Adj i j) :
      (if s i then g i else f i) ≠ (if s j then f j else g j) := by
    have a := hs i j h
    have b : f i ≠ f j := hf i j h
    have c : g i ≠ g j := hg i j h
    cases hi : s i <;> cases hj : s j <;> simp [hi,hj] at a ⊢ <;> tauto
  refine ⟨s,?_⟩
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl _ => contradiction
    | inr j => exact aux i j h
  | inr i =>
    cases j with
    | inl j => exact (aux j i h).symm
    | inr _ => contradiction

-- In a vertex swap each vertex either keeps the two colors or
-- exchanges them. The new pair must be proper across the two
-- sheets of the bipartite double cover. coloring_swap_iff proves
-- equivalence to bipartiteness of the violated edges.
def canSwitch (q : ℕ) (f g : V → Fin q) : Prop :=
  ∃ s : V → Bool, homRule (cover G) properH
    (Sum.elim (fun i => if s i then g i else f i) (fun i => if s i then f i else g i))

def regularSwitch (q : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ), 0 < d →
    regularOn H univ d → ∀ f g : W → Fin q,
      homRule H properH f → homRule H properH g → canSwitch H q f g

theorem obstruction (q : ℕ) (hq : 3 ≤ q) : ¬ regularSwitch q := by
  let f : Fin 3 → Fin q := Fin.castLE hq
  let g : Fin 3 → Fin q := fun i => f (i+1)
  have hinj : Function.Injective f := Fin.castLE_injective hq
  have hg : Function.Injective g := fun _ _ he => add_right_cancel (hinj he)
  have pf : homRule smallTri properH f := fun _ _ e => hinj.ne e.ne
  have pg : homRule smallTri properH g := fun _ _ e => hg.ne e.ne
  intro h
  obtain ⟨side,hs⟩ := (coloring_swap_iff smallTri f g pf pg).mp
    (h (Fin 3) smallTri 2 (by decide) tri_regular f g pf pg)
  have h0 := hs 0 1 (by simp [smallTri]) (.inr rfl)
  have h1 := hs 1 2 (by simp [smallTri]) (.inr rfl)
  have h2 := hs 2 0 (by simp [smallTri]) (.inr rfl)
  cases ha : side 0 <;> cases hb : side 1 <;> cases hc : side 2 <;>
    simp_all only [ne_eq,not_true_eq_false]

-- [REPAIR] Section 5.3. The scope is failure of the named method
-- for q ≥ 3 on regular graphs. We restrict the obstruction test
-- to d > 0 as the displayed exponent is n/(2d). Edgeless graphs
-- always allow every exchange, and the obstruction has degree two.
-- No conclusion about the counting
-- conjecture or about a different method is claimed. As a stronger
-- statement we locate the exact threshold and include q ≤ 2.
def claim_1 : Prop :=
  (¬ ∀ q : ℕ, 3 ≤ q → regularSwitch q) ∧
  (∀ q : ℕ, regularSwitch q ↔ q ≤ 2)

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun h => obstruction 3 le_rfl (h 3 le_rfl),?_⟩
  intro q
  constructor
  · intro h
    by_contra! hh
    exact obstruction q hh h
  intro h W _ H d _ _ f g pf pg
  apply (coloring_swap_iff H f g pf pg).mpr
  refine ⟨fun v => decide ((f v).val = 0),?_⟩
  intro i j hij _ eq
  have hne : f i ≠ f j := pf i j hij
  have hi := (f i).isLt
  have hj := (f j).isLt
  simp only [decide_eq_decide] at eq
  apply hne
  apply Fin.ext
  omega

end Audit.A9844
