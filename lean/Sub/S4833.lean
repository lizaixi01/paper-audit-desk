import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Defs.Filter
import Audit.A4784
import Audit.A4784s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4833

open Audit.A4784 Audit.A4784s1 Filter

theorem chain_path {N n : ℕ} {R : Fin N → Fin N → Prop} :
    pathOn R n ↔ ∃ v : Fin n ↪ Fin N, ∀ i j : Fin n, i.val + 1 = j.val → R (v i) (v j) := by
  constructor
  · rintro ⟨l, hl, hc, rfl⟩
    refine ⟨⟨l.get, List.nodup_iff_injective_get.mp hl⟩, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ (h : i + 1 = j)
    subst j
    exact List.isChain_iff_getElem.mp hc i hj
  · rintro ⟨v, hv⟩
    refine ⟨List.ofFn v, List.nodup_ofFn.mpr v.injective, List.isChain_ofFn.mpr ?_,
      List.length_ofFn⟩
    exact fun i hi => hv ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ rfl

theorem mem_image_pair {N : ℕ} {g : Finset (Fin N × Fin N)} {x y : Fin N} :
    s(x, y) ∈ (fun e : Fin N × Fin N => s(e.1, e.2)) '' (g : Set (Fin N × Fin N)) ↔
      linked g x y := by
  constructor
  · rintro ⟨⟨a, b⟩, h, eq⟩
    change s(a, b) = s(x, y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨(x, y), h, rfl⟩
    · exact ⟨(y, x), h, Sym2.eq_swap⟩

theorem edge_count {N : ℕ} {g : Finset (Fin N × Fin N)} {G : SimpleGraph (Fin N)}
    (hg : g ⊆ pairs (Fin N)) (hadj : ∀ x y, linked g x y ↔ G.Adj x y) :
    G.edgeSet.ncard = g.card := by
  let f := fun e : Fin N × Fin N => s(e.1, e.2)
  have he : G.edgeSet = f '' (g : Set (Fin N × Fin N)) := by
    ext e
    refine Sym2.inductionOn e ?_
    intro x y
    exact (hadj x y).symm.trans mem_image_pair.symm
  have hi : Set.InjOn f (g : Set (Fin N × Fin N)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k e
    have hab : a < b := (Finset.mem_filter.mp (hg h)).2
    have hcd : c < d := (Finset.mem_filter.mp (hg k)).2
    change s(a, b) = s(c, d) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (not_lt_of_ge (le_of_lt hab) hcd).elim
  rw [he, hi.ncard_image, Set.ncard_coe_finset]

open scoped Classical in
theorem red_edge {V : Type} {g b : Finset (V × V)} {x y : V} :
    (x,y) ∈ g \ b ↔ (x,y) ∈ g ∧ (x,y) ∉ b :=
  Finset.mem_sdiff

theorem arrow_iff {N n : ℕ} {g : Finset (Fin N × Fin N)} {G : SimpleGraph (Fin N)}
    (hadj : ∀ x y, linked g x y ↔ G.Adj x y) :
    arrows g n ↔ arrowsPath n G := by
  classical
  constructor
  · intro h col
    let blue := g.filter fun e => col s(e.1, e.2) = true
    rcases h blue (Finset.filter_subset _ _) with hb | hr
    · obtain ⟨v,hv⟩ := chain_path.mp hb
      refine ⟨v, true, fun i j hij => ?_⟩
      rcases hv i j hij with hxy|hyx
      · obtain ⟨a,b⟩ := Finset.mem_filter.mp hxy
        exact ⟨(hadj _ _).mp (Or.inl a), b⟩
      · obtain ⟨a,b⟩ := Finset.mem_filter.mp hyx
        exact ⟨(hadj _ _).mp (Or.inr a), (congrArg col Sym2.eq_swap).trans b⟩
    · obtain ⟨v,hv⟩ := chain_path.mp hr
      refine ⟨v, false, fun i j hij => ?_⟩
      rcases hv i j hij with hxy|hyx
      · obtain ⟨a,b⟩ := red_edge.mp hxy
        refine ⟨(hadj _ _).mp (Or.inl a), Bool.eq_false_iff.mpr ?_⟩
        exact fun he => b (Finset.mem_filter.mpr ⟨a,he⟩)
      · obtain ⟨a,b⟩ := red_edge.mp hyx
        refine ⟨(hadj _ _).mp (Or.inr a), Bool.eq_false_iff.mpr ?_⟩
        exact fun he => b (Finset.mem_filter.mpr ⟨a,(congrArg col Sym2.eq_swap).trans he⟩)
  · intro h blue _
    let S := (fun e : Fin N × Fin N => s(e.1, e.2)) '' (blue : Set (Fin N × Fin N))
    obtain ⟨v, b, hv⟩ := h (fun e => decide (e ∈ S))
    cases b with
    | true =>
      left
      exact chain_path.mpr ⟨v, fun i j hij => mem_image_pair.mp (of_decide_eq_true (hv i j hij).2)⟩
    | false =>
      right
      refine chain_path.mpr ⟨v, fun i j hij => ?_⟩
      obtain ⟨ha,hc⟩ := hv i j hij
      have hn : ¬linked blue (v i) (v j) :=
        fun hb => of_decide_eq_false hc (mem_image_pair.mpr hb)
      rcases (hadj _ _).mpr ha with hl | hr
      · exact Or.inl (red_edge.mpr ⟨hl, fun he => hn (Or.inl he)⟩)
      · exact Or.inr (red_edge.mpr ⟨hr, fun he => hn (Or.inr he)⟩)

theorem solution : Audit.A4784.claim_1 ↔ Audit.A4784s1.claim_1 := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, hbound⟩ := hN n hn
    obtain ⟨k,g,hg,hcard,ha⟩ := (show possible n m from hm.1)
    let G : SimpleGraph (Fin k) :=
      { Adj := linked g
        symm := ⟨fun _ _ he => Or.symm he⟩
        loopless := ⟨fun x he => by
          have hx : (x,x) ∈ g := Or.elim he id id
          exact (lt_irrefl x) (Finset.mem_filter.mp (hg hx)).2⟩ }
    have hadj : ∀ x y, linked g x y ↔ G.Adj x y := fun _ _ => Iff.rfl
    exact ⟨k, G, (arrow_iff hadj).mp ha, by rw [edge_count hg hadj, hcard]; exact hbound⟩
  · classical
    rintro ⟨N,hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    obtain ⟨k,G,ha,hbound⟩ := hN n hn
    let g := (pairs (Fin k)).filter fun p => G.Adj p.1 p.2
    have hg : g ⊆ pairs (Fin k) := Finset.filter_subset _ _
    have hadj : ∀ x y, linked g x y ↔ G.Adj x y := by
      intro x y
      constructor
      · rintro (h|h)
        · exact (Finset.mem_filter.mp h).2
        · exact (show G.Adj y x from (Finset.mem_filter.mp h).2).symm
      · intro h
        rcases lt_or_gt_of_ne h.ne with hxy|hyx
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩, h.symm⟩)
    have hp : possible n G.edgeSet.ncard :=
      ⟨k,g,hg,(edge_count hg hadj).symm,(arrow_iff hadj).mpr ha⟩
    have hex : ∃ m, possible n m := ⟨_,hp⟩
    exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩,
      lt_of_le_of_lt (Nat.find_min' hex hp) hbound⟩

end Sub.S4833
