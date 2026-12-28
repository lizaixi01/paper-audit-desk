import Mathlib
import Audit.A10219
import Audit.A10219s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s66

open Audit.A10219 Audit.A10219s66 Relation

private theorem noPath {n : ℕ} {S : Edges n n} (h : cutExists S) :
    ¬ bipartiteConnected (↑S : Set (Fin n × Fin n)) := by
  obtain ⟨f,g,⟨i,j,hd⟩,hg⟩ := h
  let label : Fin n ⊕ Fin n → Bool := Sum.elim f g
  have same : ∀ a b, bipartiteAdj (↑S : Set (Fin n × Fin n)) a b →
      label a = label b := by
    rintro (a|a) (b|b) e
    · cases e
    · exact hg a b e
    · exact (hg b a e).symm
    · cases e
  have onPath : ∀ a b, ReflTransGen (bipartiteAdj (↑S : Set (Fin n × Fin n))) a b →
      label a = label b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (same _ _ hbc)
  intro hconn
  exact hd (onPath _ _ (hconn (.inl i) (.inr j)))

private theorem constructCut {n : ℕ} (hn : 0 < n) (S : Edges n n)
    (h : ¬ bipartiteConnected (↑S : Set (Fin n × Fin n))) : cutExists S := by
  classical
  unfold bipartiteConnected at h
  push Not at h
  obtain ⟨a,b,hab⟩ := h
  let R := bipartiteAdj (↑S : Set (Fin n × Fin n))
  let label := fun z => decide (ReflTransGen R a z)
  refine ⟨fun i => label (.inl i), fun j => label (.inr j), ?_, ?_⟩
  · by_contra! hc
    let k : Fin n := ⟨0,hn⟩
    have fixed (z) : label z = label (.inr k) := by
      cases z with
      | inl i => exact hc i k
      | inr j => exact (hc k j).symm.trans (hc k k)
    have ha : label a = true := decide_eq_true (show ReflTransGen R a a from .refl)
    have hb : label b = true := (fixed b).trans ((fixed a).symm.trans ha)
    exact hab (of_decide_eq_true hb)
  · intro i j hij
    have reach : ReflTransGen R a (.inl i) ↔ ReflTransGen R a (.inr j) :=
      ⟨fun p => p.tail (show R (.inl i) (.inr j) from hij),
        fun p => p.tail (show R (.inr j) (.inl i) from hij)⟩
    exact decide_eq_decide.mpr reach

theorem solution : Audit.A10219.claim_66 ↔ Audit.A10219s66.claim_1 := by
  classical
  constructor
  · rintro h n hn Ω M hdisc ⟨x,y,hx,hy,rfl⟩
    have hc := constructCut hn Ω.toFinset (by simpa only [Set.coe_toFinset] using hdisc)
    obtain ⟨z,w,hz,hw,he,hne⟩ := h n Ω.toFinset x y hn hx hy hc
    refine ⟨outer z w, ⟨z,w,hz,hw,rfl⟩, hne, ?_⟩
    intro i j hij
    exact he i j (Set.mem_toFinset.mpr hij)
  · intro h n S x y hn hx hy hm
    obtain ⟨N,⟨z,w,hz,hw,rfl⟩,hne,he⟩ := h n hn ↑S (outer x y) (noPath hm) ⟨x,y,hx,hy,rfl⟩
    exact ⟨z,w,hz,hw,he,hne⟩

end Sub.S10219s66
