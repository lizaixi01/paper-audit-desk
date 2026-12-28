import Mathlib
import Audit.A3514
import Audit.A3514s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s2

open Audit.A3514 Audit.A3514s2 Finset

private theorem nEdges (m : ℕ) : Fintype.card (RandomGraphEdge m) = m.choose 2 := by
  unfold RandomGraphEdge
  have hc2 : ((univ : Finset (Fin m)).powersetCard 2).card = m.choose 2 := by simp [card_powersetCard]
  rw [Fintype.card_subtype, ← hc2]
  apply card_bij (fun e _ => {e.1, e.2})
  · rintro ⟨a,b⟩ h
    have hab : a < b := (mem_filter.mp h).2
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair_eq_two_iff.mpr hab.ne⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    have hab : a < b := (mem_filter.mp h).2
    have hcd : c < d := (mem_filter.mp k).2
    change ({a,b} : Finset (Fin m)) = {c,d} at eq
    have heq (x : Fin m) : x = a ∨ x = b ↔ x = c ∨ x = d := by
      simpa only [mem_insert, mem_singleton] using Iff.of_eq (congrArg (fun s => x ∈ s) eq)
    have ha := (heq a).mp (.inl rfl)
    have hb := (heq b).mp (.inr rfl)
    grind
  · intro s hs
    have hc := (mem_powersetCard.mp hs).2
    let f := s.orderEmbOfFin hc
    refine ⟨(f 0,f 1),mem_filter.mpr ⟨mem_univ _, f.strictMono (by decide : (0 : Fin 2) < 1)⟩, ?_⟩
    have e : (univ : Finset (Fin 2)) = {0,1} := by decide
    simpa only [e, image_insert, image_singleton, f] using s.image_orderEmbOfFin_univ hc

private theorem edgeMass {m : ℕ} (p : ℝ) (G : RandomGraphEdge m → Bool) :
    gWeight p G = p ^ randomGraphEdgeCount m G *
        (1-p) ^ (m.choose 2 - randomGraphEdgeCount m G) := by
  unfold gWeight randomGraphEdgeCount
  rw [prod_ite, prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := univ) (fun e => G e = true)
  rw [card_univ, nEdges] at hc
  rw [← hc, Nat.add_sub_cancel_left]

private theorem sortedUnique {m : ℕ} (a b c x y z : Fin m)
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (eq : ({a,b,c} : Finset (Fin m)) = {x,y,z}) :
    (a,b,c) = (x,y,z) := by
  have hm (t : Fin m) : t = a ∨ t = b ∨ t = c ↔ t = x ∨ t = y ∨ t = z := by
    simpa only [mem_insert, mem_singleton] using Iff.of_eq (congrArg (fun s => t ∈ s) eq)
  have ha := (hm a).mp (.inl rfl)
  have hb := (hm b).mp (.inr (.inl rfl))
  have hc := (hm c).mp (.inr (.inr rfl))
  grind

private theorem triangles {m : ℕ} (G : RandomGraphEdge m → Bool) :
    randomGraphTriangleCount m G = triCount G := by
  unfold randomGraphTriangleCount triCount
  apply card_bij (fun t _ => {t.1,t.2.1,t.2.2})
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨hab,hbc,hab',hac',hbc'⟩ := (mem_filter.mp ht).2
    change a < b at hab
    change b < c at hbc
    have hac := lt_trans hab hbc
    change epresent G a b = true at hab'
    change epresent G a c = true at hac'
    change epresent G b c = true at hbc'
    unfold triSet
    rw [mem_filter]
    constructor
    · exact mem_powersetCard.mpr ⟨subset_univ _,
        card_eq_three.mpr ⟨a,b,c,hab.ne,hac.ne,hbc.ne,rfl⟩⟩
    · intro i hi j hj hij
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | assumption | omega
  · rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hu eq
    have ht' := (mem_filter.mp ht).2
    have hu' := (mem_filter.mp hu).2
    exact sortedUnique a b c x y z ht'.1 ht'.2.1 hu'.1 hu'.2.1 eq
  · intro s hs
    obtain ⟨hmem,htri⟩ := mem_filter.mp hs
    have hc := (mem_powersetCard.mp hmem).2
    let f := s.orderEmbOfFin hc
    have h01 := f.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 := f.strictMono (by decide : (1 : Fin 3) < 2)
    have hin (i : Fin 3) : f i ∈ s := s.orderEmbOfFin_mem hc i
    refine ⟨(f 0,f 1,f 2),mem_filter.mpr ⟨mem_univ _,h01,h12,
      htri _ (hin 0) _ (hin 1) h01, htri _ (hin 0) _ (hin 2) (lt_trans h01 h12),
      htri _ (hin 1) _ (hin 2) h12⟩,?_⟩
    have e : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    simpa only [e, image_insert, image_singleton, f] using s.image_orderEmbOfFin_univ hc

private theorem twoFull {α : Type} {i j : Fintype α} {f g : α → ℝ}
    (hf : ∀ a, f a = g a) :
    (@Finset.univ α i).sum f = (@Finset.univ α j).sum g := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rw [funext hf]

private theorem triTail (m : ℕ) (p : ℝ) :
    randomGraphTriangleProb m p = triProbGT m p (2 * (m.choose 3 : ℝ) * p ^ 3) := by
  simp only [randomGraphTriangleProb, triProbGT]
  apply twoFull
  intro G
  refine if_congr ?_ (edgeMass p G).symm rfl
  rw [triangles]

theorem solution : Audit.A3514.claim_2 ↔ Audit.A3514s2.claim_1 := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro m p hm hp hu hl hlt
    rw [triTail, ← neg_mul, ← neg_mul]
    exact h m hm p hp hu (by simpa only [one_div] using hl) (not_le.mpr hlt)
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro m hm p hp hu hl hlt
    rw [neg_mul, neg_mul, ← triTail]
    exact h m p hm hp hu (by simpa only [one_div] using hl) (not_le.mp hlt)

end Sub.S3514s2
