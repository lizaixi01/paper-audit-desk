import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8222

open Audit.A3749

open Finset
open scoped Classical

-- Theorem 2.3, arXiv:math/0301343v3, pp. 4–5. The final sentence
-- quantifies a' over A and b' over B, as in v1 and v2. Its use in the
-- next proof only concerns differences from selected subsets C,D.
-- The argument below addresses the printed all-elements assertion only.
variable {G : Type}

abbrev Choices (A : Finset G) := (Fin 3 → {a : G // a ∈ A}) × (Fin 3 → {a : G // a ∈ A})

def sixSum [AddCommGroup G] {A : Finset G} (w : Choices A) :=
  ((w.1 0).val - (w.2 0).val) - ((w.1 1).val - (w.2 1).val) + ((w.1 2).val - (w.2 2).val)

def fiveEntries {A : Finset G} (w : Choices A) : (G × G × G) × G × G :=
  (((w.1 0).val,(w.2 1).val,(w.1 2).val),(w.2 0).val,(w.1 1).val)

theorem recoverSix [AddCommGroup G] {A : Finset G} {u v : Choices A} (h : sixSum u = sixSum v)
    (he : fiveEntries u = fiveEntries v) : u = v := by
  simp only [fiveEntries,Prod.mk.injEq] at he
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := he
  rw [sixSum,sixSum,h₁,h₂,h₃,h₄,h₅,add_right_inj,sub_right_inj] at h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    fin_cases i
    · exact h₁
    · exact h₅
    · exact h₃
  · funext i
    apply Subtype.ext
    fin_cases i
    · exact h₄
    · exact h₂
    · exact h

def markedTriples [DecidableEq G] (A : Finset G) (e : G) : Finset (G × G × G) :=
  ({e} ×ˢ (A ×ˢ A) ∪ A ×ˢ ({e} ×ˢ A)) ∪ A ×ˢ (A ×ˢ {e})

theorem sizeMarked [DecidableEq G] (A : Finset G) (e : G) :
    (markedTriples A e).card ≤ 3*A.card^2 := by
  rw [markedTriples]
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  simp only [card_product,card_singleton,mul_one,one_mul]
  exact le_of_eq (by ring)

-- Specifying the three positive entries and the first two negative
-- entries in an alternating sum determines the final negative entry.
theorem boundSix [AddCommGroup G] (A : Finset G) (e : G)
    (h : ∀ w : Choices A, e = sixSum w →
      (w.1 0).val=e ∨ (w.2 1).val=e ∨ (w.1 2).val=e) :
    auditSixCount A A e ≤ 3*A.card^4 := by
  let W := ((univ : Finset (Fin 3 → {x : G // x ∈ A})) ×ˢ univ).filter
    (fun w : Choices A => e = sixSum w)
  change W.card ≤ _
  have hb : W.card ≤ (markedTriples A e ×ˢ (A ×ˢ A)).card := by
    apply card_le_card_of_injOn fiveEntries
    · intro w hw
      have hm := h w (mem_filter.mp hw).2
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨(w.2 0).property,(w.1 1).property⟩⟩
      simp only [fiveEntries,markedTriples,mem_union,mem_product,mem_singleton]
      rcases hm with he|he|he
      · exact Or.inl (Or.inl ⟨he,(w.2 1).property,(w.1 2).property⟩)
      · exact Or.inl (Or.inr ⟨(w.1 0).property,he,(w.1 2).property⟩)
      exact Or.inr ⟨(w.1 0).property,(w.2 1).property,he⟩
    intro u hu v hv
    exact recoverSix ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  rw [card_product,card_product] at hb
  exact hb.trans ((Nat.mul_le_mul_right _ (sizeMarked A e)).trans_eq (by ring))

-- The subgroup Z/nZ × {0} supplies all graph edges. Attach one
-- exceptional point in the second coordinate to each vertex set.
variable (n : ℕ) [NeZero n]

def layer : Finset (ZMod n × ℤ) :=
  univ.image (fun x : ZMod n => (x,(0:ℤ)))

def outlier : ZMod n × ℤ := (0,1)

def enlarged := insert (outlier n) (layer n)

theorem layerMem (x : ZMod n × ℤ) : x ∈ layer n ↔ x.2=0 := by
  obtain ⟨u,v⟩ := x
  simp [layer,eq_comm]

theorem layerSize : (layer n).card = n := by
  rw [layer,card_image_of_injective _ (by intro x y h;exact congrArg Prod.fst h),
    card_univ,ZMod.card]

theorem enlargedSize : (enlarged n).card = n+1 := by
  rw [enlarged,card_insert_of_notMem,layerSize]
  rw [layerMem]
  exact one_ne_zero

theorem edgeSize : ((layer n) ×ˢ (layer n)).card = n*n := by
  rw [card_product,layerSize]

theorem sumSize :
    (((layer n) ×ˢ (layer n)).image (fun v => v.1 + v.2)).card ≤ n := by
  apply le_trans _ (layerSize n).le
  apply card_le_card
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [mem_product,layerMem,layerMem] at hv
  rw [layerMem,Prod.snd_add,hv.1,hv.2,add_zero]

theorem markedMember (x : ZMod n × ℤ) (hx : x ∈ enlarged n) :
    x = outlier n ∨ x.2 = 0 := by
  rwa [enlarged,mem_insert,layerMem] at hx

theorem sndNonneg (x : ZMod n × ℤ) (hx : x ∈ enlarged n) : 0 ≤ x.2 := by
  rcases markedMember n x hx with rfl|he
  · exact zero_le_one
  exact he.ge

theorem outlierBound :
    auditSixCount (enlarged n) (enlarged n) (outlier n) ≤ 3*(n+1)^4 := by
  rw [← enlargedSize n]
  apply boundSix
  intro w hw
  by_contra! he
  have ha := (markedMember n _ (w.1 0).property).resolve_left he.1
  have hb := (markedMember n _ (w.2 1).property).resolve_left he.2.1
  have hc := (markedMember n _ (w.1 2).property).resolve_left he.2.2
  have hh := congrArg Prod.snd hw
  simp only [outlier,sixSum,Prod.snd_add,Prod.snd_sub] at hh
  linarith [sndNonneg n _ (w.2 0).property,sndNonneg n _ (w.1 1).property,
    sndNonneg n _ (w.2 2).property]

-- In this very example the selected subsets can be the two copies
-- of the subgroup. Every difference between them has at least n^5
-- representations, obtained by choosing five subgroup entries freely.
def asEntry (x : ZMod n) : {a // a ∈ enlarged n} :=
  ⟨(x,0),mem_insert_of_mem ((layerMem n _).mpr rfl)⟩

def completeSix (z : ZMod n) (v : Fin 5 → ZMod n) : Choices (enlarged n) :=
  (![asEntry n (v 0),asEntry n (v 1),asEntry n (v 2)],
   ![asEntry n (v 3),asEntry n (v 4),asEntry n (v 0-v 3-(v 1-v 4)+v 2-z)])

theorem completeValue (z : ZMod n) (v : Fin 5 → ZMod n) :
    (z,(0:ℤ)) = sixSum (completeSix n z v) := by
  apply Prod.ext
  · change z = (v 0-v 3)-(v 1-v 4)+(v 2-(v 0-v 3-(v 1-v 4)+v 2-z))
    abel
  · change (0:ℤ) = 0-0-(0-0)+(0-0)
    norm_num

theorem completeInjective (z : ZMod n) : Function.Injective (completeSix n z) := by
  intro v w h
  funext i
  fin_cases i
  · exact congrArg (fun u => (u.1 0).val.1) h
  · exact congrArg (fun u => (u.1 1).val.1) h
  · exact congrArg (fun u => (u.1 2).val.1) h
  · exact congrArg (fun u => (u.2 0).val.1) h
  · exact congrArg (fun u => (u.2 1).val.1) h

theorem lowerFromFamily [AddCommGroup G] {A : Finset G} {z : G} {α : Type} [Fintype α]
    (f : α → Choices A) (hi : Function.Injective f) (hh : ∀ v, z = sixSum (f v)) :
    Fintype.card α ≤ auditSixCount A A z := by
  rw [← card_univ,auditSixCount]
  apply card_le_card_of_injOn f _ hi.injOn
  intro v _
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hh v⟩

theorem subgroupRepresentations (a b : ZMod n × ℤ) (ha : a ∈ layer n) (hb : b ∈ layer n) :
    n^5 ≤ auditSixCount (enlarged n) (enlarged n) (a-b) := by
  have he : a-b = (a.1-b.1,(0:ℤ)) := by
    refine Prod.ext ?_ ?_
    · rfl
    rw [Prod.snd_sub,(layerMem n a).mp ha,(layerMem n b).mp hb,sub_zero]
  rw [he]
  have h := lowerFromFamily (completeSix n (a.1-b.1)) (completeInjective _ _) (completeValue _ _)
  rwa [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h

-- Keep K=4 fixed. No positive absolute c,C can make a fifth-power
-- lower estimate compatible with the fourth-power upper estimate.
theorem refute_claim_6 : ¬ Audit.A3749.claim_6 := by
  rintro ⟨c,C,hc,_,h⟩
  let r := c * (4:ℝ)^(-C)
  have hr : 0 < r := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨N,hN⟩ := exists_nat_gt (3/r)
  have ht := (div_lt_iff₀ hr).mp hN
  have hp : 0 < (N:ℝ) := lt_trans (by positivity : 0 < 3/r) hN
  have hpos : 0 < N := by exact_mod_cast hp
  have : NeZero N := ⟨hpos.ne'⟩
  have hone : (1:ℝ) ≤ N := by exact_mod_cast hpos
  have hs : (layer N) ×ˢ (layer N) ⊆ (enlarged N) ×ˢ (enlarged N) := by
    intro v hv
    exact mem_product.mpr ⟨mem_insert_of_mem (mem_product.mp hv).1,
      mem_insert_of_mem (mem_product.mp hv).2⟩
  have hg : ((enlarged N).card : ℝ) * ((enlarged N).card : ℝ) / 4 ≤
      (((layer N) ×ˢ (layer N)).card:ℝ) := by
    rw [edgeSize,enlargedSize]
    push_cast
    nlinarith [mul_nonneg (show (0:ℝ) ≤ N-1 by linarith) (show (0:ℝ) ≤ 3*N+1 by linarith)]
  have hs' : ((((layer N) ×ˢ (layer N)).image (fun v => v.1 + v.2)).card : ℝ) ≤
      4 * ((enlarged N).card:ℝ) := by
    refine (Nat.cast_le.mpr (sumSize N)).trans ?_
    rw [enlargedSize]
    push_cast
    linarith
  have hzero : (0 : ZMod N × ℤ) ∈ enlarged N :=
    mem_insert_of_mem ((layerMem N _).mpr rfl)
  have lower := (h _ _ _ _ 4 (by norm_num) rfl hs hg hs').2
    _ (mem_insert_self _ _) 0 hzero
  rw [sub_zero,enlargedSize] at lower
  have upper := Nat.cast_le (α:=ℝ) |>.mpr (outlierBound N)
  have bad := lower.trans upper
  push_cast at bad
  have strict : 3 * ((N:ℝ)+1)^4 < r * ((N:ℝ)+1)^5 := by
    calc
      _ < (r * ((N:ℝ)+1)) * ((N:ℝ)+1)^4 :=
        mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      _ = _ := by ring
  exact strict.not_ge bad

end Sub.S8222
