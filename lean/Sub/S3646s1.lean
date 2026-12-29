import Mathlib
import Audit.A3646
import Audit.A3646s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3646s1

open Audit.A3646
open Audit.A3646s1
open Finset
open Classical

private theorem countYes {X : Type} (p : X → Prop) [DecidablePred p] (t : Finset X) :
    #(t.filter p) = ∑ x ∈ t, if p x then (1:ℕ) else 0 := by simp

private theorem sameTest {p : Prop} {a b : Decidable p} :
    @ite ℕ p a 1 0 = @ite ℕ p b 1 0 := by
  rw [Subsingleton.elim a b]

private theorem edgeMax (s : ℕ) : F2fun s = F2 s := by
  classical
  unfold F2fun F2
  apply congrArg (fun f => (univ : Finset (Fin s → Fin s → Bool)).sup f)
  funext c
  rw [goodCount, countYes]
  simp only [Fintype.sum_prod_type, good3, triCount] <;> congr! 3 <;> exact sameTest

private def cyclic {s : ℕ} (o : Fin s → Fin s → Bool) (x : Fin s × Fin s × Fin s) : Prop :=
  x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧
    ((o x.1 x.2.1 = true ∧ o x.2.1 x.2.2 = true ∧ o x.2.2 x.1 = true) ∨
     (o x.1 x.2.2 = true ∧ o x.2.2 x.2.1 = true ∧ o x.2.1 x.1 = true))

private abbrev Cy {s : ℕ} (o : Fin s → Fin s → Bool) := {x // cyclic o x}

private theorem cycleCard {s : ℕ} (o : Fin s → Fin s → Bool) :
    Fintype.card (Cy o) = tourneyCount s o := by
  classical
  rw [Fintype.card_subtype, countYes]
  simp only [Fintype.sum_prod_type, cyclic, tourneyCount] <;> congr! 3 <;> exact sameTest

private def bag {s : ℕ} {o : Fin s → Fin s → Bool} (p : Cy o) : TriTy s :=
  ⟨{p.val.1,p.val.2.1,p.val.2.2}, by
    obtain ⟨⟨a,b,d⟩,hab,hbd,_⟩ := p
    simp [hab.ne, hbd.ne, (lt_trans hab hbd).ne]⟩

private theorem bagInj {s : ℕ} {o : Fin s → Fin s → Bool} :
    Function.Injective (bag (o := o)) := by
  rintro ⟨⟨a,b,d⟩,hab,hbd,_⟩ ⟨⟨x,y,z⟩,hxy,hyz,_⟩ h
  change a < b at hab
  change b < d at hbd
  change x < y at hxy
  change y < z at hyz
  have he : ({a,b,d} : Finset (Fin s)) = {x,y,z} := congrArg Subtype.val h
  have hm (t : Fin s) : (t = a ∨ t = b ∨ t = d) ↔ (t = x ∨ t = y ∨ t = z) := by
    simpa using (show t ∈ ({a,b,d} : Finset (Fin s)) ↔ t ∈ ({x,y,z} : Finset (Fin s)) by rw [he])
  apply Subtype.ext
  change (a,b,d) = (x,y,z)
  have ha := (hm a).mp (by simp)
  have hx := (hm x).mpr (by simp)
  have hb := (hm b).mp (by simp)
  have hy := (hm y).mpr (by simp)
  have hd := (hm d).mp (by simp)
  have hz := (hm z).mpr (by simp)
  have e1 : a = x := by omega
  have e2 : d = z := by omega
  have e3 : b = y := by omega
  exact Prod.ext e1 (Prod.ext e3 e2)

private theorem disjointBags {s : ℕ} {o : Fin s → Fin s → Bool}
    (ho : ∀ a b, a ≠ b → o a b ≠ o b a)
    (p : Cy o) (q : SrcTy s o) : bag p ≠ toTri o (.inr q) := by
  obtain ⟨⟨a,b,d⟩,hp⟩ := p
  obtain ⟨v,T,hT⟩ := q
  intro h
  have e : ({a,b,d} : Finset (Fin s)) = insert v T := congrArg Subtype.val h
  have hv : v ∈ ({a,b,d} : Finset (Fin s)) := by rw [e]; simp
  have hh (x : Fin s) (hx : x ∈ ({a,b,d} : Finset (Fin s))) (hne : x ≠ v) : o x v ≠ true := by
    rw [e] at hx
    have hh' := (mem_filter.mp (hT.1 ((mem_insert.mp hx).resolve_left hne))).2
    rcases hh'.2 with h' | h'
    · rw [← h'.2]
      exact ho x v hne
    · simp [h'.2]
  simp only [mem_insert, mem_singleton] at hv
  change a < b ∧ b < d ∧ _ at hp
  rcases hp with ⟨hab,hbd,hc⟩
  have had := hab.trans hbd
  rcases hv with rfl|rfl|rfl
  · exact hc.elim (fun u => hh d (by simp) had.ne' u.2.2) (fun u => hh b (by simp) hab.ne' u.2.2)
  · exact hc.elim (fun u => hh a (by simp) hab.ne u.1) (fun u => hh d (by simp) hbd.ne' u.2.1)
  · exact hc.elim (fun u => hh b (by simp) hbd.ne u.2.1) (fun u => hh a (by simp) had.ne u.1)

private theorem countBound {s : ℕ} (o : Fin s → Fin s → Bool)
    (ho : ∀ a b, a ≠ b → o a b ≠ o b a) :
    tourneyCount s o + (∑ v : Fin s, (outNbr o v).card.choose 2) ≤ s.choose 3 := by
  let f : Cy o ⊕ SrcTy s o → TriTy s := Sum.elim bag (fun q => toTri o (.inr q))
  have hi : Function.Injective f := by
    rintro (p|q) (p'|q') h
    · exact congrArg Sum.inl (bagInj h)
    · exact (disjointBags ho p q' h).elim
    · exact (disjointBags ho p' q h.symm).elim
    · have he : Sum.inr (α := GoodTy s o) q = Sum.inr q' := toTri_inj o h
      exact congrArg Sum.inr (Sum.inr.inj he)
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sum, card_TriTy, cycleCard, card_SrcTy] at h
  exact h

private theorem tangent (d k : ℕ) :
    2 * k * d ≤ 2 * d.choose 2 + k * (k+1) := by
  rw [two_choose]
  rcases d with _|d
  · simp
  rw [Nat.succ_sub_one]
  by_cases h : k ≤ d
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ k by omega)
    nlinarith

private theorem polyBound {s : ℕ} (o : Fin s → Fin s → Bool)
    (ho : ∀ a b, a ≠ b → o a b ≠ o b a) (k : ℕ) :
    24 * tourneyCount s o + 12*k*(s*(s-1)) ≤
    4*(s*(s-1)*(s-2)) + 12*s*(k*(k+1)) := by
  have h := sum_le_sum (s := (univ : Finset (Fin s)))
    (fun v _ => tangent (outNbr o v).card k)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm 2 k, mul_assoc k 2, sum_out_two] at h
  have b := countBound o ho
  have a := six_choose_three s
  linarith only [h,b,a]

private theorem upperT {s : ℕ} (hs : 0 < s) : Tfun s ≤ Tval s := by
  unfold Tfun
  apply Finset.sup_le
  intro o _
  split
  next ho =>
    unfold Tval
    split
    next h =>
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
      have h' : s = 2*(s/2)+1 := by omega
      obtain ⟨n,hn⟩ : ∃ n, s = 2*n+1 := ⟨s/2,h'⟩
      subst s
      have p := polyBound o ho n
      by_cases hz : n = 0
      · subst n; norm_num at p ⊢; exact p
      have ie : 2*n+1-1 = 2*n := by omega
      have it : 2*n+1-2+1 = 2*n := by omega
      rw [ie] at p ⊢
      nlinarith only [p, congrArg (fun t => 4*((2*n+1)*(2*n)*t)) it]
    next h =>
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
      obtain ⟨n,hn⟩ : ∃ n, s = 2*n+2 := ⟨s/2-1,by omega⟩
      subst s
      have p := polyBound o ho n
      have ie : 2*n+2-1 = 2*n+1 := by omega
      have it : 2*n+2-2 = 2*n := by omega
      rw [ie,it] at p
      rw [it]
      linarith only [p]
  next => exact Nat.zero_le _

private theorem lowerT (s : ℕ) : Tval s ≤ Tfun s := by
  let o : Fin s → Fin s → Bool := fun a b => if a < b then cPar a b else !(cPar b a)
  have ho : ∀ a b, a ≠ b → o a b ≠ o b a := by
    intro a b ne
    rcases lt_or_gt_of_ne ne with h|h
    · simp [o,h,not_lt.mpr h.le]
    · simp [o,h,not_lt.mpr h.le]
  have gp : Tval s = goodCount s cPar := by
    by_cases h : s % 2 = 1
    · obtain ⟨n,rfl⟩ : ∃ n, s = 2*n+1 := ⟨s/2,by omega⟩
      exact (goodCount_cPar_odd_val n).symm
    · obtain ⟨n,rfl⟩ : ∃ n, s = 2*n := ⟨s/2,by omega⟩
      exact (goodCount_cPar_even_val n).symm
  have ok (x : Fin s × Fin s × Fin s) (h : good3 cPar x) : cyclic o x := by
    obtain ⟨a,b,d⟩ := x
    rcases h with ⟨hab,hbd,ha,hb,hd⟩
    exact ⟨hab,hbd,.inl ⟨by simp only [o, if_pos hab,ha], by simp only [o, if_pos hbd,hb],
      by simp [o,not_lt.mpr (lt_trans hab hbd).le,hd]⟩⟩
  let f : GoodTy s cPar → Cy o := fun x => ⟨x.val,ok x.val x.property⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : Cy o => z.val) e)
  rw [gp, ← card_GoodTy]
  refine le_trans (Fintype.card_le_of_injective f hf) ?_
  rw [cycleCard]
  unfold Tfun
  have hu := Finset.le_sup (f := fun w : Fin s → Fin s → Bool =>
    if ∀ a b, a ≠ b → w a b ≠ w b a then tourneyCount s w else 0) (mem_univ o)
  rw [if_pos ho] at hu
  exact hu

theorem solution : Audit.A3646.claim_1 ↔ Audit.A3646s1.claim_1 := by
  unfold Audit.A3646.claim_1 Audit.A3646s1.claim_1
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  rw [edgeMax, le_antisymm (upperT hs) (lowerT s)]

end Sub.S3646s1
