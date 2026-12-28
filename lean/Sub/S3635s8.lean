import Mathlib
import Audit.A3635
import Audit.A3635s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s8

open Finset Audit.A3635 Audit.A3635s8

private theorem bridge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (hf : Function.Injective f) (S : EFV) (H : EFH)
    (hs : ∀ n, n ∈ S ↔ ∃ x, n = f x)
    (hh : ∀ e, e ∈ H ↔ ∃ x y, G.Adj x y ∧ e = {f x, f y})
    (D : ℕ) :
    (boundD S H D → colorH H (D+1) ∧ ((S.filter fun v => degE H v = D).card ≤ 2 → colorH H D)) ↔
    ((∀ v : V, vertexDegree G v ≤ D) → edgeChromaticIndexLe G (D+1) ∧
      ((univ.filter fun v : V => vertexDegree G v = D).card ≤ 2 → edgeChromaticIndexLe G D)) := by
  classical
  have atV (v : V) (e : EFV) : e ∈ H ∧ f v ∈ e ↔ ∃ u, G.Adj v u ∧ e = {f v, f u} := by
    constructor
    · rintro ⟨he,hv⟩
      obtain ⟨x,y,h,rfl⟩ := (hh e).mp he
      simp only [mem_insert, mem_singleton, hf.eq_iff] at hv
      rcases hv with rfl|rfl
      · exact ⟨y,h,rfl⟩
      · exact ⟨x,h.symm,pair_comm _ _⟩
    · rintro ⟨u,h,rfl⟩
      exact ⟨(hh _).mpr ⟨v,u,h,rfl⟩, by simp⟩
  have uniq (v u w : V) (hu : G.Adj v u) (e : ({f v, f u} : EFV) = {f v, f w}) : u = w := by
    have h : f u ∈ ({f v, f w} : EFV) := e ▸ (by simp : f u ∈ ({f v, f u} : EFV))
    simp only [mem_insert,mem_singleton,hf.eq_iff] at h
    exact h.resolve_left hu.ne.symm
  have deg (v : V) : vertexDegree G v = degE H (f v) := by
    unfold vertexDegree degE
    apply card_bij (fun u _ => ({f v, f u} : EFV))
    · exact fun u h => mem_filter.mpr ((atV v _).mpr ⟨u,(mem_filter.mp h).2,rfl⟩)
    · exact fun u hu w _ => uniq v u w (mem_filter.mp hu).2
    · intro e he
      obtain ⟨u,hu,rfl⟩ := (atV v _).mp (mem_filter.mp he)
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have bd : boundD S H D ↔ ∀ v : V, vertexDegree G v ≤ D := by
    constructor
    · intro h v
      rw [deg]
      exact h _ ((hs _).mpr ⟨v,rfl⟩)
    · intro h n hn
      obtain ⟨v,rfl⟩ := (hs n).mp hn
      rw [← deg]
      exact h v
  have cnt : (univ.filter fun v : V => vertexDegree G v = D).card =
      (S.filter fun v => degE H v = D).card := by
    apply card_bij (fun v _ => f v)
    · exact fun v h => mem_filter.mpr ⟨(hs _).mpr ⟨v,rfl⟩,(deg v).symm.trans (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ e => hf e
    · intro n hn
      obtain ⟨v,rfl⟩ := (hs n).mp (mem_filter.mp hn).1
      exact ⟨v,mem_filter.mpr ⟨mem_univ _, (deg v).trans (mem_filter.mp hn).2⟩,rfl⟩
  have colors (k : ℕ) : colorH H k ↔ edgeChromaticIndexLe G k := by
    have mem (v u : V) (h : G.Adj v u) : ({f v, f u} : EFV) ∈ H :=
      (hh _).mpr ⟨v,u,h,rfl⟩
    constructor
    · rintro ⟨c,hc,hlt⟩
      let a (v u : V) : Option (Fin k) := if h : G.Adj v u then
        some ⟨c {f v,f u}, hlt _ (mem v u h)⟩ else none
      refine ⟨a,?_,?_,?_⟩
      · intro v u h
        simp only [a,dite_eq_left h,dite_eq_left h.symm,Option.some.injEq]
        apply Fin.ext
        exact congrArg c (pair_comm _ _)
      · intro v u h
        simp [a,h]
      · intro v u w hu hw hn e
        simp only [a,dite_eq_left hu,dite_eq_left hw,Option.some.injEq] at e
        apply hc _ (mem v u hu) _ (mem v w hw) (fun t => hn (uniq v u w hu t))
        · exact not_disjoint_iff.mpr ⟨f v,by simp,by simp⟩
        · exact congrArg Fin.val e
    · rintro ⟨a,hsym,hne,hd⟩
      have ex (e : EFV) (he : e ∈ H) :
          ∃ t : Fin k, ∀ x y, G.Adj x y → e = {f x, f y} → a x y = some t := by
        obtain ⟨u,v,h,rfl⟩ := (hh e).mp he
        obtain ⟨t,ht⟩ : ∃ t, a u v = some t := by
          cases z : a u v with
          | none => exact (hne u v h z).elim
          | some t => exact ⟨t,rfl⟩
        refine ⟨t,?_⟩
        intro x y hx hxy
        have hu : f u ∈ ({f x,f y} : EFV) := by rw [← hxy];simp
        simp only [mem_insert,mem_singleton,hf.eq_iff] at hu
        rcases hu with rfl|rfl
        · obtain rfl := uniq u v y h hxy
          exact ht
        · rw [pair_comm (f x)] at hxy
          obtain rfl := uniq u v x h hxy
          exact (hsym _ _ h.symm).trans ht
      choose t ht using ex
      let c (e : EFV) := if he : e ∈ H then (t e he).val else 0
      refine ⟨c,?_,fun e he => by simp only [c,dite_eq_left he];exact (t e he).isLt⟩
      intro e he d hd' hn hmeet heq
      obtain ⟨n,h₁,h₂⟩ := not_disjoint_iff.mp hmeet
      have ns : n ∈ S := by
        obtain ⟨x,y,_,hx⟩ := (hh _).mp he
        rw [hx] at h₁
        simp only [mem_insert,mem_singleton] at h₁
        exact (hs _).mpr (h₁.elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩))
      obtain ⟨v,rfl⟩ := (hs n).mp ns
      obtain ⟨u,hu,eu⟩ := (atV v _).mp ⟨he,h₁⟩
      obtain ⟨w,hw,ew⟩ := (atV v _).mp ⟨hd',h₂⟩
      apply hd v u w hu hw (by intro h;subst w;exact hn (eu.trans ew.symm))
      rw [ht _ he v u hu eu,ht _ hd' v w hw ew]
      simp only [c,dite_eq_left he,dite_eq_left hd'] at heq
      exact congrArg some (Fin.ext heq)
  rw [bd,cnt,colors,colors]

theorem solution : Audit.A3635.claim_8 ↔ Audit.A3635s8.claim_1 := by
  classical
  constructor
  · intro h V inst G dec D
    let f : V → ℕ := fun x => (Fintype.equivFin V x).val
    have hf : Function.Injective f := fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)
    let S := univ.image f
    let H := (univ.filter fun p : V × V => G.Adj p.1 p.2).image
      (fun p => ({f p.1,f p.2} : EFV))
    have hs (i) : i ∈ S ↔ ∃ v, i = f v := by
      simp only [S,mem_image,mem_univ,true_and]
      exact exists_congr fun _ => eq_comm
    have hh (e) : e ∈ H ↔ ∃ x y, G.Adj x y ∧ e = {f x,f y} := by
      simp only [H,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨x,y⟩,hx,hy⟩
        exact ⟨x,y,hx,hy.symm⟩
      · rintro ⟨x,y,hx,hy⟩
        exact ⟨⟨x,y⟩,hx,hy.symm⟩
    apply (bridge G f hf S H hs hh D).mp
    apply h
    constructor
    · intro e he
      obtain ⟨x,y,_,rfl⟩ := (hh _).mp he
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      exact (hs _).mpr (hv.elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩))
    · intro e he
      obtain ⟨x,y,hxy,rfl⟩ := (hh _).mp he
      exact card_pair (hf.ne hxy.ne)
  · intro h S H D gh
    let f : S → ℕ := Subtype.val
    let G : SimpleGraph S := {
      Adj := fun x y => x ≠ y ∧ ({f x,f y} : EFV) ∈ H
      symm := ⟨fun x y h => ⟨h.1.symm,by rw [pair_comm];exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hs (i) : i ∈ S ↔ ∃ v, i = f v := by
      constructor
      · intro hi
        exact ⟨⟨i,hi⟩,rfl⟩
      · rintro ⟨v,rfl⟩
        exact v.property
    have hh (e) : e ∈ H ↔ ∃ x y, G.Adj x y ∧ e = {f x,f y} := by
      constructor
      · intro he
        obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp (gh.2 e he)
        have hu := gh.1 _ he (show u ∈ ({u,v} : EFV) by simp)
        have hv := gh.1 _ he (show v ∈ ({u,v} : EFV) by simp)
        exact ⟨⟨u,hu⟩,⟨v,hv⟩,⟨fun t => hne (congrArg f t),he⟩,rfl⟩
      · rintro ⟨x,y,hxy,rfl⟩
        exact hxy.2
    exact (bridge G f Subtype.val_injective S H hs hh D).mpr (h S G D)

end Sub.S3635s8
