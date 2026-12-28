import Mathlib
import Audit.A3111
import Audit.A3111s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s11

open Finset Audit.A3111 Audit.A3111s11

private abbrev Edges {n} (G : SimpleGraph (Fin n)) :=
  {z : Fin n × Fin n // z.1 < z.2 ∧ G.Adj z.1 z.2}

private def represents {n m} (N : GM n m) (G : SimpleGraph (Fin n)) (e : Fin m ≃ Edges G) :=
  ∀ i j, N i j = if i = (e j).val.1 ∨ i = (e j).val.2 then 1 else 0

private theorem locate {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    {x y} (h : G.Adj x y) : ∃ j, (e j).val = (x,y) ∨ (e j).val = (y,x) := by
  rcases lt_or_gt_of_ne h.ne with lt|gt
  · obtain ⟨j,eq⟩ := e.surjective ⟨(x,y),lt,h⟩
    exact ⟨j,Or.inl (congrArg Subtype.val eq)⟩
  · obtain ⟨j,eq⟩ := e.surjective ⟨(y,x),gt,h.symm⟩
    exact ⟨j,Or.inr (congrArg Subtype.val eq)⟩

private theorem linked {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (x y) : linkedN N x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨ne,j,hx,hy⟩
    unfold represents at r
    simp [r] at hx hy
    replace hx : x = (e j).val.1 ∨ x = (e j).val.2 := or_iff_not_imp_left.mpr hx
    replace hy : y = (e j).val.1 ∨ y = (e j).val.2 := or_iff_not_imp_left.mpr hy
    have ha := (e j).property.2
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact ha
    · exact ha.symm
    · exact (ne rfl).elim
  · intro h
    obtain ⟨j,hj⟩ := locate e h
    unfold represents at r
    refine ⟨h.ne,j,?_⟩
    rcases hj with eq|eq <;> simp [r,eq]

private theorem simple {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) : SimpleN N := by
  refine ⟨fun j => ⟨_,_,(e j).property.1.ne,fun i => r i j⟩,?_⟩
  intro a b h
  have h₁ := congrFun h (e a).val.1
  have h₂ := congrFun h (e a).val.2
  unfold represents at r
  simp [Matrix.col_apply,r] at h₁ h₂
  have ha := (e a).property.1
  have hb := (e b).property.1
  apply e.injective
  apply Subtype.ext
  apply Prod.ext <;> omega

private theorem present {n m} (N : GM n m) (h : SimpleN N) :
    ∃ (G : SimpleGraph (Fin n)) (e : Fin m ≃ Edges G), represents N G e := by
  have ex (j : Fin m) : ∃ a b : Fin n, a < b ∧ ∀ i, N i j = if i = a ∨ i = b then 1 else 0 := by
    obtain ⟨a,b,ne,he⟩ := h.1 j
    rcases lt_or_gt_of_ne ne with hab|hba
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hba,fun i => by simp only [he,or_comm]⟩
  choose a b hab r using ex
  let G : SimpleGraph (Fin n) := {
    Adj := linkedN N
    symm := ⟨by rintro x y ⟨ne,j,hx,hy⟩;exact ⟨ne.symm,j,hy,hx⟩⟩
    loopless := ⟨fun _ v => v.1 rfl⟩ }
  let e : Fin m → Edges G := fun i => ⟨(a i,b i),hab i,(hab i).ne,i,by simp [r],by simp [r]⟩
  have bij : Function.Bijective e := by
    constructor
    · intro i j eq
      have z : (a i,b i) = (a j,b j) := congrArg Subtype.val eq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj z
      apply h.2
      funext x
      simp only [Matrix.col_apply,r,h₁,h₂]
    · rintro ⟨⟨x,y⟩,lt,ne,i,hx,hy⟩
      change x < y at lt
      change N x i = 1 at hx
      change N y i = 1 at hy
      simp [r] at hx hy
      have := hab i
      refine ⟨i,Subtype.ext ?_⟩
      change (a i,b i) = (x,y)
      apply Prod.ext <;> simp only <;> omega
  exact ⟨G,Equiv.ofBijective e bij,fun x j => r j x⟩

private noncomputable def inside {n} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) := by
  classical
  exact univ.filter (fun a : Fin n × Fin n => a.1 < a.2 ∧ G.Adj a.1 a.2 ∧ a.1 ∈ P ∧ a.2 ∈ P)

private theorem diag {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : closedN N P C) :
    ∀ j, ((e j).val.1 ∈ P ↔ j ∈ C) ∧ ((e j).val.2 ∈ P ↔ j ∈ C) := by
  intro j
  unfold represents at r
  exact ⟨h _ j (by simp [r]), h _ j (by simp [r])⟩

private theorem size {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : closedN N P C) :
    C.card = (inside G P).card := by
  classical
  have d := diag r P C h
  apply card_bij (fun j _ => (e j).val)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(e j).property.1,(e j).property.2,(d j).1.mpr hj,(d j).2.mpr hj⟩
  · exact fun i _ j _ eq => e.injective (Subtype.ext eq)
  · intro z hz
    obtain ⟨_,lt,adj,hx,_⟩ := mem_filter.mp hz
    obtain ⟨j,hj⟩ := e.surjective ⟨z,lt,adj⟩
    exact ⟨j,(d j).1.mp (by rw [hj];exact hx),congrArg Subtype.val hj⟩

private theorem part {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) :
    (∃ C, treePart N P C ∧ ∃ j, j ∉ C) ↔
    (P.Nonempty ∧ (∀ x ∈ P, ∀ y, G.Adj x y → y ∈ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ P ∧ b ∈ P) x y) ∧
      (inside G P).card + 1 = P.card) ∧ (∃ x y, G.Adj x y ∧ ¬ (x ∈ P ∧ y ∈ P)) := by
  constructor
  · rintro ⟨C,⟨⟨hp,hc,hconn⟩,hs⟩,j,hj⟩
    have d := diag r P C hc
    refine ⟨⟨hp,?_,?_,by rw [← size r P C hc,hs]⟩,?_⟩
    · intro x hx y hxy
      obtain ⟨i,hi⟩ := locate e hxy
      have eq := (d i).1.trans (d i).2.symm
      rcases hi with a|a <;> rw [a] at eq
      · exact eq.mp hx
      · exact eq.mpr hx
    · intro x hx y hy
      exact hconn (Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ P ∧ b ∈ P) x)
        (fun i hi k hk hik h => h.tail ⟨(linked r _ _).mp hik,hi,hk⟩) x hx .refl y hy
    · exact ⟨_,_,(e j).property.2,fun t => hj ((d j).1.mp t.1)⟩
  · rintro ⟨⟨hp,stay,conn,hs⟩,x,y,hxy,out⟩
    let C := univ.filter fun j => (e j).val.1 ∈ P
    have both (j) : (e j).val.1 ∈ P ↔ (e j).val.2 ∈ P :=
      ⟨fun h => stay _ h _ (e j).property.2,fun h => stay _ h _ (e j).property.2.symm⟩
    have hc : closedN N P C := by
      intro i j ne
      have h : i = (e j).val.1 ∨ i = (e j).val.2 := by
        by_contra t
        exact ne ((r i j).trans (ite_eq_right t))
      simp only [C,mem_filter,mem_univ,true_and]
      exact h.elim (fun a => by rw [a]) (fun a => by rw [a];exact (both j).symm)
    refine ⟨C,⟨⟨hp,hc,?_⟩,by rw [size r P C hc,hs]⟩,?_⟩
    · intro U step a ha ua b hb
      have travel {v} (walk : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ P ∧ b ∈ P) a v) : U v := by
        induction walk with
        | refl => exact ua
        | tail _ edge h => exact step _ edge.2.1 _ edge.2.2 ((linked r _ _).mpr edge.1) h
      exact travel (conn a ha b hb)
    · obtain ⟨i,hi⟩ := locate e hxy
      refine ⟨i,?_⟩
      intro h
      have z := diag r P C hc i
      have q := And.intro (z.1.mpr h) (z.2.mpr h)
      rcases hi with a|a <;> rw [a] at q
      · exact out q
      · exact out q.symm

private theorem matchTree {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) :
    (∃ C, treePart N P C ∧ ∃ j, j ∉ C) ↔ IsTreeComponent G P ∧ HasEdgeNotOnTree G P := by
  classical
  rw [part r]
  have eq : inside G P = edgesInside G P := rfl
  rw [eq]
  constructor
  · rintro ⟨⟨hp,hs,hc,hn⟩,ho⟩
    exact ⟨⟨hp,hs,fun u hu v hv =>
      Relation.ReflTransGen.mono (fun _ _ h => ⟨h.2.1,h.2.2,h.1⟩) _ _ (hc u hu v hv),
      by omega⟩,ho⟩
  · rintro ⟨⟨hp,hs,hc,hn⟩,ho⟩
    have pos := card_pos.mpr (show P.Nonempty from hp)
    exact ⟨⟨hp,hs,fun u hu v hv =>
      Relation.ReflTransGen.mono (fun _ _ h => ⟨h.2.2,h.1,h.2.1⟩) _ _ (hc u hu v hv),
      by omega⟩,ho⟩

private theorem detZero {n} {G : SimpleGraph (Fin (n+1))} {e : Fin n ≃ Edges G}
    {N : GM (n+1) n} (r : represents N G e) (i) :
    (dropN N i).det = 0 ↔ detAfterDelete G e i = 0 := by
  let M := deleteRow (incMatrix G e) i
  have hm : dropN N i = M.map (Int.castRingHom ℝ) := by
    ext a b
    change N (i.succAbove a) b = _
    rw [r]
    let P := i.succAbove a = (e b).val.1 ∨ i.succAbove a = (e b).val.2
    letI : Decidable P := by unfold P;infer_instance
    change (if P then (1 : ℝ) else 0) = (Int.castRingHom ℝ) (if P then 1 else 0)
    split <;> simp
  have eq : (M.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) M.det :=
    ((Int.castRingHom ℝ).map_det M).symm
  rw [hm,eq]
  exact Int.cast_eq_zero

theorem solution : Audit.A3111.claim_11 ↔ Audit.A3111s11.claim_1 := by
  constructor
  · intro h n G e P hp ho i hi
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      let N : GM (n+1) n := (incMatrix G e).map (Int.castRingHom ℝ)
      have r : represents N G e := by
        intro x j
        simp [N,incMatrix]
        rfl
      obtain ⟨C,hc,he⟩ := (matchTree r P).mpr ⟨hp,ho⟩
      exact (detZero r i).mp (h n N (simple r) P C hc he i hi)
  · intro h n N hs P C ht he i hi
    obtain ⟨G,e,r⟩ := present N hs
    obtain ⟨hp,ho⟩ := (matchTree r P).mp ⟨C,ht,he⟩
    exact (detZero r i).mpr (h _ G e P hp ho i hi)

end Sub.S3111s11
