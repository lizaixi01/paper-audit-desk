import Mathlib
import Audit.A1739
import Audit.A1739s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1739s2

open Audit.A1739 Audit.A1739s2

private abbrev Idx := Fin 5 ⊕ (Fin 5 × Bool)
private abbrev Node := Fin 6

private def labels : List Idx :=
  (List.ofFn (fun i : Fin 5 => Sum.inl i)) ++
  (List.ofFn (fun i : Fin 5 => [Sum.inr (i,false),Sum.inr (i,true)])).flatten

private def pair (e : Idx) : WheelEdge := ((endsW e).1.val,(endsW e).2.val)
private def vert (v : List ℕ) : Set Node := {x | x.val ∈ v}
private def edge (t : List Idx) : Set Idx := {x | x ∈ t}
private def inside (v : List ℕ) : List Idx :=
  labels.filter (fun e => v.contains (endsW e).1.val && v.contains (endsW e).2.val)
private def validV (v : List ℕ) : Prop := ∀ x ∈ v, x ∈ List.range 6

private theorem allE (e : Idx) : e ∈ labels := by
  revert e
  decide

private theorem labelNodup : labels.Nodup := by decide
private theorem labelList : labels.map pair = wheelEdges 5 2 := by decide

private theorem insideMap (v : List ℕ) :
    (inside v).map pair = inducedEdges v (wheelEdges 5 2) := by
  rw [inducedEdges, ← labelList, List.filter_map]
  rfl

private theorem insideE (v : List ℕ) : edge (inside v) = IndEdges endsW (vert v) := by
  ext e
  simp [inside, edge, allE, IndEdges, vert]

private theorem lenV (v : List ℕ) (hd : v.Nodup) (hr : validV v) :
    (vert v).ncard = v.length := by
  rw [← List.toFinset_card_of_nodup hd, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun i _ => i.val)
  · intro i hi
    exact List.mem_toFinset.mpr hi
  · exact fun _ _ _ _ e => Fin.ext e
  · intro n hn
    have h := List.mem_toFinset.mp hn
    exact ⟨⟨n,List.mem_range.mp (hr n h)⟩,h,rfl⟩

private theorem lenE {l : List Idx} (h : l.Nodup) : (edge l).ncard = l.length := by
  have e : edge l = (l.toFinset : Set Idx) := by ext; simp [edge]
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup h]

private theorem subUnique {s t : List Idx} (h : s.Sublist t) (hd : t.Nodup)
    (p : Idx → Bool) (hp : ∀ x ∈ t, p x = true ↔ x ∈ s) : t.filter p = s := by
  induction h with
  | slnil => rfl
  | @cons l r x sub ih =>
    obtain ⟨hx,hr⟩ := List.nodup_cons.mp hd
    have e : p x ≠ true := fun he => hx (sub.subset ((hp x (by simp)).mp he))
    simpa [List.filter,e] using ih hr (fun y hy => hp y (List.mem_cons_of_mem _ hy))
  | @cons_cons l r x sub ih =>
    obtain ⟨hx,hr⟩ := List.nodup_cons.mp hd
    have e : p x = true := (hp x (by simp)).mpr (by simp)
    have rest := ih hr (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      simpa [ne] using hp y (List.mem_cons_of_mem _ hy))
    simp [List.filter,e,rest]

private theorem chooseList (t : List Idx) (k : ℕ) :
    (edgeSelections (t.map pair) k).Perm
      ((t.sublistsLen k).map (List.map pair)) := by
  induction t generalizing k with
  | nil => cases k <;> simp [edgeSelections]
  | cons e t ih =>
    cases k with
    | zero => simp [edgeSelections]
    | succ k =>
      rw [List.map_cons,edgeSelections,List.sublistsLen_succ_cons,List.map_append]
      refine List.Perm.trans (List.Perm.append ((ih k).map (List.cons (pair e))) (ih (k+1))) ?_
      simp only [List.map_map]
      exact List.perm_append_comm

private theorem adjacent (t : List Idx) (a b : Node) :
    incident (t.map pair) a.val b.val = true ↔ Adj endsW (edge t) a b := by
  simp only [incident,List.any_eq_true,List.mem_map,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,p⟩
    refine ⟨e,he,?_⟩
    simpa only [pair, Prod.mk.injEq, Fin.val_inj] using p
  · rintro ⟨e,he,p⟩
    refine ⟨pair e,⟨e,he,rfl⟩,?_⟩
    simpa only [pair, Prod.mk.injEq, Fin.val_inj] using p

private def step (v : List ℕ) (t : List Idx) (s : List ℕ) :=
  v.filter (fun b => s.contains b || s.any (fun a => incident (t.map pair) a b))

private theorem stepIff (v s : List ℕ) (t : List Idx) (hs : validV s) (b : Node) :
    b ∈ vert (step v t s) ↔ b ∈ vert v ∧
      (b ∈ vert s ∨ ∃ a ∈ vert s, Adj endsW (edge t) a b) := by
  simp only [vert,Set.mem_setOf_eq,step,List.mem_filter,Bool.or_eq_true,
    List.contains_iff,List.any_eq_true]
  refine and_congr_right fun _ => or_congr_right ?_
  constructor
  · rintro ⟨i,hi,h⟩
    let a : Node := ⟨i,List.mem_range.mp (hs i hi)⟩
    exact ⟨a,hi,(adjacent t a b).mp h⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨a.val,ha,(adjacent t a b).mpr e⟩

private theorem pathsOut (v : List ℕ) (t : List Idx) (hv : validV v) (start : Node)
    (s : List ℕ) (hs : validV s)
    (hpath : ∀ b ∈ vert s, Reach endsW (edge t) start b) (k : ℕ) :
    ∀ b ∈ vert (reachableVertices v (t.map pair) k s), Reach endsW (edge t) start b := by
  induction k generalizing s with
  | zero => exact hpath
  | succ k ih =>
    apply ih (step v t s) (fun i hi => hv i (List.mem_filter.mp hi).1)
    intro b hb
    rcases ((stepIff v s t hs b).mp hb).2 with old | ⟨a,ha,ab⟩
    · exact hpath _ old
    · exact .tail (hpath a ha) ab

private theorem chainPaths (F : Set Idx) (a b c : Node)
    (h : Reach endsW F a b) (h' : Reach endsW F b c) : Reach endsW F a c := by
  induction h' with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem reversePath (F : Set Idx) (a b : Node)
    (h : Reach endsW F a b) : Reach endsW F b a := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih =>
    obtain ⟨i,hi,he⟩ := e
    exact chainPaths _ _ _ _ (.tail (.refl _) ⟨i,hi,he.symm⟩) ih

private theorem fill (v : List ℕ) (t : List Idx) (hv : validV v)
    (he : edge t ⊆ IndEdges endsW (vert v)) (a : Node)
    (hall : ∀ b ∈ vert v, Reach endsW (edge t) a b)
    (s : List ℕ) (hs : validV s) (hsub : vert s ⊆ vert v) (ha : a ∈ vert s)
    (k : ℕ) (enough : (vert v).ncard ≤ k + (vert s).ncard) :
    vert v ⊆ vert (reachableVertices v (t.map pair) k s) := by
  induction k generalizing s with
  | zero =>
    change vert v ⊆ vert s
    by_contra ne
    have lt := Set.ncard_lt_ncard (show vert s ⊂ vert v from ⟨hsub,ne⟩)
    omega
  | succ k ih =>
    let u := step v t s
    have hu : validV u := fun i hi => hv i (List.mem_filter.mp hi).1
    have uv : vert u ⊆ vert v := fun b hb => ((stepIff _ _ _ hs b).mp hb).1
    have su : vert s ⊆ vert u :=
      fun b hb => (stepIff _ _ _ hs b).mpr ⟨hsub hb,.inl hb⟩
    refine ih u hu uv (su ha) ?_
    by_cases h : vert u ⊆ vert s
    · have all : vert v ⊆ vert u := by
        intro b hb
        have path := hall b hb
        clear hb
        induction path with
        | refl => exact su ha
        | @tail y z _ adj ihp =>
          obtain ⟨i,hi,orient⟩ := adj
          have hz : z ∈ vert v := by
            rcases orient with ⟨_,rfl⟩|⟨rfl,_⟩
            · exact (he hi).2
            · exact (he hi).1
          exact (stepIff _ _ _ hs _).mpr ⟨hz,.inr ⟨_,h ihp,i,hi,orient⟩⟩
      exact (Set.ncard_le_ncard all).trans (Nat.le_add_left _ _)
    · have lt := Set.ncard_lt_ncard (show vert s ⊂ vert u from ⟨su,h⟩)
      omega

private theorem connIff (v : List ℕ) (t : List Idx) (hv : validV v)
    (hd : v.Nodup) (hne : v ≠ [])
    (he : edge t ⊆ IndEdges endsW (vert v)) :
    connectedOn v (t.map pair) = true ↔
      ∀ x ∈ vert v, ∀ y ∈ vert v, Reach endsW (edge t) x y := by
  cases v with
  | nil => contradiction
  | cons i r =>
    have hi := hv i (by simp)
    let a : Node := ⟨i,List.mem_range.mp hi⟩
    have hs : validV [i] := by simpa [validV] using hi
    have ha : a ∈ vert [i] := by change i ∈ [i]; simp
    have sub : vert [i] ⊆ vert (i::r) := by simp [vert,Set.subset_def]; exact fun x hx => .inl hx
    rw [connectedOn,List.all_eq_true]
    constructor
    · intro check
      have ok (b : Node) (hb : b ∈ vert (i::r)) : Reach endsW (edge t) a b := by
        refine pathsOut (i::r) t hv a [i] hs ?_ r.length b (List.contains_iff.mp (check _ hb))
        intro w hw
        have : w = a := Fin.ext (List.mem_singleton.mp hw)
        rw [this]
        exact .refl _
      exact fun x hx y hy => chainPaths _ x a y (reversePath _ _ _ (ok x hx)) (ok y hy)
    · intro path j hj
      let b : Node := ⟨j,List.mem_range.mp (hv j hj)⟩
      apply List.contains_iff.mpr
      refine fill (i::r) t hv he a (path a (sub ha)) [i] hs sub ha r.length ?_ (show b ∈ vert (i::r) from hj)
      rw [lenV _ hd hv,lenV _ (by simp : [i].Nodup) hs]
      simp

private theorem sameCount (v : List ℕ) (hv : validV v) (hd : v.Nodup)
    (hne : v ≠ []) :
    spanningCount v (inducedEdges v (wheelEdges 5 2)) =
      TreeCount endsW (vert v) (IndEdges endsW (vert v)) := by
  classical
  let t := inside v
  let k := v.length - 1
  let good := (t.sublistsLen k).filter ((connectedOn v) ∘ (List.map pair))
  have nt : t.Nodup := labelNodup.filter _
  have ng : good.Nodup := (List.nodup_sublistsLen k nt).filter _
  have count : spanningCount v (inducedEdges v (wheelEdges 5 2)) = good.length := by
    rw [spanningCount,← insideMap,((chooseList t k).filter (connectedOn v)).length_eq,
      List.filter_map,List.length_map]
  rw [count,← List.toFinset_card_of_nodup ng,← Set.ncard_coe_finset,TreeCount]
  have good_iff (s : List Idx) :
      s ∈ (good.toFinset : Set (List Idx)) ↔
      s.Sublist t ∧ s.length = k ∧ connectedOn v (s.map pair) = true := by
    simp only [good, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_sublistsLen, Function.comp_apply, and_assoc]
  have et : edge t = IndEdges endsW (vert v) := insideE v
  apply Set.ncard_congr (fun s _ => edge s)
  · intro s h
    obtain ⟨sub,sz,ok⟩ := (good_iff s).mp h
    have incl : edge s ⊆ IndEdges endsW (vert v) := et ▸
      (show edge s ⊆ edge t from fun _ hx => sub.subset hx)
    refine ⟨incl,fun _ he => incl he,(connIff v s hv hd hne incl).mp ok,?_⟩
    rw [lenE (sub.nodup nt),lenV v hd hv,sz]
  · intro s r hs hr eq
    have fix (l : List Idx) (hl : l.Sublist t) (e : edge l = edge r) :
        t.filter (fun x => decide (x ∈ edge r)) = l := by
      apply subUnique hl nt
      intro x _
      rw [decide_eq_true_eq,← e]
      rfl
    exact (fix s ((good_iff s).mp hs).1 eq).symm.trans (fix r ((good_iff r).mp hr).1 rfl)
  · rintro T ⟨inc,_,paths,sz⟩
    have sub : T ⊆ edge t := et.symm ▸ inc
    let s := t.filter (fun e => decide (e ∈ T))
    have rep : edge s = T := by
      ext e
      simp only [edge,Set.mem_setOf_eq,s,List.mem_filter,decide_eq_true_eq]
      exact and_iff_right_of_imp (fun h => sub h)
    refine ⟨s,(good_iff s).mpr ⟨List.filter_sublist,?_,?_⟩,rep⟩
    · rw [← lenE (nt.filter _),rep,sz,lenV v hd hv]
    · exact (connIff v s hv hd hne (rep.symm ▸ inc)).mpr (rep.symm ▸ paths)

private theorem outsideIff (v : List ℕ) :
    (let r := (List.range 6).filter (fun x => !v.contains x)
     r.all (fun u => r.any (fun w => incident (wheelEdges 5 2) u w)) = true) ↔
    (∀ x : Node, x ∉ vert v → ∃ e, (endsW e).1 ∉ vert v ∧ (endsW e).2 ∉ vert v ∧
      (x = (endsW e).1 ∨ x = (endsW e).2)) := by
  let r := (List.range 6).filter (fun x => !v.contains x)
  have rem (x : Node) : x.val ∈ r ↔ x ∉ vert v := by
    simp [r,vert,x.isLt]
  change (r.all (fun u => r.any (fun w => incident (wheelEdges 5 2) u w)) = true) ↔ _
  rw [List.all_eq_true,← labelList]
  constructor
  · intro h x hx
    obtain ⟨i,hi,e⟩ := List.any_eq_true.mp (h x.val ((rem x).mpr hx))
    let y : Node := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
    have hy : y ∉ vert v := (rem y).mp hi
    obtain ⟨a,_,⟨eq,f⟩|⟨eq,f⟩⟩ := (adjacent labels x y).mp e
    · exact ⟨a,eq.symm ▸ hx,f.symm ▸ hy,.inl eq.symm⟩
    · exact ⟨a,eq.symm ▸ hy,f.symm ▸ hx,.inr f.symm⟩
  · intro h j hj
    let x : Node := ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩
    obtain ⟨a,ha,hb,e⟩ := h x ((rem x).mp hj)
    apply List.any_eq_true.mpr
    rcases e with e|e
    · exact ⟨_,(rem _).mpr hb,(adjacent labels x _).mpr ⟨a,allE a,.inl ⟨e.symm,rfl⟩⟩⟩
    · exact ⟨_,(rem _).mpr ha,(adjacent labels x _).mpr ⟨a,allE a,.inr ⟨rfl,e.symm⟩⟩⟩

private theorem inClass (v : List ℕ) (hv : validV v) (hd : v.Nodup) :
    fourPiece v ↔ vert v ∈ C4 := by
  have connected (h : v.length = 4) :
      connectedOn v (inducedEdges v (wheelEdges 5 2)) = true ↔
      ∀ a ∈ vert v, ∀ b ∈ vert v, Reach endsW (IndEdges endsW (vert v)) a b := by
    have hn : v ≠ [] := by rintro rfl; contradiction
    rw [← insideMap,connIff _ _ hv hd hn (insideE v).subset,insideE]
  constructor
  · rintro ⟨_,sz,h0,_,hc,out⟩
    exact ⟨h0,(lenV v hd hv).trans sz,(connected sz).mp hc,(outsideIff v).mp out⟩
  · rintro ⟨h0,card,hc,out⟩
    have sz := (lenV v hd hv).symm.trans card
    exact ⟨hd,sz,h0,hv,(connected sz).mpr hc,(outsideIff v).mpr out⟩

theorem solution : Audit.A1739.claim_2 ↔ Audit.A1739s2.claim_1 := by
  constructor
  · intro h S hS
    classical
    let v := S.toFinset.toList.map Fin.val
    have hd : v.Nodup := S.toFinset.nodup_toList.map Fin.val_injective
    have hv : validV v := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr x.isLt
    have eq : vert v = S := by
      ext x
      simp [v,vert,Fin.val_inj]
    have four := (inClass v hv hd).mpr (eq.symm ▸ hS)
    have hn : v ≠ [] := by have z := four.2.2.1; exact List.ne_nil_of_mem z
    rw [← eq,← sameCount v hv hd hn]
    exact h v four
  · intro h v hv
    have b : validV v := hv.2.2.2.1
    have hn := List.ne_nil_of_mem hv.2.2.1
    rw [sameCount v b hv.1 hn]
    exact h _ ((inClass v b hv.1).mp hv)

end Sub.S1739s2
