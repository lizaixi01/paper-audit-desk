import Mathlib
import Audit.A8081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10343

open Audit.A8081 Audit.A8081.Rule Finset
open scoped Classical

-- Two more parts go down than up. The final pair of threes adds six
-- and marks a repeated odd part even when the input was distinct.
def bonus5 (a : Parts) : Parts :=
  let k := (a.length - 2) / 2
  (a.take k).map (· + 1) ++ (a.drop k).map (· - 1) ++ [3, 3]

def restore5 (b : Parts) : Parts :=
  let c := b.take (b.length - 2)
  let k := (b.length - 4) / 2
  (c.take k).map (· - 1) ++ (c.drop k).map (· + 1)

theorem bonus5_spec (a : Parts) (len : 2 ≤ a.length) (ev : a.length%2=0)
    (co : colour 0 a) (fa : falling 0 a) (mi : ∀ x ∈ a, 4 ≤ x) :
    (bonus5 a).sum = a.sum+4 ∧ (bonus5 a).length = a.length+2 ∧
    colour 1 (bonus5 a) ∧ falling 0 (bonus5 a) ∧ 1 ∉ bonus5 a ∧
    ¬(bonus5 a).Nodup ∧ restore5 (bonus5 a) = a := by
  let k := (a.length - 2) / 2
  let u := a.take k
  let v := a.drop k
  let l := u.map (· + 1)
  let r := v.map (· - 1)
  have split : u ++ v = a := List.take_append_drop k a
  have hu : u.length = k := by simp only [u, List.length_take, k]; omega
  have hv : v.length = k + 2 := by simp only [v, List.length_drop, k]; omega
  have hl : l.length = k := by simp only [l, List.length_map, hu]
  have size : (l ++ r).length = a.length := by
    simpa only [l, r, List.length_append, List.length_map] using congrArg List.length split
  have undoR : r.map (· + 1) = v := by
    rw [show r = v.map (· - 1) from rfl, List.map_map]
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id v)
    intro x hx
    exact Nat.sub_add_cancel (co x (List.mem_of_mem_drop hx)).1
  have odd : ∀ x ∈ l ++ r, 3 ≤ x ∧ x%2 = 1 := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_of_mem_take hi
      have := co i hi'
      have := mi i hi'
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_of_mem_drop hi
    have := co i hi'
    have := mi i hi'
    omega
  rw [show bonus5 a = l ++ r ++ [3, 3] from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have inc (s : Parts) : (s.map (· + 1)).sum = s.sum + s.length := by
      simp
    have hr := inc r
    rw [undoR, show r.length = v.length from List.length_map _] at hr
    have hs := congrArg List.sum split
    rw [List.sum_append] at hs
    rw [List.sum_append, List.sum_append, show l.sum = u.sum + u.length from inc u,
      show [3, 3].sum = 6 from rfl]
    omega
  · rw [List.length_append, size]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := odd x h
      omega
    simp at h
    omega
  · have ord : falling 0 (u ++ v) := split.symm ▸ fa
    obtain ⟨fu, fv, sep⟩ := List.pairwise_append.mp ord
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, by simp, ?_⟩
    · exact List.pairwise_map.mpr (fu.imp (fun {x y} h => by omega))
    · exact List.pairwise_map.mpr (fv.imp (fun {x y} h => by omega))
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have := sep i hi j hj
      omega
    intro x hx y hy
    have := odd x hx
    simp at hy
    omega
  · intro h
    have := odd 1 (by simpa using h)
    omega
  · intro h
    simpa using h.of_append_right
  · have cut : (l ++ r ++ [3, 3]).length - 2 = (l ++ r).length := by
      rw [List.length_append, show [3, 3].length = 2 from rfl, Nat.add_sub_cancel]
    have mid : ((l ++ r ++ [3, 3]).length - 4) / 2 = l.length := by omega
    simp only [restore5, cut, mid, List.take_left, List.drop_left, undoR]
    simpa [l, Function.comp_def] using split

open Audit.A8081 Audit.A8081.Rule Finset
open scoped Classical
variable {a b t : Parts} {x y n p d : ℕ}

def sub5 (a : Parts) := a.map (fun x => x-1)
def inc5 (a : Parts) := a.map Nat.succ
def len5 (z : SplitPair) := z.1.length + z.2.length

structure Source5 (a b : Parts) : Prop where
  ev : colour 0 a
  od : colour 1 b
  dec : falling 0 a
  asc : rising 1 b
  sep : ∀ x ∈ a, ∀ y ∈ b, y+1 ≤ x

structure Output5 (a b : Parts) : Prop where
  od : colour 1 a
  ev : colour 0 b
  dec : falling 0 a
  asc : rising 1 b
  sep : ∀ x ∈ a, ∀ y ∈ b, y+1 ≤ x

-- Three shapes reserved to certify strictness.
def safe5 (z : SplitPair) : Prop :=
  (z.2 = [] → z.1.length % 2 = 1 → 1 ∈ z.1 ∨ z.1.Nodup) ∧
  (z.1 = [] → z.2.length ≠ 2) ∧
  (z.1.length = 1 → z.2.length = 1 → 9 ≤ z.1.sum + z.2.sum)

theorem sub5_mass (c : colour p a) : (sub5 a).sum + a.length = a.sum := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨h,_,e⟩ := colorCons.mp c
    have := ih e
    simp only [sub5,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem sub5_back (c : colour p a) : inc5 (sub5 a) = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨h,_,e⟩ := colorCons.mp c
    exact congrArg₂ List.cons (Nat.succ_pred_eq_of_pos h) (ih e)

theorem sub5_even (c : colour 0 a) : colour 1 (sub5 a) := by
  intro x h
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp h
  have := c w g
  omega

theorem sub5_odd (c : colour 1 a) (h : 1 ∉ a) : colour 0 (sub5 a) := by
  intro x e
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp e
  have := c w g
  have : w ≠ 1 := by rintro rfl; contradiction
  omega

theorem sub5_dec (f : falling 0 a) : falling 0 (sub5 a) :=
  List.pairwise_map.mpr (f.imp fun {_ _} h => by omega)

theorem sub5_asc (c : colour 1 a) (f : rising 1 a) : rising 1 (sub5 a) := by
  apply List.pairwise_map.mpr
  exact f.imp_of_mem (fun {x y} hx _ h => by have := c x hx; omega)

def simple5 (a b : Parts) : SplitPair :=
  (sub5 a ++ b.reverse ++ List.replicate a.length 1, [])

def undoSimple5 (l : Parts) : SplitPair :=
  let i := min (l.count 1) (l.length / 2)
  (inc5 (l.take i), ((l.drop i).take (l.length-2*i)).reverse)

theorem simple5_id (h : Source5 a b) (e : 1 ∉ b ∨ b = [1]) :
    undoSimple5 (simple5 a b).1 = (a,b) := by
  let l := (simple5 a b).1
  have sz : l.length = 2*a.length+b.length := by simp [l,simple5,sub5]; omega
  have cnt : l.count 1 = (sub5 a).count 1 + b.count 1 + a.length := by
    simp [l,simple5,List.count_append,add_assoc]
  have m : min (l.count 1) (l.length / 2) = a.length := by
    apply min_eq_iff.mpr
    by_cases v : b = [] ∨ b = [1]
    · right
      have : b.length ≤ 1 := by rcases v with rfl|rfl <;> simp
      omega
    · left
      have hb := e.resolve_right (fun w => v (.inr w))
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil b (fun w => v (.inl w))
      have ny : y ≠ 1 := by rintro rfl; contradiction
      have na : 1 ∉ sub5 a := by
        intro q
        obtain ⟨x,hx,ex⟩ := List.mem_map.mp q
        have := h.sep x hx y hy
        have := h.od y hy
        omega
      rw [List.count_eq_zero_of_not_mem na,List.count_eq_zero_of_not_mem hb] at cnt
      omega
  change undoSimple5 l = _
  unfold undoSimple5
  simp only [m]
  simp only [sz,show 2*a.length+b.length-2*a.length=b.length by omega]
  have v : (sub5 a).length = a.length := by simp [sub5]
  have w : b.reverse.length = b.length := List.length_reverse
  unfold l simple5
  simp only [List.append_assoc]
  rw [← v, List.take_left, List.drop_left,←w, List.take_left,
    List.reverse_reverse,sub5_back h.ev]

theorem simple5_ok (h : Source5 a b) (_e : 1 ∉ b ∨ b = [1]) :
    Output5 (simple5 a b).1 (simple5 a b).2 ∧
    (simple5 a b).1.sum + (simple5 a b).2.sum = a.sum + b.sum ∧ safe5 (simple5 a b) := by
  let l := sub5 a ++ b.reverse ++ List.replicate a.length 1
  have m : ∀ x ∈ List.replicate a.length 1, x = 1 := by simp
  have col : colour 1 l := by
    intro x hx
    simp only [l,List.mem_append,List.mem_reverse] at hx
    rcases hx with (v|v)|v
    · exact sub5_even h.ev x v
    · exact h.od x v
    · simp [m x v]
  have f : falling 0 l := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨sub5_dec h.dec,fallRev 0 b |>.mpr
      (h.asc.imp (by intros; omega)),?_⟩,?_,?_⟩
    · intro x hx y hy
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      have := h.sep t ht y (List.mem_reverse.mp hy)
      omega
    · exact List.pairwise_replicate.mpr (by simp)
    · intro x hx y hy
      have := col x (List.mem_append_left _ hx)
      simp [m y hy]; omega
  refine ⟨⟨col,by simp [simple5,colour],f,by simp [simple5,rising],by simp [simple5]⟩,
    ?_,?_,by simp [simple5],by simp [simple5]⟩
  · have := sub5_mass h.ev
    simp [simple5,List.sum_replicate]
    omega
  · intro _ _
    by_cases z : a=[]
    · right
      simp only [simple5,z,sub5,List.map_nil,List.nil_append,List.length_nil,
        List.replicate_zero,List.append_nil,List.nodup_reverse]
      exact h.asc.imp (by intros;omega)
    · left
      have : 0<a.length := List.length_pos_iff.mpr z
      simp [simple5,this.ne']


-- With an odd number of parts and at least two small odds, keep the
-- largest small odd in place. Use the remaining small odds to encode
-- which of two transfers was used.
def top5 (d : ℕ) : Parts → Parts
  | [] => []
  | x::l => (x+d)::l
def untop5 (d : ℕ) : Parts → Parts
  | [] => []
  | x::l => (x-d)::l
def wide5 (a b : Parts) (x : ℕ) : SplitPair :=
  (top5 (a.length+b.length+1) (sub5 a ++ [x]),sub5 b)
def thin5 (a : Parts) (x : ℕ) : SplitPair :=
  (top5 (a.length-1) (sub5 a ++ [x]),[2])
def unwide5 (z : SplitPair) : SplitPair :=
  let v := untop5 (len5 z) z.1
  (inc5 v.dropLast, 1 :: (inc5 z.2 ++ [v.getLast!]))
def unthin5 (z : SplitPair) : SplitPair :=
  let v := untop5 (z.1.length-2) z.1
  (inc5 v.dropLast,[1,v.getLast!])

theorem top5_back (d : ℕ) (a : Parts) : untop5 d (top5 d a) = a := by
  cases a <;> simp [top5,untop5]
theorem top5_len (d : ℕ) (a : Parts) : (top5 d a).length = a.length := by
  cases a <;> rfl
theorem top5_sum (d : ℕ) (h : a ≠ []) : (top5 d a).sum = a.sum+d := by
  cases a
  · contradiction
  simp [top5];omega

theorem top5_order (h : Output5 a b) (e : d%2=0) : Output5 (top5 d a) b := by
  cases a with
  | nil => exact h
  | cons i u =>
    obtain ⟨p,q,r⟩ := colorCons.mp h.od
    obtain ⟨s,t⟩ := downCons.mp h.dec
    refine ⟨colorCons.mpr ⟨by omega,by omega,r⟩,h.ev,downCons.mpr ⟨?_,t⟩,h.asc,?_⟩
    · intro j hj
      have := s j hj
      omega
    intro j hj y hy
    rcases List.mem_cons.mp hj with rfl|v
    · have := h.sep i (by simp) y hy
      omega
    exact h.sep j (by simp [v]) y hy

theorem head5 (h : Source5 a (1::(b++[x]))) :
    colour 1 (sub5 a ++ [x]) ∧ falling 0 (sub5 a ++ [x]) ∧
      3 ≤ x ∧ ∀ y ∈ sub5 a ++ [x], x ≤ y := by
  have hx := h.od x (by simp)
  have lt := (upCons.mp h.asc).1 x (by simp)
  have u (y) (hy : y ∈ sub5 a) : x ≤ y := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have := h.sep w hw x (by simp)
    omega
  refine ⟨?_,List.pairwise_append.mpr ⟨sub5_dec h.dec,by simp,?_⟩,by omega,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with g|g
    · exact sub5_even h.ev _ g
    · rwa [List.mem_singleton.mp g]
  · intro y hy z hz
    rw [List.mem_singleton.mp hz]
    exact u y hy
  intro y hy
  rcases List.mem_append.mp hy with g|g
  · exact u y g
  · exact (List.mem_singleton.mp g).ge

theorem thin5_spec (h : Source5 a [1,x]) (e : (a.length+2)%2=1) :
    Output5 (thin5 a x).1 (thin5 a x).2 ∧
    (thin5 a x).1.sum + (thin5 a x).2.sum = a.sum + [1,x].sum ∧
    safe5 (thin5 a x) ∧ len5 (thin5 a x) % 2 = 1 ∧
    unthin5 (thin5 a x) = (a,[1,x]) := by
  have len : (thin5 a x).1.length = a.length+1 := by simp [thin5,top5_len,sub5]
  obtain ⟨c,f,hx,minx⟩ := head5 (b:=[]) (x:=x) h
  refine ⟨top5_order ⟨c,by simp [thin5,colour],f,by simp [thin5,rising],?_⟩ (by omega),
    ?_,?_,?_,?_⟩
  · intro i hi j hj
    have := minx i hi
    have : j=2 := List.mem_singleton.mp hj
    omega
  · have := sub5_mass h.ev
    simp only [thin5, top5_sum _ (show sub5 a ++ [x] ≠ [] by simp),List.sum_append,
      List.sum_cons,List.sum_nil]
    omega
  · have : 2 ≤ (thin5 a x).1.length := by omega
    unfold safe5
    refine ⟨by simp [thin5],?_,by omega⟩
    intro hn
    rw [hn] at this
    simp at this
  · rw [len5,len]
    exact e
  unfold unthin5
  simp only [len,show a.length+1-2=a.length-1 by omega]
  simp only [thin5,top5_back]
  simp [sub5_back h.ev,List.getLast!_eq_getLast?_getD]

theorem wide5_spec (h : Source5 a (1::(b++[x]))) (ne : b ≠ [])
    (e : (a.length+b.length+2)%2=1) :
    Output5 (wide5 a b x).1 (wide5 a b x).2 ∧
    (wide5 a b x).1.sum + (wide5 a b x).2.sum = a.sum + (1::(b++[x])).sum ∧
    safe5 (wide5 a b x) ∧ (wide5 a b x).2 ≠ [] ∧ len5 (wide5 a b x) % 2 = 0 ∧
    unwide5 (wide5 a b x) = (a,1::(b++[x])) := by
  have lu : (wide5 a b x).1.length = a.length+1 := by simp [wide5,top5_len,sub5]
  have lv : (wide5 a b x).2.length = b.length := by simp [wide5,sub5]
  have len : len5 (wide5 a b x) = a.length+b.length+1 := by rw [len5,lu,lv]; omega
  obtain ⟨c,f,hx,minx⟩ := head5 h
  have ordb := List.pairwise_append.mp (upCons.mp h.asc).2
  have gt (w) (hw : w ∈ b) := (upCons.mp h.asc).1 w (by simp [hw])
  have cb : colour 1 b := fun w hw => h.od w (by simp [hw])
  have one : 1 ∉ b := fun g => by have := gt 1 g; omega
  have sep (w) (hw : w ∈ b) := ordb.2.2 w hw x (by simp)
  refine ⟨top5_order ⟨c,sub5_odd cb one,f,sub5_asc cb ordb.1,?_⟩ (by omega),
    ?_,?_,by simp [wide5,sub5,ne],by omega,?_⟩
  · intro i hi j hj
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
    have := minx i hi
    have := sep w hw
    omega
  · have := sub5_mass h.ev
    have := sub5_mass cb
    simp only [wide5,top5_sum _ (show sub5 a ++ [x] ≠ [] by simp),List.sum_append,
      List.sum_cons,List.sum_nil]
    omega
  · refine ⟨by simp [wide5,sub5,ne],by simp [wide5,top5,sub5]; grind,?_⟩
    intro l r
    have ma := sub5_mass h.ev
    have mb := sub5_mass cb
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil b ne
    have := gt w hw
    have := sep w hw
    have := cb w hw
    have := h.od x (by simp)
    have := List.single_le_sum (fun k _ => Nat.zero_le k) w hw
    simp only [wide5, top5_sum _ (show sub5 a ++ [x] ≠ [] by simp),
      List.sum_append,List.sum_cons,List.sum_nil]
    omega
  unfold unwide5
  simp only [len]
  simp only [wide5,top5_back]
  simp [sub5_back h.ev,sub5_back cb,List.getLast!_eq_getLast?_getD]


-- The largest remaining part is at the head of the upper list, or at
-- the last entry of the lower list when there is no upper part.
def adjustEv5 (f : ℕ → ℕ) (a b : Parts) : SplitPair :=
  if a = [] then ([], (b.reverse.modifyHead f).reverse) else (a.modifyHead f, b)

def even5 (a t : Parts) : SplitPair :=
  adjustEv5 (· + (a.length + t.length + 1)) (sub5 a) (sub5 t)

def undoEven5 (z : SplitPair) : SplitPair :=
  let w := adjustEv5 (· - (len5 z + 1)) z.1 z.2
  (inc5 w.1, 1 :: inc5 w.2)

theorem headEv5 (c : colour p (x :: a)) (f : falling d (x :: a)) (e : n % 2 = 0) :
    colour p ((x + n) :: a) ∧ falling d ((x + n) :: a) := by
  obtain ⟨pos, parity, tail⟩ := colorCons.mp c
  obtain ⟨top, rest⟩ := downCons.mp f
  exact ⟨colorCons.mpr ⟨by omega, by omega, tail⟩,
    downCons.mpr ⟨fun i hi => (top i hi).trans (Nat.le_add_right x n), rest⟩⟩

theorem adjustEv5_spec (h : Output5 a b) (hb : b ≠ []) (hn : 2 ≤ n)
    (pe : n % 2 = 0) (ex : ¬(a ≠ [] ∧ b = [2])) :
    let z := adjustEv5 (· + n) a b
    Output5 z.1 z.2 ∧ z.1.sum + z.2.sum = a.sum + b.sum + n ∧
    len5 z = a.length + b.length ∧ z.2 ≠ [] ∧ z.2 ≠ [2] ∧
    adjustEv5 (· - n) z.1 z.2 = (a, b) := by
  cases a with
  | nil =>
    obtain ⟨x, s, rev⟩ := List.exists_cons_of_ne_nil
      (show b.reverse ≠ [] by simpa using hb)
    have eq : b = (x :: s).reverse := by rw [← rev, List.reverse_reverse]
    subst b
    have c := (colourRev _ _).mp h.ev
    have f := (riseRev _ _).mp h.asc
    obtain ⟨cn, fnn⟩ := headEv5 c f pe
    simp only [adjustEv5, ite_true, List.reverse_reverse, List.modifyHead_cons]
    refine ⟨⟨h.od, (colourRev _ _).mpr cn, h.dec, (riseRev _ _).mpr fnn, by simp⟩,
      ?_, ?_, by simp, ?_, ?_⟩
    · simp only [List.sum_reverse, List.sum_cons]
      omega
    · simp [len5]
    · intro he
      have hh : x + n = 2 ∧ s = [] := by simpa using congrArg List.reverse he
      have := (colorCons.mp c).1
      omega
    · simp
  | cons x a =>
    obtain ⟨cn, fnn⟩ := headEv5 h.od h.dec pe
    simp only [adjustEv5, List.cons_ne_nil, ite_false, List.modifyHead_cons]
    refine ⟨⟨cn, h.ev, fnn, h.asc, ?_⟩, ?_, rfl, hb,
      fun e => ex ⟨List.cons_ne_nil _ _, e⟩, ?_⟩
    · intro i hi j hj
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (h.sep x List.mem_cons_self j hj).trans (Nat.le_add_right x n)
      exact h.sep i (List.mem_cons_of_mem x hi) j hj
    · simp only [List.sum_cons]
      omega
    · simp

theorem even5_spec (h : Source5 a (1::t)) (ht : t ≠ []) (pe : (a.length+t.length+1)%2 = 0)
    (ex : ¬(a ≠ [] ∧ t = [3])) :
    Output5 (even5 a t).1 (even5 a t).2 ∧
    (even5 a t).1.sum + (even5 a t).2.sum = a.sum + (1::t).sum ∧
    safe5 (even5 a t) ∧ (even5 a t).2 ≠ [] ∧ len5 (even5 a t) % 2 = 1 ∧
    (even5 a t).2 ≠ [2] ∧ undoEven5 (even5 a t) = (a,1::t) := by
  have c := (colorCons.mp h.od).2.2
  obtain ⟨low, asc⟩ := upCons.mp h.asc
  have no1 : 1 ∉ t := fun q => by have := low 1 q; omega
  have out : Output5 (sub5 a) (sub5 t) := by
    refine ⟨sub5_even h.ev, sub5_odd c no1, sub5_dec h.dec, sub5_asc c asc, ?_⟩
    intro i hi j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    have := h.sep x hx y (List.mem_cons_of_mem 1 hy)
    have := c y hy
    omega
  have nonempty : sub5 t ≠ [] := by simpa [sub5] using ht
  have excluded : ¬(sub5 a ≠ [] ∧ sub5 t = [2]) := by
    rintro ⟨ha, he⟩
    apply ex
    refine ⟨by simpa [sub5] using ha, ?_⟩
    rw [← sub5_back c, he]
    rfl
  have hn : 2 ≤ a.length + t.length + 1 := by
    have := List.length_pos_iff.mpr ht
    omega
  obtain ⟨ok, mass, size, ne, exc, back⟩ := adjustEv5_spec out nonempty hn pe excluded
  let z := even5 a t
  have sz : len5 z = a.length + t.length := by
    simpa only [z, even5, sub5, List.length_map] using size
  have odd : len5 z % 2 = 1 := by omega
  refine ⟨ok, ?_, ?_, ne, odd, exc, ?_⟩
  · change z.1.sum + z.2.sum = _
    change z.1.sum + z.2.sum = _ at mass
    have := sub5_mass h.ev
    have := sub5_mass c
    rw [List.sum_cons]
    omega
  · change safe5 z
    unfold len5 at odd
    refine ⟨fun e => False.elim (ne e), ?_, ?_⟩
    · intro e
      rw [e, List.length_nil] at odd
      omega
    · intro u v
      omega
  · change undoEven5 z = _
    change adjustEv5 _ z.1 z.2 = _ at back
    simp only [undoEven5, sz, back, sub5_back h.ev, sub5_back c]

-- Decode the disjoint branches using the lower list, the parity of
-- the total length and, when all parts are odd, the ones and repeats.
def decode5 (z : SplitPair) : SplitPair :=
  if z.2 = [] then
    if 1 ∈ z.1 ∨ z.1.Nodup then undoSimple5 z.1
    else (restore5 z.1,[1,3])
  else if len5 z % 2 = 0 then unwide5 z
  else if z.2 = [2] then unthin5 z
  else undoEven5 z

theorem simple5_tag (h : Source5 a b) :
    1 ∈ (simple5 a b).1 ∨ (simple5 a b).1.Nodup := by
  by_cases z : a=[]
  · right
    simp only [simple5,z,sub5,List.map_nil,List.nil_append,List.length_nil,
      List.replicate_zero,List.append_nil,List.nodup_reverse]
    exact h.asc.imp (by intros;omega)
  left
  simp [simple5,z]

theorem sends5 (h : Source5 a b) :
    ∃ z : SplitPair, Output5 z.1 z.2 ∧ z.1.sum+z.2.sum = a.sum+b.sum ∧ safe5 z ∧
      decode5 z = (a,b) := by
  by_cases sm : 1 ∉ b ∨ b = [1]
  · obtain ⟨r,s,u⟩ := simple5_ok h sm
    refine ⟨simple5 a b,r,s,u,?_⟩
    rw [decode5,ite_eq_left (by rfl),ite_eq_left (simple5_tag h)]
    exact simple5_id h sm
  push Not at sm
  obtain ⟨p,q⟩ := sm
  obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem p)
  have first : i=1 := by
    rcases List.mem_cons.mp p with r|r
    · exact r.symm
    have := (upCons.mp h.asc).1 1 r
    have := h.od i (by simp)
    omega
  subst i
  have ne : t ≠ [] := fun e => q (by simp [e])
  by_cases pe : (a.length+t.length+1)%2=0
  · by_cases ex : a ≠ [] ∧ t=[3]
    · obtain ⟨an,rfl⟩ := ex
      have : 0 < a.length := List.length_pos_iff.mpr an
      simp only [List.length_cons,List.length_nil] at pe
      obtain ⟨s,l,c,f,m,u,r⟩ := bonus5_spec a (by omega) (by omega) h.ev h.dec
        (fun x hx => h.sep x hx 3 (by simp))
      refine ⟨(bonus5 a,[]),⟨c,by simp [colour],f,by simp [rising],by simp⟩,
        by simp [s],?_,?_⟩
      · simp only [safe5,List.length_nil,l]
        omega
      simp [decode5,m,u,r]
    obtain ⟨v,w,s,t0,p0,k,d⟩ := even5_spec h ne pe ex
    refine ⟨even5 a t,v,w,s,?_⟩
    rw [decode5,ite_eq_right t0,ite_eq_right (by omega),ite_eq_right k,d]
  have eq : t = t.dropLast ++ [t.getLast ne] := (List.dropLast_append_getLast ne).symm
  generalize t.dropLast = b at eq
  generalize t.getLast ne = x at eq
  subst t
  simp only [List.length_append,List.length_cons,List.length_nil] at pe
  by_cases empty : b=[]
  · subst b
    simp only [List.length_nil] at pe
    obtain ⟨u,w,v,g,r⟩ := thin5_spec (x:=x) h (by omega)
    refine ⟨thin5 a x,u,w,v,?_⟩
    rw [decode5,ite_eq_right (by simp [thin5]),ite_eq_right (by omega),ite_eq_left (by rfl),r]
    rfl
  obtain ⟨u,w,v,j,g,r⟩ := wide5_spec h empty (by omega)
  refine ⟨wide5 a b x,u,w,v,?_⟩
  rw [decode5,ite_eq_right j,ite_eq_left g,r]


theorem witness5 (n : ℕ) (h : 5 ≤ n) :
    ∃ z ∈ familyP n 1 free once, ¬safe5 z := by
  by_cases e : n%2=0
  · refine ⟨([],[2,n-2]),famMem.mpr ?_,?_⟩
    · simp [admissible,shape,colour,Audit.A8081.falling,Audit.A8081.rising,stride,demand]
      omega
    simp [safe5]
  by_cases l : n<9
  · refine ⟨([n-2],[2]),famMem.mpr ?_,?_⟩
    · simp [admissible,shape,colour,Audit.A8081.falling,Audit.A8081.rising,stride,demand]
      omega
    simp [safe5];omega
  refine ⟨([n-6,3,3],[]),famMem.mpr ?_,?_⟩
  · simp [admissible,shape,colour,Audit.A8081.falling,Audit.A8081.rising,stride,demand]
    omega
  simp [safe5];omega

theorem prove_claim_5 : Audit.A8081.claim_5 := by
  intro n
  let s := familyP n 0 free once
  let t := (familyP n 1 free once).filter safe5
  have sur : ∀ z ∈ s, ∃ w ∈ t, decode5 w = z := by
    rintro ⟨a,b⟩ hz
    obtain ⟨mass,⟨c,d,f,g,p⟩,_⟩ := famMem.mp hz
    obtain ⟨w,⟨c',d',f',g',p'⟩,m,safe,back⟩ := sends5 (a:=a) (b:=b) ⟨c,d,f,g,p⟩
    exact ⟨w,mem_filter.mpr ⟨famMem.mpr ⟨m.trans mass,⟨c',d',f',g',p'⟩,
      by simp [demand],by simp [demand]⟩,safe⟩,back⟩
  have le : s.card ≤ t.card := by
    apply le_trans _ (card_image_le (s:=t) (f:=decode5))
    exact card_le_card (fun z hz => mem_image.mpr (sur z hz))
  have sub : t ⊆ familyP n 1 free once := filter_subset _ _
  refine ⟨le.trans (card_le_card sub),fun h => lt_of_le_of_lt le (card_lt_card ?_)⟩
  obtain ⟨z,hz,f⟩ := witness5 n h
  exact (ssubset_iff_of_subset sub).mpr ⟨z,hz,fun w => f (mem_filter.mp w).2⟩

end Sub.S10343
