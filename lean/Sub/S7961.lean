import Mathlib
import Audit.A5111

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7961

open Audit.A5111 Multiset
open scoped Classical

abbrev Bit := ZMod 2
abbrev Score (α : Type) := Multiset α → Bit
variable {α β : Type}

-- Mod-two simplicial chains represented by multisets of vertices, with
-- multiplicities. All boundary and subdivision identities are elementary.
noncomputable def push (x : α) (f : Score α) : Score α := fun A => f (x ::ₘ A)
noncomputable def faces (f : Score α) : Score α := fun A =>
  (A.map (fun x => f (A.erase x))).sum

theorem twice (a : Bit) : a+a=0 := by
  rw [←two_mul,show (2:Bit)=0 by decide,zero_mul]

theorem facesOn {A : Multiset α} {f g : Score α}
    (h : ∀ x ∈ A, f (A.erase x) = g (A.erase x)) : faces f A = faces g A :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem facesZero (A : Multiset α) : faces (fun _ => (0:Bit)) A = 0 := by
  simp [faces]

theorem facesSome {A : Multiset α} {f : Score α} (h : faces f A ≠ 0) :
    ∃ x ∈ A, f (A.erase x) ≠ 0 := by
  by_contra! none
  exact h ((facesOn none).trans (facesZero _))

theorem facesAdd (A : Multiset α) (f g : Score α) :
    faces (f+g) A = faces f A + faces g A := Multiset.sum_map_add

theorem faceCone (f : Score α) (x : α) (A : Multiset α) :
    faces f (x ::ₘ A) = f A + faces (push x f) A := by
  unfold faces
  rw [map_cons,sum_cons,erase_cons_head]
  congr 2
  exact Multiset.map_congr rfl fun y hy => congrArg f (erase_cons_tail_of_mem hy)

theorem facesFaces (A : Multiset α) (f : Score α) : faces (faces f) A = 0 := by
  induction A using Multiset.induction_on generalizing f with
  | empty => simp [faces]
  | cons x A ih =>
    have e : push x (faces f) = f + faces (push x f) := funext fun B => faceCone _ _ _
    rw [faceCone,e,facesAdd,ih,add_zero,twice]

theorem facesMap (c : α → β) (f : Score β) (A : Multiset α) :
    faces (fun B => f (B.map c)) A = faces f (A.map c) := by
  unfold faces
  rw [map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun x hx =>
    congrArg f (map_erase_of_mem c A hx)))

noncomputable def byFaces (p : Multiset α → α) : ℕ → Score α → Score α
  | 0, f => f
  | n+1, f => fun A =>
      if A=0 then f 0 else faces (byFaces p n (push (p A) f)) A

noncomputable def subdiv (p : Multiset α → α) (f : Score α) : Score α :=
  fun A => byFaces p A.card f A

theorem subZero (p : Multiset α → α) (f : Score α) : subdiv p f 0 = f 0 := by
  rw [subdiv,card_zero,byFaces]

theorem subStep (p : Multiset α → α) (f : Score α) {A : Multiset α} (h : A ≠ 0) :
    subdiv p f A = faces (subdiv p (push (p A) f)) A := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show A.card ≠ 0 from mt card_eq_zero.mp h)
  rw [subdiv,eq,byFaces]
  simp only [ite_eq_right h]
  apply facesOn
  intro x hx
  rw [subdiv,card_erase_of_mem hx,eq,Nat.pred_succ]

theorem smaller {A : Multiset α} {x : α} (hx : x ∈ A) : A.erase x < A := by
  exact lt_of_le_of_ne (erase_le _ _) (fun eq => by
    have hc := congrArg Multiset.card (cons_erase hx)
    rw [card_cons,eq] at hc
    omega)

theorem subAdd (p : Multiset α → α) (f g : Score α) :
    subdiv p (f+g) = subdiv p f + subdiv p g := by
  funext A
  induction A using Multiset.strongInductionOn generalizing f g with
  | ih A ih =>
    by_cases empty : A=0
    · simp [empty,subZero]
    rw [Pi.add_apply,subStep p _ empty,subStep p f empty,subStep p g empty,←facesAdd]
    apply facesOn
    intro x hx
    exact ih _ (smaller hx) (push (p A) f) (push (p A) g)

theorem chainMap (p : Multiset α → α) (f : Score α) :
    subdiv p (faces f) = faces (subdiv p f) := by
  funext A
  induction A using Multiset.strongInductionOn generalizing f with
  | ih A ih =>
    by_cases empty : A=0
    · rw [empty,subZero];simp [faces]
    have e : push (p A) (faces f) = f + faces (push (p A) f) := funext fun B => faceCone _ _ B
    rw [subStep p _ empty,e,subAdd,facesAdd]
    have z : faces (subdiv p (faces (push (p A) f))) A =
        faces (faces (subdiv p (push (p A) f))) A :=
      facesOn (fun _ hx => ih _ (smaller hx) _)
    rw [z,facesFaces,add_zero]

noncomputable def hit (S : Multiset β) : Score β := fun A => if A=S then 1 else 0
noncomputable def label (c : α → β) (S : Multiset β) : Score α := fun A => hit S (A.map c)

theorem hitEq {S T : Multiset β} (h : hit S T ≠ 0) : T=S := by
  by_contra ne
  exact h (ite_eq_right ne)

theorem uniqueFace {x : β} {S : Multiset β} (miss : x ∉ S) :
    faces (hit S) (x ::ₘ S) = 1 := by
  rw [faceCone,show hit S S = 1 from ite_eq_left rfl]
  have e : faces (push x (hit S)) S = 0 := by
    by_contra ne
    obtain ⟨_,_,h⟩ := facesSome ne
    exact miss ((hitEq h) ▸ mem_cons_self _ _)
  rw [e,add_zero]

theorem doubleFace {x : β} {S : Multiset β} (twiceLabel : x ∈ S)
    (nd : S.Nodup) : faces (hit S) (x ::ₘ S) = 0 := by
  obtain ⟨T,rfl⟩ := exists_cons_of_mem twiceLabel
  let f := hit (x ::ₘ T)
  have zero : faces (push x (push x f)) T = 0 := by
    by_contra ne
    obtain ⟨_,_,h⟩ := facesSome ne
    have dup := (hitEq h).symm ▸ nd
    simp at dup
  rw [faceCone,faceCone,zero,add_zero]
  exact twice _

-- Removing the target label x gives a boundary count. A cell with one
-- repeated label contributes twice and cancels modulo two.
theorem boundaryColor {x : β} {T A : Multiset β} (nd : (x ::ₘ T).Nodup)
    (sub : ∀ i ∈ A, i ∈ x ::ₘ T) : hit (x ::ₘ T) A = faces (hit T) A := by
  obtain ⟨nx,nt⟩ := nodup_cons.mp nd
  by_cases eq : A=x ::ₘ T
  · rw [eq,uniqueFace nx]
    exact ite_eq_left rfl
  rw [show hit (x ::ₘ T) A = 0 from ite_eq_right eq]
  symm
  by_contra ne
  obtain ⟨a,ha,h⟩ := facesSome ne
  have e : a ::ₘ T = A := by rw [←hitEq h,cons_erase ha]
  have mem : a ∈ T := (mem_cons.mp (sub a ha)).resolve_left (fun ex => eq (by rw [←e,ex]))
  exact ne (by rw [←e,doubleFace mem nt])

noncomputable def refineScore (p : Multiset α → α) : ℕ → Score α → Score α
  | 0, f => f
  | n+1, f => subdiv p (refineScore p n f)

theorem refineAdd (p : Multiset α → α) (n : ℕ) (f g : Score α) :
    refineScore p n (f+g) = refineScore p n f + refineScore p n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [refineScore,ih,subAdd]

theorem refineFaces (p : Multiset α → α) (n : ℕ) (f : Score α) :
    refineScore p n (faces f) = faces (refineScore p n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [refineScore,ih,chainMap]

theorem emptyScore (p : Multiset α → α) (n : ℕ) (f : Score α) :
    refineScore p n f 0 = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [refineScore,subZero,ih]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lives (A : Multiset E) (U : Set E) := ∀ x ∈ A, x ∈ U
def small (A : Multiset E) (D : ℝ) := ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D
noncomputable def center (A : Multiset E) := (A.card:ℝ)⁻¹ • A.sum
noncomputable def ratio (n : ℕ) : ℝ := n / ((n:ℝ)+1)

theorem centerCons (x : E) (A : Multiset E) :
    center (x ::ₘ A) = ((A.card:ℝ)+1)⁻¹ • x + ratio A.card • center A := by
  by_cases hz : A=0
  · simp [hz,center,ratio]
  have p : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hz)
  rw [center,card_cons,Nat.cast_succ,sum_cons,smul_add,center,smul_smul]
  congr 2
  unfold ratio
  field_simp

theorem centerIn {U : Set E} (cv : Convex ℝ U) {A : Multiset E}
    (ne : A ≠ 0) (h : lives A U) : center A ∈ U := by
  induction A using Multiset.induction_on with
  | empty => contradiction
  | cons x A ih =>
    have hx := h x (mem_cons_self _ _)
    by_cases hz : A=0
    · simpa [hz,center] using hx
    have hA : lives A U := fun z hz => h _ (mem_cons_of_mem hz)
    rw [centerCons]
    refine cv hx (ih hz hA) (by positivity) (by unfold ratio;positivity) ?_
    unfold ratio
    field_simp
    ring

theorem radius {A : Multiset E} {D : ℝ} {N : ℕ}
    (h : small A D) (cap : A.card ≤ N) (nd : 0 ≤ D)
    (x : E) (hx : x ∈ A) : dist x (center A) ≤ ratio N * D := by
  obtain ⟨B,rfl⟩ := exists_cons_of_mem hx
  by_cases z : B=0
  · simp [z,center]
    exact mul_nonneg (by unfold ratio; positivity) nd
  have haveAll : lives B (Metric.closedBall x D) := by
    intro y hy
    exact Metric.mem_closedBall.mpr (h y (mem_cons_of_mem hy) x (mem_cons_self _ _))
  have bd := Metric.mem_closedBall.mp
    (centerIn (convex_closedBall x D) z haveAll)
  have lt : ratio B.card ≤ ratio N := by
    unfold ratio
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [card_cons] at cap
    linarith [show (B.card:ℝ) ≤ N from Nat.cast_le.mpr (by omega)]
  have e : ((B.card:ℝ)+1)⁻¹ = 1-ratio B.card := by unfold ratio;field_simp;ring
  rw [dist_comm,dist_eq_norm,centerCons,e]
  rw [show (1-ratio B.card) • x + ratio B.card • center B - x =
    ratio B.card • (center B-x) by module,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ratio B.card by unfold ratio;positivity)]
  rw [dist_eq_norm] at bd
  exact mul_le_mul lt bd (norm_nonneg _) (by unfold ratio;positivity)

-- Every contributing simplex is obtained by coning over a subdivided
-- facet. Its mesh shrinks by a fixed factor at most N/(N+1).
theorem child {A : Multiset E} {f : Score E} {D : ℝ} {N : ℕ}
    (h : small A D) (cap : A.card ≤ N) (nd : 0 ≤ D) (nz : subdiv center f A ≠ 0) :
    ∃ B : Multiset E, B.card=A.card ∧ small B (ratio N*D) ∧ f B ≠ 0 ∧
      ∀ U, Convex ℝ U → lives A U → lives B U := by
  induction A using Multiset.strongInductionOn generalizing f with
  | ih A ih =>
    by_cases zero : A=0
    · subst A
      rw [subZero] at nz
      exact ⟨0,rfl,fun _ h => (notMem_zero _ h).elim,nz,fun _ _ h => h⟩
    rw [subStep center f zero] at nz
    obtain ⟨x,hx,pick⟩ := facesSome nz
    have rest : small (A.erase x) D := fun a ha b hb =>
      h _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)
    obtain ⟨B,hb,sb,good,keeps⟩ := ih _ (smaller hx) rest
      ((card_le_card (erase_le _ _)).trans cap) pick
    have clear : lives B (Metric.closedBall (center A) (ratio N*D)) :=
      keeps _ (convex_closedBall _ _) (fun z hz => Metric.mem_closedBall.mpr
        (radius h cap nd z (mem_of_mem_erase hz)))
    refine ⟨center A ::ₘ B,?_,?_,good,?_⟩
    · rw [card_cons,hb,card_erase_of_mem hx]
      exact Nat.succ_pred_eq_of_pos (card_pos.mpr zero)
    · intro u hu v hv
      rcases mem_cons.mp hu with rfl|uB <;> rcases mem_cons.mp hv with rfl|vB
      · rw [dist_self];exact mul_nonneg (by unfold ratio;positivity) nd
      · rw [dist_comm];exact Metric.mem_closedBall.mp (clear _ vB)
      · exact Metric.mem_closedBall.mp (clear _ uB)
      · exact sb _ uB _ vB
    · intro U cv all z hz
      rcases mem_cons.mp hz with rfl|zB
      · exact centerIn cv zero all
      · exact keeps U cv (fun _ hm => all _ (mem_of_mem_erase hm)) _ zB

theorem witness {A : Multiset E} {f : Score E} {D : ℝ} {N : ℕ} (q : ℕ)
    {U : Set E} (h : small A D) (cap : A.card ≤ N) (nd : 0 ≤ D)
    (cv : Convex ℝ U) (inside : lives A U) (nz : refineScore center q f A ≠ 0) :
    ∃ B : Multiset E, B.card=A.card ∧ small B (ratio N^q*D) ∧ f B ≠ 0 ∧ lives B U := by
  induction q generalizing A D with
  | zero =>
    rw [refineScore] at nz
    exact ⟨A,rfl,by simpa using h,nz,inside⟩
  | succ q ih =>
    rw [refineScore] at nz
    obtain ⟨B,hB,sB,good,keep⟩ := child h cap nd nz
    obtain ⟨C,hC,sC,ok,inc⟩ := ih sB (hB.trans_le cap)
      (mul_nonneg (by unfold ratio;positivity) nd) (keep U cv inside) good
    exact ⟨C,hC.trans hB,by rw [pow_succ,mul_assoc];exact sC,ok,inc⟩

theorem sameScore {A : Multiset E} {f g : Score E} {D : ℝ} (q : ℕ)
    {U : Set E} (h : small A D) (nd : 0 ≤ D)
    (cv : Convex ℝ U) (inside : lives A U) (eq : ∀ B, lives B U → f B = g B) :
    refineScore center q f A = refineScore center q g A := by
  have zero : refineScore center q (f+g) A = 0 := by
    by_contra ne
    obtain ⟨B,_,_,good,hB⟩ := witness q h le_rfl nd cv inside ne
    exact good (by rw [Pi.add_apply,eq B hB,twice])
  rw [refineAdd,Pi.add_apply] at zero
  exact add_right_cancel (zero.trans (twice _).symm)

variable {I : Type} [Fintype I]
abbrev Coordinates (I : Type) := I → ℝ
noncomputable def vertex (i : I) : Coordinates I := fun j => if i=j then 1 else 0
noncomputable def verts (T : Multiset I) := T.map vertex
def face (T : Multiset I) :=
  {z : Coordinates I | z ∈ stdSimplex ℝ I ∧ ∀ i, i ∉ T → z i=0}

theorem faceConvex (T : Multiset I) : Convex ℝ (face T) := by
  rintro x ⟨hx,hX⟩ y ⟨hy,hY⟩ a b ha hb eq
  refine ⟨(convex_stdSimplex ℝ I) hx hy ha hb eq,?_⟩
  intro i no
  simp [hX i no,hY i no]

theorem inFace (T : Multiset I) : lives (verts T) (face T) := by
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  refine ⟨⟨fun j => by unfold vertex;split <;> norm_num,by simp [vertex]⟩,?_⟩
  intro j hj
  exact ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))

theorem initialMesh (T : Multiset I) : small (verts T) 2 := by
  have one (i : I) : ‖vertex i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold vertex;split <;> simp
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [one i,one j])

def permitted (c : Coordinates I → I) := ∀ T, ∀ x ∈ face T, c x ∈ T

theorem scoreSupport {c : Coordinates I → I} (hc : permitted c)
    {T S : Multiset I} {q : ℕ}
    (h : refineScore center q (label c S) (verts T) ≠ 0) :
    ∀ i ∈ S, i ∈ T := by
  obtain ⟨B,_,_,nz,inside⟩ := witness q (initialMesh T) le_rfl (by norm_num)
    (faceConvex T) (inFace T) h
  have eq : B.map c = S := hitEq nz
  rw [←eq]
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
  exact hc T x (inside x hx)

-- Sperner parity: in every iterated barycentric subdivision of every
-- initial face, the number of cells carrying all labels is odd.
theorem sperner {c : Coordinates I → I} (hc : permitted c)
    (T : Multiset I) (nd : T.Nodup) (q : ℕ) :
    refineScore center q (label c T) (verts T) = 1 := by
  induction T using Multiset.induction_on with
  | empty =>
    rw [verts,map_zero,emptyScore]
    simp [label,hit]
  | cons x T ih =>
    have e : refineScore center q (label c (x ::ₘ T)) (verts (x ::ₘ T)) =
        refineScore center q (faces (label c T)) (verts (x ::ₘ T)) := by
      apply sameScore q (initialMesh _) (by norm_num) (faceConvex _) (inFace _)
      intro B inside
      unfold label
      rw [facesMap]
      apply boundaryColor nd
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      exact hc _ _ (inside a ha)
    let F : Score I := fun S => refineScore center q (label c T) (verts S)
    have bd : faces (push x F) T = 0 := by
      by_contra ne
      obtain ⟨i,hi,h⟩ := facesSome ne
      have bad : i ∈ x ::ₘ T.erase i :=
        scoreSupport (T:=x ::ₘ T.erase i) hc h i hi
      rcases mem_cons.mp bad with rfl|r
      · exact (nodup_cons.mp nd).1 hi
      · exact (nodup_cons.mp nd).2.notMem_erase r
    rw [e,refineFaces,verts,←facesMap,faceCone]
    change F T + faces (push x F) T = 1
    rw [bd,add_zero]
    exact ih (nodup_cons.mp nd).2

-- A finite-dimensional KKM lemma on coordinate simplices. A Lebesgue
-- number for the complements of the closed sets rules out a small rainbow
-- simplex unless a common point exists.
theorem simplexIntersection [Nonempty I] (T : I → Set (Coordinates I))
    (closed : ∀ i, IsClosed (T i))
    (cover : ∀ x ∈ stdSimplex ℝ I, ∃ i, x i ≠ 0 ∧ x ∈ T i) :
    ∃ x ∈ stdSimplex ℝ I, ∀ i, x ∈ T i := by
  have chooseLabel (x : Coordinates I) : ∃ i, x ∈ stdSimplex ℝ I → x i ≠ 0 ∧ x ∈ T i := by
    by_cases h : x ∈ stdSimplex ℝ I
    · obtain ⟨i,hi⟩ := cover x h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨Classical.arbitrary I,fun e => (h e).elim⟩
  choose c hc using chooseLabel
  have ok : permitted c := by
    intro S x hx
    by_contra miss
    exact (hc _ hx.1).1 (hx.2 _ miss)
  by_contra! bad
  have covers : stdSimplex ℝ I ⊆ ⋃ i, (T i)ᶜ := by
    intro x hx
    obtain ⟨i,hi⟩ := bad x hx
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,pos,localCover⟩ := lebesgue_number_lemma_of_metric
    (isCompact_stdSimplex ℝ I) (fun i => (closed i).isOpen_compl) covers
  let S := (Finset.univ : Finset I).val
  let N := (verts S).card
  have lt : ratio N < 1 := by
    unfold ratio;rw [div_lt_one (by positivity)];linarith
  obtain ⟨q,hq⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2 by positivity) lt
  have parity := sperner ok S Finset.univ.nodup q
  obtain ⟨A,_,mesh,nz,hA⟩ := witness q (initialMesh S) (show (verts S).card ≤ N from le_rfl)
    (by norm_num) (faceConvex S) (inFace S) (parity.trans_ne one_ne_zero)
  have eq : A.map c = S := hitEq nz
  have all (i : I) : ∃ x ∈ A, c x=i := mem_map.mp (by rw [eq];simp [S])
  obtain ⟨x,hx,_⟩ := all (Classical.arbitrary I)
  obtain ⟨i,ev⟩ := localCover x (hA x hx).1
  obtain ⟨y,hy,ei⟩ := all i
  have inBall : y ∈ Metric.ball x δ :=
    Metric.mem_ball.mpr ((mesh _ hy _ hx).trans_lt (by linarith))
  exact ev inBall (ei ▸ (hc _ (hA y hy).1).2)

noncomputable def combine (g : I → E) (z : Coordinates I) := ∑ i, z i • g i

theorem combinationCover {X : Set E} (g : I → E) (inc : ∀ i, g i ∈ X)
    (T : E → Set E) (h : ∀ S : Set E, S.Finite → S ⊆ X → convexHull ℝ S ⊆ ⋃ x ∈ S, T x)
    (z : Coordinates I) (hz : z ∈ stdSimplex ℝ I) :
    ∃ i, z i ≠ 0 ∧ combine g z ∈ T (g i) := by
  let A := Finset.univ.filter (fun i => z i ≠ 0)
  let S := g '' (A : Set I)
  have sum : ∑ i ∈ A, z i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ A) (fun i _ hi =>
      by simpa [A] using hi)]
    exact hz.2
  have e : combine g z = ∑ i ∈ A, z i • g i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    have h0 : z i = 0 := by simpa [A] using hi
    rw [h0,zero_smul]
  have mem : combine g z ∈ convexHull ℝ S := by
    rw [e]
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hz.1 i) sum
      (fun i hi => subset_convexHull _ _ ⟨i,hi,rfl⟩)
  have sub : S ⊆ X := by rintro _ ⟨i,_,rfl⟩; exact inc i
  have inner := h S (A.finite_toSet.image g) sub mem
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp inner
  obtain ⟨⟨i,hi,rfl⟩,hit⟩ := Set.mem_iUnion.mp hx
  exact ⟨i,(Finset.mem_filter.mp hi).2,hit⟩

theorem finiteKKM [Nonempty I] {X : Set E} (g : I → E) (inc : ∀ i, g i ∈ X)
    (T : E → Set E)
    (closed : ∀ x ∈ X, IsClosed (toWeakSpace ℝ E '' T x))
    (cover : ∀ S : Set E, S.Finite → S ⊆ X → convexHull ℝ S ⊆ ⋃ x ∈ S, T x) :
    ∃ y : E, ∀ i, y ∈ T (g i) := by
  have cont : Continuous (combine g) := by unfold combine;fun_prop
  have h (i) : IsClosed ((combine g) ⁻¹' (T (g i))) := by
    have eq : T (g i) = (toWeakSpace ℝ E) ⁻¹' (toWeakSpace ℝ E '' T (g i)) :=
      (Set.preimage_image_eq _ (toWeakSpace ℝ E).injective).symm
    rw [eq,Set.preimage_preimage]
    exact (closed _ (inc i)).preimage ((toWeakSpaceCLM ℝ E).continuous.comp cont)
  obtain ⟨z,_,all⟩ := simplexIntersection _ h (combinationCover g inc T cover)
  exact ⟨combine g z,all⟩

theorem prove_claim_1 : Audit.A5111.claim_1 := by
  intro E _ _ _ X _ T h x₀ hx₀ compact cover
  let A := fun i : X => toWeakSpace ℝ E '' T i
  have fini (S : Finset X) :
      (toWeakSpace ℝ E '' T x₀ ∩ ⋂ i ∈ S, A i).Nonempty := by
    let x : X := ⟨x₀,hx₀⟩
    let U := insert x S
    have mem : x ∈ U := Finset.mem_insert_self _ _
    haveI : Nonempty U := ⟨⟨x,mem⟩⟩
    obtain ⟨y,hy⟩ := finiteKKM (I:=U) (X:=X) (fun i => i.val.val)
      (fun i => i.val.property) T (fun a ha => (h a ha).2) cover
    refine ⟨toWeakSpace ℝ E y,⟨y,hy ⟨x,mem⟩,rfl⟩,?_⟩
    exact Set.mem_iInter₂.mpr fun i hi => ⟨y,hy ⟨i,Finset.mem_insert_of_mem hi⟩,rfl⟩
  obtain ⟨z,⟨y,hy,rfl⟩,all⟩ := compact.inter_iInter_nonempty A (fun i => (h _ i.property).2) fini
  have every (x) (hx : x ∈ X) : y ∈ T x := by
    obtain ⟨u,hu,e⟩ := Set.mem_iInter.mp all ⟨x,hx⟩
    exact (toWeakSpace ℝ E).injective e ▸ hu
  exact ⟨⟨y,Set.mem_iInter₂.mpr (fun x hx => ⟨every x hx,hy⟩)⟩,
    y,Set.mem_iInter₂.mpr every⟩

end Sub.S7961
