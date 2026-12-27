import Mathlib
import Audit.A3230

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10197

open Audit.A3230 Finset Matrix
open scoped Classical

-- arXiv 1110.3489v4, Proposition 2.5. First identify a determinant
-- with the path sum by peeling an exposed sink, then use adjacent
-- minors and the insertion recursion.
variable {n k l x y r s : ℕ}

abbrev Grid := ℕ × ℕ
abbrev Word := List Bool
abbrev DataD := ℕ → ℕ → ℝ
abbrev Sinks (l : ℕ) := Fin l → Grid

-- Row zero consists only of the distinct sources. The first step
-- must go down, and this extra row carries no weight.
def valid (w : Word) := w.head? ≠ some false
def tip (i : ℕ) (w : Word) : Grid := (w.count true,i+1+w.count false)
def sites (i : ℕ) (w : Word) : Finset Grid :=
  (range (w.length+1)).image fun j => tip i (w.take j)
noncomputable def valW (d : DataD) (i : ℕ) (w : Word) :=
  ∏ j ∈ range w.length, Function.uncurry d (tip i (w.take (j+1)))

lemma steps (w : Word) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

lemma present (i : ℕ) (w : Word) : tip i w ∈ sites i w :=
  mem_image.mpr ⟨w.length,mem_range.mpr (by omega),by simp⟩

lemma past {g : Grid} {w : Word} (h : g ∈ sites r w) :
    g.1 ≤ (tip r w).1 ∧ g.2 ≤ (tip r w).2 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have z (b : Bool) : (w.take j).count b ≤ w.count b := by
    have e := List.count_append (a := b) (l₁ := w.take j) (l₂ := w.drop j)
    rw [List.take_append_drop] at e
    omega
  exact ⟨z _,Nat.add_le_add_left (z _) _⟩

lemma moreSites (i : ℕ) (w : Word) (b : Bool) :
    sites i (w++[b]) = insert (tip i (w++[b])) (sites i w) := by
  unfold sites
  rw [List.length_append,List.length_singleton,range_add_one,image_insert]
  have e : (w++[b]).take (w.length+1) = w++[b] := List.take_of_length_le (by simp)
  rw [e]
  exact congrArg _ (image_congr fun j h => congrArg _ (List.take_append_of_le_length
    (Nat.le_of_lt_succ (mem_range.mp h))))

lemma moreWeight (d : DataD) (i : ℕ) (w : Word) (b : Bool) :
    valW d i (w++[b]) = valW d i w * Function.uncurry d (tip i (w++[b])) := by
  unfold valW
  rw [List.length_append,List.length_singleton,prod_range_succ]
  have e : (w++[b]).take (w.length+1) = w++[b] := List.take_of_length_le (by simp)
  rw [e]
  congr 1
  exact prod_congr rfl fun j h => by
    rw [List.take_append_of_le_length (mem_range.mp h)]

def legal (T : Sinks l) (p : Fin l → Word) :=
  (∀ i, valid (p i) ∧ tip i.val (p i) = T i) ∧
    Pairwise fun i j => Disjoint (sites i.val (p i)) (sites j.val (p j))

abbrev Bundle (T : Sinks l) := {p // legal T p}

noncomputable instance bundleFinite (T : Sinks l) : Fintype (Bundle T) := by
  let L (i : Fin l) := (T i).1 + (T i).2 - (i.val+1)
  have len (p : Bundle T) (i : Fin l) : (p.val i).length = L i := by
    unfold L
    rw [← (p.prop.1 i).2]
    unfold tip
    dsimp
    have := steps (p.val i)
    omega
  let f (p : Bundle T) (i : Fin l) : List.Vector Bool (L i) := ⟨p.val i,len p i⟩
  exact Fintype.ofInjective f (fun p q h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

noncomputable def cost (d : DataD) {T : Sinks l} (p : Bundle T) :=
  ∏ i, valW d i.val (p.val i)

noncomputable def total (d : DataD) (T : Sinks l) := ∑ p : Bundle T, cost d p

def predecessor (x y : ℕ) (b : Bool) : Grid := if b then (x,y+1) else (x+1,y)
def back (T : Sinks l) (i : Fin l) (x y : ℕ) (b : Bool) :=
  Function.update T i (predecessor x y b)
def corner (T : Sinks l) (i : Fin l) := ∀ j, j ≠ i →
  (T j).1 < (T i).1 ∨ (T j).2 < (T i).2
def push (i : Fin l) (b : Bool) (p : Fin l → Word) := Function.update p i (p i++[b])

variable {T : Sinks l} {i : Fin l}

lemma forward (w : Word) (b : Bool) :
    tip r (w++[b]) = (x+1,y+1) ↔ tip r w = predecessor x y b := by
  cases b <;> simp [tip,predecessor];omega

lemma extendIff (h : T i = (x+1,y+1)) (ok : corner T i) (b : Bool) (p : Fin l → Word) :
    legal T (push i b p) ↔ legal (back T i x y b) p := by
  have ends : (∀ j, valid (push i b p j) ∧ tip j.val (push i b p j) = T j) ↔
      (∀ j, valid (p j) ∧ tip j.val (p j) = back T i x y b j) := by
    apply forall_congr'
    intro j
    by_cases u : j = i
    · subst j
      simp only [push,back,Function.update_self,h,forward]
      cases e : p i with
      | nil => cases b <;> simp [valid,tip,predecessor]
      | cons => simp [valid]
    · simp [push,back,u]
  have more (j : Fin l) : sites j.val (p j) ⊆ sites j.val (push i b p j) := by
    by_cases u : j = i
    · subst j; simp only [push,Function.update_self,moreSites];exact subset_insert _ _
    · simp [push,u]
  unfold legal
  rw [ends]
  constructor
  · exact fun ⟨a,q⟩ => ⟨a,fun j k n => (q n).mono (more _) (more _)⟩
  rintro ⟨a,q⟩
  refine ⟨a,?_⟩
  have dis (j : Fin l) (n : j ≠ i) :
      Disjoint (sites i.val (push i b p i)) (sites j.val (push i b p j)) := by
    have z := (a i).2
    have u := (a j).2
    simp [back,n] at z u
    simp only [push,Function.update_self,Function.update_of_ne n,moreSites,
      (forward _ _).mpr z,←h]
    apply disjoint_insert_left.mpr
    refine ⟨fun e => ?_,q n.symm⟩
    have m := past e
    rw [u] at m
    rcases ok j n with w|w <;> omega
  intro j k n
  by_cases e : j = i
  · subst j; exact dis k n.symm
  by_cases u : k = i
  · subst k; exact (dis j e).symm
  simpa only [push,Function.update_of_ne e,Function.update_of_ne u] using q n

abbrev Prev (T : Sinks l) (i : Fin l) (x y : ℕ) :=
  Σ b : Bool, Bundle (back T i x y b)

def extendB (h : T i = (x+1,y+1)) (ok : corner T i) (v : Prev T i x y) : Bundle T :=
  ⟨push i v.1 v.2.val,(extendIff h ok _ _).mpr v.2.prop⟩

lemma bijExt (h : T i = (x+1,y+1)) (ok : corner T i) : Function.Bijective (extendB h ok) := by
  constructor
  · rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have w : push i b p.val = push i c q.val := congrArg Subtype.val eq
    have a := congrFun w i
    simp only [push,Function.update_self] at a
    have : b = c := (List.cons.inj (List.append_inj_right' a rfl)).1
    subst c
    congr 1
    apply Subtype.ext
    funext j
    by_cases z : j = i
    · subst j; exact List.append_inj_left' a rfl
    · simpa [push,z] using congrFun w j
  · intro p
    rcases List.eq_nil_or_concat (p.val i) with e|⟨w,b,e⟩
    · have z := (p.prop.1 i).2.trans h
      simp [e,tip] at z
    rw [List.concat_eq_append] at e
    let q := Function.update p.val i w
    have eq : push i b q = p.val := by
      funext j
      by_cases ne : j = i
      · subst j; simp [push,q,e]
      · simp [push,q,ne]
    exact ⟨⟨b,⟨q,(extendIff h ok b q).mp (by rw [eq];exact p.prop)⟩⟩,Subtype.ext eq⟩

variable (d : DataD)

lemma extra (h : T i = (x+1,y+1)) (ok : corner T i) (v : Prev T i x y) :
    cost d (extendB h ok v) = d (x+1) (y+1) * cost d v.2 := by
  have s := (v.2.prop.1 i).2
  simp only [back,Function.update_self] at s
  unfold cost
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => valW d j.val (v.2.val j))
    (mem_univ i)]
  simp only [extendB,push,Function.update_self,moreWeight,(forward _ _).mpr s,Function.uncurry]
  rw [mul_comm _ (d _ _),mul_assoc]
  congr 2
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]

lemma totalStep (h : T i = (x+1,y+1)) (ok : corner T i) :
    total d T = d (x+1) (y+1) * (total d (back T i x y true) + total d (back T i x y false)) := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (bijExt h ok)) (fun p => cost d p)]
  change (∑ v : Prev T i x y, cost d (extendB h ok v)) = _
  simp_rw [extra d h ok]
  rw [← mul_sum,Fintype.sum_sigma]
  simp [add_comm]

noncomputable def entry (j : ℕ) : ℕ → ℕ → ℝ
  | 0, y => if j+1 = y then 1 else 0
  | _+1, 0 => 0
  | x+1,y+1 => d (x+1) (y+1) * (entry j x (y+1) + entry j (x+1) y)
termination_by x y => x+y

noncomputable def lineV (l x y : ℕ) (j : Fin l) := entry d j.val x y

noncomputable def mesh (T : Sinks l) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i => lineV d l (T i).1 (T i).2

lemma meshUpdate (g : Grid) :
    mesh d (Function.update T i g) = (mesh d T).updateRow i (lineV d l g.1 g.2) := by
  ext u v
  by_cases e : u = i
  · subst u; simp [mesh]
  · simp [mesh,e]

lemma lineStep (l x y : ℕ) :
    lineV d l (x+1) (y+1) = d (x+1) (y+1) • (lineV d l x (y+1) + lineV d l (x+1) y) := by
  funext j; simp [lineV,entry]

lemma detStep (h : T i = (x+1,y+1)) :
    (mesh d T).det = d (x+1) (y+1) *
      ((mesh d (back T i x y true)).det + (mesh d (back T i x y false)).det) := by
  have eq : (mesh d T).updateRow i (lineV d l (x+1) (y+1)) = mesh d T := by
    rw [← show lineV d l (T i).1 (T i).2 = lineV d l (x+1) (y+1) by rw [h]]
    exact updateRow_eq_self (mesh d T) i
  unfold back
  rw [meshUpdate,meshUpdate]
  conv_lhs => rw [←eq,lineStep,det_updateRow_smul,det_updateRow_add]
  rfl

def orderedT (T : Sinks l) := ∀ i j, i < j → (T j).1 ≤ (T i).1 ∧ (T i).2 ≤ (T j).2

lemma noBundle (h : ∀ _p : Bundle T, False) : total d T = 0 :=
  sum_eq_zero fun p _ => (h p).elim

lemma zeroLayer (ant : orderedT T) (base : ∀ i, (T i).1 = 0) :
    total d T = (mesh d T).det := by
  have none (p : Bundle T) (i : Fin l) : p.val i = [] := by
    have z := (p.prop.1 i).1
    have e : (p.val i).count true = 0 := by
      rw [←base i,←(p.prop.1 i).2]; rfl
    unfold valid at z
    generalize p.val i = u at z e ⊢
    cases u with
    | nil => rfl
    | cons b w => cases b <;> simp_all
  by_cases p : ∀ i, T i = (0,i.val+1)
  · have a : mesh d T = 1 := by
      ext i j
      simp [mesh,lineV,p,entry,Matrix.one_apply,Fin.ext_iff,eq_comm]
    rw [a,det_one]
    let e : Bundle T := ⟨fun _ => [],by
      constructor
      · intro i; simp [valid,tip,p]
      · intro i j ne
        simp [sites,tip,← Fin.ext_iff,ne]⟩
    have u : ∀ z : Bundle T, z = e := fun z => Subtype.ext (funext (none z))
    rw [total,sum_eq_single_of_mem e (mem_univ _) (fun z _ ne => (ne (u z)).elim)]
    simp [e,cost,valW]
  rw [noBundle d (T := T) (fun z => p fun i => by rw [← (z.prop.1 i).2,none];rfl),det_apply']
  symm
  apply sum_eq_zero
  intro σ _
  have bad : ∃ i : Fin l, i.val+1 ≠ (T (σ i)).2 := by
    by_contra! h
    have sm : StrictMono σ := by
      intro i j ij
      by_contra! w
      have le : (T (σ j)).2 ≤ (T (σ i)).2 := by
        rcases w.eq_or_lt with e|e
        · rw [e]
        · exact (ant _ _ e).2
      rw [← h,← h] at le
      omega
    apply p
    intro i
    have u : σ i = i := congrFun sm.eq_id i
    exact Prod.ext (base i) (by simpa [u] using (h i).symm)
  obtain ⟨i,ne⟩ := bad
  rw [prod_eq_zero (mem_univ i) (by simp [mesh,lineV,entry,base,ne]),mul_zero]

lemma retreatOrder (ant : orderedT T) (h : T i = (x+1,y+1)) (c : corner T i)
    (b : Bool) : orderedT (back T i x y b) := by
  intro j k lt
  have a := ant j k lt
  by_cases e : j = i
  · subst j
    have u := c k lt.ne'
    rw [h] at a u
    simp only [back,Function.update_self,Function.update_of_ne lt.ne']
    cases b <;> simp [predecessor] <;> omega
  by_cases f : k = i
  · subst k
    have u := c j e
    rw [h] at a u
    simp only [back,Function.update_self,Function.update_of_ne e]
    cases b <;> simp [predecessor] <;> omega
  simpa [back,e,f] using a

def volumeT (T : Sinks l) := ∑ i, ((T i).1+(T i).2)

lemma retreatSmaller (h : T i = (x+1,y+1)) (b : Bool) :
    volumeT (back T i x y b) < volumeT T := by
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases e : j = i
    · subst j;cases b <;> simp [back,h,predecessor]
    · simp [back,e]
  · cases b <;> simp [back,h,predecessor]

lemma pathsDet (T : Sinks l) (ant : orderedT T) : total d T = (mesh d T).det := by
  by_cases inj : Function.Injective T
  case neg =>
    unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,e,n⟩ := inj
    rw [det_zero_of_row_eq n (by change lineV _ _ _ _ = lineV _ _ _ _;rw [e])]
    exact noBundle d fun p => disjoint_left.mp (p.prop.2 n)
      (present _ _) (by rw [(p.prop.1 i).2,e,← (p.prop.1 j).2]; exact present _ _)
  by_cases base : ∀ i, (T i).1 = 0
  · exact zeroLayer d ant base
  push Not at base
  obtain ⟨u,hu⟩ := base
  let S := univ.filter fun j => (T j).1 ≠ 0
  obtain ⟨i,hi,mx⟩ := S.exists_max_image (fun j => (T j).1+(T j).2)
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have a := (mem_filter.mp hi).2
  have c : corner T i := by
    intro j ne
    by_contra! e
    have v := mx j (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact ne (inj (Prod.ext (by omega) (by omega)))
  by_cases b : (T i).2 = 0
  · rw [det_eq_zero_of_row_eq_zero i (by intro j;cases h : (T i).1 <;> simp [mesh,lineV,h,b,entry])]
    exact noBundle d fun p => by rw [←(p.prop.1 i).2] at b; simp [tip] at b
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero a
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero b
  have h : T i = (x+1,y+1) := Prod.ext hx hy
  rw [totalStep d h c,detStep d h,pathsDet _ (retreatOrder ant h c true),
    pathsDet _ (retreatOrder ant h c false)]
termination_by volumeT T
decreasing_by all_goals exact retreatSmaller h _

variable {L : ℕ}
def encodeP (f : Fin L → Bool) := true :: List.ofFn f

lemma cutCount (f : Fin L → Bool) (b : Bool) (h : k ≤ L) :
    ((List.ofFn f).take k).count b =
      (univ.filter (fun j : Fin L => j.val < k ∧ f j = b)).card := by
  have e : (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (i.castLE h)) := by
    apply List.ext_getElem (by simp [h])
    intro i a z
    simp
  rw [e,List.count_ofFn]
  apply card_bij (fun i _ => i.castLE h)
  · intro i hi;simpa using hi
  · intro i _ j _ z;exact Fin.ext (congrArg (@Fin.val L) z)
  · intro j hj
    obtain ⟨_,m,hj⟩ := mem_filter.mp hj
    exact ⟨⟨j.val,m⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

lemma frontCoord (i : ℕ) (f : Fin L → Bool) (j : Fin (L+1)) :
    tip i ((encodeP f).take (j.val+1)) = pathCoord (i+1) f j := by
  have h : j.val ≤ L := by omega
  unfold tip encodeP pathCoord
  simp [cutCount f _ h,add_comm]

lemma sourceFree {i j : ℕ} (f : Fin L → Bool) : (0,j) ∉ pathVertices i f := by
  intro h
  obtain ⟨k,_,e⟩ := mem_image.mp h
  simp [pathCoord] at e

lemma encodedSites (i : ℕ) (f : Fin L → Bool) :
    sites i (encodeP f) = insert (0,i+1) (pathVertices (i+1) f) := by
  have len : (encodeP f).length = L+1 := by simp [encodeP]
  ext z
  rw [sites,len,mem_image,mem_insert,pathVertices,mem_image]
  constructor
  · rintro ⟨(_|j),h,rfl⟩
    · exact Or.inl rfl
    · have hj := mem_range.mp h
      exact Or.inr ⟨⟨j,by omega⟩,mem_univ _,(frontCoord _ _ _).symm⟩
  · rintro (rfl|⟨j,_,rfl⟩)
    · exact ⟨0,mem_range.mpr (by omega),rfl⟩
    · exact ⟨j.val+1,mem_range.mpr (by omega),frontCoord _ _ j⟩

lemma encodedVal (i : ℕ) (f : Fin L → Bool) :
    valW d i (encodeP f) = pathWeight d (i+1) f := by
  rw [valW,pathWeight,show (encodeP f).length=L+1 by simp [encodeP]]
  symm
  apply prod_bij (fun j _ => j.val)
  · exact fun _ _ => mem_range.mpr (by omega)
  · exact fun _ _ _ _ => Fin.ext
  · exact fun i h => ⟨⟨i,mem_range.mp h⟩,mem_univ _,rfl⟩
  · intro j _
    rw [frontCoord]
    rfl

def endsAt (l n r : ℕ) : Sinks l := fun i => (n,r+i.val)

lemma validT (i : ℕ) (f : Fin (n-1+x) → Bool) (hn : 1 ≤ n) :
    tip i (encodeP f) = (n,x+1+i) ↔ (univ.filter (fun t => f t = true)).card = n-1 := by
  have c := steps (List.ofFn f)
  simp only [List.count_ofFn,List.length_ofFn] at c
  simp [tip,encodeP,List.count_ofFn]
  omega

lemma matchSource {i j : Fin l} (h : i ≠ j) (f g : Fin L → Bool) :
    Disjoint (sites i.val (encodeP f)) (sites j.val (encodeP g)) ↔
      Disjoint (pathVertices (i.val+1) f) (pathVertices (j.val+1) g) := by
  rw [encodedSites,encodedSites,disjoint_insert_left,disjoint_insert_right]
  simp [sourceFree,←Fin.ext_iff,h]

lemma legalMatch (hn : 1 ≤ n) (f : Fin l → Fin (n-1+(k-l)) → Bool) :
    legal (endsAt l n (k-l+1)) (fun i => encodeP (f i)) ↔ NonIntersectingPaths n k l f := by
  unfold legal NonIntersectingPaths Pairwise
  constructor
  · exact fun h => ⟨fun i => (validT _ _ hn).mp (h.1 i).2,
      fun _ _ ne => (matchSource ne _ _).mp (h.2 ne)⟩
  · exact fun h => ⟨fun i => ⟨by simp [encodeP,valid],(validT _ _ hn).mpr (h.1 i)⟩,
      fun _ _ ne => (matchSource ne _ _).mpr (h.2 _ _ ne)⟩

abbrev Families (n k l : ℕ) :=
  {s : Fin l → Fin (n-1+(k-l)) → Bool // NonIntersectingPaths n k l s}

def encodeAll (hn : 1 ≤ n) (s : Families n k l) : Bundle (endsAt l n (k-l+1)) :=
  ⟨_,(legalMatch hn s.val).mpr s.prop⟩

lemma encodeOnto (hn : 1 ≤ n) : Function.Bijective (encodeAll (l:=l) (k:=k) hn) := by
  constructor
  · intro s t eq
    apply Subtype.ext
    funext i
    have h : encodeP (s.val i) = encodeP (t.val i) :=
      congrFun (congrArg Subtype.val eq) i
    exact List.ofFn_injective (List.cons.inj h).2
  · intro p
    have code (i : Fin l) : ∃ f : Fin (n-1+(k-l)) → Bool, encodeP f = p.val i := by
      obtain ⟨u,h⟩ := p.prop.1 i
      have a := steps (p.val i)
      have L : (p.val i).length = n-1+(k-l)+1 := by
        simp only [tip,endsAt,Prod.mk.injEq] at h
        omega
      generalize p.val i = v at u L ⊢
      cases v with
      | nil => simp at L
      | cons b w =>
        have eb : b = true := by cases b <;> simp_all [valid]
        subst b
        have z : w.length = n-1+(k-l) := Nat.succ.inj L
        refine ⟨fun j => w.get (j.cast z.symm),?_⟩
        unfold encodeP
        congr 1
        exact List.ext_getElem (by simp [z]) (by intros;simp)
    choose f hf using code
    have eq := funext hf
    exact ⟨⟨f,(legalMatch hn f).mp (by rw [eq]; exact p.prop)⟩,Subtype.ext eq⟩

noncomputable def minorD (n r l : ℕ) := (mesh d (endsAt l n r)).det

lemma matchDet (hn : 1 ≤ n) (k l : ℕ) :
    tauPath d n k l = minorD d n (k-l+1) l := by
  unfold minorD
  by_cases z : l = 0
  · subst l; simp [tauPath]
  rw [← pathsDet d _ (by intro i j h; simp [endsAt,h.le]),tauPath,ite_eq_right z,total]
  exact Fintype.sum_equiv (Equiv.ofBijective _ (encodeOnto hn)) _ _ (by
    intro p
    exact prod_congr rfl fun i _ => (encodedVal d i.val (p.val i)).symm)

abbrev Mat (l : ℕ) := Matrix (Fin l) (Fin l) ℝ

noncomputable def lead (A : Mat (l+1)) : Mat l := A.submatrix Fin.castSucc Fin.castSucc
noncomputable def low (A : Mat (l+1)) : Mat l := A.submatrix Fin.succ Fin.castSucc
noncomputable def addFront (A : Mat (l+1)) (v : Fin (l+1) → ℝ) : Mat (l+1) :=
  Matrix.of (Fin.cons v (fun i : Fin l => A i.castSucc))

lemma rotateRows (A B : Mat (l+1)) (e : A (Fin.last l) = B 0)
    (h : ∀ i : Fin l, A i.castSucc = B i.succ) : A.det = (-1)^l*B.det := by
  have eq : A = B.submatrix (finRotate _) id := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp only [submatrix_apply,id,finRotate_last,e]
    | cast i =>
      have z : finRotate (l+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simp only [submatrix_apply,id,z,h]
  rw [eq,det_permute]
  simp

-- A three-term exchange between two adjacent maximal minors. The
-- cramer identity also works when the ambient matrix is singular.
lemma exchange (A : Mat (l+2)) (v : Fin (l+2) → ℝ) :
    (A.updateRow 0 v).det * (lead A).det =
      A.det * ((lead A).updateRow 0 (fun j => v j.castSucc)).det +
      (addFront A v).det * (low A).det := by
  let c := A.transpose.cramer v
  let w (j : Fin (l+1)) := A (Fin.last (l+1)) j.castSucc
  have eq : A.det • (fun j : Fin (l+1) => v j.castSucc) =
      (∑ i : Fin (l+1), c i.castSucc • lead A i) + c (Fin.last _) • w := by
    funext j
    have e := congrFun (mulVec_cramer A.transpose v) j.castSucc
    simp only [mulVec_apply,dotProduct,det_transpose,
      Pi.smul_apply,smul_eq_mul] at e
    simp only [c,w,lead,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa [mul_comm,Fin.sum_univ_castSucc] using e.symm
  have a : (A.updateRow (Fin.last (l+1)) v).det = (-1)^(l+1) * (addFront A v).det := by
    apply rotateRows
    · funext j; simp [addFront]
    · intro i; funext j; simp [addFront]
  have b : (low A).det = (-1)^l * ((lead A).updateRow 0 w).det := by
    apply rotateRows
    · funext j; simp [low,w]
    · intro i; funext j; simp [low,lead]
  have h := det_updateRow_smul (lead A) 0 A.det (fun j => v j.castSucc)
  rw [eq,det_updateRow_add,det_updateRow_sum,det_updateRow_smul,smul_eq_mul] at h
  unfold c at h
  rw [cramer_transpose_apply,cramer_transpose_apply,a,Fin.castSucc_zero] at h
  rw [b,←h,pow_succ]
  ring

noncomputable def stack (n r l : ℕ) : Mat l := mesh d (endsAt l n r)

noncomputable def mix (n r l j : ℕ) : Mat (l+1) := Matrix.of fun i =>
  lineV d _ (if i.val ≤ j then n+1 else n) (r+i.val)

noncomputable def edgeProd (n r l : ℕ) := ∏ j ∈ range l, d (n+1) (r+j+1)

lemma mixMore {j : ℕ} (h : j < l) :
    (mix d n r l (j+1)).det = d (n+1) (r+j+1) * (mix d n r l j).det := by
  let A := mix d n r l j
  let i : Fin (l+1) := ⟨j+1,by omega⟩
  let u : Fin (l+1) := ⟨j,by omega⟩
  have ne : i ≠ u := by simp [i,u]
  have eq : mix d n r l (j+1) =
      A.updateRow i (d (n+1) (r+j+1) • (A i + A u)) := by
    funext a b
    by_cases e : a = i
    · subst a
      rw [updateRow_self]
      simp only [mix,of_apply,ite_eq_left (show i.val ≤ j+1 from le_rfl)]
      change lineV d _ (n+1) (r+(j+1)) b = _
      have z : A i = lineV d _ n (r+(j+1)) := by funext t; simp [A,i,mix]
      have w : A u = lineV d _ (n+1) (r+j) := by funext t;simp [A,u,mix]
      rw [z,w,← Nat.add_assoc,lineStep]
    · rw [updateRow_ne e]
      have q : a.val ≠ j+1 := fun f => e (Fin.ext f)
      simp [mix,A,show a.val ≤ j+1 ↔ a.val ≤ j by omega]
  rw [eq,det_updateRow_smul,det_updateRow_add_self A ne]

lemma strip (n r l : ℕ) :
    minorD d (n+1) r (l+1) = edgeProd d n r l *
      (addFront (stack d n (r+1) (l+1)) (lineV d _ (n+1) r)).det := by
  have start : mix d n r l 0 =
      addFront (stack d n (r+1) (l+1)) (lineV d _ (n+1) r) := by
    ext i j
    induction i using Fin.cases with
    | zero => simp [mix,addFront]
    | succ i => simp [mix,addFront,stack,mesh,endsAt,add_comm,add_left_comm]
  have go (j : ℕ) (h : j ≤ l) :
      (mix d n r l j).det = edgeProd d n r j * (mix d n r l 0).det := by
    induction j with
    | zero => simp [edgeProd]
    | succ j ih =>
      rw [mixMore d h,ih (by omega),edgeProd,edgeProd,prod_range_succ]
      ring
  have last : mix d n r l l = stack d (n+1) r (l+1) := by
    ext i j
    simp [mix,show i.val ≤ l by omega,stack,mesh,endsAt]
  have eq := go l le_rfl
  rw [last,start] at eq
  exact eq

noncomputable def betaV (n r l : ℕ) :=
  lineV d l n (r+1) + lineV d l (n+1) r

lemma stripMain (n r l : ℕ) :
    minorD d (n+1) (r+1) (l+1) = edgeProd d n r (l+1) *
      ((stack d n (r+1) (l+1)).updateRow 0 (betaV d n r _)).det := by
  have a : addFront (stack d n (r+1+1) (l+1)) (lineV d _ (n+1) (r+1)) =
      (stack d n (r+1) (l+1)).updateRow 0 (d (n+1) (r+1) • betaV d n r _) := by
    rw [lineStep]
    ext i j
    induction i using Fin.cases with
    | zero => simp [addFront,betaV]
    | succ i => simp [addFront,stack,mesh,endsAt,add_comm,add_left_comm]
  have w : edgeProd d n r (l+1) = edgeProd d n (r+1) l * d (n+1) (r+1) := by
    unfold edgeProd
    rw [prod_range_succ']
    simp [add_comm,add_left_comm]
  rw [strip,a,det_updateRow_smul,w,mul_assoc]

lemma stripLeft (n r l : ℕ) :
    minorD d (n+1) r (l+2) = edgeProd d n r (l+1) *
      (addFront (stack d n (r+1) (l+2)) (betaV d n r _)).det := by
  let A := addFront (stack d n (r+1) (l+2)) (lineV d _ (n+1) r)
  let j := Fin.succ (0 : Fin (l+1))
  have eq : addFront (stack d n (r+1) (l+2)) (betaV d n r _) =
      A.updateRow 0 (A 0 + A j) := by
    ext i k
    induction i using Fin.cases with
    | zero => simp [j,A,addFront,betaV,stack,mesh,endsAt];exact add_comm _ _
    | succ i => simp [A,addFront]
  rw [strip,eq,det_updateRow_add_self A (show 0 ≠ j by simp [j])]

lemma condensate (n r l : ℕ) :
    minorD d (n+1) (r+1) (l+1) * minorD d n (r+1) l =
      d (n+1) (r+l+1) * (minorD d n (r+1) (l+1) * minorD d (n+1) (r+1) l +
        minorD d (n+1) r (l+1) * minorD d n (r+2) l) := by
  cases l with
  | zero =>
    simp [minorD,mesh,endsAt,lineV,det_unique,entry]
  | succ l =>
    let A := stack d n (r+1) (l+2)
    let v := betaV d n r (l+2)
    have h := exchange A v
    have top : lead A = stack d n (r+1) (l+1) := by ext i j;rfl
    have bot : low A = stack d n (r+2) (l+1) := by
      ext i j
      simp [A,low,stack,mesh,endsAt,lineV,show r+1+(i.val+1)=r+2+i.val by omega]
    have head : (fun j : Fin (l+1) => v j.castSucc) = betaV d n r (l+1) := rfl
    rw [top,bot,head] at h
    have w : edgeProd d n r (l+2) = edgeProd d n r (l+1)*d (n+1) (r+(l+1)+1) := by
      rw [edgeProd,edgeProd,prod_range_succ]
    rw [stripMain,stripMain d n r l,stripLeft,w]
    change edgeProd d n r (l+1) * d (n+1) (r+(l+1)+1) *
      (A.updateRow 0 v).det * (stack d n (r+1) (l+1)).det = _
    rw [mul_assoc,h]
    unfold A v stack minorD
    ring

def posD (n k : ℕ) := ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ k → 0 < d i j
noncomputable def altered (A : Mat (l+1)) (n r : ℕ) :=
  (A.updateRow 0 (lineV d (l+1) n r)).det

-- Undo one layer of the path recursion in just one row of a minor.
lemma unroll (A : Mat (l+1)) (h : posD d n (r+n))
    (hz : ∀ j, r < j → j ≤ r+n → altered d A n j = 0) :
    altered d A 0 (r+n) = (-1)^n*altered d A n r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have one (j) (ge : r ≤ j) (le : j ≤ r+n) :
        altered d A n (j+1) = -altered d A (n+1) j := by
      have z := hz (j+1) (by omega) (by omega)
      rw [altered,lineStep,det_updateRow_smul,det_updateRow_add] at z
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left
        (h (n+1) (j+1) (by omega) le_rfl (by omega) (by omega)).ne')
    have p : posD d n (r+1+n) := fun i j a b c e => h i j a (by omega) c (by omega)
    have q : ∀ j, r+1 < j → j ≤ r+1+n → altered d A n j = 0 := by
      rintro (_|j) a b
      · omega
      rw [one j (by omega) (by omega),hz j (by omega) (by omega),neg_zero]
    rw [show r+n.succ = r+1+n by omega,ih p q,one r le_rfl (by omega),pow_succ]
    ring

lemma minorBoundary (hr : 1 ≤ r) (h : posD d n (r+n)) :
    minorD d n r (n+1) = if r = 1 then minorD d n (r+1) n else 0 := by
  let A := stack d n r (n+1)
  have hz (j) (a : r < j) (b : j ≤ r+n) : altered d A n j = 0 := by
    let i : Fin (n+1) := ⟨j-r,by omega⟩
    have u : A i = lineV d _ n j := by
      change lineV d _ n (r+(j-r)) = _
      rw [show r+(j-r)=j by omega]
    rw [altered,←u]
    exact det_updateRow_eq_zero (show i ≠ 0 by intro e; have := congrArg Fin.val e;dsimp [i] at this;omega)
  have orig : altered d A n r = minorD d n r (n+1) := congrArg det (updateRow_eq_self A 0)
  have eq := unroll d A h hz
  rw [orig] at eq
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0))
  rw [← eq,altered]
  split
  · rename_i e
    rw [det_succ_row_zero,sum_eq_single (Fin.last n)]
    · rw [updateRow_self,lineV,entry,ite_eq_left (by simp;omega),mul_one,Fin.val_last,Fin.succAbove_last]
      congr 1
      apply congrArg det
      ext i j
      simp [A,stack,mesh,endsAt,add_comm,add_left_comm];rfl
    · intro i _ ne
      rw [updateRow_self,lineV,entry,ite_eq_right (by
        intro q;apply ne;exact Fin.ext (by simp;omega)),mul_zero,zero_mul]
    · simp
  · rename_i ne
    rw [mul_zero]
    apply det_eq_zero_of_row_eq_zero 0
    intro j
    rw [updateRow_self,lineV,entry,ite_eq_right (by omega)]

noncomputable def tau (n k l : ℕ) := minorD d n (k+1-l) l

lemma tauZero (n k : ℕ) : tau d n k 0 = 1 := by simp [tau,minorD]
lemma tauExcess (hn : 1 ≤ n) (k : ℕ) : tau d n k (k+1) = 0 := by
  unfold tau minorD
  apply det_eq_zero_of_row_eq_zero 0
  intro j
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [mesh,endsAt,lineV,entry]

lemma tauEdge (h : n+1 ≤ k) (hp : posD d n k) :
    tau d n k (n+1) = tau d n k n * (if k = n+1 then 1 else 0) := by
  have p : posD d n (k+1-(n+1)+n) := fun i j a b c e => hp i j a b c (by omega)
  rw [tau,minorBoundary d (by omega) p,tau]
  rw [show k+1-(n+1)+1=k+1-n by omega]
  by_cases e : k=n+1
  · simp [e]
  rw [ite_eq_right (show k+1-(n+1) ≠ 1 by omega),ite_eq_right e,mul_zero]

lemma octa (n : ℕ) (h : l ≤ k) :
    tau d (n+1) (k+1) (l+1)*tau d n k l =
      d (n+1) (k+1) * (tau d n (k+1) (l+1)*tau d (n+1) k l +
        tau d (n+1) k (l+1)*tau d n (k+1) l) := by
  have z := condensate d n (k-l) l
  rw [show k-l+l=k by omega] at z
  unfold tau
  rw [show k+1+1-(l+1) = k-l+1 by omega,show k+1-l=k-l+1 by omega,
    show k+1-(l+1)=k-l by omega,show k+1+1-l=k-l+2 by omega]
  exact z

lemma octaAt (n : ℕ) (hl : 1 ≤ l) (h : l ≤ k) :
    tau d (n+1) k l * tau d n (k-1) (l-1) =
      d (n+1) k * (tau d n k l*tau d (n+1) (k-1) (l-1) +
        tau d (n+1) (k-1) l*tau d n k (l-1)) := by
  simpa [Nat.sub_add_cancel hl,Nat.sub_add_cancel (hl.trans h)] using
    octa d n (show l-1 ≤ k-1 by omega)

variable {m : ℕ}
noncomputable def incoming (m l : ℕ) := gRSKEmptyAux (m+1) (gRSKEmptyIter d m) (d (m+1)) l
noncomputable def seed (m k l : ℕ) :=
  if l = m+1 then (if k = m+1 then (1 : ℝ) else 0) else gRSKEmptyIter d m k l

lemma startEmpty (h : 1 ≤ l) (le : l ≤ m+1) :
    gRSKEmptyIter d (m+1) l l = incoming d m l l * seed d m l l := by
  simp only [gRSKEmptyIter,h,le,le_refl,true_and,↓reduceIte,seed]
  by_cases z : l = m+1
  · subst l; simp [incoming,emptyRowInsertXi]
  · simp only [ite_eq_right z,rowInsertXi_eq_self _ h]
    rfl

lemma advanceEmpty (h : 1 ≤ l) (le : l ≤ m+1) (hk : l ≤ k) :
    gRSKEmptyIter d (m+1) (k+1) l = incoming d m l (k+1) *
      (gRSKEmptyIter d (m+1) k l + seed d m (k+1) l) := by
  simp only [gRSKEmptyIter,h,hk,show l ≤ k+1 by omega,le,true_and,↓reduceIte,seed]
  by_cases z : l = m+1
  · subst l
    simp [emptyRowInsertXi,show k ≠ m by omega,hk.not_gt,show ¬k+1 < m+1 by omega,
      prod_Icc_succ_top (show m+1 ≤ k+1 by omega),incoming,mul_comm]
  · simp only [ite_eq_right z,rowInsertXi_succ _ _ hk]
    rfl

lemma feedEmpty (h : 1 ≤ l) (le : l ≤ m) (hk : l ≤ k) :
    incoming d m (l+1) (k+1) = incoming d m l (k+1) *
      (gRSKEmptyIter d m (k+1) l * gRSKEmptyIter d (m+1) k l) /
      (gRSKEmptyIter d m k l * gRSKEmptyIter d (m+1) (k+1) l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [incoming,gRSKEmptyAux,ite_eq_left (by omega),rowInsertB,ite_eq_right (by omega)]
  simp only [gRSKEmptyIter,h,hk,show j+1 ≤ k+1 by omega,show j+1 ≤ m+1 by omega,
    true_and,↓reduceIte,ite_eq_right (show j+1 ≠ m+1 by omega)]
  rfl

-- Products of columns of the insertion array are the consecutive
-- minors. Track positivity to justify every cancellation.
variable {N : ℕ}

def matched (n k l : ℕ) :=
  0 < gRSKEmptyIter d n k l ∧ 0 < tau d n k l ∧
    tau d n k l = tau d n k (l-1) * gRSKEmptyIter d n k l

def colOK (N n l : ℕ) := ∀ k, l ≤ k → k ≤ N → matched d n k l
def layerOK (N n : ℕ) := ∀ l, 1 ≤ l → l ≤ n → colOK d N n l

def cash (m k l : ℕ) :=
  0 < incoming d m l k ∧
    incoming d m l k * (tau d m (k-1) (l-1) * tau d (m+1) k (l-1)) =
      d (m+1) k * (tau d m k (l-1) * tau d (m+1) (k-1) (l-1))

lemma oldPositive (old : layerOK d N m) (hl : l ≤ m) (h : l ≤ k) (hk : k ≤ N) :
    0 < tau d m k l := by
  by_cases e : l = 0
  · simp [e,tauZero]
  exact (old l (by omega) hl k h hk).2.1

lemma seedOK (old : layerOK d N m) (pd : posD d (m+1) N)
    (hl : 1 ≤ l) (hm : l ≤ m+1) (h : l ≤ k) (hk : k ≤ N) :
    tau d m k l = tau d m k (l-1) * seed d m k l ∧
      0 ≤ seed d m k l ∧ (k = l → 0 < seed d m k l) := by
  by_cases e : l = m+1
  · subst l
    have p : posD d m k := fun i j a b c u => pd i j a (by omega) c (u.trans hk)
    rw [seed,ite_eq_left rfl,Nat.add_sub_cancel,tauEdge d h p]
    split <;> simp_all
  · rw [seed,ite_eq_right e]
    have t := old l hl (by omega) k h hk
    exact ⟨t.2.2,t.1.le,fun _ => t.1⟩

lemma getMatch (old : layerOK d N m) (pd : posD d (m+1) N)
    (hl : 1 ≤ l) (hm : l ≤ m+1) (h : l ≤ k) (hk : k ≤ N)
    (prev : 0 < tau d (m+1) k (l-1))
    (feed : cash d m k l) {v : ℝ}
    (e : tau d (m+1) (k-1) l = tau d (m+1) (k-1) (l-1)*v)
    (out : gRSKEmptyIter d (m+1) k l = incoming d m l k*(v + seed d m k l))
    (pos : 0 < v + seed d m k l) : matched d (m+1) k l := by
  have ok := (seedOK d old pd hl hm h hk).1
  have zi : 0 < gRSKEmptyIter d (m+1) k l := out.symm ▸ mul_pos feed.1 pos
  have neq := (oldPositive d old (l := l-1) (k := k-1) (by omega) (by omega) (by omega)).ne'
  have eq : tau d (m+1) k l = tau d (m+1) k (l-1)*gRSKEmptyIter d (m+1) k l := by
    apply mul_right_cancel₀ neq
    rw [octaAt d m hl h,e,ok,out]
    linear_combination -(v + seed d m k l) * feed.2
  exact ⟨zi,eq.symm ▸ mul_pos prev zi,eq⟩

def paid (N m l : ℕ) := ∀ k, l ≤ k → k ≤ N → cash d m k l

lemma matchColumn (old : layerOK d N m) (pd : posD d (m+1) N)
    (hl : 1 ≤ l) (hm : l ≤ m+1) (feed : paid d N m l)
    (prev : ∀ k, l ≤ k → k ≤ N → 0 < tau d (m+1) k (l-1)) : colOK d N (m+1) l := by
  intro k h hk
  induction k,h using Nat.le_induction with
  | base =>
    apply getMatch d old pd hl hm le_rfl hk (prev l le_rfl hk) (feed l le_rfl hk) (v := 0)
    · have e := tauExcess d (Nat.succ_pos m) (l-1)
      rw [Nat.sub_add_cancel hl] at e
      rw [e,mul_zero]
    · rw [zero_add,startEmpty d hl hm]
    · rw [zero_add]; exact (seedOK d old pd hl hm le_rfl hk).2.2 rfl
  | succ k h ih =>
    have u := ih (by omega)
    apply getMatch d old pd hl hm (by omega) hk (prev _ (by omega) hk)
      (feed _ (by omega) hk) (v := gRSKEmptyIter d (m+1) k l)
    · exact u.2.2
    · exact advanceEmpty d hl hm h
    · exact add_pos_of_pos_of_nonneg u.1 (seedOK d old pd hl hm (by omega) hk).2.1

lemma bump (old : layerOK d N m) (hl : 1 ≤ l) (hm : l ≤ m)
    (feed : paid d N m l) (now : colOK d N (m+1) l) : paid d N m (l+1) := by
  rintro (_|j) h hk
  · omega
  have a := old l hl hm j (by omega) (by omega)
  have b := old l hl hm (j+1) (by omega) hk
  have u := now j (by omega) (by omega)
  have v := now (j+1) (by omega) hk
  have e := feed (j+1) (by omega) hk
  unfold cash at e ⊢
  simp only [Nat.add_sub_cancel] at e ⊢
  rw [feedEmpty d hl hm (by omega)]
  refine ⟨div_pos (mul_pos e.1 (mul_pos b.1 u.1)) (mul_pos a.1 v.1),?_⟩
  rw [a.2.2,b.2.2,u.2.2,v.2.2]
  have h₁ := a.1.ne'
  have h₂ := v.1.ne'
  field_simp
  linear_combination (gRSKEmptyIter d m (j+1) l * gRSKEmptyIter d (m+1) j l) * e.2

lemma liftLayer (old : layerOK d N m) (pd : posD d (m+1) N) :
    layerOK d N (m+1) := by
  suffices aux : ∀ l, 1 ≤ l → l ≤ m+1 → paid d N m l ∧ colOK d N (m+1) l from
    fun l hl le => (aux l hl le).2
  intro l hl le
  induction l,hl using Nat.le_induction with
  | base =>
    have first : paid d N m 1 := by
      intro k hk hN
      refine ⟨pd (m+1) k (Nat.succ_pos _) le_rfl hk hN,?_⟩
      simp [tauZero, incoming,gRSKEmptyAux]
    exact ⟨first,matchColumn d old pd le_rfl le first (by simp [tauZero])⟩
  | succ l hl ih =>
    obtain ⟨pay,now⟩ := ih (by omega)
    have e := bump d old hl (by omega) pay now
    exact ⟨e,matchColumn d old pd (by omega) le e (fun k h hk => (now k (by omega) hk).2.1)⟩

lemma layersDone (pd : posD d n N) : layerOK d N n := by
  induction n with
  | zero => intro _ _ _; omega
  | succ n ih => exact liftLayer d (ih (fun i j a b => pd i j a (by omega))) pd

theorem prove_claim_1 : Audit.A3230.claim_1 := by
  intro n N hn _ d hd k l hl h hk ln
  have layer := layersDone d (n := n) (N := N) hd
  have z := (layer l hl ln k h hk).2.2
  have nonzero := (oldPositive d layer (l := l-1) (k := k) (by omega) (by omega) hk).ne'
  rw [pathArrayP,matchDet d hn,matchDet d hn,
    show k-l+1 = k+1-l by omega, show k-(l-1)+1 = k+1-(l-1) by omega]
  exact (div_eq_iff nonzero).mpr (z.trans (mul_comm _ _))

end Sub.S10197
