import Mathlib
import Audit.A7975

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10406

open Finset Audit.A7975
open scoped Classical



variable {V W U A B : Vert} {G H : Dig} {k m n d e : ℕ} {p q : ℕ → ℕ} {C : Paint 2}

-- Concatenate two vertex-disjoint paths across a single arc.
theorem joinP15 (a : pathOn V G d p) (b : pathOn V G e q)
    (sep : ∀ i ≤ d, ∀ j ≤ e, p i ≠ q j) (edge : G (p d) (q 0)) :
    ∃ r, pathOn V G (d+1+e) r ∧ r 0 = p 0 ∧ r (d+1+e) = q e := by
  let r (i : ℕ) := if i ≤ d then p i else q (i-(d+1))
  have left (i) (h : i ≤ d) : r i = p i := ite_eq_left h
  have right (i) (h : d < i) : r i = q (i-(d+1)) := ite_eq_right (by omega)
  refine ⟨r,⟨?_,?_,?_⟩,left _ (by omega),by rw [right _ (by omega),Nat.add_sub_cancel_left]⟩
  · intro i hi
    rcases le_or_gt i d with h|h
    · rw [left _ h]; exact a.1 _ h
    rw [right _ h]; exact b.1 _ (by omega)
  · intro i j ij hj
    by_cases h : j ≤ d
    · rw [left _ (by omega),left _ h]
      exact a.2.1 _ _ ij h
    rw [right j (by omega)]
    rcases le_or_gt i d with hi|hi
    · rw [left _ hi]; exact sep _ hi _ (by omega)
    rw [right _ hi]; exact b.2.1 _ _ (by omega) (by omega)
  intro i hi
  rcases lt_trichotomy i d with h|rfl|h
  · rw [left _ h.le,left _ h]; exact a.2.2 _ h
  · rw [left _ le_rfl,right _ (by omega),Nat.sub_self]; exact edge
  rw [right _ h,right _ (by omega),show i+1-(d+1) = i-(d+1)+1 by omega]
  exact b.2.2 _ (by omega)

theorem enlargeP15 (a : pathOn U G d p) (sub : U ⊆ V) : pathOn V G d p :=
  ⟨fun i hi => sub (a.1 i hi),a.2⟩

theorem intervalP15 (a : pathOn W G d p) {l r : ℕ} (h : r ≤ d+1) :
    ((Ico l r).image p) ⊆ W ∧ ((Ico l r).image p).card = r-l := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact a.1 i (by have := (mem_Ico.mp hi).2; omega)
  rw [card_image_of_injOn,Nat.card_Ico]
  intro i hi j hj eq
  have il := (mem_Ico.mp hi).2
  have jl := (mem_Ico.mp hj).2
  rcases lt_trichotomy i j with ij|ij|ij
  · exact False.elim (a.2.1 i j ij (by omega) eq)
  · exact ij
  exact False.elim (a.2.1 j i ij (by omega) eq.symm)

-- Each point of the coreP15 can reach at least 2k other points of the
-- coreP15 by a blue path with at least k edges in this block.
def coreP15 (W : Vert) (H : Dig) (k : ℕ) (A : Vert) : Prop :=
  A ⊆ W ∧ 3*k ≤ A.card ∧ ∀ x ∈ A, ∃ U ⊆ A, 2*k ≤ U.card ∧
    ∀ y ∈ U, ∃ d ≥ k, ∃ p, pathOn W H d p ∧ p 0 = x ∧ p d = y

theorem buildCoreP15 (hk : 1 ≤ k) (ps : pseudo W H k) (big : 8*k ≤ W.card) :
    ∃ A, coreP15 W H k A := by
  obtain ⟨d,hd,p,a⟩ := longPath (card_pos.mp (by omega)) hk ps
  have len : 6*k ≤ d := by omega
  obtain ⟨start,sc⟩ := intervalP15 (l:=0) (r:=k) a (by omega)
  obtain ⟨finish,fc⟩ := intervalP15 (l:=5*k) (r:=6*k) a (by omega)
  have sep : Disjoint ((Ico (5*k) (6*k)).image p) ((Ico 0 k).image p) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,e⟩ := mem_image.mp hy
    rw [mem_Ico] at hu hv
    exact a.2.1 v u (by omega) (by omega) e
  obtain ⟨x,hx,y,hy,edge⟩ := ps _ finish _ start sep (by omega) (by omega)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [mem_Ico] at hu hv
  let T := (Ico k (4*k)).image p
  obtain ⟨sub,tc⟩ := intervalP15 (l:=k) (r:=4*k) a (by omega)
  refine ⟨T,sub,by unfold T; omega,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_Ico] at hi
  let bad := (Ico i (i+k)).image p
  have bc : bad.card ≤ k := card_image_le.trans (by rw [Nat.card_Ico]; omega)
  have sz : 2*k ≤ (T \ bad).card := by
    have t : T.card = 4*k-k := tc
    have := le_card_sdiff bad T
    omega
  refine ⟨T \ bad,sdiff_subset,sz,?_⟩
  intro y hy
  obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [mem_Ico] at hj
  by_cases fwd : i ≤ j
  · have far : i+k ≤ j := le_of_not_gt fun lt => ny (mem_image_of_mem p (mem_Ico.mpr ⟨fwd,lt⟩))
    exact ⟨j-i,by omega,_,pathPiece (i:=i) a (by omega),rfl,by rw [Nat.add_sub_of_le fwd]⟩
  -- Wrap around along the arc from the last k vertices to the first k.
  have pi := pathPiece (i:=i) (j:=u-i) a (by omega)
  have pj := pathPiece (i:=v) (j:=j-v) a (by omega)
  obtain ⟨r,pr,first,last⟩ := joinP15 pi pj (by
    intro s hs t ht
    exact (a.2.1 (v+t) (i+s) (by omega) (by omega)).symm)
    (by simpa [Nat.add_sub_of_le (show i ≤ u by omega)] using edge)
  refine ⟨_,by show k ≤ u-i+1+(j-v); omega,r,pr,first,?_⟩
  simpa [Nat.add_sub_of_le (show v ≤ j by omega)] using last

-- Pigeonhole in the red vertex colouring. Every arc of the chosen
-- set is blue, so its induced blue graph inherits pseudorandomness.
theorem blueBlockP15 (hm : 1 ≤ m) (ps : pseudo V G k) (lab : proper V (hue G C 0) m)
    (cnt : m*n ≤ V.card) : ∃ W ⊆ V, W.card = n ∧ pseudo W (hue G C 1) k := by
  obtain ⟨h,prop⟩ := lab
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z,_,big⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=V) (t:=univ) (b:=n) (f:=h) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa using cnt)
  obtain ⟨W,sub,wc⟩ := exists_subset_card_eq big
  have wv := sub.trans (filter_subset _ _)
  refine ⟨W,wv,wc,?_⟩
  intro X sx Y sy dis a b
  obtain ⟨x,hx,y,hy,e⟩ := ps X (sx.trans wv) Y (sy.trans wv) dis a b
  have ne : C x y ≠ 0 := fun bad => prop x (wv (sx hx)) y (wv (sy hy)) ⟨e,bad⟩
    ((mem_filter.mp (sub (sx hx))).2.trans (mem_filter.mp (sub (sy hy))).2.symm)
  exact ⟨x,hx,y,hy,e,by omega⟩

-- With m colours available, remove one class fragment of size 8k at
-- a time. Keeping a reserve of 8km suffices for every pigeonhole step.
theorem packP15 (hk : 1 ≤ k) (hm : 1 ≤ m) (ps : pseudo V G k)
    (lab : proper V (hue G C 0) m) (n : ℕ) (size : 8*k*(m+n) ≤ V.card) :
    ∃ S A : ℕ → Vert,
      (∀ i < n, S i ⊆ V ∧ coreP15 (S i) (hue G C 1) k (A i)) ∧
      ∀ i < n, ∀ j < n, i ≠ j → Disjoint (S i) (S j) := by
  induction n generalizing V with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.mul_succ] at size
    have cnt : m * (8*k) ≤ V.card := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right m n)).trans (by omega)
    obtain ⟨W,wv,wc,blue⟩ := blueBlockP15 hm ps lab cnt
    obtain ⟨T,rich⟩ := buildCoreP15 hk blue wc.ge
    obtain ⟨h,prop⟩ := lab
    have rest : V \ W ⊆ V := sdiff_subset
    obtain ⟨S,A,good,apart⟩ := ih (V:=V \ W)
      (fun X sx Y sy => ps X (sx.trans rest) Y (sy.trans rest))
      ⟨h,fun x hx y hy => prop x (rest hx) y (rest hy)⟩
      (by rw [card_sdiff_of_subset wv]; omega)
    have off (i) (hi : i < n) : Disjoint (S i) W :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp ((good i hi).1 hx)).2
    refine ⟨fun i => if i = n then W else S i,fun i => if i = n then T else A i,?_,?_⟩
    · intro i hi
      dsimp only
      split_ifs with eq
      · exact ⟨wv,rich⟩
      obtain ⟨sub,g⟩ := good i (by omega)
      exact ⟨sub.trans rest,g⟩
    intro i hi j hj ne
    dsimp only
    split_ifs with a b b
    · omega
    · exact (off j (by omega)).symm
    · exact off i (by omega)
    exact apart i (by omega) j (by omega) ne

-- Colour a pair of cores red if there are at least 2k vertices
-- in the first from which no blue arc enters the second.
def redPairP15 (H : Dig) (k : ℕ) (A B : Vert) : Prop :=
  ∃ U ⊆ A, 2*k ≤ U.card ∧ ∀ x ∈ U, ∀ y ∈ B, ¬ H x y

-- Backward step of Claim 4.3, restricted to red pairs.
theorem redStepP15 (ps : pseudo V G k) (av : A ⊆ V) (bv : B ⊆ V) (dis : Disjoint A B)
    (red : redPairP15 (hue G C 1) k A B) (sub : U ⊆ B) (large : k ≤ U.card) :
    ∃ T ⊆ A, k ≤ T.card ∧ ∀ x ∈ T, ∃ y ∈ U, hue G C 0 x y := by
  obtain ⟨R,ra,sz,no⟩ := red
  let P (x) := ∃ y ∈ U, hue G C 0 x y
  refine ⟨R.filter P,(filter_subset _ _).trans ra,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have eq := card_filter_add_card_filter_not (s:=R) P
  by_contra! h
  let D := R.filter (fun x => ¬ P x)
  have da : D ⊆ A := (filter_subset _ _).trans ra
  obtain ⟨x,hx,y,hy,e⟩ := ps D (da.trans av) U (sub.trans bv) (dis.mono da sub)
    (by unfold D; omega) large
  have ne : C x y ≠ 1 := fun c => no x (mem_filter.mp hx).1 y (sub hy) ⟨e,c⟩
  exact (mem_filter.mp hx).2 ⟨y,hy,e,by omega⟩

variable {S T : ℕ → Vert}

theorem tailSetsP15 (sub : ∀ i ≤ n+1, S i ⊆ V)
    (dis : ∀ i j, i < j → j ≤ n+1 → Disjoint (S i) (S j)) :
    ∀ i ≤ n, S (i+1) ⊆ V \ S 0 := by
  intro i hi x hx
  exact mem_sdiff.mpr ⟨sub _ (by omega) hx,fun h =>
    disjoint_left.mp (dis 0 (i+1) (by omega) (by omega)) h hx⟩

theorem redWalkP15 (ps : pseudo V G k) (sub : ∀ i ≤ n, T i ⊆ V)
    (big : ∀ i ≤ n, k ≤ (T i).card)
    (dis : ∀ i j, i < j → j ≤ n → Disjoint (T i) (T j))
    (red : ∀ i < n, redPairP15 (hue G C 1) k (T i) (T (i+1))) :
    ∃ U ⊆ T 0, k ≤ U.card ∧ ∀ x ∈ U, ∃ p, pathOn V (hue G C 0) n p ∧ p 0 = x := by
  induction n generalizing V T with
  | zero =>
    refine ⟨T 0,Subset.rfl,big _ le_rfl,?_⟩
    exact fun x hx => ⟨fun _ => x,⟨fun _ _ => sub 0 le_rfl hx,by intros;omega,by intros;omega⟩,rfl⟩
  | succ n ih =>
    have rest : V \ T 0 ⊆ V := sdiff_subset
    obtain ⟨U,ub,sz,good⟩ := ih (V:=V \ T 0) (T:=fun i => T (i+1))
      (fun X sx Y sy => ps X (sx.trans rest) Y (sy.trans rest))
      (tailSetsP15 sub dis) (fun i hi => big _ (by omega))
      (fun i j ij hj => dis _ _ (by omega) (by omega))
      (fun i hi => red _ (by omega))
    obtain ⟨D,da,count,step⟩ := redStepP15 ps (sub 0 (by omega)) (sub 1 (by omega))
      (dis 0 1 (by omega) (by omega)) (red 0 (by omega)) ub sz
    refine ⟨D,da,count,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := step x hx
    obtain ⟨q,b,first⟩ := good y hy
    have a : pathOn V (hue G C 0) 0 (fun _ => x) :=
      ⟨fun _ _ => sub 0 (by omega) (da hx),by intros;omega,by intros;omega⟩
    obtain ⟨p,hp,start,_⟩ := joinP15 a (enlargeP15 b rest)
      (fun _ _ j hj => (ne_of_mem_of_not_mem (da hx) (mem_sdiff.mp (b.1 j hj)).2))
      (by rw [first]; exact e)
    exact ⟨p,by simpa [Nat.add_comm] using hp,start⟩

theorem blueWalkP15 (hk : 1 ≤ k) (sub : ∀ i ≤ n, S i ⊆ V)
    (rich : ∀ i ≤ n, coreP15 (S i) H k (T i))
    (dis : ∀ i j, i < j → j ≤ n → Disjoint (S i) (S j))
    (blue : ∀ i < n, ¬ redPairP15 H k (T i) (T (i+1))) :
    ∀ x ∈ T 0, ∃ d ≥ k*(n+1), ∃ p, pathOn V H d p ∧ p 0 = x := by
  induction n generalizing V S T with
  | zero =>
    intro x hx
    obtain ⟨U,_,sz,good⟩ := (rich 0 le_rfl).2.2 x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨d,large,p,a,start,_⟩ := good y hy
    exact ⟨d,by simpa using large,p,enlargeP15 a (sub 0 le_rfl),start⟩
  | succ n ih =>
    intro x hx
    obtain ⟨U,ut,sz,good⟩ := (rich 0 (by omega)).2.2 x hx
    have step : ∃ y ∈ U, ∃ z ∈ T 1, H y z := by
      by_contra! no
      exact blue 0 (by omega) ⟨U,ut,sz,no⟩
    obtain ⟨y,hy,z,hz,e⟩ := step
    obtain ⟨d,large,p,a,start,finish⟩ := good y hy
    obtain ⟨l,lb,q,b,first⟩ := ih (V:=V \ S 0) (S:=fun i => S (i+1)) (T:=fun i => T (i+1))
      (tailSetsP15 sub dis) (fun i hi => rich _ (by omega))
      (fun i j ij hj => dis _ _ (by omega) (by omega))
      (fun i hi => blue _ (by omega)) z hz
    have rest : V \ S 0 ⊆ V := sdiff_subset
    obtain ⟨r,c,fst,_⟩ := joinP15 (enlargeP15 a (sub 0 (by omega))) (enlargeP15 b rest)
      (fun i hi j hj => ne_of_mem_of_not_mem (a.1 i hi) (mem_sdiff.mp (b.1 j hj)).2)
      (by rw [finish,first];exact e)
    exact ⟨d+1+l,by rw [Nat.mul_succ k (n+1)];omega,r,c,fst.trans start⟩

-- Raynaud supplies at least m edges on the 2m auxiliary vertices.
-- Count the final block as well, so no remainder is lost in the blue case.
theorem blocksP15 (hk : 1 ≤ k) (hm : 1 ≤ m) (ps : pseudo V G k)
    (lab : proper V (hue G C 0) m) (size : 24*k*m ≤ V.card) :
    reaches V (hue G C 0) m ∨ reaches V (hue G C 1) (k*(m+1)) := by
  obtain ⟨S,A,good,apart⟩ := packP15 hk hm ps lab (2*m)
    (by rw [show 8*k*(m+2*m) = 24*k*m by ring];exact size)
  let D : Paint 2 := fun i j => if redPairP15 (hue G C 1) k (A i) (A j) then 0 else 1
  obtain ⟨b,d,lb,p,path⟩ := (prove_claim_6 (range (2*m)) (by rw [card_range];omega) D).2
  rw [card_range] at lb
  have md : m ≤ d := by omega
  have index (i) (hi : i ≤ d) := mem_range.mp (path.1 i hi)
  have sub (i) (hi : i ≤ d) : S (p i) ⊆ V := (good _ (index _ hi)).1
  have rich (i) (hi : i ≤ d) : coreP15 (S (p i)) (hue G C 1) k (A (p i)) :=
    (good _ (index _ hi)).2
  have dis (i j) (ij : i < j) (hj : j ≤ d) : Disjoint (S (p i)) (S (p j)) :=
    apart _ (index i (by omega)) _ (index j hj) (path.2.1 i j ij hj)
  by_cases col : b = 0
  · have red (i) (hi : i < d) : redPairP15 (hue G C 1) k (A (p i)) (A (p (i+1))) := by
      have h := (path.2.2 i hi).2.trans col
      by_contra no
      simp [D,no] at h
    obtain ⟨U,_,sz,walk⟩ := redWalkP15 (n:=d) (T:=fun i => A (p i)) ps
      (fun i hi => (rich i hi).1.trans (sub i hi))
      (fun i hi => (show k ≤ 3*k by omega).trans (rich i hi).2.1)
      (fun i j ij hj => (dis i j ij hj).mono (rich i (by omega)).1 (rich j hj).1)
      red
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨q,a,_⟩ := walk x hx
    exact Or.inl ⟨d,md,q,a⟩
  have blue (i) (hi : i < d) : ¬ redPairP15 (hue G C 1) k (A (p i)) (A (p (i+1))) := by
    intro h
    exact col ((path.2.2 i hi).2.symm.trans (ite_eq_left h))
  have sz := (rich 0 (by omega)).2.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A (p 0)).card by omega)
  obtain ⟨l,ge,q,a,_⟩ := blueWalkP15 (n:=d) (T:=fun i => A (p i)) (S:=fun i => S (p i))
    hk sub rich dis blue x hx
  exact Or.inr ⟨l,(Nat.mul_le_mul_left k (Nat.succ_le_succ md)).trans ge,q,a⟩

-- [REPAIR] SAFE_GENERALIZATION: for n ≥ 3k prove floor(n/(28k))+1 or floor(n/28)+1 edges, exceeding the printed thresholds even before rounding.
theorem strictBoundsP15 (hk : 1 ≤ k) (free : loopsFree V G) (ps : pseudo V G k)
    (big : 3*k ≤ V.card) (C : Paint 2) :
    reaches V (hue G C 0) (V.card/(28*k)+1) ∨ reaches V (hue G C 1) (V.card/28+1) := by
  let t := V.card/(28*k)
  have small : 28*k*t ≤ V.card := Nat.mul_div_le _ _
  have large : V.card < 28*k*(t+1) := Nat.lt_mul_div_succ V.card (by omega)
  by_cases yes : reaches V (hue G C 0) (t+1)
  · exact Or.inl yes
  have short : cap V (hue G C 0) t := by
    intro d p path
    exact Nat.le_of_not_gt fun ge => yes ⟨d,ge,p,path⟩
  have lab := prove_claim_7 _ _ _ (fun x hx e => free x hx e.1) short
  by_cases fit : 24*k*(t+1) ≤ V.card
  · rcases blocksP15 hk (Nat.succ_pos t) ps lab fit with h|h
    · exact Or.inl h
    obtain ⟨d,b,p,a⟩ := h
    rw [mul_assoc] at large
    rw [Nat.mul_succ k (t+1)] at b
    exact Or.inr ⟨d,by omega,p,a⟩
  have few : t < 6 := by
    by_contra! ht
    apply fit
    apply le_trans _ small
    have h := Nat.mul_le_mul_left k ht
    rw [mul_assoc,Nat.mul_succ,mul_assoc]
    omega
  have room : (t+1)*(V.card/28+2*k) ≤ V.card := by
    rcases Nat.eq_zero_or_pos t with h|h
    · rw [h,zero_add,one_mul]; omega
    have lower : 28*k ≤ V.card := (Nat.le_mul_of_pos_right _ h).trans small
    exact (Nat.mul_le_mul_right _ (show t+1 ≤ 6 by omega)).trans (by omega)
  obtain ⟨W,sub,eq,blue⟩ := blueBlockP15 (Nat.succ_pos t) ps lab room
  obtain ⟨d,lb,p,a⟩ := longPath (card_pos.mp (by omega)) hk blue
  exact Or.inr ⟨d,by omega,p,enlargeP15 a sub⟩



-- [REPAIR] SAFE_GENERALIZATION: use the p. 3 rounding convention in Lemma 4.5 and extend the frozen integer bounds to all nonempty graphs. For n < 3k the red floor is zero.
theorem bound15here : Audit.A7975.claim_15 := by
  intro V G k non hk free ps C
  by_cases big : 3*k ≤ V.card
  · rcases strictBoundsP15 hk free ps big C with ⟨d,b,p,a⟩|⟨d,b,p,a⟩
    · exact Or.inl ⟨d,by omega,p,a⟩
    exact Or.inr ⟨d,by omega,p,a⟩
  obtain ⟨x,hx⟩ := non
  exact Or.inl ⟨0,(Nat.div_eq_of_lt (show V.card < 28*k by omega)).le,
    fun _ => x,fun _ _ => hx,by intros;omega,by intros;omega⟩


open Finset Filter Audit.A7975
open scoped Classical

abbrev Tape3 := Finset (ℕ × ℕ)
def dir3 (E : Tape3) : Dig := fun x y =>
  (x < y ∧ (x,y) ∈ E) ∨ (y < x ∧ (y,x) ∉ E)

theorem orient3 (V : Vert) (E : Tape3) : oriented V (dir3 E) := by
  intro i _ j _ a b
  rcases a with a|a <;> rcases b with b|b <;> first | exact a.2 b.2 | exact b.2 a.2 | omega

def key3 (e : ℕ × ℕ) := if e.1 < e.2 then e else e.swap
noncomputable def failure3 (V A B : Vert) := ((V ×ˢ V).powerset).filter
  fun E => ∀ a ∈ A, ∀ b ∈ B, ¬dir3 E a b

theorem count3 {V A B : Vert} (u : A ⊆ V) (v : B ⊆ V) (d : Disjoint A B) :
    (failure3 V A B).card ≤ 2^(V.card * V.card - A.card*B.card) := by
  let R := (A ×ˢ B).image key3
  have sub : R ⊆ (V ×ˢ V) := by
    intro z hz
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h
    simp only [key3,Prod.swap_prod_mk]
    split
    · exact mem_product.mpr ⟨u ha,v hb⟩
    exact mem_product.mpr ⟨v hb,u ha⟩
  have rc : R.card = A.card*B.card := by
    rw [← card_product]
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce eq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,he⟩ := mem_product.mp hce
    simp only [key3,Prod.swap_prod_mk] at eq
    split at eq <;> split at eq
    · exact eq
    · exact (disjoint_left.mp d ha ((Prod.mk.inj eq).1.symm ▸ he)).elim
    · exact (disjoint_left.mp d hc (by rw [← (Prod.mk.inj eq).1]; exact hb)).elim
    exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
  have hits {T U : Tape3} (t : T ∈ failure3 V A B) (w : U ∈ failure3 V A B)
      {z} (hz : z ∈ R) (h : z ∈ T) : z ∈ U := by
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    have l := (mem_filter.mp t).2 a ha b hb
    have r := (mem_filter.mp w).2 a ha b hb
    simp only [key3,Prod.swap_prod_mk] at h ⊢
    split at h
    · exact (l (Or.inl ⟨by assumption,h⟩)).elim
    rename_i notlt
    have diff : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
    rw [ite_eq_right notlt]
    exact of_not_not fun hn => r (Or.inr ⟨by omega,hn⟩)
  have b : (failure3 V A B).card ≤ ((V ×ˢ V) \ R).powerset.card := by
    refine card_le_card_of_injOn (fun E => E \ R) ?_ ?_
    · intro E h
      apply mem_powerset.mpr
      intro z hz
      obtain ⟨i,j⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp h).1 i,j⟩
    intro T t U w eq
    change T \ R = U \ R at eq
    ext z
    by_cases hz : z ∈ R
    · exact ⟨hits t w hz,hits w t hz⟩
    simpa [hz] using (show z ∈ T \ R ↔ z ∈ U \ R by rw [eq])
  simpa [card_powerset,card_sdiff_of_subset sub,card_product,rc] using b

theorem good3 (V : Vert) (k : ℕ) (sk : k ≤ V.card)
    (tiny : V.card^k * V.card^k < 2^(k*k)) :
    ∃ E, oriented V (dir3 E) ∧ pseudo V (dir3 E) k := by
  let L := V.powersetCard k
  let W := (L ×ˢ L).filter fun P => Disjoint P.1 P.2
  let F := fun (P : Vert × Vert) => failure3 V P.1 P.2
  let D := V.card * V.card
  have b : W.card ≤ V.card^k * V.card^k := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product]
    unfold L
    rw [card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
  have lt : (W.biUnion F).card < (V ×ˢ V).powerset.card := by
    calc
      _ ≤ ∑ _P ∈ W, 2^(D-k*k) := by
        refine card_biUnion_le.trans (sum_le_sum ?_)
        rintro ⟨A,B⟩ hw
        obtain ⟨w,d⟩ := mem_filter.mp hw
        obtain ⟨a,c⟩ := mem_product.mp w
        obtain ⟨u,r⟩ := mem_powersetCard.mp a
        obtain ⟨v,s⟩ := mem_powersetCard.mp c
        have h := count3 u v d
        rw [r,s] at h
        exact h
      _ = W.card*2^(D-k*k) := by simp
      _ < 2^(k*k)*2^(D-k*k) := Nat.mul_lt_mul_of_pos_right (b.trans_lt tiny) (by positivity)
      _ = _ := by
        rw [← pow_add,Nat.add_sub_of_le (show k*k ≤ D from Nat.mul_le_mul sk sk),
          card_powerset,card_product]
  obtain ⟨E,eV,hE⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨E,orient3 _ _,?_⟩
  intro A au B bv d la lb
  obtain ⟨X,xa,xk⟩ := exists_subset_card_eq la
  obtain ⟨Y,yb,yk⟩ := exists_subset_card_eq lb
  by_contra! no
  apply hE
  refine mem_biUnion.mpr ⟨(X,Y),?_,?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨xa.trans au,xk⟩,
      mem_powersetCard.mpr ⟨yb.trans bv,yk⟩⟩,d.mono xa yb⟩
  exact mem_filter.mpr ⟨eV,fun x hx y hy => no x (xa hx) y (yb hy)⟩

theorem choose3 (n : ℕ) (hn : 224 ≤ n) :
    ∃ N k : ℕ, 1 ≤ k ∧ N = 28*k*n ∧
      (k:ℝ) ≤ 16*lg n ∧ lg n ≤ k ∧ N^k * N^k < 2^(k*k) := by
  let l := n.log2+1
  let k := 8*l
  let N := 28*k*n
  have lp : 0 < l := Nat.succ_pos _
  have pos : 0 < n := by omega
  have small : l ≤ n := by
    unfold l
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self _ (by omega)
  have t : n < 2^l := Nat.lt_log2_self
  have m : n.log2 ≥ 1 := by
    by_contra! a
    have e : l = 1 := by unfold l; omega
    rw [e,pow_one] at t
    omega
  have low : (n.log2:ℝ) ≤ lg n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have high : lg n < l := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast t
  refine ⟨N,k,by unfold k;omega,rfl,?_,?_,?_⟩
  · have b : (1:ℝ) ≤ n.log2 := by exact_mod_cast m
    unfold k l
    push_cast
    linarith
  · exact high.le.trans (by exact_mod_cast (show l ≤ k by unfold k; omega))
  have b : N ≤ 2^(l*3) := by
    rw [pow_mul]
    calc
      N = 224*l*n := by unfold N k; ring
      _ ≤ n*n*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn small)
      _ = n^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left t.le _
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left b k) (Nat.pow_le_pow_left b k)).trans_lt ?_
  rw [← pow_mul,← pow_add,← add_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right
    (by unfold k; omega) (by unfold k; omega))

-- Choose more than enough bits for the union bound. Lemma 4.5 below
-- is reproved here and yields both integer targets without dropping a step.
theorem prove_claim_3 : Audit.A7975.claim_3 := by
  refine ⟨448^2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 224] with n hn
  obtain ⟨N,k,hk,rfl,ub,lb,lt⟩ := choose3 n hn
  let V := range (28*k*n)
  have c : V.card = 28*k*n := card_range _
  have pos : 0 < n := by omega
  have big : k ≤ V.card := by
    rw [c]
    exact (show k ≤ 28*k by omega).trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨E,o,s⟩ := good3 V k big (by rw [c]; exact lt)
  refine ⟨V,dir3 E,o,?_,?_⟩
  · have le := card_le_card (filter_subset (fun z => dir3 E z.1 z.2) (V ×ˢ V))
    rw [card_product,c] at le
    have u : ((arcs V (dir3 E)).card : ℝ) ≤ (28*(k:ℝ)*n)*(28*k*n) := by exact_mod_cast le
    apply u.trans
    have t : 28*(k:ℝ)*n ≤ 448*n*lg n := by
      nlinarith [mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) n)]
    convert mul_self_le_mul_self (by positivity) t using 1 <;> ring
  intro C
  have ne : V.Nonempty := card_pos.mp (by omega)
  have free : loopsFree V (dir3 E) := fun i hi h => o i hi i hi h h
  rcases bound15here V _ k ne hk free s C with ⟨d,h,p,g⟩|⟨d,h,p,g⟩
  · rw [c,Nat.mul_div_cancel_left _ (by omega : 0 < 28*k)] at h
    exact Or.inl ⟨d,h,p,g⟩
  · rw [c,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 28)] at h
    refine Or.inr ⟨d,le_trans (Nat.ceil_le.mpr ?_) h,p,g⟩
    push_cast
    rw [mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg _)

end Sub.S10406
