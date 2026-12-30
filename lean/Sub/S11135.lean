import Mathlib
import Audit.A7975

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11135

open Finset Filter Audit.A7975
open scoped Classical

variable {V W U R : Vert} {G : Dig} {k a : ℕ}

theorem mgBoxes (U V : Vert) (G : Dig) :
    (∑ x ∈ V, (U.filter (G x)).card) = ∑ y ∈ U, (V.filter fun x => G x y).card := by
  simp only [Finset.card_filter]
  rw [sum_comm]

theorem mgEdges (V : Vert) (G : Dig) :
    (∑ y ∈ V, (V.filter fun x => G x y).card) = (arcs V G).card := by
  rw [← mgBoxes]
  simp only [arcs,Finset.card_filter,Finset.sum_product]

theorem mgMark {f : ℕ → ℕ} {A B : ℕ} (hf : (∑ x ∈ V, f x * A) ≤ B) (b : ℕ) :
    (V.filter fun x => ¬ f x ≤ b).card * b * A ≤ B := by
  rw [mul_assoc,←smul_eq_mul,←sum_const]
  refine le_trans ?_ hf
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  intro x hx
  exact Nat.mul_le_mul_right A (le_of_not_ge (mem_filter.mp hx).2)

theorem mgSizes (ha : 1 ≤ a) (hs : (2*(a+1))^(k+4) ≤ V.card) :
    8*a ≤ V.card ∧ 8 * (a^k * 2^k) ≤ V.card ∧ 8*2^k ≤ V.card := by
  have hb : 8*a ≤ (2*(a+1))^4 := by
    rw [show 4 = 3+1 from rfl,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ 2*(a+1) by omega) 3) (by omega)
  have c := (Nat.pow_le_pow_right (show 0 < 2*(a+1) by omega) (show 4 ≤ k+4 by omega)).trans hs
  have d : 8 * (a^k * 2^k) ≤ V.card := by
    apply le_trans _ hs
    rw [←mul_pow,pow_add,mul_comm ((2*(a+1))^k)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have v := Nat.one_le_pow k a ha
  exact ⟨hb.trans c,d,(Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ v)).trans d⟩

theorem mgGoodIn (V : Vert) (G : Dig) :
    ∃ W ⊆ V, 3*V.card ≤ 4*W.card ∧
      ∀ y ∈ W, (V.filter fun x => G x y).card * V.card ≤ 4*(arcs V G).card := by
  let f (y : ℕ) := (V.filter fun x => G x y).card * V.card
  let E := (arcs V G).card
  have b : (∑ y ∈ V, f y * 1) ≤ E * V.card := by simp [f,←sum_mul,mgEdges,E]
  have h := mgMark b (4*E)
  let X := V.filter fun y => ¬ f y ≤ 4*E
  have bound : X.card * 4 ≤ V.card := by
    by_cases e : E = 0
    · have hX : X = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y u
        obtain ⟨t,hf⟩ := mem_filter.mp u
        have sml := single_le_sum (f:=fun y => f y * 1) (fun _ _ => Nat.zero_le _) t
        have := sml.trans b
        exact hf (by rw [e] at this ⊢;omega)
      rw [hX];simp
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
    calc
      _ = X.card * (4*E) * 1 := by ring
      _ ≤ _ := h
  have count := card_filter_add_card_filter_not (s:=V) (fun x => f x ≤ 4*E)
  refine ⟨V.filter (fun x => f x ≤ 4*E),filter_subset _ _,?_,fun _ m => (mem_filter.mp m).2⟩
  unfold X at bound
  omega

theorem mgSmallOut (ws : 3*V.card ≤ 4*W.card)
    (light : ∀ y ∈ W, (V.filter fun x => G x y).card * V.card ≤ 4*(arcs V G).card)
    (uv : U ⊆ W) (wv : W ⊆ V) (ua : U.card ≤ a) (hk : 1 ≤ k)
    (he : 32*(arcs V G).card*a ≤ V.card^2*k) (size : 8*a ≤ V.card) (pos : 0 < V.card) :
    ∃ R ⊆ W, Disjoint U R ∧ V.card ≤ 2*R.card ∧
      ∀ x ∈ R, (U.filter (G x)).card ≤ k := by
  let f (x : ℕ) := (U.filter (G x)).card
  let T := V.filter fun x => ¬ f x ≤ k
  have tot : (∑ x ∈ V, f x * V.card) ≤ a*(4*(arcs V G).card) := by
    unfold f
    rw [←sum_mul,mgBoxes,sum_mul]
    calc
      _ ≤ ∑ _ ∈ U, 4*(arcs V G).card := sum_le_sum fun y t => light _ (uv t)
      _ = U.card*(4*(arcs V G).card) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ua
  have small : 8*T.card ≤ V.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*V.card by positivity)
    calc
      _ = 8 * (T.card*k*V.card) := by ring
      _ ≤ 8 * (a*(4*(arcs V G).card)) := Nat.mul_le_mul_left _ (mgMark tot k)
      _ = 32*(arcs V G).card*a := by ring
      _ ≤ _ := he
      _ = _ := by ring
  refine ⟨W \ (U ∪ T),sdiff_subset,?_,?_,?_⟩
  · exact disjoint_right.mpr fun _ h u => (mem_sdiff.mp h).2 (mem_union_left _ u)
  · have l := le_card_sdiff (U ∪ T) W
    have h := card_union_le U T
    omega
  intro x t
  obtain ⟨h,j⟩ := mem_sdiff.mp t
  exact le_of_not_gt fun lt => j (mem_union_right _ (mem_filter.mpr ⟨wv h,not_le.mpr lt⟩))

theorem mgAppend (u : acyclic U G) (v : acyclic R G) (_d : Disjoint U R)
    (f : ∀ x ∈ R, ∀ y ∈ U, ¬ G x y) : acyclic (U ∪ R) G := by
  obtain ⟨g,a⟩ := u
  obtain ⟨h,b⟩ := v
  let c := U.sup g + 1
  refine ⟨fun x => if x ∈ U then g x else c + h x,?_⟩
  intro x hx y hy e
  dsimp only
  by_cases l : x ∈ U
  · rw [ite_eq_left l]
    split
    · exact a _ l _ (by assumption) e
    exact (Nat.lt_succ_of_le (le_sup (f:=g) l)).trans_le (Nat.le_add_right c _)
  have r := (mem_union.mp hx).resolve_left l
  have m : y ∉ U := fun t => f x r y t e
  rw [ite_eq_right l,ite_eq_right m]
  exact Nat.add_lt_add_left (b _ r _ ((mem_union.mp hy).resolve_left m) e) _

-- A capped, size-sensitive replacement for the sparse auxiliary bound.
-- It is only invoked with blocks small compared to the vertex set.
theorem mgSparse {V : Vert} {G : Dig} {a k : ℕ} (ori : oriented V G)
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hs : (2*(a+1))^(k+4) ≤ V.card)
    (he : 32 * (arcs V G).card * a ≤ V.card^2 * k) : acSize V G a := by
  obtain ⟨sa,sb,sc⟩ := mgSizes ha hs
  obtain ⟨W,w,ws,light⟩ := mgGoodIn V G
  let F := W.powerset.filter (fun s => acyclic s G)
  have ex : 2^k ≤ W.card := by omega
  obtain ⟨B,b,c,d⟩ := powersOfTwo _ (orientedSub ori w) ex
  have bm : B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr b,d⟩
  obtain ⟨U,hu,best⟩ := exists_max_image F Finset.card ⟨B,bm⟩
  obtain ⟨u,ac⟩ := mem_filter.mp hu
  have uw := mem_powerset.mp u
  have ku : k ≤ U.card := (Nat.le_succ k).trans (c.trans (best B bm))
  by_cases l : a ≤ U.card
  · exact ⟨U,uw.trans w,l,ac⟩
  obtain ⟨R,r,ur,sz,few⟩ := mgSmallOut ws light uw w (not_le.mp l).le hk he sa (by omega)
  choose! g good using fun x (h : x ∈ R) =>
    exists_subsuperset_card_eq (filter_subset (G x) U) (few x h) ku
  have bb : (U.powersetCard k).card • (2^k : ℕ) ≤ (R.card:ℕ) := by
    rw [smul_eq_mul,card_powersetCard]
    have bound := (Nat.choose_le_pow U.card k).trans (Nat.pow_le_pow_left (not_le.mp l).le k)
    exact (Nat.mul_le_mul_right _ bound).trans (by omega)
  have ne : (U.powersetCard k).Nonempty := powersetCard_nonempty.mpr ku
  obtain ⟨D,hD,large⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s:=R)
    (t:=U.powersetCard k) (b:=(2^k : ℕ)) (f:=g)
    (fun x h => mem_powersetCard.mpr (good x h).2) ne bb
  obtain ⟨du,dk⟩ := mem_powersetCard.mp hD
  obtain ⟨A,af,m,ax⟩ := powersOfTwo k
    (orientedSub ori ((filter_subset (fun x => g x = D) R).trans (r.trans w))) large
  have ar := af.trans (filter_subset _ _)
  have dis : Disjoint (U \ D) A := ur.mono sdiff_subset ar
  have ok : acyclic ((U \ D) ∪ A) G := by
    apply mgAppend _ ax dis
    · intro x hx y hy e
      obtain ⟨h,eq⟩ := mem_filter.mp (af hx)
      obtain ⟨t,notin⟩ := mem_sdiff.mp hy
      have sub := (good x h).1
      rw [eq] at sub
      exact notin (sub (mem_filter.mpr ⟨t,e⟩))
    obtain ⟨z,hz⟩ := ac
    exact ⟨z,fun _ e _ f => hz _ (sdiff_subset e) _ (sdiff_subset f)⟩
  have too := best _ (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset (sdiff_subset.trans uw) (ar.trans r)),ok⟩)
  rw [card_union_of_disjoint dis,card_sdiff_of_subset du,dk] at too
  omega

-- Maximize a properly colored induced part. Every vertex left out of
-- this part needs at least N incident edges to the colored vertices.
theorem mgCore {V : Vert} {G : Dig} {N : ℕ} (ori : oriented V G) (hN : 1 ≤ N) :
    ∃ W ⊆ V, proper (V \ W) G N ∧ ∀ x ∈ W,
      N ≤ (V \ W).card ∧ N ≤ (V.filter (G x)).card + (V.filter fun y => G y x).card := by
  let F := V.powerset.filter fun U => proper U G N
  have ep : proper ∅ G N := ⟨fun _ => ⟨0,hN⟩,by simp⟩
  obtain ⟨U,h,best⟩ := exists_max_image F Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),ep⟩⟩
  obtain ⟨u,f,hf⟩ := mem_filter.mp h
  have sub := mem_powerset.mp u
  have eq : V \ (V \ U) = U := by
    apply Finset.ext
    intro x
    constructor
    · intro h
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
      exact by_contra fun z => b (mem_sdiff.mpr ⟨a,z⟩)
    intro h
    exact mem_sdiff.mpr ⟨sub h,fun v => (mem_sdiff.mp v).2 h⟩
  refine ⟨V \ U,sdiff_subset,?_⟩
  rw [eq]
  refine ⟨⟨f,hf⟩,?_⟩
  intro x hx
  obtain ⟨xv,xo⟩ := mem_sdiff.mp hx
  let S := U.filter fun y => G x y ∨ G y x
  have many : N ≤ S.card := by
    by_contra! low
    have sz : (S.image f).card < (univ : Finset (Fin N)).card := by
      simpa using (card_image_le (s:=S) (f:=f)).trans_lt low
    obtain ⟨z,_,avoid⟩ := exists_mem_notMem_of_card_lt_card sz
    let g (a : ℕ) := if a = x then z else f a
    have gx : g x = z := by simp [g]
    have gu (a : ℕ) (ha : a ∈ U) : g a = f a := ite_eq_right (ne_of_mem_of_not_mem ha xo)
    have extra : proper (insert x U) G N := by
      refine ⟨g,?_⟩
      intro a ha b hb e eq
      rcases mem_insert.mp ha with rfl|i <;> rcases mem_insert.mp hb with rfl|j
      · exact noLoop ori _ xv e
      · rw [gx,gu b j] at eq
        exact avoid (mem_image.mpr ⟨b,mem_filter.mpr ⟨j,Or.inl e⟩,eq.symm⟩)
      · rw [gu a i,gx] at eq
        exact avoid (mem_image.mpr ⟨a,mem_filter.mpr ⟨i,Or.inr e⟩,eq⟩)
      rw [gu a i,gu b j] at eq
      exact hf _ i _ j e eq
    have impossible := best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xv sub),extra⟩)
    rw [card_insert_of_notMem xo] at impossible
    omega
  have inc : S ⊆ (V.filter (G x)) ∪ (V.filter fun y => G y x) := by
    intro y hy
    obtain ⟨t,w⟩ := mem_filter.mp hy
    rcases w with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨sub t,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨sub t,e⟩)
  exact ⟨many.trans (card_le_card (filter_subset _ _)),
    (many.trans (card_le_card inc)).trans (card_union_le _ _)⟩

theorem mgProperSmall {V : Vert} {G : Dig} {N : ℕ} (ori : oriented V G) (hN : 1 ≤ N)
    (small : V.card ≤ N) : proper V G N := by
  obtain ⟨W,w,h,e⟩ := mgCore ori hN
  rcases W.eq_empty_or_nonempty with rfl|⟨x,u⟩
  · simpa using h
  have t := (e x u).1
  rw [card_sdiff_of_subset w] at t
  have l := card_pos.mpr (show W.Nonempty from ⟨x,u⟩)
  omega

theorem mgLow {V : Vert} {G : Dig} {N H : ℕ} (ori : oriented V G) (hN : 1 ≤ N)
    (he : (arcs V G).card ≤ N^2 * H) :
    ∃ W ⊆ V, W.card ≤ 2*N*H ∧ proper (V \ W) G N := by
  obtain ⟨W,w,h,e⟩ := mgCore ori hN
  refine ⟨W,w,?_,h⟩
  apply Nat.le_of_mul_le_mul_right _ hN
  calc
    _ = ∑ _ ∈ W, N := by simp
    _ ≤ ∑ x ∈ W, ((V.filter (G x)).card + (V.filter fun y => G y x).card) :=
      sum_le_sum fun x hx => (e x hx).2
    _ ≤ ∑ x ∈ V, ((V.filter (G x)).card + (V.filter fun y => G y x).card) :=
      sum_le_sum_of_subset w
    _ = (arcs V G).card + (arcs V G).card := by rw [sum_add_distrib,mgBoxes,mgEdges]
    _ ≤ N^2 * H + N^2 * H := Nat.add_le_add he he
    _ = _ := by ring

def mgPaint (V : Vert) (G : Dig) (q r : ℕ) : Prop :=
  ∃ C : Paint (q+1), colourCap V G C r

-- Each class can be coloured on its own, before edges between classes
-- are assigned colours.
def mgPack (V : Vert) (G : Dig) (q r k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ x ∈ V, f x < k) ∧
    ∀ i < k, mgPaint (V.filter (fun x => f x = i)) G q r

theorem mgPaintMono {V A : Vert} {G : Dig} {q r s : ℕ}
    (c : mgPaint V G q r) (sub : A ⊆ V) (le : r ≤ s) : mgPaint A G q s := by
  obtain ⟨C,hC⟩ := c
  exact ⟨C,fun b d p hp => (hC b d p ⟨fun i hi => sub (hp.1 _ hi),hp.2⟩).trans le⟩

theorem mgEmpty {V : Vert} {G : Dig} {q r k : ℕ} (e : V = ∅) : mgPack V G q r k := by
  subst V
  refine ⟨fun _ => 0,by simp,fun _ _ => ⟨fun _ _ => 0,?_⟩⟩
  intro b d p hp
  have bad := hp.1 0 (Nat.zero_le d)
  simp at bad

theorem mgCombine {V A B : Vert} {G : Dig} {q r k : ℕ}
    (sub : V ⊆ A ∪ B) (left : mgPaint A G q r) (right : mgPack B G q r k) :
    mgPack V G q r (k+1) := by
  obtain ⟨f,small,col⟩ := right
  let label (x : ℕ) := if x ∈ A then k else f x
  have chosen (x) (hx : x ∈ V) (h : x ∉ A) : x ∈ B :=
    (mem_union.mp (sub hx)).resolve_left h
  refine ⟨label,?_,?_⟩
  · intro x hx
    unfold label
    split
    · omega
    · exact Nat.lt_succ_of_lt (small x (chosen x hx (by assumption)))
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
  · apply mgPaintMono (col i lt) _ le_rfl
    intro x hx
    obtain ⟨h,m⟩ := mem_filter.mp hx
    have out : x ∉ A := by
      intro a
      simp only [label,ite_eq_left a] at m
      omega
    exact mem_filter.mpr ⟨chosen x h out,by simpa [label,out] using m⟩
  apply mgPaintMono left _ le_rfl
  intro x hx
  obtain ⟨h,m⟩ := mem_filter.mp hx
  by_contra out
  rw [show label x = f x by simp [label,out]] at m
  exact (small x (chosen x h out)).ne (m.trans eq)

theorem mgJoin {V : Vert} {G : Dig} {q r k a : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (fit : k ≤ a^q) (pack : mgPack V G q r k) :
    mgPaint V G q (q*(r+1)*a) := by
  obtain ⟨f,small,col⟩ := pack
  unfold mgPaint at col
  choose! C good using col
  let label (x : ℕ) : Fin k := ⟨f x % k,Nat.mod_lt _ hk⟩
  have val (x) (hx : x ∈ V) : (label x).val = f x := Nat.mod_eq_of_lt (small x hx)
  let D : Paint (q+1) := fun x y => C (f x) x y
  have localCap (b d p) (hp : pathOn V (hue G D b) d p)
      (eq : ∀ j ≤ d, label (p j) = label (p 0)) : d ≤ r := by
    have same (j) (hj : j ≤ d) : f (p j) = f (p 0) := by
      rw [← val _ (hp.1 j hj),eq _ hj,val _ (hp.1 _ (Nat.zero_le d))]
    apply good _ (small _ (hp.1 0 (Nat.zero_le d))) b d p
    refine ⟨fun i hi => mem_filter.mpr ⟨hp.1 _ hi,same _ hi⟩,hp.2.1,?_⟩
    intro i hi
    obtain ⟨e,c⟩ := hp.2.2 i hi
    exact ⟨e,by simpa only [D,same i hi.le] using c⟩
  obtain ⟨E,_,short⟩ := liftClasses hk hq label D localCap
  have root : ceilRoot q k ≤ a := Nat.sInf_le (s:={x : ℕ | k ≤ x^q}) fit
  exact ⟨E,fun b d p hp => (short b d p hp).trans (Nat.mul_le_mul_left _ root)⟩

-- Acyclic classes use all q+1 digits, since every arc points forward.
theorem mgAcyclic {V : Vert} {G : Dig} {q R : ℕ}
    (hr : 1 ≤ R) (acy : acyclic V G) (sz : V.card ≤ R^(q+1)) : mgPaint V G q R := by
  have short : cap V G (R^(q+1)-1) := by
    intro d p hp
    have le := card_le_card_of_injOn (s:=range (d+1)) (t:=V) p
      (fun i hi => hp.1 i (Nat.le_of_lt_succ (mem_range.mp hi))) (by
        intro i hi j hj e
        have l := mem_range.mp hi
        have u := mem_range.mp hj
        rcases lt_trichotomy i j with t|t|t
        · exact (hp.2.1 i j t (by omega) e).elim
        · exact t
        exact (hp.2.1 j i t (by omega) e.symm).elim)
    rw [card_range] at le
    omega
  obtain ⟨h,rise⟩ := heights acy short
  obtain ⟨f,lift⟩ := digitsOf (q+1) hr
  have lift' (x y) (e : h x < h y) : ∃ b, f (h x).val b < f (h y).val b :=
    lift _ _ e ((h y).isLt.trans_le (Nat.sub_add_cancel (show 0 < R^(q+1) by positivity)).le)
  let C : Paint (q+1) := fun x y => if e : h x < h y then (lift' x y e).choose else 0
  refine ⟨C,?_⟩
  intro b
  let key (x) := (f (h x).val b).val
  rw [← mul_one R]
  apply everyBlock (r:=0) key (fun _ _ => (f _ _).isLt)
  intro p hp
  obtain ⟨e,col⟩ := hp.2.2 0 (by decide)
  have lt := rise _ (hp.1 _ (by decide)) _ (hp.1 _ le_rfl) e
  unfold key
  rw [← col]
  simp only [C,dite_eq_left lt]
  exact (lift' _ _ lt).choose_spec

theorem mgPeel {V : Vert} {G : Dig} {q R k b : ℕ} (hr : 1 ≤ R)
    (size : V.card ≤ k*R^(q+1))
    (large : ∀ W ⊆ V, b ≤ W.card → acSize W G (R^(q+1))) :
    ∃ U ⊆ V, U.card ≤ b ∧ mgPack (V \ U) G q R k := by
  induction k generalizing V with
  | zero =>
    rw [zero_mul] at size
    exact ⟨V,Subset.rfl,by omega,mgEmpty (by simp)⟩
  | succ k ih =>
    by_cases sm : V.card ≤ b
    · exact ⟨V,Subset.rfl,sm,mgEmpty (by simp)⟩
    obtain ⟨A,av,ca,hA⟩ := large V Subset.rfl (by omega)
    obtain ⟨B,ba,cb⟩ := exists_subset_card_eq ca
    have bv := ba.trans av
    have sz : (V \ B).card ≤ k*R^(q+1) := by
      rw [card_sdiff_of_subset bv,cb]
      rw [Nat.succ_mul] at size
      omega
    obtain ⟨U,ub,uc,pack⟩ := ih sz (fun _ sub => large _ (sub.trans sdiff_subset))
    have ac : acyclic B G := by
      obtain ⟨f,hf⟩ := hA
      exact ⟨f,fun x hx y hy => hf x (ba hx) y (ba hy)⟩
    refine ⟨U,ub.trans sdiff_subset,uc,mgCombine ?_ (mgAcyclic hr ac cb.le) pack⟩
    intro x hx
    obtain ⟨inV,out⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inV,h⟩,out⟩)

theorem mgOneScale {V : Vert} {G : Dig} {q M S R b : ℕ}
    (hq : 1 ≤ q) (hs : 1 ≤ S) (hr : 1 ≤ R)
    (cost : S*R ≤ 3*M) (size : V.card ≤ S^q*R^(q+1))
    (large : ∀ W ⊆ V, b ≤ W.card → acSize W G (R^(q+1))) :
    ∃ U ⊆ V, U.card ≤ b ∧ mgPaint (V \ U) G q (6*q*M) := by
  obtain ⟨U,uv,cu,pack⟩ := mgPeel hr size large
  have col := mgJoin hq (show 0 < S^q by positivity) (le_rfl : S^q ≤ S^q) pack
  refine ⟨U,uv,cu,mgPaintMono col Subset.rfl ?_⟩
  calc
    q*(R+1)*S ≤ q*(2*R)*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2*q*(S*R) := by ring
    _ ≤ 2*q*(3*M) := Nat.mul_le_mul_left _ cost
    _ = 6*q*M := by ring

-- On each successive scale leave at most half the former budget
-- of vertices to the smaller scales. The final remainder has size ≤ N.
theorem mgScales {V : Vert} {G : Dig} {q M N h : ℕ} (hq : 1 ≤ q)
    (size : V.card ≤ 2*N*2^h)
    (block : ∀ s : ℕ, 1 ≤ s → s ≤ 2^h → ∃ S R : ℕ, 1 ≤ S ∧ 1 ≤ R ∧
      S*R ≤ 3*M ∧ 2*N*s ≤ S^q*R^(q+1) ∧
      ∀ W ⊆ V, N*s ≤ W.card → acSize W G (R^(q+1))) :
    ∃ U ⊆ V, U.card ≤ N ∧ mgPack (V \ U) G q (6*q*M) (h+1) := by
  induction h generalizing V with
  | zero =>
    obtain ⟨S,R,hs,hr,cost,sz,large⟩ := block 1 le_rfl (by simp)
    obtain ⟨U,uv,cu,col⟩ := mgOneScale hq hs hr cost ((by simpa using size :
      V.card ≤ 2*N*1).trans sz) large
    exact ⟨U,uv,by simpa using cu,mgCombine (A:=V \ U) (B:=∅) subset_union_left col
      (mgEmpty rfl)⟩
  | succ h ih =>
    obtain ⟨S,R,hs,hr,cost,sz,large⟩ := block (2^(h+1))
      (show 0 < (2:ℕ)^(h+1) by positivity) le_rfl
    obtain ⟨A,av,ca,col⟩ := mgOneScale hq hs hr cost (size.trans sz) large
    rw [show N*2^(h+1) = 2*N*2^h by ring] at ca
    have pow : (2:ℕ)^h ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    obtain ⟨U,ua,cu,pack⟩ := ih ca (by
      intro s hs le
      obtain ⟨S',R',hS,hR,c,z,t⟩ := block s hs (le.trans pow)
      exact ⟨S',R',hS,hR,c,z,fun W wa => t _ (wa.trans av)⟩)
    refine ⟨U,ua.trans av,cu,mgCombine ?_ col pack⟩
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,out⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,h⟩)

-- For the last two unions use two colours on the crossing arcs, one
-- in each direction. A monochromatic path can cross only once.
theorem mgPair {V A : Vert} {G : Dig} {q r : ℕ} (hq : 1 ≤ q)
    (left : mgPaint A G q r) (right : mgPaint (V \ A) G q r) :
    mgPaint V G q (2*(r+1)) := by
  obtain ⟨C,c⟩ := left
  obtain ⟨D,d⟩ := right
  let z : Fin (q+1) := ⟨0,by omega⟩
  let o : Fin (q+1) := ⟨1,by omega⟩
  have ne : z ≠ o := fun e => by have eq := congrArg Fin.val e; exact Nat.zero_ne_one eq
  let E : Paint (q+1) := fun x y =>
    if x ∈ A then (if y ∈ A then C x y else z) else (if y ∈ A then o else D x y)
  refine ⟨E,?_⟩
  intro b
  let key (x : ℕ) : ℕ := if b = z then (if x ∈ A then 0 else 1) else
    (if x ∈ A then 1 else 0)
  have mono (x) (_ : x ∈ V) (y) (_ : y ∈ V) (e : hue G E b x y) : key x ≤ key y := by
    unfold key
    rw [← e.2]
    by_cases a : x ∈ A <;> by_cases u : y ∈ A <;> simp [E,a,u,ne.symm]
  apply everyBlock key (fun x _ => by unfold key; split <;> split <;> omega)
  intro p hp
  by_contra! down
  have same (i) (hi : i ≤ r+1) : p i ∈ A ↔ p 0 ∈ A := by
    have eq : key (p i) = key (p 0) := le_antisymm ((traceMono hp mono hi le_rfl).trans down)
      (traceMono hp mono (Nat.zero_le i) hi)
    by_cases a : p i ∈ A <;> by_cases u : p 0 ∈ A <;> by_cases y : b = z <;>
      simp [key,a,u,y] at eq ⊢
  by_cases h : p 0 ∈ A
  · apply (Nat.not_succ_le_self r)
    apply c b _ p
    refine ⟨fun i hi => (same i hi).mpr h,hp.2.1,?_⟩
    intro i hi
    have ar := hp.2.2 i hi
    exact ⟨ar.1,by simpa [E,(same i hi.le).mpr h,(same (i+1) hi).mpr h] using ar.2⟩
  have out (i) (hi : i ≤ r+1) := mt (same i hi).mp h
  apply (Nat.not_succ_le_self r)
  apply d b _ p
  refine ⟨fun i hi => mem_sdiff.mpr ⟨hp.1 i hi,out i hi⟩,hp.2.1,?_⟩
  intro i hi
  have ar := hp.2.2 i hi
  exact ⟨ar.1,by simpa [E,out i hi.le,out (i+1) hi] using ar.2⟩

theorem mgAssembly {q M P h n : ℕ} {V : Vert} {G : Dig}
    (hq : 1 ≤ q) (hM : 1 ≤ M) (hP : 1 ≤ P) (hh : h+1 ≤ P^q)
    (hn : 128*(q+1)^2*M*P < n) (ori : oriented V G) (forced : arrow V G (q+1) n)
    (he : (arcs V G).card ≤ ((M*P)^q)^2 * 2^h)
    (hblock : ∀ s : ℕ, 1 ≤ s → s ≤ 2^h → ∃ S R : ℕ, 1 ≤ S ∧ 1 ≤ R ∧
      S*R ≤ 3*M ∧ 2*(M*P)^q*s ≤ S^q*R^(q+1) ∧
      ∀ W ⊆ V, (M*P)^q*s ≤ W.card → acSize W G (R^(q+1))) : False := by
  have hN : 0 < (M*P)^q := by positivity
  obtain ⟨W,wv,cw,low⟩ := mgLow ori hN he
  obtain ⟨U,uw,cu,pack⟩ := mgScales (M:=M) hq cw (by
    intro s hs le
    obtain ⟨S,R,u,v,c,z,t⟩ := hblock s hs le
    exact ⟨S,R,u,v,c,z,fun A aw => t _ (aw.trans wv)⟩)
  let R := q*(6*q*M+1)*P
  have main : mgPaint (W \ U) G q R := mgJoin hq (by omega) hh pack
  have colour (A : Vert) (a : proper A G ((M*P)^q)) : mgPaint A G q R := by
    have col := prove_claim_12 _ _ hN hq A G a
    have r : ceilRoot q ((M*P)^q) ≤ M*P := Nat.sInf_le
      (s:={x : ℕ | (M*P)^q ≤ x^q}) (le_rfl : (M*P)^q ≤ (M*P)^q)
    apply mgPaintMono col Subset.rfl
    calc
      _ ≤ q*(M*P) := Nat.mul_le_mul_left _ r
      _ = q*M*P := (mul_assoc _ _ _).symm
      _ ≤ R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right M (show 1 ≤ 6*q by omega)
        omega))
  have tail := colour U (mgProperSmall (orientedSub ori (uw.trans wv)) hN cu)
  have joined := mgPair hq tail main
  obtain ⟨C,c⟩ := mgPair hq joined (mgPaintMono (colour _ low) Subset.rfl (by omega))
  obtain ⟨b,d,bd,p,hp⟩ := forced C
  have upper := bd.trans (c b d p hp)
  have extra : 1 ≤ M*P := Nat.mul_pos hM hP
  have cost : 2*(2*(R+1)+1) ≤ 128*(q+1)^2*M*P := by
    unfold R
    nlinarith only [extra,Nat.mul_le_mul_left q (Nat.mul_le_mul_right P hM),
      Nat.zero_le (q^2*M*P),Nat.zero_le (q*M*P)]
  exact hn.not_ge (upper.trans cost)

open Finset Filter
open scoped Classical

-- At phase s the block height is s * P^q. The largest blocks
-- occur at s = 2^h. The number of phases is h + 1.
def mgC (q : ℕ) := 256*(q+1)^2
def mgFactor (q : ℕ) := 4*(q+1)*(40+mgC q)*(2^q)^(q+2)
def mgCost (q h : ℕ) := mgFactor q * (2^h)^q * (h+1)^(q+2)
def mgA (q B H : ℕ) := (B*H)^(q+1)
def mgK (q B H : ℕ) := 32*H^q*B^(q+1)

theorem mgRound (q h : ℕ) (hq : 1 ≤ q) :
    ∃ P : ℕ, 1 ≤ P ∧ h+1 ≤ P^q ∧ P^q ≤ 2^q*(h+1) := by
  let S := {p : ℕ | h+1 ≤ p^q}
  let P := sInf S
  have lb : h+1 ≤ P^q := Nat.sInf_mem (s:=S) ⟨h+1,Nat.le_pow hq⟩
  have pos : 1 ≤ P := by
    by_contra! h0
    rw [show P = 0 by omega,zero_pow (by omega)] at lb
    omega
  refine ⟨P,pos,lb,?_⟩
  by_cases h1 : P = 1
  · rw [h1,one_pow]; exact Nat.succ_le_of_lt (by positivity)
  have prev : (P-1)^q < h+1 := by
    by_contra! e
    have : P ≤ P-1 := Nat.sInf_le (s:=S) e
    omega
  calc
    _ ≤ (2*(P-1))^q := Nat.pow_le_pow_left (by omega) q
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ prev.le

theorem mgCostLarge (q h : ℕ) (hq : 1 ≤ q) : 2^(h+1) ≤ mgCost q h := by
  have f : 2 ≤ mgFactor q := by
    unfold mgFactor
    calc
      2 ≤ 4*(q+1)*(40+mgC q) := by nlinarith [Nat.zero_le (mgC q)]
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  rw [pow_succ',mgCost]
  exact (Nat.mul_le_mul f (Nat.le_pow hq)).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem mgScale (q n : ℕ) (hq : 1 ≤ q) (hn : 2^(mgCost q 0) ≤ n) :
    ∃ h : ℕ, 2^(mgCost q h) ≤ n ∧ n < 2^(mgCost q (h+1)) := by
  let Q (i : ℕ) := 2^(mgCost q i) ≤ n
  let h := Nat.findGreatest Q n
  have h₀ : Q h := Nat.findGreatest_spec (P:=Q) (Nat.zero_le n) hn
  have h₁ : h+1 ≤ n := calc
    h+1 ≤ 2^(h+1) := Nat.lt_two_pow_self.le
    _ ≤ mgCost q h := mgCostLarge q h hq
    _ ≤ 2^(mgCost q h) := Nat.lt_two_pow_self.le
    _ ≤ n := h₀
  exact ⟨h,h₀,lt_of_not_ge (Nat.findGreatest_is_greatest (P:=Q) (Nat.lt_succ_self _) h₁)⟩

theorem mgFit (q P h : ℕ) (hq : 1 ≤ q) (hp : 1 ≤ P)
    (hlo : h+1 ≤ P^q) (hhi : P^q ≤ 2^q*(h+1)) :
    let B := P^q
    let H := 2^h
    (2*(mgA q B H+1))^(mgK q B H+4) * (mgC q*P) ≤ 2^(mgCost q h) := by
  let B := P^q
  let H := 2^h
  let A := mgA q B H
  let K := mgK q B H
  let D := 2*(A+1)
  have bpos : 0 < B := by unfold B; positivity
  have hpos : 0 < H := by unfold H; positivity
  have apos : 0 < A := by unfold A mgA; positivity
  have dpos : 2 ≤ D := by unfold D; omega
  have ph : P ≤ D := calc
    P ≤ B := Nat.le_pow hq
    _ ≤ B*H := Nat.le_mul_of_pos_right _ hpos
    _ ≤ A := Nat.le_pow (Nat.succ_pos _)
    _ ≤ D := by unfold D; omega
  have cd : mgC q ≤ D^(mgC q) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left dpos _)
  have base : D ≤ 2^(4*(q+1)*B) := by
    have bh : B*H ≤ 2^(2*B) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_right (by decide) (show h ≤ B by unfold B; omega))
    calc
      D ≤ 4*A := by unfold D; omega
      _ ≤ 2^2 * (2^(2*B))^(q+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bh _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
  have height : K + 4 + (mgC q + 1) ≤ (40+mgC q) * (H^q * B^(q+1)) := by
    have z : 1 ≤ H^q*B^(q+1) := Nat.succ_le_of_lt (by positivity)
    unfold K mgK
    nlinarith [Nat.mul_le_mul_left (mgC q) z]
  change D^(K+4) * (mgC q*P) ≤ _
  calc
    _ ≤ D^(K+4) * (D^(mgC q)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul cd ph)
    _ = D^(K+4+(mgC q+1)) := by rw [pow_add D (K+4),pow_succ D (mgC q)]
    _ ≤ (2^(4*(q+1)*B))^(K+4+(mgC q+1)) := Nat.pow_le_pow_left base _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ 4*(q+1)*B * ((40+mgC q) * (H^q * B^(q+1))) := Nat.mul_le_mul_left _ height
        _ = 4*(q+1)*(40+mgC q)*H^q * B^(q+2) := by ring
        _ ≤ 4*(q+1)*(40+mgC q)*H^q * (2^q*(h+1))^(q+2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)
        _ = mgCost q h := by rw [mul_pow]; unfold mgCost mgFactor H; ring

theorem mgChoices (q h n : ℕ) (hq : 1 ≤ q) (hn : 2^mgCost q h ≤ n) :
    ∃ M P : ℕ, 1 ≤ M ∧ 1 ≤ P ∧ h+1 ≤ P^q ∧
      (2*(mgA q (P^q) (2^h)+1))^(mgK q (P^q) (2^h)+4) ≤ M ∧
      128*(q+1)^2*M*P < n ∧ n ≤ (2*mgC q)*(M*P) := by
  obtain ⟨P,hp,h₁,h₂⟩ := mgRound q h hq
  let M := n / (mgC q*P)
  have hc : 0 < mgC q * P := by unfold mgC; positivity
  have hM : (2*(mgA q (P^q) (2^h)+1))^(mgK q (P^q) (2^h)+4) ≤ M :=
    (Nat.le_div_iff_mul_le hc).mpr ((mgFit q P h hq hp h₁ h₂).trans hn)
  have hmp : 1 ≤ M := Nat.succ_le_of_lt (lt_of_lt_of_le (by positivity) hM)
  refine ⟨M,P,hmp,hp,h₁,hM,?_,?_⟩
  · have hi : M*(mgC q*P) ≤ n := Nat.div_mul_le_self _ _
    apply lt_of_lt_of_le _ hi
    unfold mgC
    nlinarith only [show 0 < (q+1)^2*M*P by positivity]
  calc
    n ≤ mgC q*P*(M+1) := (Nat.lt_mul_div_succ n hc).le
    _ ≤ mgC q*P*(2*M) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

-- Sparse extraction is only needed while the vertex count is
-- at least N*s and the block height is R = B*s.
theorem mgBlockBound {q B H s N e v : ℕ} (hq : 1 ≤ q) (hs : s ≤ H)
    (he : e ≤ N^2*H) (hv : N*s ≤ v) :
    32 * e * (B*s)^(q+1) ≤ v^2 * mgK q B H := by
  have split : H*s^(q+1) ≤ s^2*H^q := by
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, q = t+1 := ⟨q-1,by omega⟩
    calc
      H*s^(t+1+1) = H*s^2*s^t := by ring
      _ ≤ H*s^2*H^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = _ := by ring
  calc
    _ ≤ 32*(N^2*H)*(B*s)^(q+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = 32*N^2*B^(q+1)*(H*s^(q+1)) := by rw [mul_pow]; ring
    _ ≤ 32*N^2*B^(q+1)*(s^2*H^q) := Nat.mul_le_mul_left _ split
    _ = (N*s)^2 * mgK q B H := by unfold mgK; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)

theorem mgCapacity {q M P s : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ P) (hs : 1 ≤ s)
    (hm : P^q*s ≤ M) :
    ∃ S : ℕ, 1 ≤ S ∧ S*(P^q*s) ≤ 3*M ∧
      2*(M*P)^q*s ≤ S^q*(P^q*s)^(q+1) := by
  let R := P^q*s
  let S := 2*M/R+1
  have hr : 0 < R := by unfold R; positivity
  have lower : 2*M < S*R := by rw [mul_comm S R]; exact Nat.lt_mul_div_succ _ hr
  have upper : S*R ≤ 3*M := by
    unfold S
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*M) R
    change R ≤ M at hm
    omega
  refine ⟨S, Nat.succ_pos _,upper,?_⟩
  calc
    2*(M*P)^q*s = (2*M^q)*R := by unfold R; rw [mul_pow]; ring
    _ ≤ (2^q*M^q)*R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_pow hq))
    _ = (2*M)^q*R := by rw [mul_pow]
    _ ≤ (S*R)^q*R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lower.le _)
    _ = S^q*R^(q+1) := by rw [mul_pow,pow_succ,mul_assoc]

theorem mgBlocks {q M P h : ℕ} {V : Vert} {G : Dig}
    (hq : 1 ≤ q) (hp : 1 ≤ P)
    (fit : (2*(mgA q (P^q) (2^h)+1))^(mgK q (P^q) (2^h)+4) ≤ M)
    (ori : oriented V G) (he : (arcs V G).card ≤ ((M*P)^q)^2 * 2^h) :
    ∀ s : ℕ, 1 ≤ s → s ≤ 2^h → ∃ S R : ℕ, 1 ≤ S ∧ 1 ≤ R ∧ S*R ≤ 3*M ∧
      2*(M*P)^q*s ≤ S^q*R^(q+1) ∧ ∀ W ⊆ V, (M*P)^q*s ≤ W.card → acSize W G (R^(q+1)) := by
  intro s hs hs'
  let R := P^q*s
  let A := mgA q (P^q) (2^h)
  let K := mgK q (P^q) (2^h)
  have hr : 1 ≤ R := by unfold R; exact Nat.succ_le_of_lt (by positivity)
  have ha : R^(q+1) ≤ A := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs') _
  have hm : R ≤ M := calc
    R ≤ R^(q+1) := Nat.le_pow (by omega)
    _ ≤ A := ha
    _ ≤ 2*(A+1) := by omega
    _ ≤ (2*(A+1))^(K+4) := Nat.le_pow (by omega)
    _ ≤ M := fit
  obtain ⟨S,hS,h₁,h₂⟩ := mgCapacity hq hp hs hm
  refine ⟨S,R,hS,hr,h₁,h₂,?_⟩
  intro W hw hw'
  have ew : (arcs W G).card ≤ ((M*P)^q)^2 * 2^h := by
    refine (card_le_card ?_).trans he
    intro e he'
    obtain ⟨hh,hh'⟩ := mem_filter.mp he'
    obtain ⟨hu,hv⟩ := mem_product.mp hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hw hu, hw hv⟩,hh'⟩
  apply mgSparse (k:=K) (fun x hx y hy => ori x (hw hx) y (hw hy))
    (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by unfold K mgK; positivity))
  · calc
      _ ≤ (2*(A+1))^(K+4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ M := fit
      _ ≤ M*P := Nat.le_mul_of_pos_right _ hp
      _ ≤ (M*P)^q := Nat.le_pow hq
      _ ≤ (M*P)^q*s := Nat.le_mul_of_pos_right _ hs
      _ ≤ W.card := hw'
  exact mgBlockBound hq hs' ew hw'

-- The maximal admissible scale h gives both bounds needed on
-- the logarithms. No asymptotic estimate with a varying q is used.
def mgBase (q : ℕ) := mgFactor q * 2^q * 2^(q+2)

theorem mgCostUpper (q h : ℕ) :
    mgCost q (h+1) ≤ mgBase q * (2^h)^q * (h+1)^(q+2) := by
  calc
    _ ≤ mgFactor q*(2^(h+1))^q * (2*(h+1))^(q+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by
      rw [pow_succ 2 h,mul_pow,mul_pow]
      unfold mgBase
      ring

theorem mgLogPow (t : ℕ) : lg ((2:ℝ)^t) = t := by
  unfold lg
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem mgEstimate (q h n : ℕ) (hq : 1 ≤ q)
    (lo : 2^(mgCost q h) ≤ n) (hi : n < 2^(mgCost q (h+1))) :
    0 < lg (lg n) ∧
    lg n ^ (1/(q:ℝ)) ≤ (mgBase q : ℝ)^(1/(q:ℝ)) * ((2^h:ℕ):ℝ) *
        lg (lg n) ^ (((q:ℝ)+2)/q) := by
  have posn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) lo)
  have lower : (2:ℝ)^(h+1) ≤ lg n := by
    have e : lg ((2:ℝ)^mgCost q h) ≤ lg n :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast lo)
    rw [mgLogPow] at e
    exact (show (2:ℝ)^(h+1) ≤ mgCost q h by exact_mod_cast mgCostLarge q h hq).trans e
  have lgpos : 0 < lg n := lt_of_lt_of_le (by positivity) lower
  have lab : ((h+1:ℕ):ℝ) ≤ lg (lg n) := by
    rw [← mgLogPow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) lower
  have lpos : 0 < lg (lg n) := lt_of_lt_of_le (by positivity) lab
  have upper : lg n ≤ (mgBase q:ℝ) * ((2^h:ℕ):ℝ)^q * lg (lg n)^(q+2) := by
    calc
      lg n ≤ lg ((2:ℝ)^mgCost q (h+1)) :=
        Real.logb_le_logb_of_le (by norm_num) posn (by exact_mod_cast hi.le)
      _ = (mgCost q (h+1) : ℝ) := mgLogPow _
      _ ≤ (mgBase q:ℝ) * ((2^h:ℕ):ℝ)^q * ((h+1:ℕ):ℝ)^(q+2) := by
        exact_mod_cast mgCostUpper q h
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lab _) (by positivity)
  refine ⟨lpos, (Real.rpow_le_rpow lgpos.le upper (show (0:ℝ) ≤ 1/q by positivity)).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega),
      ← Real.rpow_natCast_mul lpos.le]
  push_cast
  rw [div_eq_mul_inv]

noncomputable def mgDen (q : ℕ) : ℝ :=
  ((2*mgC q:ℕ):ℝ)^(2*q) * (mgBase q:ℝ)^(1/(q:ℝ))

theorem mgDenPos (q : ℕ) : 0 < mgDen q := by
  unfold mgDen mgBase mgFactor mgC
  positivity

theorem mgComparison (q h n M P : ℕ) (hq : 1 ≤ q)
    (lo : 2^(mgCost q h) ≤ n) (hi : n < 2^(mgCost q (h+1)))
    (hm : n ≤ (2*mgC q)*(M*P)) :
    (mgDen q)⁻¹ * (n:ℝ)^(2*q) * lg n ^ (1/(q:ℝ)) / lg (lg n) ^ (((q:ℝ)+2)/q)
      ≤ ((((M*P)^q)^2 * 2^h:ℕ):ℝ) := by
  obtain ⟨lp,est⟩ := mgEstimate q h n hq lo hi
  have pn : (n:ℝ)^(2*q) ≤ ((2*mgC q:ℕ):ℝ)^(2*q) * ((((M*P)^q)^2:ℕ):ℝ) := by
    have p := Nat.pow_le_pow_left hm (2*q)
    rw [mul_pow, mul_comm 2 q, pow_mul (M*P), mul_comm q 2] at p
    exact_mod_cast p
  rw [div_le_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ (mgDenPos q)]
  have one : 1 ≤ n := Nat.succ_le_of_lt (lt_of_lt_of_le (by positivity) lo)
  have nl : 0 ≤ lg n := Real.logb_nonneg (by norm_num) (by exact_mod_cast one)
  apply (mul_le_mul pn est (by positivity) (by positivity)).trans_eq
  unfold mgDen
  rw [Nat.cast_mul (((M*P)^q)^2)]
  ring

theorem mgFinish
    (assemble : ∀ {q M P h n : ℕ} {V : Vert} {G : Dig}, 1 ≤ q → 1 ≤ M → 1 ≤ P →
      h+1 ≤ P^q → 128*(q+1)^2*M*P < n → oriented V G → arrow V G (q+1) n →
      (arcs V G).card ≤ ((M*P)^q)^2 * 2^h →
      (∀ s : ℕ, 1 ≤ s → s ≤ 2^h → ∃ S R : ℕ, 1 ≤ S ∧ 1 ≤ R ∧ S*R ≤ 3*M ∧
        2*(M*P)^q*s ≤ S^q*R^(q+1) ∧
        ∀ W ⊆ V, (M*P)^q*s ≤ W.card → acSize W G (R^(q+1))) → False) :
    Audit.A7975.claim_1 := by
  intro q hq
  refine ⟨(mgDen q)⁻¹, inv_pos.mpr (mgDenPos q), ?_⟩
  filter_upwards [eventually_ge_atTop (2^(mgCost q 0))] with n hn
  intro V G ori forced
  obtain ⟨h,lo,hi⟩ := mgScale q n hq hn
  obtain ⟨M,P,hm,hp,levels,fit,capN,large⟩ := mgChoices q h n hq lo
  refine (mgComparison q h n M P hq lo hi large).trans ?_
  have many : ((M*P)^q)^2 * 2^h < (arcs V G).card := by
    by_contra! he
    exact assemble hq hm hp levels capN ori forced he (mgBlocks hq hp fit ori he)
  exact_mod_cast many.le

-- [REPAIR] Proof only. The unrestricted sparse estimate in Lemma 3.3 fails at very small density. Use mgSparse with an explicit block-size cap, verifying its two size conditions separately in every phase. Theorem 1 retains all fixed integers q ≥ 1, including q = 1.
theorem prove_claim_1 : Audit.A7975.claim_1 := mgFinish mgAssembly

end Sub.S11135
