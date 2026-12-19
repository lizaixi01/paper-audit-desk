import Mathlib
import Audit.A2379

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8248

open Audit.A2379

open Finset hiding choose

private lemma factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold factorial at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      Nat.factorial_succ,mul_comm]

private lemma choose_eq (n k : ℕ) : choose n k = n.choose k := by
  unfold choose
  split
  next h => exact (Nat.choose_eq_zero_of_lt h).symm
  next h => simp only [factorial_eq,Nat.choose_eq_factorial_div_factorial (le_of_not_gt h)]

private def shape : ℕ → List ℕ → Prop
  | _, [] => True
  | m, r::p => 0 < r ∧ r ≤ m ∧ shape r p

private lemma mem_shapes (l m : ℕ) (p : List ℕ) :
    p ∈ shapes l m ↔ shape m p ∧ p.length = l := by
  induction l generalizing m p with
  | zero => cases p <;> simp [shapes,shape]
  | succ l ih =>
    simp only [shapes,List.mem_flatten,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,hm⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hs,hl⟩ := (ih _ _).mp ht
      exact ⟨⟨by omega,by omega,hs⟩,by simp [hl]⟩
    · rintro ⟨hs,hl⟩
      cases p with
      | nil => simp at hl
      | cons r t =>
        obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := by
          have : 0 < r := hs.1
          exact ⟨r-1,by omega⟩
        exact ⟨_,⟨k,hs.2.1,rfl⟩,List.mem_map.mpr ⟨t,(ih _ _).mpr ⟨hs.2.2,by simpa using hl⟩,rfl⟩⟩

private lemma shapes_nodup (l m : ℕ) : (shapes l m).Nodup := by
  induction l generalizing m with
  | zero => simp [shapes]
  | succ l ih =>
    rw [shapes,List.nodup_flatten,List.pairwise_map]
    constructor
    · intro L h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (ih _).map (fun _ _ he => (List.cons.inj he).2)
    apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ hij
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,_,he⟩ := List.mem_map.mp hq
    exact hij (Nat.succ.inj (List.cons.inj he).1).symm

private lemma entries {m : ℕ} {p : List ℕ} (hp : shape m p) :
    ∀ a ∈ p, a ≤ m := by
  induction p generalizing m with
  | nil => simp
  | cons r p ih =>
    intro a ha
    rw [List.mem_cons] at ha
    exact ha.elim (fun h => h.symm ▸ hp.2.1) (fun h => (ih hp.2.2 _ h).trans hp.2.1)

-- β is the set of first-column hook lengths.
private def beta : List ℕ → Finset ℕ
  | [] => ∅
  | r::p => insert (r+p.length) (beta p)

private lemma beta_info {m : ℕ} {p : List ℕ} (h : shape m p) :
    (beta p).card = p.length ∧ 0 ∉ beta p ∧ ∀ b ∈ beta p, b < m + p.length := by
  induction p generalizing m with
  | nil => simp [beta]
  | cons r p ih =>
    obtain ⟨hc,hz,hb⟩ := ih h.2.2
    have hr := h.1
    have hm := h.2.1
    have hn : r+p.length ∉ beta p := fun he => lt_irrefl _ (hb _ he)
    rw [beta,card_insert_of_notMem hn,hc,List.length_cons,mem_insert]
    refine ⟨rfl,not_or.mpr ⟨by omega,hz⟩,?_⟩
    intro b h'
    rcases mem_insert.mp h' with rfl | he
    · omega
    have := hb _ he
    omega

private lemma same_shape {m : ℕ} {p q : List ℕ} (hp : shape m p) (hq : shape m q)
    (hl : p.length = q.length) (hb : beta p = beta q) : p = q := by
  induction p generalizing m q with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x p ih =>
    cases q with
    | nil => simp at hl
    | cons y q =>
      have h1 := (beta_info hp.2.2).2.2
      have h2 := (beta_info hq.2.2).2.2
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [beta,beta] at hb
      have hx : x+p.length ∈ insert (y+q.length) (beta q) := hb ▸ mem_insert_self _ _
      have hy : y+q.length ∈ insert (x+p.length) (beta p) := hb.symm ▸ mem_insert_self _ _
      have he : x = y := by
        rcases mem_insert.mp hx with e|h
        · omega
        rcases mem_insert.mp hy with e|h'
        · omega
        have := h2 _ h
        have := h1 _ h'
        omega
      subst y
      have hne1 : x+p.length ∉ beta p := fun h => lt_irrefl _ (h1 _ h)
      have hne2 : x+q.length ∉ beta q := fun h => lt_irrefl _ (h2 _ h)
      rw [hl] at hb hne1
      have hs := congrArg (fun s => s.erase (x+q.length)) hb
      simp only [erase_insert hne1,erase_insert hne2] at hs
      exact congrArg (x::·) (ih hp.2.2 hq.2.2 hl hs)

private lemma make_shape {l m : ℕ} {B : Finset ℕ} (hc : B.card = l) (hz : 0 ∉ B)
    (hu : ∀ b ∈ B, b < m+l) :
    ∃ p, shape m p ∧ p.length = l ∧ beta p = B := by
  induction l generalizing m B with
  | zero => exact ⟨[],trivial,rfl,(card_eq_zero.mp hc).symm⟩
  | succ l ih =>
    have hn : B.Nonempty := card_pos.mp (by omega)
    let b := B.max' hn
    have hb : b ∈ B := B.max'_mem _
    have hl : l < b := by
      have hsub : insert 0 B ⊆ range (b+1) := by
        intro v hv
        rw [mem_range]
        rcases mem_insert.mp hv with rfl | h
        · omega
        exact Nat.lt_succ_of_le (B.le_max' v h)
      have h := card_le_card hsub
      rw [card_insert_of_notMem hz,hc,card_range] at h
      omega
    have hcard : (B.erase b).card = l := by rw [card_erase_of_mem hb,hc]; omega
    have he : ∀ v ∈ B.erase b, v < b-l+l := by
      intro v hv
      obtain ⟨hne,h⟩ := mem_erase.mp hv
      have hle : v ≤ b := B.le_max' v h
      omega
    obtain ⟨p,hp,hpl,hB⟩ := ih hcard (fun h => hz (mem_erase.mp h).2) he
    have := hu b hb
    refine ⟨(b-l)::p,⟨by omega,by omega,hp⟩,by simp [hpl],?_⟩
    rw [beta,hpl,Nat.sub_add_cancel hl.le,hB,insert_erase hb]

private def skipAt (p : List ℕ) (j : ℕ) :=
  j + (p.filter (fun x => x ≤ j)).length

private lemma core_cons (t r : ℕ) (p : List ℕ) :
    core t (r::p) = true ↔
      (∀ j < r, ((r-j)+(p.filter fun x => j < x).length)%t ≠ 0) ∧ core t p = true := by
  simp [core,List.zipIdx_cons,List.zipIdx_succ,List.all_map,Function.comp_def]

private lemma hook_diff (r : ℕ) (p : List ℕ) {j : ℕ} (hj : j < r) :
    r-j+(p.filter fun x => j < x).length = r+p.length-skipAt p j := by
  have h : (p.filter (fun x => j < x)).length + (p.filter (fun x => x ≤ j)).length =
      p.length := by
    induction p with
    | nil => rfl
    | cons x p ih =>
      by_cases hx : x ≤ j
      · simp [hx,not_lt_of_ge hx]
        omega
      · simp [hx,lt_of_not_ge hx]
        omega
  unfold skipAt
  omega

private lemma skip_lt (p : List ℕ) {j r : ℕ} (h : j < r) :
    skipAt p j < r+p.length :=
  Nat.add_lt_add_of_lt_of_le h (List.length_filter_le _ _)

private lemma skip_strict (p : List ℕ) : StrictMono (skipAt p) := by
  intro i j hij
  have hs : (p.filter (fun x => x ≤ i)).length ≤ (p.filter (fun x => x ≤ j)).length := by
    induction p with
    | nil => simp
    | cons x p ih =>
      by_cases hi : x ≤ i
      · simp [hi,hi.trans hij.le,ih]
      · by_cases hj : x ≤ j <;> simp [hi,hj] <;> omega
  exact Nat.add_lt_add_of_lt_of_le hij hs

private lemma skip_misses {m : ℕ} {p : List ℕ} (h : shape m p) (j : ℕ) :
    skipAt p j ∉ beta p := by
  induction p generalizing m with
  | nil => simp [beta]
  | cons x p ih =>
    rw [beta,mem_insert]
    by_cases hx : j < x
    · rw [show skipAt (x::p) j = skipAt p j by simp [skipAt,hx.not_ge]]
      exact not_or.mpr ⟨(skip_lt p hx).ne,ih h.2.2⟩
    have hsub : (p.filter (fun t => t ≤ j)) = p :=
      List.filter_eq_self.mpr fun a ha =>
        decide_eq_true ((entries h.2.2 a ha).trans (le_of_not_gt hx))
    have he : skipAt (x::p) j = j+(p.length+1) := by
      simp [skipAt,le_of_not_gt hx,hsub]
    rw [he]
    refine not_or.mpr ⟨by omega,?_⟩
    intro h'
    have := (beta_info h.2.2).2.2 _ h'
    omega

-- The column gaps of the top row complement the lower beta set.
private lemma gaps_fill {r : ℕ} {p : List ℕ} (h : shape r p) :
    (range r).image (skipAt p) ∪ beta p = range (r+p.length) := by
  have hd : Disjoint ((range r).image (skipAt p)) (beta p) := by
    apply disjoint_left.mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact skip_misses h i
  apply eq_of_subset_of_card_le
  · intro v hv
    rw [mem_range]
    rcases mem_union.mp hv with he | he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact skip_lt p (mem_range.mp hi)
    exact (beta_info h).2.2 _ he
  · rw [card_union_of_disjoint hd,card_image_of_injective _ (skip_strict p).injective,
      card_range,card_range,(beta_info h).1]

private def closed (t : ℕ) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ v < b, (b-v)%t = 0 → v ∈ B

private lemma core_closed {m t : ℕ} {p : List ℕ} (h : shape m p) :
    core t p = true ↔ closed t (beta p) := by
  induction p generalizing m with
  | nil => simp [core,closed,beta]
  | cons r p ih =>
    rw [core_cons,ih h.2.2,beta]
    constructor
    · rintro ⟨hrow,hcore⟩ b hb v hv hm
      apply mem_insert.mpr
      right
      rcases mem_insert.mp hb with rfl | hb'
      · have he : v ∈ (range r).image (skipAt p) ∪ beta p := by
          rw [gaps_fill h.2.2]
          exact mem_range.mpr hv
        rcases mem_union.mp he with he | he
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
          apply False.elim
          apply hrow j (mem_range.mp hj)
          rw [hook_diff _ _ (mem_range.mp hj)]
          exact hm
        exact he
      exact hcore b hb' _ hv hm
    · intro hcl
      constructor
      · intro j hj
        rw [hook_diff _ _ hj]
        intro hm
        have hl := skip_lt p hj
        have he := hcl _ (mem_insert_self _ _) _ hl hm
        exact skip_misses h.2.2 j ((mem_insert.mp he).resolve_left hl.ne)
      intro b hb v hv hm
      have hb' := (beta_info h.2.2).2.2 _ hb
      have he := hcl b (mem_insert_of_mem hb) _ hv hm
      exact (mem_insert.mp he).resolve_left (hv.trans hb').ne

private lemma same_mod {v b t : ℕ} (hv : v < b) (h : (b-v)%t = 0) :
    v%t = b%t := by
  calc
    _ = (b-v+v)%t := by rw [Nat.add_mod,h,zero_add,Nat.mod_mod]
    _ = _ := by rw [Nat.sub_add_cancel hv.le]

-- The residue classes 1,...,t-1 are the columns of the abacus.
private def bead (t : ℕ) (i : Fin (t-1)) (q : ℕ) := t*q+(i.val+1)

private lemma bead_mod {t : ℕ} (i : Fin (t-1)) (q : ℕ) :
    bead t i q % t = i.val+1 := by
  rw [bead,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

private lemma bead_div {t : ℕ} (i : Fin (t-1)) (q : ℕ) :
    bead t i q / t = q := by
  rw [bead,Nat.mul_add_div (show 0 < t by have := i.isLt; omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]

private lemma bead_inj {t : ℕ} (i : Fin (t-1)) : Function.Injective (bead t i) := by
  intro u v h
  exact (bead_div i u).symm.trans (h ▸ bead_div i v)

private lemma bead_of_mod {t b : ℕ} {i : Fin (t-1)} (he : b%t = i.val+1) :
    bead t i (b/t) = b := by
  rw [bead,←he,add_comm,Nat.mod_add_div]

private def column (t : ℕ) (B : Finset ℕ) (i : Fin (t-1)) :=
  B.filter (fun b => b%t = i.val+1)

private def height (t : ℕ) (B : Finset ℕ) (i : Fin (t-1)) := (column t B i).card

private def decode (t : ℕ) (c : Fin (t-1) → ℕ) :=
  univ.biUnion fun i => (range (c i)).image (bead t i)

private lemma decode_mem {t b : ℕ} {c : Fin (t-1) → ℕ} :
    b ∈ decode t c ↔ ∃ i : Fin (t-1), b%t = i.val+1 ∧ b/t < c i := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact ⟨i,bead_mod i q,by rw [bead_div]; exact mem_range.mp hq⟩
  rintro ⟨i,hi,hq⟩
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,mem_range.mpr hq,bead_of_mod hi⟩⟩

private lemma size_decode (t : ℕ) (c : Fin (t-1) → ℕ) :
    (decode t c).card = ∑ i, c i := by
  unfold decode
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => by rw [card_image_of_injective _ (bead_inj i),card_range]
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro b hb hc
  obtain ⟨s,_,rfl⟩ := mem_image.mp hb
  obtain ⟨r,_,he⟩ := mem_image.mp hc
  have h1 := congrArg (· % t) he
  rw [bead_mod,bead_mod] at h1
  exact hne (Fin.ext (Nat.succ.inj h1.symm))

private lemma height_decode (t : ℕ) (c : Fin (t-1) → ℕ) :
    height t (decode t c) = c := by
  funext i
  have he : column t (decode t c) i = (range (c i)).image (bead t i) := by
    ext b
    rw [column,mem_filter,decode_mem]
    constructor
    · rintro ⟨⟨j,hj,hq⟩,hi⟩
      have eq : j = i := Fin.ext (by omega)
      subst j
      exact mem_image.mpr ⟨_,mem_range.mpr hq,bead_of_mod hi⟩
    intro hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact ⟨⟨i,bead_mod _ _,by rw [bead_div]; exact mem_range.mp hq⟩,bead_mod _ _⟩
  rw [height,he,card_image_of_injective _ (bead_inj i),card_range]

private lemma decode_closed (t : ℕ) (c : Fin (t-1) → ℕ) :
    closed t (decode t c) ∧ 0 ∉ decode t c := by
  constructor
  · intro b hb v hv he
    obtain ⟨i,hi,hq⟩ := decode_mem.mp hb
    exact decode_mem.mpr ⟨i,(same_mod hv he).trans hi,(Nat.div_le_div_right hv.le).trans_lt hq⟩
  intro h
  obtain ⟨i,hi,_⟩ := decode_mem.mp h
  rw [Nat.zero_mod] at hi
  omega

private lemma lower_bead {t : ℕ} {B : Finset ℕ} (h : closed t B)
    {i : Fin (t-1)} {q : ℕ} (hq : bead t i q ∈ B) (r : ℕ) (hr : r ≤ q) :
    bead t i r ∈ column t B i := by
  refine mem_filter.mpr ⟨?_,bead_mod _ _⟩
  rcases hr.eq_or_lt with he | he
  · exact he.symm ▸ hq
  have hlt : bead t i r < bead t i q :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left he (by have := i.isLt; omega)) _
  apply h _ hq _ hlt
  rw [bead,bead,Nat.add_sub_add_right,←Nat.mul_sub,Nat.mul_mod_right]

private lemma packed_column {t : ℕ} {B : Finset ℕ} (hc : closed t B) (i : Fin (t-1)) :
    column t B i = (range (height t B i)).image (bead t i) := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨hm,hi⟩ := mem_filter.mp hb
    have hg := bead_of_mod (i := i) hi
    have ht : (range (b/t+1)).image (bead t i) ⊆ column t B i := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact lower_bead hc (q := b/t) (by rw [hg]; exact hm) q (Nat.le_of_lt_succ (mem_range.mp hq))
    have hq := card_le_card ht
    rw [card_image_of_injective _ (bead_inj i),card_range] at hq
    exact mem_image.mpr ⟨b/t,mem_range.mpr hq,hg⟩
  rw [card_image_of_injective _ (bead_inj i),card_range]
  exact le_rfl

private lemma decode_height {t : ℕ} (ht : 0 < t) {B : Finset ℕ}
    (hc : closed t B) (hz : 0 ∉ B) : decode t (height t B) = B := by
  ext b
  unfold decode
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    rw [←packed_column hc i] at hi
    exact (mem_filter.mp hi).1
  intro hb
  have h0 : b%t ≠ 0 := by
    intro hm
    apply hz
    exact hc _ hb 0 (Nat.pos_of_ne_zero (fun he => hz (he ▸ hb))) (by simpa using hm)
  have hl := Nat.mod_lt b ht
  let i : Fin (t-1) := ⟨b%t - 1,by omega⟩
  refine ⟨i,mem_univ _,?_⟩
  rw [←packed_column hc i]
  exact mem_filter.mpr ⟨hb,by unfold i; simp only; omega⟩

private lemma decode_bounded {t l : ℕ} (ht : 0 < t) (c : Fin (t-1) → ℕ)
    (hc : ∑ i, c i = l) (b : ℕ) (hb : b ∈ decode t c) : b < l*(t-1)+l := by
  obtain ⟨i,hi,hq⟩ := decode_mem.mp hb
  have hl : c i ≤ l := hc ▸ single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hdiv : b/t < l := hq.trans_le hl
  rw [show l*(t-1)+l = l*t by
    rw [←Nat.mul_succ,show (t-1).succ=t by omega]]
  exact (Nat.div_lt_iff_lt_mul ht).mp hdiv

theorem prove_claim_1 : Audit.A2379.claim_1 := by
  intro t l ht _
  let m := l*(t-1)
  let L := (shapes l m).filter (core t)
  let S := L.toFinset
  have exact_shape (p : List ℕ) :
      p ∈ S ↔ (shape m p ∧ p.length = l) ∧ core t p = true := by
    simp only [S,L,List.mem_toFinset,List.mem_filter,mem_shapes]
  have recovers (p : List ℕ) (hp : p ∈ S) : decode t (height t (beta p)) = beta p := by
    obtain ⟨⟨h,_⟩,hc⟩ := (exact_shape _).mp hp
    exact decode_height ht ((core_closed h).mp hc) (beta_info h).2.1
  have size (p : List ℕ) (hp : p ∈ S) : ∑ i, height t (beta p) i = l := by
    obtain ⟨⟨h,hl⟩,_⟩ := (exact_shape _).mp hp
    rw [←size_decode,recovers p hp,(beta_info h).1,hl]
  let e := Sym.equivNatSumOfFintype (Fin (t-1)) l
  let enc (p : List ℕ) (hp : p ∈ S) := e.symm ⟨height t (beta p),size p hp⟩
  have value (p : List ℕ) (hp : p ∈ S) : (e (enc p hp)).val = height t (beta p) := by
    simp [enc]
  have hc : S.card = (univ : Finset (Sym (Fin (t-1)) l)).card := by
    apply card_bij enc (fun _ _ => mem_univ _)
    · intro p hp q hq he
      have eq := congrArg (fun z => (e z).val) he
      simp only [value] at eq
      obtain ⟨⟨h1,h2⟩,_⟩ := (exact_shape _).mp hp
      obtain ⟨⟨h3,h4⟩,_⟩ := (exact_shape _).mp hq
      apply same_shape h1 h3 (h2.trans h4.symm)
      rw [←recovers p hp,←recovers q hq,eq]
    intro z _
    let c := (e z).val
    have hcz : ∑ i, c i = l := (e z).property
    obtain ⟨hcl,hz⟩ := decode_closed t c
    have hsz : (decode t c).card = l := (size_decode _ _).trans hcz
    obtain ⟨p,hp,hl,hb⟩ := make_shape hsz hz (decode_bounded ht c hcz)
    have hs : p ∈ S := (exact_shape p).mpr
      ⟨⟨hp,hl⟩,(core_closed hp).mpr (hb.symm ▸ hcl)⟩
    refine ⟨p,hs,e.injective (Subtype.ext ?_)⟩
    rw [value p hs,hb,height_decode]
  rw [card_univ,Sym.card_sym_eq_choose,Fintype.card_fin] at hc
  change L.length = _
  rw [choose_eq,←List.toFinset_card_of_nodup ((shapes_nodup l m).filter (core t)),hc,
    show t-1+l-1 = l+t-2 by omega]

end Sub.S8248
