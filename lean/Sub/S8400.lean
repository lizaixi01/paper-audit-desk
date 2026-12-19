import Mathlib
import Audit.A3111

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8400

open Audit.A3111

open Finset
open scoped Classical

variable {n m k r s : ℕ} {A : GM n m}

private lemma entry_one (h : SimpleN A) {i j} (he : A i j ≠ 0) : A i j = 1 := by
  obtain ⟨a,b,_,hh⟩ := h.1 j
  rw [hh] at he ⊢
  split <;> simp_all

private lemma endpoints (h : SimpleN A) {x y : Fin n} {j : Fin m} (hne : x ≠ y)
    (hx : A x j = 1) (hy : A y j = 1) (i : Fin n) :
    A i j = if i = x ∨ i = y then 1 else 0 := by
  obtain ⟨a,b,_,hh⟩ := h.1 j
  rw [hh] at hx hy ⊢
  have hx' : x = a ∨ x = b := by by_contra ht; simp [ht] at hx
  have hy' : y = a ∨ y = b := by by_contra ht; simp [ht] at hy
  have he : i = a ∨ i = b ↔ i = x ∨ i = y := by
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> tauto
  simp only [he]

private lemma linked_rev {i j} (h : linkedN A i j) : linkedN A j i := by
  obtain ⟨hn,k,hk,hl⟩ := h
  exact ⟨hn.symm,k,hl,hk⟩

private def graphOfN (A : GM n m) : SimpleGraph (Fin n) where
  Adj := linkedN A
  symm := ⟨fun _ _ => linked_rev⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma many_edges (h : SimpleN A) : Nat.card (Fin m) ≤ (graphOfN A).edgeSet.ncard := by
  choose a b hab ha using h.1
  let f := fun j => s(a j,b j)
  have hf : Function.Injective f := by
    intro i j hij
    apply h.2
    funext x
    change A x i = A x j
    rw [ha,ha]
    rcases Sym2.eq_iff.mp hij with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2]
    simp only [h1,h2,or_comm]
  rw [← Set.ncard_range_of_injective hf]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨j,rfl⟩
  exact (graphOfN A).mem_edgeSet.mpr ⟨hab j,j,by simp [ha],by simp [ha]⟩

private def around (i : Fin (r+3)) : Fin (r+3) :=
  if h : i.val + 1 < r+3 then ⟨i.val+1,h⟩ else 0

private lemma cycle_rule (i j : Fin (r+3)) :
    cycleEntry (r+3) i j = if i = j ∨ i = around j then 1 else 0 := by
  unfold cycleEntry around
  split_ifs <;> first | rfl | (simp only [Fin.ext_iff,Fin.val_zero] at *; omega)

-- Extract actual column labels for the cycle of the underlying simple graph.
private lemma find_circuit {M : GM n n} (h : SimpleN M) (hn : 0 < n) :
    ∃ r, ∃ (v e : Fin (r+3) ↪ Fin n), ∀ i j, M (v i) (e j) = cycleEntry (r+3) i j := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,p,hp⟩ := SimpleGraph.exists_isCycle_of_card_le (G := graphOfN M) (many_edges h)
  let r := p.length - 3
  have hl : p.length = r+3 := by
    have := hp.three_le_length
    unfold r
    omega
  let v : Fin (r+3) ↪ Fin n := {
    toFun := fun i => p.getVert i.val
    inj' := fun i j he => Fin.ext (hp.getVert_injOn'
      (show i.val ≤ p.length-1 by omega) (show j.val ≤ p.length-1 by omega) he)
  }
  have hlink (i : Fin (r+3)) : linkedN M (v i) (v (around i)) := by
    have hs := p.adj_getVert_succ (show i.val < p.length by omega)
    change linkedN M (p.getVert i.val) (p.getVert (around i).val)
    unfold around
    split
    · exact hs
    · have he : i.val+1 = p.length := by omega
      rw [he,p.getVert_length] at hs
      rw [Fin.val_zero,p.getVert_zero]
      exact hs
  choose e he he' using fun i => (hlink i).2
  have inj : Function.Injective e := by
    intro i j hij
    have ha := endpoints h (hlink i).1 (he i) (he' i)
    rw [hij] at ha
    have h1 := he j
    have h2 := he' j
    rw [ha] at h1 h2
    by_contra hn
    have hh : v j ≠ v i := v.injective.ne (Ne.symm hn)
    have hji : j = around i := by
      by_contra ht
      simp [hh,v.injective.ne ht] at h1
    have hj' : around j = i := by
      by_contra ht
      have hne : v (around j) ≠ v (around i) := by rw [← hji]; exact (hlink j).1.symm
      simp [hne,v.injective.ne ht] at h2
    rw [Fin.ext_iff] at hji hj'
    unfold around at hji hj'
    split_ifs at hji hj' <;> simp only [Fin.val_zero] at * <;> omega
  refine ⟨r,v,⟨e,inj⟩,?_⟩
  intro i j
  change M (v i) (e j) = _
  rw [endpoints h (hlink j).1 (he j) (he' j),cycle_rule]
  simp

private lemma boundary {P : Finset (Fin n)} (hc : connN A)
    (hp : P.Nonempty) (hn : P.card < n) :
    ∃ x ∈ P, ∃ y ∉ P, linkedN A x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := hp
  have he : P = univ := eq_univ_of_forall (hc (fun i => i ∈ P)
    (fun i k hl hi => by by_contra hk; exact h i hi k hk hl) x hx)
  rw [he,card_univ,Fintype.card_fin] at hn
  omega

-- Grow a labelled connected core by a new vertex and its joining edge.
-- Every new column is supported on the core and the vertices so far.
private lemma grow (hs : SimpleN A) (hc : connN A) {P : Finset (Fin n)}
    (hp : P.Nonempty) (t : ℕ) (ht : P.card+t ≤ n) :
    ∃ (u : Fin t ↪ Fin n) (w : Fin t ↪ Fin m),
      (∀ i, u i ∉ P) ∧ (∀ i, A (u i) (w i) = 1) ∧
      (∀ i x, A x (w i) ≠ 0 → x ∈ P ∨ ∃ j ≤ i, u j = x) := by
  induction t with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,⟨Fin.elim0,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨u,w,hu,hw,hm⟩ := ih (by omega)
    let Q := P ∪ univ.image u
    have hq : Q.card < n := by
      have h := card_union_le P (univ.image u)
      rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin] at h
      exact h.trans_lt (by omega)
    obtain ⟨a,ha,b,hb,hn,j,haj,hbj⟩ := boundary hc (hp.mono subset_union_left) hq
    have hbn : b ∉ P := fun h => hb (mem_union_left _ h)
    have hbu : b ∉ Set.range u := by
      rintro ⟨i,hi⟩
      exact hb (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
    have hjw : j ∉ Set.range w := by
      rintro ⟨i,rfl⟩
      rcases hm i b (by rw [hbj]; norm_num) with h|⟨z,_,h⟩
      · exact hbn h
      · exact hbu ⟨z,h⟩
    let u' : Fin (t+1) ↪ Fin n := ⟨Fin.snoc u b,Fin.snoc_injective_of_injective u.injective hbu⟩
    let w' : Fin (t+1) ↪ Fin m := ⟨Fin.snoc w j,Fin.snoc_injective_of_injective w.injective hjw⟩
    have ul : u' (Fin.last t) = b := by simp [u']
    have wl : w' (Fin.last t) = j := by simp [w']
    have uf (i : Fin t) : u' i.castSucc = u i := by simp [u']
    have wf (i : Fin t) : w' i.castSucc = w i := by simp [w']
    refine ⟨u',w',?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [ul]
      | cast i => rw [uf]; exact hu i
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [ul,wl]
      | cast i => rw [uf,wf]; exact hw i
    intro i x hx
    cases i using Fin.lastCases with
    | last =>
      rw [wl,endpoints hs hn haj hbj] at hx
      have h : x = a ∨ x = b := by by_contra hh; simp [hh] at hx
      rcases h with rfl|rfl
      · rcases mem_union.mp ha with hp|h
        · exact .inl hp
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        exact .inr ⟨i.castSucc,(Fin.castSucc_lt_last i).le,(uf i).trans hi⟩
      exact .inr ⟨_,le_rfl,ul⟩
    | cast i =>
      rw [wf] at hx
      rcases hm i x hx with h|⟨k,hk,he⟩
      · exact .inl h
      exact .inr ⟨k.castSucc,hk,(uf k).trans he⟩

private lemma glue_inj (f : Fin k ↪ Fin n) (g : Fin s ↪ Fin n)
    (h : ∀ i j, f i ≠ g j) : Function.Injective (Sum.elim f g) := by
  rintro (a|a) (b|b) he
  · exact congrArg Sum.inl (f.injective he)
  · exact (h a b he).elim
  · exact (h b a he.symm).elim
  · exact congrArg Sum.inr (g.injective he)

private lemma upper_block {M : GM n n} (e : Fin n ≃ Fin (k+s))
    (v w : Fin k ↪ Fin n) (u f : Fin s ↪ Fin n)
    (hv : ∀ i j, v i ≠ u j) (hw : ∀ i j, w i ≠ f j) (h0 : ∀ i j, M (u i) (w j) = 0) :
    relabelN M ((blockN (M.submatrix v w) (M.submatrix v f)
      (M.submatrix u f)).submatrix e e) := by
  let E : Fin n ≃ Fin k ⊕ Fin s := e.trans finSumFinEquiv.symm
  have hc := (Fintype.card_congr E).symm
  let p := E.trans (Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨glue_inj v u hv,hc⟩))
  let q := E.trans (Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨glue_inj w f hw,hc⟩))
  refine ⟨p,q,?_⟩
  ext i j
  change M (Sum.elim v u (E i)) (Sum.elim w f (E j)) =
    Matrix.fromBlocks (M.submatrix v w) (M.submatrix v f) 0 (M.submatrix u f) (E i) (E j)
  cases E i <;> cases E j <;> simp [h0]

private lemma around_ne (i : Fin (r+3)) : i ≠ around i := by
  unfold around
  split <;> simp only [Ne,Fin.ext_iff,Fin.val_zero] <;> omega

private lemma support_cycle {M : GM n m} (hs : SimpleN M)
    (v : Fin (r+3) ↪ Fin n) (e : Fin (r+3) ↪ Fin m)
    (h : ∀ i j, M (v i) (e j) = cycleEntry (r+3) i j)
    {x : Fin n} (hx : x ∉ univ.image v) (j : Fin (r+3)) : M x (e j) = 0 := by
  have hn (i) : x ≠ v i := fun he => hx (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  have h1 : M (v j) (e j) = 1 := by simp [h,cycle_rule]
  have h2 : M (v (around j)) (e j) = 1 := by simp [h,cycle_rule]
  rw [endpoints hs (v.injective.ne (around_ne j)) h1 h2]
  simp [hn]

private lemma connected_cycle {M : GM n n} (hs : SimpleN M) (hc : connN M)
    (v e : Fin (r+3) ↪ Fin n) (h : ∀ i j, M (v i) (e j) = cycleEntry (r+3) i j) :
    uniN M r := by
  let P := univ.image v
  have hP : P.card = r+3 := by simp [P,card_image_of_injective _ v.injective]
  have hpn : P.card ≤ n := by simpa using card_le_univ P
  have hp : P.Nonempty := card_pos.mp (by omega)
  let s := n-(r+3)
  have he : n = r+3+s := by unfold s; omega
  let E := finCongr he
  obtain ⟨u,f,hu,hf,hcol⟩ := grow hs hc hp s (by omega)
  have hv (i j) : v i ≠ u j := fun h => hu j (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have h0 (i j) : M (u i) (e j) = 0 := support_cycle hs v e h (hu i) j
  have hw (i j) : e i ≠ f j := by
    intro h'
    have hz := h0 j i
    rw [h',hf] at hz
    norm_num at hz
  have hD : rootedN (M.submatrix u f) := by
    refine ⟨Equiv.refl _,Equiv.refl _,?_,hf⟩
    intro i j hij
    change j < i at hij
    change M (u i) (f j) = 0
    by_contra hne
    obtain ⟨a,ha,he⟩ := (hcol j _ hne).resolve_left (hu i)
    exact (not_le.mpr hij) (u.injective he ▸ ha)
  have heq : M.submatrix v e = cycleN r := by ext i j; exact h i j
  refine ⟨hs,hc,s,E,M.submatrix v f,M.submatrix u f,hD,?_⟩
  rw [← heq]
  exact upper_block E v e u f hv hw h0

variable {P : Finset (Fin n)} {C : Finset (Fin m)}

private lemma closed_step (hc : closedN A P C) {i j} (h : linkedN A i j)
    (hi : i ∈ P) : j ∈ P := by
  obtain ⟨_,k,h1,h2⟩ := h
  exact (hc j k (by rw [h2]; norm_num)).mpr ((hc i k (by rw [h1]; norm_num)).mp hi)

private lemma closed_sub {U : Finset (Fin n)} {D : Finset (Fin m)}
    (hc : closedN A P C) (hd : closedN A U D) : closedN A (P \ U) (C \ D) := by
  intro i j hij
  simp only [mem_sdiff,hc i j hij,hd i j hij]

private lemma find_piece (hs : SimpleN A) (hc : closedN A P C) (x : Fin n) (hx : x ∈ P) :
    ∃ U ⊆ P, ∃ D ⊆ C, compN A U D ∧ x ∈ U := by
  let R := fun i => ∀ Q : Fin n → Prop, (∀ j k, linkedN A j k → Q j → Q k) → Q x → Q i
  let U := univ.filter R
  let D := univ.filter fun j => ∃ i ∈ U, A i j ≠ 0
  have hu (i) : i ∈ U ↔ R i := by simp [U]
  have hu' : U ⊆ P := fun i hi => (hu i).mp hi (fun y => y ∈ P)
    (fun _ _ => closed_step hc) hx
  have hd : D ⊆ C := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := (mem_filter.mp hj).2
    exact (hc i j hij).mp (hu' hi)
  have hstep (i j) (h : linkedN A i j) (hi : i ∈ U) : j ∈ U := by
    apply (hu j).mpr
    intro Q hQ hx
    exact hQ _ _ h ((hu i).mp hi Q hQ hx)
  have hclosed : closedN A U D := by
    intro i j hij
    constructor
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _,i,hi,hij⟩
    intro hj
    obtain ⟨a,ha,haj⟩ := (mem_filter.mp hj).2
    by_cases h : a = i
    · exact h ▸ ha
    exact hstep a i ⟨h,j,entry_one hs haj,entry_one hs hij⟩ ha
  have hux : x ∈ U := (hu x).mpr fun _ _ h => h
  refine ⟨U,hu',D,hd,⟨⟨x,hux⟩,hclosed,?_⟩,hux⟩
  intro Q hQ i hi hqi k hk
  have reach (y : Fin n) (hy : y ∈ U) : Q x → Q y := by
    have h := (hu y).mp hy (fun z => z ∈ U ∧ Q z)
      (fun a b hab hg => ⟨hstep a b hab hg.1,hQ a hg.1 b (hstep a b hab hg.1) hab hg.2⟩)
    exact fun hqx => (h ⟨hux,hqx⟩).2
  apply reach k hk
  by_contra hnx
  have h := (hu i).mp hi (fun z => z ∈ U ∧ ¬ Q z)
    (fun a b hab hg => ⟨hstep a b hab hg.1,fun hqb =>
      hg.2 (hQ b (hstep a b hab hg.1) a hg.1 (linked_rev hab) hqb)⟩) ⟨hux,hnx⟩
  exact h.2 hqi

private lemma piece_subset {U : Finset (Fin n)} {D : Finset (Fin m)}
    (hc : compN A P C) (hd : closedN A U D) {x : Fin n} (hx : x ∈ P) (hx' : x ∈ U) :
    P ⊆ U := by
  intro i hi
  exact hc.2.2 (fun z => z ∈ U) (fun _ _ _ _ => closed_step hd) x hx hx' i hi

private lemma columns_follow (hs : SimpleN A) {U : Finset (Fin n)} {D : Finset (Fin m)}
    (hc : closedN A P C) (hd : closedN A U D) (h : P ⊆ U) : C ⊆ D := by
  intro j hj
  obtain ⟨i,b,_,he⟩ := hs.1 j
  have hi : A i j ≠ 0 := by simp [he]
  exact (hd i j hi).mp (h ((hc i j hi).mpr hj))

private lemma enumerate_set (P : Finset (Fin n)) (hk : P.card = k) :
    ∃ f : Fin k ↪ Fin n, univ.image f = P := by
  let f := P.orderIsoOfFin hk
  let g : Fin k ↪ Fin n := ⟨fun i => (f i).val,fun i j h => f.injective (Subtype.ext h)⟩
  refine ⟨g,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (f i).property
  intro x hx
  obtain ⟨i,h⟩ := f.surjective ⟨x,hx⟩
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val h⟩

variable {f : Fin k ↪ Fin n} {g : Fin s ↪ Fin m}

private lemma restrict_simple (hs : SimpleN A)
    (h : closedN A (univ.image f) (univ.image g)) : SimpleN (A.submatrix f g) := by
  have hh (i j) (hne : A i (g j) ≠ 0) : i ∈ univ.image f :=
    (h i (g j) hne).mpr (mem_image_of_mem _ (mem_univ _))
  constructor
  · intro j
    obtain ⟨x,y,hne,he⟩ := hs.1 (g j)
    obtain ⟨a,_,ha⟩ := mem_image.mp (hh x j (by simp [he]))
    obtain ⟨b,_,hb⟩ := mem_image.mp (hh y j (by simp [he]))
    refine ⟨a,b,fun ht => hne (ha.symm.trans ((congrArg f ht).trans hb)),?_⟩
    intro i
    change A (f i) (g j) = _
    rw [he,← ha,← hb]
    simp
  intro i j he
  apply g.injective
  apply hs.2
  funext x
  change A x (g i) = A x (g j)
  by_cases hx : x ∈ univ.image f
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact congrFun he a
  rw [not_not.mp (fun h => hx (hh x i h)),not_not.mp (fun h => hx (hh x j h))]

private lemma restrict_link (h : closedN A (univ.image f) (univ.image g)) (x y : Fin k) :
    linkedN (A.submatrix f g) x y ↔ linkedN A (f x) (f y) := by
  constructor
  · rintro ⟨hne,j,h1,h2⟩
    exact ⟨f.injective.ne hne,g j,h1,h2⟩
  rintro ⟨hne,j,h1,h2⟩
  have hj := (h (f x) j (by rw [h1]; norm_num)).mp (mem_image_of_mem _ (mem_univ _))
  obtain ⟨i,_,hi⟩ := mem_image.mp hj
  subst j
  exact ⟨fun h => hne (congrArg f h),i,h1,h2⟩

private lemma restrict_piece (h : closedN A (univ.image f) (univ.image g))
    (U : Finset (Fin k)) (D : Finset (Fin s)) :
    compN (A.submatrix f g) U D ↔ compN A (U.image f) (D.image g) := by
  constructor
  · rintro ⟨hu,hc,ht⟩
    refine ⟨hu.image f,?_,?_⟩
    · intro x y he
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp ((h _ _ he).mp (mem_image_of_mem _ (mem_univ i)))
        exact mem_image_of_mem _ ((hc i j he).mp hi)
      intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp ((h _ _ he).mpr (mem_image_of_mem _ (mem_univ j)))
      exact mem_image_of_mem _ ((hc i j he).mpr hj)
    intro Q hQ x hx hqx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ht (fun a => Q (f a)) (fun a ha b hb hab =>
      hQ _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) ((restrict_link h a b).mp hab))
      i hi hqx j hj
  rintro ⟨hu,hc,ht⟩
  refine ⟨image_nonempty.mp hu,?_,?_⟩
  · intro i j he
    simpa [mem_image] using hc (f i) (g j) he
  intro Q hQ x hx hqx y hy
  let R := fun a => ∃ i ∈ U, f i = a ∧ Q i
  have hr : R (f y) := by
    refine ht R ?_ (f x) (mem_image_of_mem _ hx) ⟨x,hx,rfl,hqx⟩ _ (mem_image_of_mem _ hy)
    intro a _ b hb hab hRa
    obtain ⟨i,hi,rfl,hqi⟩ := hRa
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact ⟨j,hj,rfl,hQ i hi j hj ((restrict_link h i j).mpr hab) hqi⟩
  obtain ⟨j,_,hj,hqj⟩ := hr
  exact f.injective hj ▸ hqj

private lemma restrict_conn (h : compN A (univ.image f) (univ.image g)) :
    connN (A.submatrix f g) := by
  have h' := (restrict_piece h.2.1 univ univ).mpr h
  intro Q hQ x hx y
  exact h'.2.2 Q (fun i _ j _ => hQ i j) x (mem_univ _) hx y (mem_univ _)

private lemma lift_even (A : GM n m) (f : Fin k ↪ Fin n) (g : Fin s ↪ Fin m)
    (h : evenIn (A.submatrix f g)) : evenIn A := by
  obtain ⟨_,_,r,⟨v,e,_,_,hh⟩,he⟩ := h
  exact ⟨_,_,r,⟨v.trans f,e.trans g,rfl,rfl,hh⟩,he⟩

private lemma size_of_piece (hs : SimpleN A) (h : compN A P C) :
    P.card ≤ C.card+1 := by
  obtain ⟨u,hu⟩ := enumerate_set P rfl
  obtain ⟨w,hw⟩ := enumerate_set C rfl
  have hp : compN A (univ.image u) (univ.image w) := by rwa [hu,hw]
  have ha := restrict_simple hs hp.2.1
  have hn := card_pos.mpr h.1
  let x : Fin P.card := ⟨0,hn⟩
  obtain ⟨_,e,_⟩ := grow ha (restrict_conn hp) (singleton_nonempty x) (P.card-1)
    (by rw [card_singleton]; omega)
  have hb := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  omega

private def balancedParts (M : GM n m) :=
  ∀ P C, compN M P C → P.card = C.card

private lemma closed_count (hs : SimpleN A)
    (hn : ¬ ∃ P C, treePart A P C) (P : Finset (Fin n)) (C : Finset (Fin m))
    (hc : closedN A P C) : P.card ≤ C.card := by
  induction P using Finset.strongInductionOn generalizing C with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨x,hx⟩ := hp
      obtain ⟨U,hu,D,hd,h,_⟩ := find_piece hs hc x hx
      have h1 := size_of_piece hs h
      have h2 : U.card ≠ D.card+1 := fun he => hn ⟨U,D,h,he⟩
      have h3 := ih _ (sdiff_ssubset hu h.1) _ (closed_sub hc h.2.1)
      have h4 := card_sdiff_add_card_eq_card hu
      have h5 := card_sdiff_add_card_eq_card hd
      omega
    simp [not_nonempty_iff_eq_empty.mp hp]

private lemma closed_compl (h : closedN A P C) : closedN A Pᶜ Cᶜ := by
  intro i j hij
  simp only [mem_compl,h i j hij]

private lemma balance_of_no_tree {M : GM n n} (hs : SimpleN M)
    (hn : ¬ ∃ P C, treePart M P C) : balancedParts M := by
  intro P C hc
  have h1 := closed_count hs hn P C hc.2.1
  have h2 := closed_count hs hn _ _ (closed_compl hc.2.1)
  rw [card_compl,card_compl,Fintype.card_fin] at h2
  have hp : P.card ≤ n := by simpa using card_le_univ P
  have hq : C.card ≤ n := by simpa using card_le_univ C
  omega

private lemma restrict_balance (hb : balancedParts A)
    (hc : closedN A (univ.image f) (univ.image g)) : balancedParts (A.submatrix f g) := by
  intro U D h
  have he := hb _ _ ((restrict_piece hc U D).mp h)
  rwa [card_image_of_injective _ f.injective,card_image_of_injective _ g.injective] at he

private lemma image_piece {U : Finset (Fin n)} {D : Finset (Fin m)}
    (hs : SimpleN A) (h : compN A U D) (hc : closedN A (univ.image f) (univ.image g))
    (hu : U ⊆ univ.image f) :
    ∃ X Y, compN (A.submatrix f g) X Y ∧ X.image f = U ∧ Y.image g = D := by
  have hd := columns_follow hs h.2.1 hc hu
  let X := univ.filter fun i => f i ∈ U
  let Y := univ.filter fun j => g j ∈ D
  have hx : X.image f = U := by
    ext u
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hu h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hy : Y.image g = D := by
    ext u
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hd h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine ⟨X,Y,(restrict_piece hc _ _).mpr ?_,hx,hy⟩
  rwa [hx,hy]

private lemma same_piece (hs : SimpleN A) {U : Finset (Fin n)} {D : Finset (Fin m)}
    (h : compN A P C) (h' : compN A U D) {x : Fin n} (hx : x ∈ P) (hx' : x ∈ U) :
    P = U ∧ C = D := by
  have h1 := piece_subset h h'.2.1 hx hx'
  have h2 := piece_subset h' h.2.1 hx' hx
  exact ⟨Subset.antisymm h1 h2,Subset.antisymm (columns_follow hs h.2.1 h'.2.1 h1)
    (columns_follow hs h'.2.1 h.2.1 h2)⟩

private def uniParts (M : GM n m) :=
  {P : Finset (Fin n) | ∃ C, compN M P C ∧ P.card = C.card}

private lemma count_piece (hs : SimpleN A) (h : compN A P C)
    (hf : univ.image f = Pᶜ) (hg : univ.image g = Cᶜ) :
    countUni A = countUni (A.submatrix f g) + if P.card = C.card then 1 else 0 := by
  have hc : closedN A (univ.image f) (univ.image g) := by rw [hf,hg]; exact closed_compl h.2.1
  let T := (fun X => X.image f) '' uniParts (A.submatrix f g)
  have hn : P ∉ T := by
    rintro ⟨X,_,he⟩
    change X.image f = P at he
    obtain ⟨x,hx⟩ := h.1
    have hy : x ∈ Pᶜ := by
      rw [← hf]
      exact image_subset_image (subset_univ X) (he.symm ▸ hx)
    exact mem_compl.mp hy hx
  have hT : T ⊆ uniParts A := by
    rintro _ ⟨X,⟨Y,hh,he⟩,rfl⟩
    exact ⟨Y.image g,(restrict_piece hc _ _).mp hh,by
      rwa [card_image_of_injective _ f.injective,card_image_of_injective _ g.injective]⟩
  have hall (U : Finset (Fin n)) (hu : U ∈ uniParts A) :
      (U = P ∧ P.card = C.card) ∨ U ∈ T := by
    obtain ⟨D,hd,he⟩ := hu
    by_cases hi : (U ∩ P).Nonempty
    · obtain ⟨x,hx⟩ := hi
      obtain ⟨hp,hq⟩ := same_piece hs hd h (mem_inter.mp hx).1 (mem_inter.mp hx).2
      exact .inl ⟨hp,by rwa [← hp,← hq]⟩
    have hu' : U ⊆ univ.image f := by
      rw [hf]
      exact fun i hU => mem_compl.mpr fun hP => hi ⟨i,mem_inter.mpr ⟨hU,hP⟩⟩
    obtain ⟨X,Y,hXY,hx,hy⟩ := image_piece hs hd hc hu'
    rw [← hx,← hy,card_image_of_injective _ f.injective,card_image_of_injective _ g.injective] at he
    exact .inr ⟨X,⟨Y,hXY,he⟩,hx⟩
  have hncard : T.ncard = countUni (A.submatrix f g) :=
    Set.ncard_image_of_injective _ (image_injective f.injective)
  change (uniParts A).ncard = _
  split
  next he =>
    have heq : uniParts A = insert P T := by
      ext U
      constructor
      · intro hu
        exact (hall U hu).imp And.left id
      rintro (rfl|hu)
      · exact ⟨C,h,he⟩
      · exact hT hu
    rw [heq,Set.ncard_insert_of_notMem hn,hncard]
  next he =>
    have heq : uniParts A = T := Set.Subset.antisymm
      (fun U hu => (hall U hu).resolve_left (fun h => he h.2)) hT
    rw [heq,hncard,add_zero]

private lemma split_square {M : GM n n} (hn : n = k+s)
    (v w : Fin k ↪ Fin n) (u d : Fin s ↪ Fin n)
    (hc : closedN M (univ.image v) (univ.image w))
    (hu : univ.image u = (univ.image v)ᶜ) (hd : univ.image d = (univ.image w)ᶜ) :
    let B := M.submatrix v w
    let D := M.submatrix u d
    M.det^2 = B.det^2 * D.det^2 ∧
     (∀ r t, uniN B r → Odd (r+3) → oddBlocks D t → oddBlocks M (t+1)) := by
  subst n
  intro B D
  have h1 (i : Fin s) : u i ∉ univ.image v :=
    mem_compl.mp (hu ▸ mem_image_of_mem u (mem_univ i))
  have h2 (i : Fin s) : d i ∉ univ.image w :=
    mem_compl.mp (hd ▸ mem_image_of_mem d (mem_univ i))
  have hv (i j) : v i ≠ u j := fun h => h1 j (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have hw (i j) : w i ≠ d j := fun h => h2 j (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have hz (i j) : M (u i) (w j) = 0 := by
    by_contra h
    exact h1 i ((hc _ _ h).mpr (mem_image_of_mem _ (mem_univ _)))
  have hb : M.submatrix v d = 0 := by
    ext i j
    by_contra h
    exact h2 j ((hc _ _ h).mp (mem_image_of_mem _ (mem_univ _)))
  have h := upper_block (Equiv.refl _) v w u d hv hw hz
  rw [hb] at h
  have hr : relabelN M (blockN B 0 D) := h
  exact ⟨by rw [relabelSq hr,blockDetN,mul_pow],
    fun _ _ hB hodd hD => oddBlocks.cons hB hodd hD hr⟩

-- Peel off one balanced component and retain its vertex and column
-- permutations, so the last case gives the actual block certificate.
private lemma balanced_decomposition {M : GM n n} (hs : SimpleN M) (hb : balancedParts M) :
    (evenIn M ∧ M.det = 0) ∨ oddBlocks M (countUni M) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have hz : countUni M = 0 := by
        have h : uniParts M = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro P ⟨C,⟨⟨x,_⟩,_⟩,_⟩
          exact Fin.elim0 x
        change (uniParts M).ncard = 0
        simp [h]
      have he : M = 0 := by ext i; exact Fin.elim0 i
      rw [hz,he]
      exact .inr .empty
    have hcl : closedN M univ univ := fun _ _ _ => by simp
    obtain ⟨P,_,C,_,hc,_⟩ := find_piece hs hcl ⟨0,Nat.pos_of_ne_zero hn⟩ (mem_univ _)
    have he := hb _ _ hc
    have hp := card_pos.mpr hc.1
    have hpn : P.card ≤ n := by simpa using card_le_univ P
    let k := P.card
    let s := n-k
    have hsum : n = k+s := by unfold s k; omega
    have hlt : s < n := by unfold s k; omega
    obtain ⟨v,hv⟩ := enumerate_set P (show P.card = k from rfl)
    obtain ⟨w,hw⟩ := enumerate_set C (show C.card = k from he.symm)
    obtain ⟨u,hu⟩ := enumerate_set Pᶜ (show Pᶜ.card = s by rw [card_compl,Fintype.card_fin])
    obtain ⟨d,hd⟩ := enumerate_set Cᶜ (show Cᶜ.card = s by rw [card_compl,Fintype.card_fin,← he])
    have h1 : compN M (univ.image v) (univ.image w) := by rwa [hv,hw]
    have h2 : closedN M (univ.image u) (univ.image d) := by
      rw [hu,hd]
      exact closed_compl hc.2.1
    have hB := restrict_simple hs h1.2.1
    have hD := restrict_simple hs h2
    obtain ⟨r,a,b,hcy⟩ := find_circuit hB hp
    have hi := connected_cycle hB (restrict_conn h1) a b hcy
    obtain ⟨hdet,hjoin⟩ := split_square hsum v w u d h1.2.1
      (by rwa [hv]) (by rwa [hw])
    by_cases hpar : Even (r+3)
    · left
      refine ⟨lift_even M v w ⟨_,_,r,⟨a,b,rfl,rfl,hcy⟩,hpar⟩,?_⟩
      apply sq_eq_zero_iff.mp
      rw [hdet,uniSq hi,ite_eq_left hpar,zero_mul]
    rcases ih s hlt hD (restrict_balance hb h2) with ⟨hE,hZ⟩|hO
    · left
      refine ⟨lift_even M u d hE,?_⟩
      apply sq_eq_zero_iff.mp
      rw [hdet,hZ,zero_pow (by decide : 2 ≠ 0),mul_zero]
    right
    rw [count_piece hs hc hu hd,ite_eq_left he]
    exact hjoin r _ hi (Nat.not_even_iff_odd.mp hpar) hO

private lemma selected_simple (hs : SimpleN A) (S : Picks m k) : SimpleN (pickN A S) := by
  constructor
  · intro j
    exact hs.1 (S.val.orderIsoOfFin S.property j)
  intro i j he
  apply (S.val.orderIsoOfFin S.property).injective
  apply Subtype.ext
  exact hs.2 he

private lemma classify_square {M : GM n n} (hs : SimpleN M) :
    ((∃ P C, treePart M P C) ∧ M.det = 0) ∨
    (balancedParts M ∧ evenIn M ∧ M.det = 0) ∨ oddBlocks M (countUni M) := by
  by_cases h : ∃ P C, treePart M P C
  · left
    refine ⟨h,?_⟩
    obtain ⟨P,C,hc,he⟩ := h
    apply det_eq_zero_of_row_support M P C (by omega)
    intro x hx j hj
    by_contra h
    exact hj ((hc.2.1 x j h).mp hx)
  have hb := balance_of_no_tree hs h
  exact .inr ((balanced_decomposition hs hb).imp_left (fun h => ⟨hb,h⟩))

private lemma powers_of_two {x : ℝ} (k : ℕ) (h : x^2 = 4^k) :
    x = 2^k ∨ x = -(2^k) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [h,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem prove_claim_20 : Audit.A3111.claim_20 := by
  intro n m _ N hs S H
  rcases classify_square (selected_simple hs S) with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_,h,powers_of_two _ (blocksSq h)⟩)

private lemma squared_formula
    (squares : ∀ {a b : ℕ} (N : GM a b),
      (N * N.transpose).det = ∑ S : Picks b a, (pickN N S).det ^ 2) : claim_21 := by
  intro n m _ N hs
  rw [qprod hs,squares]
  unfold ousSet
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  let M := pickN N S
  have hc := classify_square (selected_simple hs S)
  split
  next h =>
    obtain ⟨k,hk⟩ := h
    have hn : M.det ≠ 0 := by
      have hh : M.det^2 = 4^k := blocksSq hk
      intro he
      rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
      exact (by positivity : (0:ℝ) < 4^k).ne hh
    rcases hc with h|h|h
    · exact (hn h.2).elim
    · exact (hn h.2.2).elim
    · exact blocksSq h
  next h =>
    rcases hc with he|he|he
    · rw [he.2]; norm_num
    · rw [he.2.2]; norm_num
    · exact (h ⟨_,he⟩).elim

-- A dependence of the columns of an even cycle survives deletion of
-- any row. Columns of that cycle have no entries off its vertex set.
private lemma even_zero {H : GM (n+1) n} (hs : SimpleN H) (h : evenIn H) (i : Fin (n+1)) :
    (dropN H i).det = 0 := by
  obtain ⟨_,_,r,⟨v,e,_,_,hh⟩,he⟩ := h
  have hz : (cycleN r).det = 0 := by
    apply sq_eq_zero_iff.mp
    rw [cycleSq,ite_eq_left he]
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let z := Function.extend e x (fun _ => (0:ℝ))
  have hin (j : Fin (r+3)) : z (e j) = x j := e.injective.extend_apply _ _ _
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨z,?_,?_⟩
  · intro ht
    apply hx
    funext j
    rw [← hin,ht]
    rfl
  funext a
  let b := i.succAbove a
  change (∑ j, H b j*z j) = 0
  rw [← sum_subset (subset_univ (univ.image e)) (f := fun j => H b j*z j) ?_,
    sum_image e.injective.injOn]
  · by_cases hb : b ∈ univ.image v
    · obtain ⟨u,_,hu⟩ := mem_image.mp hb
      rw [← hu]
      simp only [hh,hin]
      exact congrFun h0 u
    exact sum_eq_zero fun j _ => mul_eq_zero_of_left (support_cycle hs v e hh hb j) _
  intro j _ hj
  apply mul_eq_zero_of_right
  apply Function.extend_apply'
  rintro ⟨k,hk⟩
  exact hj (mem_image.mpr ⟨k,mem_univ _,hk⟩)

private lemma drop_surplus_zero {H : GM (n+1) n} {P : Finset (Fin (n+1))} {C : Finset (Fin n)}
    (h : closedN H P C) (he : P.card < C.card) (i : Fin (n+1)) :
    (dropN H i).det = 0 := by
  let R := univ.filter fun a => i.succAbove a ∈ P
  have hsub : R.card ≤ P.card := card_le_card_of_injOn i.succAbove
    (fun _ ha => (mem_filter.mp ha).2) i.succAbove_right_injective.injOn
  rw [← Matrix.det_transpose]
  apply det_eq_zero_of_row_support _ C R (hsub.trans_lt he)
  intro j hj a ha
  by_contra hz
  exact ha (mem_filter.mpr ⟨mem_univ _,(h _ _ hz).mpr hj⟩)

private lemma not_good_zero {H : GM (n+1) n} (hs : SimpleN H) (i : Fin (n+1)) (h : ¬ goodTU H) :
    (dropN H i).det = 0 := by
  by_cases he : evenIn H
  · exact even_zero hs he i
  by_contra hd
  apply h
  refine ⟨he,?_⟩
  intro P C hC
  have h1 := size_of_piece hs hC
  have h2 : C.card ≤ P.card := le_of_not_gt fun hh => hd (drop_surplus_zero hC.2.1 hh i)
  omega

private lemma outside_tree_zero {H : GM (n+1) n} (hs : SimpleN H) (i : Fin (n+1))
    (h : ¬treeAt H i) : (dropN H i).det = 0 := by
  have hex : ∃ P C, treePart H P C := by
    by_contra he
    have hle := closed_count hs he univ univ (fun _ _ _ => by simp)
    simp at hle
  obtain ⟨P,C,ht⟩ := hex
  have hn : i ∉ P := fun hi => h ⟨P,C,ht,hi⟩
  have hex' : ∃ j, j ∉ C := by
    by_contra! hh
    have he : C = univ := eq_univ_of_forall hh
    have hpc := ht.2
    rw [he,card_univ,Fintype.card_fin] at hpc
    have hu : P = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hpc])
    exact hn (hu.symm ▸ mem_univ i)
  exact prove_claim_11 n H hs P C ht hex' i hn

private lemma closed_reverse {M : GM n m} (hs : SimpleN M) (hgood : goodTU M)
    (P : Finset (Fin n)) (C : Finset (Fin m)) (hc : closedN M P C) : C.card ≤ P.card := by
  induction P using Finset.strongInductionOn generalizing C with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨x,hx⟩ := hp
      obtain ⟨U,hu,D,hd,h,_⟩ := find_piece hs hc x hx
      have h2 := hgood.2 U D h
      have h3 := ih _ (sdiff_ssubset hu h.1) _ (closed_sub hc h.2.1)
      have h4 := card_sdiff_add_card_eq_card hu
      have h5 := card_sdiff_add_card_eq_card hd
      omega
    have hnil : closedN M ∅ ∅ := fun _ _ _ => by simp
    have he := columns_follow hs hc hnil (by rw [not_nonempty_iff_eq_empty.mp hp])
    exact (card_le_card he).trans (Nat.zero_le _)

private lemma good_restriction (h : goodTU A)
    (hc : closedN A (univ.image f) (univ.image g)) : goodTU (A.submatrix f g) := by
  refine ⟨fun he => h.1 (lift_even A f g he),?_⟩
  intro U D h'
  have hsize := h.2 _ _ ((restrict_piece hc U D).mp h')
  rwa [card_image_of_injective _ f.injective,card_image_of_injective _ g.injective] at hsize

private lemma good_square {M : GM n n} (hs : SimpleN M) (h : goodTU M) :
    M.det^2 = 4^countUni M := by
  have hb : balancedParts M := by
    intro P C hc
    have h1 := closed_reverse hs h P C hc.2.1
    have h2 := closed_reverse hs h _ _ (closed_compl hc.2.1)
    rw [card_compl,card_compl,Fintype.card_fin] at h2
    have hp : P.card ≤ n := by simpa using card_le_univ P
    have hq : C.card ≤ n := by simpa using card_le_univ C
    omega
  exact blocksSq ((balanced_decomposition hs hb).resolve_left (fun he => h.1 he.1))

private lemma tree_order {M : GM (k+1) k} (hs : SimpleN M) (hc : connN M) (x : Fin (k+1)) :
    ∃ (r : Fin k ↪ Fin (k+1)) (w : Fin k ↪ Fin k),
      (∀ i, r i ≠ x) ∧ rootedN (M.submatrix r w) := by
  obtain ⟨r,w,hr,hw,hcol⟩ := grow hs hc (singleton_nonempty x) k (by rw [card_singleton]; omega)
  refine ⟨r,w,fun i he => hr i (mem_singleton.mpr he),Equiv.refl _,Equiv.refl _,?_,hw⟩
  intro i j hij
  change j < i at hij
  change M (r i) (w j) = 0
  by_contra hne
  obtain ⟨a,ha,he⟩ := (hcol j _ hne).resolve_left (hr i)
  exact (not_le.mpr hij) (r.injective he ▸ ha)

private lemma skip_root (i : Fin (n+1)) (u : Fin k ↪ Fin (n+1)) (hu : ∀ j, u j ≠ i) :
    ∃ v : Fin k ↪ Fin n, ∀ j, i.succAbove (v j) = u j := by
  have hex (j : Fin k) : u j ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact hu j
  choose v hv using hex
  have hinj : Function.Injective v := by
    intro x y h
    apply u.injective
    rw [← hv,← hv,h]
  exact ⟨⟨v,hinj⟩,hv⟩

private lemma assemble_root {M : GM (n+1) n} {i : Fin (n+1)}
    (hn : n = k+s) (v : Fin k ↪ Fin (n+1)) (w : Fin k ↪ Fin n)
    (u : Fin s ↪ Fin (n+1)) (d : Fin s ↪ Fin n)
    (h1 : ∀ a, v a ≠ i) (h2 : ∀ a, u a ≠ i)
    (h3 : ∀ a b, v a ≠ u b) (h4 : ∀ a b, w a ≠ d b)
    (hz : ∀ a b, M (u a) (w b) = 0) (hr : rootedN (M.submatrix v w)) :
    (dropN M i).det^2 = (M.submatrix u d).det^2 := by
  obtain ⟨v',hv'⟩ := skip_root i v h1
  obtain ⟨u',hu'⟩ := skip_root i u h2
  have h3' (a b) : v' a ≠ u' b := by
    intro he
    apply h3 a b
    rw [← hv',← hu',he]
  have hz' (a b) : dropN M i (u' a) (w b) = 0 := by
    change M (i.succAbove (u' a)) (w b) = 0
    rw [hu',hz]
  have H := upper_block (finCongr hn) v' w u' d h3' h4 hz'
  have hB : (dropN M i).submatrix v' w = M.submatrix v w := by
    ext a b
    change M (i.succAbove (v' a)) (w b) = M (v a) (w b)
    rw [hv']
  have hD : (dropN M i).submatrix u' d = M.submatrix u d := by
    ext a b
    change M (i.succAbove (u' a)) (d b) = M (u a) (d b)
    rw [hu']
  rw [relabelSq H,Matrix.det_submatrix_equiv_self,blockDetN,mul_pow,hB,hD,rootSq hr,one_mul]

private lemma tree_at_weight {M : GM (n+1) n} (hs : SimpleN M) (h : goodTU M)
    {i : Fin (n+1)} (hi : treeAt M i) : (dropN M i).det^2 = 4^countUni M := by
  obtain ⟨P,C,⟨hc,he⟩,hip⟩ := hi
  let k := C.card
  let s := n-k
  have hkn : C.card ≤ n := by simpa using card_le_univ C
  have hsum : n = k+s := by unfold s k; omega
  obtain ⟨v,hv⟩ := enumerate_set P (show P.card = k+1 from he)
  obtain ⟨w,hw⟩ := enumerate_set C (show C.card = k from rfl)
  obtain ⟨u,hu⟩ := enumerate_set Pᶜ (show Pᶜ.card = s by
    rw [card_compl,Fintype.card_fin,he]; unfold s k; omega)
  obtain ⟨d,hd⟩ := enumerate_set Cᶜ (show Cᶜ.card = s by rw [card_compl,Fintype.card_fin])
  have hC : compN M (univ.image v) (univ.image w) := by rwa [hv,hw]
  have hD : closedN M (univ.image u) (univ.image d) := by
    rw [hu,hd]
    exact closed_compl hc.2.1
  obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ univ.image v by rwa [hv])
  obtain ⟨a,b,ha,hr⟩ := tree_order (restrict_simple hs hC.2.1) (restrict_conn hC) j
  have h1 (p) : (a.trans v) p ≠ i := by
    rw [← hj]
    exact v.injective.ne (ha p)
  have h2 (p) : u p ∉ P := mem_compl.mp (hu ▸ mem_image_of_mem u (mem_univ p))
  have h3 (p) : d p ∉ C := mem_compl.mp (hd ▸ mem_image_of_mem d (mem_univ p))
  have h4 (p) : (a.trans v) p ∈ P := hv ▸ mem_image_of_mem v (mem_univ (a p))
  have h5 (p) : (b.trans w) p ∈ C := hw ▸ mem_image_of_mem w (mem_univ (b p))
  have h6 (p q) : M (u p) (b.trans w q) = 0 := by
    by_contra hz
    exact h2 p ((hc.2.1 _ _ hz).mpr (h5 q))
  have hdet := assemble_root (M := M) (i := i) hsum (a.trans v) (b.trans w) u d
    h1 (fun p h => h2 p (h.symm ▸ hip)) (fun p q h => h2 q (h ▸ h4 p))
    (fun p q h => h3 q (h ▸ h5 p)) h6 hr
  have hn : P.card ≠ C.card := by omega
  rw [hdet,count_piece hs hc hu hd,ite_eq_right hn,add_zero]
  exact good_square (restrict_simple hs hD) (good_restriction h hD)

theorem prove_claim_14 : Audit.A3111.claim_14 := by
  intro n m _ N hs _ i S H
  have hh : SimpleN H := selected_simple hs S
  exact ⟨not_good_zero hh i,fun h => ⟨fun hi => powers_of_two _ (tree_at_weight hh h hi),
    outside_tree_zero hh i⟩⟩

theorem prove_claim_21 : Audit.A3111.claim_21 := squared_formula Audit.A3111.squaresN

end Sub.S8400
