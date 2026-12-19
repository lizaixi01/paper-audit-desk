import Mathlib
import Audit.A2383

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8276

open Audit.A2383

open Finset

-- Edges are stored with the smaller endpoint first. For a positive
-- edge set P the weight at v is 2*d P v - d E v.
private abbrev Family := Finset Edge
private def hit (v : ℕ) (e : Edge) := e.1 = v ∨ e.2 = v
private instance (v : ℕ) (e : Edge) : Decidable (hit v e) := by unfold hit; infer_instance

private def d (E : Family) (v : ℕ) := (E.filter (hit v)).card
private def bar (x y : ℕ) : Edge := (min x y,max x y)
private def good (n : ℕ) (E : Family) := ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n
private def Ev (n : ℕ) (E : Family) := (range n).filter (fun v => d E v % 2 = 0)

variable {x y z n : ℕ} {E F P Q : Family} {e : Edge}

private lemma swap (x y : ℕ) : bar x y = bar y x := by simp [bar,min_comm,max_comm]

private lemma bar_eq : bar x y = bar z n ↔ (x=z ∧ y=n) ∨ (x=n ∧ y=z) := by
  simp only [bar,Prod.mk.injEq]
  omega

private lemma hits : hit z (bar x y) ↔ x=z ∨ y=z := by
  unfold hit bar
  simp only
  omega

private lemma ends (h : good n E) (he : e ∈ E) (hx : hit x e) :
    ∃ y, y ≠ x ∧ e = bar x y := by
  have ht := (h e he).1
  rcases hx with rfl | rfl
  · exact ⟨e.2,ht.ne.symm,by simp [bar,min_eq_left ht.le,max_eq_right ht.le]⟩
  exact ⟨e.1,ht.ne,by simp [bar,min_eq_right ht.le,max_eq_left ht.le]⟩

private lemma edge_bounds (h : good n E) (he : bar x y ∈ E) : x<n ∧ y<n ∧ x≠y := by
  have ht := h _ he
  simp only [bar] at ht
  omega

private lemma dpos : 0 < d E x ↔ ∃ e ∈ E, hit x e := by
  rw [d,card_pos]
  exact ⟨fun ⟨e,h⟩ => ⟨e,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
    fun ⟨e,h,f⟩ => ⟨e,mem_filter.mpr ⟨h,f⟩⟩⟩

private lemma d_add (hd : Disjoint E F) (v : ℕ) : d (E ∪ F) v = d E v + d F v := by
  unfold d
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

private lemma d_split (h : F ⊆ E) (v : ℕ) : d (E \ F) v + d F v = d E v := by
  rw [←d_add sdiff_disjoint,sdiff_union_of_subset h]

private lemma d_insert' (h : e ∉ E) (v : ℕ) :
    d (insert e E) v = d E v + (if hit v e then 1 else 0) := by
  unfold d
  rw [filter_insert]
  by_cases he : hit v e <;> simp [he,h]

private lemma d_insert (hne : x ≠ y) (h : bar x y ∉ E) (v : ℕ) :
    d (insert (bar x y) E) v = d E v + (if x=v then 1 else 0) + (if y=v then 1 else 0) := by
  rw [d_insert' h]
  simp only [hits]
  split_ifs <;> omega

private inductive Route : ℕ → ℕ → Family → Prop
  | nil (x : ℕ) : Route x x ∅
  | step {x y z : ℕ} {E : Family} : x ≠ y → bar x y ∉ E → Route y z E →
      Route x z (insert (bar x y) E)

private lemma parity (h : Route x y E) (v : ℕ) :
    d E v % 2 = ((if x=v then 1 else 0) + (if y=v then 1 else 0)) % 2 := by
  induction h with
  | nil x => by_cases h : x=v <;> simp [d,h]
  | @step x y z E he hn _ ih =>
    rw [d_insert he hn]
    split_ifs at * <;> omega

private lemma cat (h : Route x y E) (g : Route y z F) (hd : Disjoint E F) :
    Route x z (E ∪ F) := by
  induction h with
  | nil => simpa using g
  | @step x y t E he hn _ ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union]
    exact .step he (fun hm => (mem_union.mp hm).elim hn hd.1) (ih g hd.2)

private lemma splice (h : Route x y E) (g : Route z z F) (hd : Disjoint E F)
    (hz : z=x ∨ 0 < d E z) : Route x y (E ∪ F) := by
  induction h with
  | nil x =>
    have he : z=x := hz.resolve_right (by simp [d])
    subst z
    simpa using g
  | @step x u v E he hn h ih =>
    by_cases hx : z=x
    · subst z
      rw [union_comm]
      exact cat g (.step he hn h) hd.symm
    have ht := hz.resolve_left hx
    rw [d_insert he hn,ite_eq_right (Ne.symm hx)] at ht
    rw [disjoint_insert_left] at hd
    rw [insert_union]
    apply Route.step he (fun hm => (mem_union.mp hm).elim hn hd.1)
    apply ih hd.2
    split_ifs at ht <;> omega

private def MaxRoute (G : Family) (x y : ℕ) (T : Family) :=
  T ⊆ G ∧ Route x y T ∧ ∀ U ⊆ G, ∀ z, Route x z U → U.card ≤ T.card

private lemma maximal_route (G : Family) (x : ℕ) : ∃ y T, MaxRoute G x y T := by
  classical
  let A := G.powerset.filter (fun E => ∃ y, Route x y E)
  have hn : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),x,.nil x⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image A Finset.card hn
  obtain ⟨hs,y,ht⟩ := mem_filter.mp hT
  exact ⟨y,T,mem_powerset.mp hs,ht,fun U hu z he =>
    hm U (mem_filter.mpr ⟨mem_powerset.mpr hu,z,he⟩)⟩

private lemma terminal (h : good n E) (hr : MaxRoute E x y F) : d E y = d F y := by
  apply congrArg Finset.card
  ext e
  rw [mem_filter,mem_filter]
  refine ⟨?_,fun ⟨he,hy⟩ => ⟨hr.1 he,hy⟩⟩
  rintro ⟨he,hy⟩
  refine ⟨?_,hy⟩
  by_contra hn
  obtain ⟨z,hz,rfl⟩ := ends h he hy
  have ht : Route y z {bar y z} := .step hz.symm (notMem_empty _) (.nil z)
  have hh := hr.2.2 _ (union_subset hr.1 (singleton_subset_iff.mpr he)) z
    (cat hr.2.1 ht (disjoint_singleton_right.mpr hn))
  rw [union_comm,singleton_union,card_insert_of_notMem hn] at hh
  omega

-- No nonempty union of edge-bearing components has all degrees even.
private def rooted (E : Family) :=
  ∀ U ⊆ E, (∀ v, d U v % 2 = 0) →
    (∀ v, 0 < d U v → ∀ e ∈ E, hit v e → e ∈ U) → U = ∅

private lemma residual (h : good n E) (hc : rooted E) (hr : MaxRoute E x y F) :
    rooted (E \ F) := by
  intro U hu ev cl
  apply hc U (hu.trans sdiff_subset) ev
  intro v hv e he hv'
  by_cases hf : e ∈ F
  · obtain ⟨t,T,ht⟩ := maximal_route U v
    have hU : good n U := fun _ h' => h _ (mem_sdiff.mp (hu h')).1
    have heq : t = v := by
      have h0 := ev t
      rw [terminal hU ht] at h0
      have hp := parity ht.2.1 t
      by_contra hne
      rw [ite_eq_right (Ne.symm hne),ite_eq_left rfl] at hp
      omega
    subst t
    have ht' : Disjoint F T := disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (hu (ht.1 hb))).2 ha
    have hs := splice hr.2.1 ht.2.1 ht' (.inr (dpos.mpr ⟨_,hf,hv'⟩))
    have hle := hr.2.2 _ (union_subset hr.1 (ht.1.trans (hu.trans sdiff_subset))) _ hs
    rw [card_union_of_disjoint ht'] at hle
    have hd := terminal hU ht
    rw [card_eq_zero.mp (by omega : T.card = 0)] at hd
    exact (hv.not_ge (hd.trans (by simp [d])).le).elim
  exact cl v hv e (mem_sdiff.mpr ⟨he,hf⟩) hv'

-- Alternating signs on a trail. The last sign is encoded by b.
private lemma alternate (h : Route x y E) :
    ∃ P ⊆ E, ∃ b : ℕ, b ≤ 1 ∧ 2*P.card = E.card + b ∧
      ∀ v, 2*d P v + (if y=v then 1 else 0) =
        d E v + (if x=v then 1 else 0) + 2*b*(if y=v then 1 else 0) := by
  induction h with
  | nil x => exact ⟨∅,Subset.refl _,0,by decide,by simp,by simp [d]⟩
  | @step x y z E he hn _ ih =>
    obtain ⟨P,hP,b,hb,hsize,hs⟩ := ih
    have hn' : bar x y ∉ E \ P := fun h' => hn (mem_sdiff.mp h').1
    refine ⟨insert (bar x y) (E \ P),insert_subset_insert _ sdiff_subset,1-b,by omega,?_,?_⟩
    · rw [card_insert_of_notMem hn',card_insert_of_notMem hn]
      have := card_sdiff_add_card_eq_card hP
      omega
    intro v
    have hd := hs v
    have hv := d_split hP v
    rw [d_insert he hn',d_insert he hn]
    split_ifs at * <;> simp only [mul_one,mul_zero] at * <;> omega

private lemma sign_trail (h : Route x y E) :
    ∃ P ⊆ E, 2*P.card ≤ E.card + 2 ∧ ∀ v, d E v ≤ 2*d P v := by
  obtain ⟨P,hp,b,hb,hs,hd⟩ := alternate h
  by_cases he : d E y ≤ 2*d P y
  · refine ⟨P,hp,by omega,?_⟩
    intro v
    by_cases hv : y=v
    · exact hv ▸ he
    have hu := hd v
    rw [ite_eq_right hv,mul_zero] at hu
    omega
  have hy := hd y
  rw [ite_eq_left rfl,mul_one] at hy
  have hdif := d_split hp y
  obtain ⟨e,hm,he'⟩ := dpos.mp (by omega : 0 < d (E \ P) y)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hm
  refine ⟨insert e P,insert_subset h1 hp,?_,?_⟩
  · rw [card_insert_of_notMem h2]
    omega
  intro v
  rw [d_insert' h2]
  by_cases hv : y=v
  · subst v
    rw [ite_eq_left he']
    omega
  have hu := hd v
  rw [ite_eq_right hv,mul_zero] at hu
  omega

private lemma bound_v (h : good n E) (hp : 0 < d E x) : x < n := by
  obtain ⟨e,he,hx⟩ := dpos.mp hp
  have := h _ he
  rcases hx with rfl | rfl <;> omega

-- Start a longest trail at an odd vertex. Its terminal vertex is odd too.
-- If a new even component survived, a closed trail from that component
-- could be spliced into the chosen trail (lemma residual).
private lemma sign_root (E : Family) (h : good n E) (hr : rooted E) :
    ∃ P ⊆ E, 2*P.card + (Ev n E).card ≤ E.card + n ∧ ∀ v, d E v ≤ 2*d P v := by
  by_cases hn : E = ∅
  · subst E
    exact ⟨∅,Subset.refl _,by simp [Ev,d],by simp [d]⟩
  obtain ⟨x,hx⟩ : ∃ x, d E x % 2 ≠ 0 := by
    by_contra! he
    exact hn (hr E (Subset.refl _) he (fun _ _ _ h' _ => h'))
  obtain ⟨y,F,hf⟩ := maximal_route E x
  have hy := terminal h hf
  have hp := parity hf.2.1 y
  rw [ite_eq_left (rfl : y=y)] at hp
  have hxy : x ≠ y := by
    rintro rfl
    simp at hp
    omega
  rw [ite_eq_right hxy] at hp
  have hp' := parity hf.2.1 x
  rw [ite_eq_left (rfl : x=x),ite_eq_right hxy.symm] at hp'
  have hsub := hf.1
  have hlt : (E \ F).card < E.card := by
    have hh := card_sdiff_add_card_eq_card hsub
    have hc : 0 < F.card := by
      by_contra! hz
      rw [card_eq_zero.mp (by omega : F.card = 0)] at hp
      simp [d] at hp
    omega
  have hR : good n (E \ F) := fun _ h' => h _ (mem_sdiff.mp h').1
  obtain ⟨P,hP,h1,h2⟩ := sign_root (E \ F) hR (residual h hr hf)
  obtain ⟨Q,hQ,h3,h4⟩ := sign_trail hf.2.1
  have hd : Disjoint P Q := sdiff_disjoint.mono hP hQ
  refine ⟨P ∪ Q,union_subset (hP.trans sdiff_subset) (hQ.trans hsub),?_,?_⟩
  · have vx : x ∉ Ev n E := fun he => hx (mem_filter.mp he).2
    have vy : y ∉ Ev n E := fun he => by have := (mem_filter.mp he).2; omega
    have hle : insert x (insert y (Ev n E)) ⊆ Ev n (E \ F) := by
      intro v hv
      have hvd := d_split hsub v
      apply mem_filter.mpr
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨mem_range.mpr (bound_v h (by omega)),by omega⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨mem_range.mpr (bound_v h (by omega)),by omega⟩
      obtain ⟨hm,hev⟩ := mem_filter.mp hv
      have hpx : x ≠ v := by rintro rfl; omega
      have hpy : y ≠ v := by rintro rfl; omega
      have := parity hf.2.1 v
      rw [ite_eq_right hpx,ite_eq_right hpy] at this
      exact ⟨hm,by omega⟩
    have hu := card_le_card hle
    rw [card_insert_of_notMem (by simp [vx,hxy]),card_insert_of_notMem vy] at hu
    rw [card_union_of_disjoint hd]
    have := card_sdiff_add_card_eq_card hsub
    omega
  intro v
  rw [d_add hd,←d_split hsub v,mul_add]
  exact add_le_add (h2 v) (h4 v)
termination_by E.card

private def answer (n : ℕ) (E : Family) : Prop :=
  ∃ P ⊆ E, 2*P.card+1 ≤ E.card+n ∧
    ∀ e ∈ E, d E e.1 + d E e.2 + (if e ∈ P then 2 else 0) ≤ 2*d P e.1 + 2*d P e.2

-- Set F positive first. An odd residual degree gives positive weight
-- automatically. At an originally even, non-isolated vertex, F supplies
-- a positive contribution. Each newly even residual vertex saves one
-- unit of the weight bound from sign_root.
private lemma force (h : good n E) (hs : F ⊆ E) (hr : rooted (E \ F))
    (hc : F.card + 1 ≤ (Ev n (E \ F)).card)
    (ht : ∀ v ∈ Ev n E, 0 < d E v → 0 < d F v) : answer n E := by
  obtain ⟨P,hp,h1,h2⟩ := sign_root (E \ F) (fun _ h' => h _ (mem_sdiff.mp h').1) hr
  have hd : Disjoint P F := sdiff_disjoint.mono_left hp
  have pos (v : ℕ) (hv : 0 < d E v) : d E v + 1 ≤ 2*d (P ∪ F) v := by
    rw [d_add hd]
    have he := d_split hs v
    have := h2 v
    by_cases hm : d E v % 2 = 0
    · have := ht v (mem_filter.mpr ⟨mem_range.mpr (bound_v h hv),hm⟩) hv
      omega
    omega
  refine ⟨P ∪ F,union_subset (hp.trans sdiff_subset) hs,?_,?_⟩
  · rw [card_union_of_disjoint hd]
    have := card_sdiff_add_card_eq_card hs
    omega
  intro e he
  have h3 := pos e.1 (dpos.mpr ⟨_,he,.inl rfl⟩)
  have h4 := pos e.2 (dpos.mpr ⟨_,he,.inr rfl⟩)
  split <;> omega

private lemma choice (h : good n E) (hp : 0 < d E x) (hev : d E x % 2 = 0) (z : ℕ) :
    ∃ y, y ≠ x ∧ y ≠ z ∧ bar x y ∈ E := by
  have hg : 2 ≤ d E x := by omega
  obtain ⟨e,hm,he⟩ := exists_mem_notMem_of_card_lt_card (t := E.filter (hit x))
    (s := {bar x z}) (by rw [card_singleton]; exact hg)
  obtain ⟨he',hx⟩ := mem_filter.mp hm
  obtain ⟨y,hne,rfl⟩ := ends h he' hx
  exact ⟨y,hne,fun e => he (mem_singleton.mpr (congrArg (bar x) e)),he'⟩

private structure Trap (n : ℕ) (E F : Family) (A : Set ℕ) : Prop where
  nonempty : A.Nonempty
  mem : ∀ v ∈ A, v ∈ Ev n (E \ F)
  step : ∀ v ∈ A, ∀ u, bar v u ∈ E → bar v u ∉ F → u ∈ A
  next : ∀ v ∈ A, ∀ z, ∃ u ∈ A, u ≠ v ∧ u ≠ z ∧ bar v u ∈ E ∧ bar v u ∉ F

private lemma trapped (h : good n E) (hr : ¬rooted (E \ F)) : ∃ A, Trap n E F A := by
  unfold rooted at hr
  push Not at hr
  obtain ⟨U,hu,he,hc,hn⟩ := hr
  have hU : good n U := fun _ hm => h _ (mem_sdiff.mp (hu hm)).1
  let A := {v | 0 < d U v}
  refine ⟨A,?_,?_,?_,?_⟩
  · obtain ⟨e,hm⟩ := hn
    exact ⟨e.1,dpos.mpr ⟨e,hm,.inl rfl⟩⟩
  · intro v hv
    have eq : (E \ F).filter (hit v) = U.filter (hit v) := by
      ext e
      rw [mem_filter,mem_filter]
      exact ⟨fun g => ⟨hc v hv _ g.1 g.2,g.2⟩,fun g => ⟨hu g.1,g.2⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (bound_v hU hv),by unfold d; rw [eq]; exact he _⟩
  · intro v hv u hm hg
    exact dpos.mpr ⟨_,hc v hv _ (mem_sdiff.mpr ⟨hm,hg⟩) (hits.mpr (.inl rfl)),
      hits.mpr (.inr rfl)⟩
  · intro v hv z
    obtain ⟨u,h1,h2,h3⟩ := choice hU hv (he v) z
    exact ⟨u,dpos.mpr ⟨_,h3,hits.mpr (.inr rfl)⟩,h1,h2,mem_sdiff.mp (hu h3)⟩

private lemma barred {A : Set ℕ} (h : Trap n E F A) (v z : ℕ)
    (h1 : ∀ u ∈ A, u ≠ v → u ≠ z → bar v u ∈ E → bar v u ∈ F) : v ∉ A := by
  intro hv
  obtain ⟨u,hu,he,hn,hm,hf⟩ := h.next v hv z
  exact hf (h1 u hu he hn hm)

private lemma mark {A B : Finset ℕ} (he : Ev n E = A) (hs : F ⊆ E)
    (hb : ∀ v ∈ B, v<n)
    (test : ∀ v, v ∈ B ↔ ((if v ∈ A then 0 else 1) + d F v) % 2 = 0) :
    Ev n (E \ F) = B := by
  ext v
  rw [Ev,mem_filter,mem_range]
  by_cases hv : v<n
  · have h0 : v ∈ A ↔ d E v % 2 = 0 := by rw [←he,Ev,mem_filter,mem_range]; simp [hv]
    have := d_split hs v
    rw [test]
    split
    next hm => have := h0.mp hm; omega
    next hm => have := mt h0.mpr hm; omega
  · exact ⟨fun g => (hv g.1).elim,fun g => (hv (hb _ g)).elim⟩

private lemma tri {A : Set ℕ} (h : Trap n E F A) {a b c : ℕ}
    (hs : ∀ v ∈ A, v=a ∨ v=b ∨ v=c) (_hab : a≠b) (_hac : a≠c) :
    a ∈ A ∧ bar a b ∈ E ∧ bar a b ∉ F := by
  obtain ⟨u,hu⟩ := h.nonempty
  obtain ⟨v,hv,hvu,_⟩ := h.next u hu u
  obtain ⟨w,hw,hwu,hwv,_⟩ := h.next u hu v
  have ha : a ∈ A := by
    have h1 := hs _ hu
    have h2 := hs _ hv
    have h3 := hs _ hw
    grind
  obtain ⟨y,hy,hya,hyc,he,hf⟩ := h.next a ha c
  have : y=b := by rcases hs _ hy with h' | h' | h' <;> omega
  subst y
  exact ⟨ha,he,hf⟩

private lemma three_edges {a b c u v w : ℕ}
    (h : a≠u) (i : b≠v) (j : c≠w)
    (h1 : bar a u ≠ bar b v) (h2 : bar a u ≠ bar c w) (h3 : bar b v ≠ bar c w)
    (t : ℕ) :
    d {bar a u,bar b v,bar c w} t =
      (if a=t then 1 else 0)+(if u=t then 1 else 0)+
      (if b=t then 1 else 0)+(if v=t then 1 else 0)+
      (if c=t then 1 else 0)+(if w=t then 1 else 0) := by
  rw [d_insert h (by simp [h1,h2]),d_insert i (by simpa using h3),
    show ({bar c w} : Family) = insert (bar c w) ∅ by rfl,d_insert j (notMem_empty _)]
  simp [d]
  omega

private lemma two_special {a b : ℕ} (h : good n E) (hab : a ≠ b) (he : Ev n E = {a,b})
    (hs : F ⊆ E) (hc : F.card ≤ 3)
    (ha : 0 < d F a) (hb : 0 < d F b)
    {r s t u : ℕ} (h1 : r≠s) (h2 : r≠t) (h3 : r≠u) (h4 : s≠t) (h5 : s≠u)
    (h6 : t≠u) (hr : Ev n (E \ F) = {r,s,t,u})
    (hn : ¬answer n E) : ∃ A, Trap n E F A ∧ ∀ v ∈ A, v=r ∨ v=s ∨ v=t ∨ v=u := by
  have ht : ∀ v ∈ Ev n E, 0 < d E v → 0 < d F v := by
    rw [he]
    intro v hv _
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hs' : F.card+1 ≤ (Ev n (E \ F)).card := by
    rw [hr]
    simp [h1,h2,h3,h4,h5,h6]
    omega
  obtain ⟨A,hA⟩ := trapped (F := F) h (fun hroot => hn (force h hs hroot hs' ht))
  exact ⟨A,hA,fun v hv => by simpa only [hr,mem_insert,mem_singleton] using hA.mem v hv⟩

-- Force ax, ay and bz positive. The only possible closed even part
-- left over is the triangle xyz.
private lemma triangle_obstruction {a b : ℕ} (h : good n E) (hab : a ≠ b)
    (he : Ev n E = {a,b}) (hn : ¬answer n E)
    (ax : bar a x ∈ E) (ay : bar a y ∈ E) (bz : bar b z ∈ E)
    (hbx : b≠x) (haz : a≠z) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    b ≠ y ∧ bar y z ∈ E ∧
      (∀ i, bar b i ∈ E → i≠z → i≠x ∧ i≠y) ∧
      (∀ i, bar x i ∈ E → i=a ∨ i=y ∨ i=z) := by
  obtain ⟨ha,hx,hax⟩ := edge_bounds h ax
  obtain ⟨_,hy,hay⟩ := edge_bounds h ay
  obtain ⟨hb,hz,hbz⟩ := edge_bounds h bz
  let F := ({bar a x,bar a y,bar b z} : Family)
  have hs : F ⊆ E := insert_subset ax (insert_subset ay (singleton_subset_iff.mpr bz))
  have h1 : bar a x ≠ bar a y := by rw [Ne,bar_eq]; omega
  have h2 : bar a x ≠ bar b z := by rw [Ne,bar_eq]; omega
  have h3 : bar a y ≠ bar b z := by rw [Ne,bar_eq]; omega
  have hr : Ev n (E \ F) = {a,x,y,z} := by
    apply mark he hs
    · intro v hv; simp only [mem_insert,mem_singleton] at hv; omega
    intro v
    rw [show d F v = _ from three_edges hax hay hbz h1 h2 h3 v]
    by_cases h' : v ∈ ({a,b} : Finset ℕ)
    · rw [ite_eq_left h']; simp only [mem_insert,mem_singleton] at h' ⊢
      split_ifs <;> first | omega | grind
    rw [ite_eq_right h']; simp only [mem_insert,mem_singleton] at h' ⊢
    split_ifs <;> first | omega | grind
  obtain ⟨A,hA,hm⟩ := two_special h hab he hs
    (by simp [F,h1,h2,h3]) (dpos.mpr ⟨bar a x,by simp [F],hits.mpr (.inl rfl)⟩)
    (dpos.mpr ⟨bar b z,by simp [F],hits.mpr (.inl rfl)⟩) hax hay haz hxy hxz hyz hr hn
  have hna : a ∉ A := by
    apply barred hA a z
    intro v hv hv' hv'' _
    rcases hm _ hv with rfl | rfl | rfl | rfl <;> first | contradiction | simp [F]
  have ht (i : ℕ) (hi : i ∈ A) : i=x ∨ i=y ∨ i=z := (hm _ hi).resolve_left
    (fun e => hna (e ▸ hi))
  obtain ⟨hxA,_,_⟩ := tri hA ht hxy hxz
  have ht' (i : ℕ) (hi : i ∈ A) : i=y ∨ i=z ∨ i=x := by have := ht _ hi; omega
  obtain ⟨hyA,hyzE,hyz'⟩ := tri hA ht' hyz (Ne.symm hxy)
  have hby : b≠y := by rintro rfl; exact hyz' (by simp [F])
  refine ⟨hby,hyzE,?_,?_⟩
  · intro i hi hi'
    have hbA : b ∉ A := fun h' => by have := ht _ h'; omega
    have hiA : i ∉ A := by
      intro hm'
      apply hbA
      apply hA.step _ hm'
      · rw [swap]; exact hi
      simp only [F,mem_insert,mem_singleton,bar_eq]
      omega
    exact ⟨fun e => hiA (e.symm ▸ hxA),fun e => hiA (e.symm ▸ hyA)⟩
  intro i hi
  by_cases hia : i=a
  · exact .inl hia
  have hiA := hA.step _ hxA i hi (by simp only [F,mem_insert,mem_singleton,bar_eq]; omega)
  have := ht i hiA
  have := (edge_bounds h hi).2.2
  omega

private lemma no_three {a b : ℕ} (h : good n E) (hab : a ≠ b) (he : Ev n E = {a,b})
    (hn : ¬answer n E) (ax : bar a x ∈ E) (ay : bar a y ∈ E) (bz : bar b z ∈ E)
    (hbx : b≠x) (haz : a≠z) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : False := by
  obtain ⟨hby,hyz',hf,_⟩ := triangle_obstruction h hab he hn ax ay bz hbx haz hxy hxz hyz
  have hm : b ∈ Ev n E := by simp [he]
  have hpos : 0 < d E b := dpos.mpr ⟨_,bz,hits.mpr (.inl rfl)⟩
  obtain ⟨w,_,hw,bw⟩ := choice h hpos (mem_filter.mp hm).2 z
  obtain ⟨hwx,hwy⟩ := hf w bw hw
  have he' : Ev n E = {b,a} := by rw [he,pair_comm]
  obtain ⟨_,_,_,hg⟩ := triangle_obstruction h hab.symm he' hn bz bw ax haz hbx
    hw.symm hxz.symm hwx
  rw [swap] at hyz'
  have := hg y hyz'
  omega

private lemma no_outer {a b u v : ℕ} (h : good n E) (hab : a ≠ b)
    (he : Ev n E = {a,b}) (hn : ¬answer n E)
    (ax : bar a x ∈ E) (by' : bar b y ∈ E) (bx : bar b x ∈ E) (hxy : x≠y)
    (uv : bar u v ∈ E) (hu : u∉({a,b,x,y} : Finset ℕ)) (hv : v∉({a,b,x,y} : Finset ℕ)) :
    False := by
  obtain ⟨_,hx,hax⟩ := edge_bounds h ax
  obtain ⟨_,hy,hby⟩ := edge_bounds h by'
  obtain ⟨_,_,hbx⟩ := edge_bounds h bx
  obtain ⟨hun,hvn,huv⟩ := edge_bounds h uv
  simp only [mem_insert,mem_singleton] at hu hv
  let F := ({bar a x,bar b y,bar u v} : Family)
  have hs : F ⊆ E := insert_subset ax (insert_subset by' (singleton_subset_iff.mpr uv))
  have h1 : bar a x ≠ bar b y := by rw [Ne,bar_eq]; omega
  have h2 : bar a x ≠ bar u v := by rw [Ne,bar_eq]; omega
  have h3 : bar b y ≠ bar u v := by rw [Ne,bar_eq]; omega
  have hr : Ev n (E \ F) = {x,y,u,v} := by
    apply mark he hs
    · intro i hi; simp only [mem_insert,mem_singleton] at hi; omega
    intro i
    rw [show d F i = _ from three_edges hax hby huv h1 h2 h3 i]
    simp only [mem_insert,mem_singleton]
    grind
  obtain ⟨A,hA,hm⟩ := two_special h hab he hs
    (by simp [F,h1,h2,h3]) (dpos.mpr ⟨bar a x,by simp [F],hits.mpr (.inl rfl)⟩)
    (dpos.mpr ⟨bar b y,by simp [F],hits.mpr (.inl rfl)⟩) hxy (by omega) (by omega)
    (by omega) (by omega) huv hr hn
  have hnx : x ∉ A := by
    intro hx'
    have hb := hA.step _ hx' b (by rw [swap]; exact bx)
      (by simp only [F,mem_insert,mem_singleton,bar_eq]; omega)
    have := hm b hb
    omega
  have ht (i : ℕ) (hi : i ∈ A) : i=u ∨ i=v ∨ i=y := by
    have := hm _ hi
    have : i ≠ x := fun e => hnx (e ▸ hi)
    omega
  exact (tri hA ht huv (by omega)).2.2 (by simp [F])

private lemma degree_le_two (h : good n E)
    (hs : ∀ v, bar x v ∈ E → v=y ∨ v=z) : d E x ≤ 2 := by
  have he : E.filter (hit x) ⊆ {bar x y,bar x z} := by
    intro e hem
    obtain ⟨he,hx⟩ := mem_filter.mp hem
    obtain ⟨v,_,rfl⟩ := ends h he hx
    rcases hs v he with rfl | rfl <;> simp
  exact (card_le_card he).trans ((card_insert_le _ _).trans (by simp))

private lemma degree_ge_two (h : good n E) (e : bar x y ∈ E) (f : bar x z ∈ E)
    (hne : y≠z) : 2 ≤ d E x := by
  have h1 := (edge_bounds h e).2.2
  have h2 := (edge_bounds h f).2.2
  have he : bar x y ≠ bar x z := by rw [Ne,bar_eq]; omega
  have hs : ({bar x y,bar x z} : Family) ⊆ E.filter (hit x) :=
    insert_subset (mem_filter.mpr ⟨e,hits.mpr (.inl rfl)⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨f,hits.mpr (.inl rfl)⟩))
  unfold d
  simpa [he] using card_le_card hs

private lemma reversed (h : bar x y ∈ E) : bar y x ∈ E := by rw [swap]; exact h

private lemma odd_at {a b : ℕ} (h : good n E) (he : Ev n E = {a,b})
    (ha : a≠x) (hb : b≠x) (hp : 0 < d E x) : d E x % 2 ≠ 0 := by
  intro hm
  have hx : x ∈ Ev n E := mem_filter.mpr ⟨mem_range.mpr (bound_v h hp),hm⟩
  rw [he,mem_insert,mem_singleton] at hx
  omega

private lemma one_negative {a : ℕ} (h : good n E) (hc : E.card ≤ n+1)
    (ax : bar a x ∈ E) (ha : 2 ≤ d E a) (hx : 3 ≤ d E x)
    (ho : ∀ v, bar a v ∈ E → v≠x → 2 ≤ d E v) : answer n E := by
  let P := E.erase (bar a x)
  have hax := (edge_bounds h ax).2.2
  have hs (v : ℕ) : d P v + (if a=v then 1 else 0) + (if x=v then 1 else 0) = d E v := by
    rw [←d_insert hax (show bar a x ∉ P from notMem_erase _ _),show P = E.erase _ from rfl,
      insert_erase ax]
  have ge (v : ℕ) (hv : 0 < d E v) :
      d E v ≤ 2*d P v ∧ (v≠a → d E v+1 ≤ 2*d P v) ∧
        (v≠a → v≠x → 2 ≤ d E v → d E v+2 ≤ 2*d P v) := by
    have hv' := hs v
    by_cases e : v=a
    · subst v; simp [hax.symm] at hv'; omega
    by_cases e' : v=x
    · subst v; simp [hax] at hv'; omega
    rw [ite_eq_right (Ne.symm e),ite_eq_right (Ne.symm e')] at hv'
    omega
  refine ⟨P,erase_subset _ _,?_,?_⟩
  · have := card_erase_add_one ax
    unfold P
    omega
  rintro ⟨u,v⟩ he
  have huv : u < v := (h _ he).1
  have hu := ge u (dpos.mpr ⟨_,he,.inl rfl⟩)
  have hv := ge v (dpos.mpr ⟨_,he,.inr rfl⟩)
  simp only
  split
  next hm =>
    have hneq := (mem_erase.mp hm).1
    have heq : (u,v) = bar u v := by simp [bar,min_eq_left huv.le,max_eq_right huv.le]
    rw [heq] at he hneq
    by_cases h1 : u=a
    · subst u
      have h' := ho v he (by rintro rfl; contradiction)
      have : v≠x := by rintro rfl; contradiction
      omega
    by_cases h2 : v=a
    · subst v
      have : u≠x := by rintro rfl; exact hneq (swap _ _)
      have h' := ho _ (reversed he) this
      omega
    omega
  next => omega

-- When the two special vertices have only the same small set of
-- neighbours, every other vertex outside this set is a leaf, unless
-- there is a third edge we can force.
private lemma few_edges {a b r : ℕ} (h : good n E) (hab : a≠b) (he : Ev n E = {a,b})
    (hn : ¬answer n E) (ax : bar a x ∈ E) (bx : bar b x ∈ E)
    (by' : bar b y ∈ E) (hxy : x≠y) (hr : r=b ∨ r=y)
    (hA : ∀ v, bar a v ∈ E → v=x ∨ v=r)
    (hB : ∀ v, bar b v ∈ E → v=x ∨ v=y) : E.card ≤ n+1 := by
  let K := ({a,b,x,y} : Finset ℕ)
  let W := range n \ K
  let C : Family := if y=a then ∅ else {bar x y}
  obtain ⟨ha,hx,hax⟩ := edge_bounds h ax
  obtain ⟨hb,hy,hby⟩ := edge_bounds h by'
  have hbx := (edge_bounds h bx).2.2
  have hw : W.card + K.card = n := by
    have hs : K ⊆ range n := by
      intro v hv
      simp only [K,mem_insert,mem_singleton] at hv
      rw [mem_range]
      omega
    exact (card_sdiff_add_card_eq_card hs).trans (card_range _)
  have hk : 4+C.card ≤ K.card+1 := by
    by_cases e : y=a
    · subst y
      simp [C,K,hbx,hby,hxy]
    · simp [C,K,e,hab,hax,hbx,hby,hxy,Ne.symm e]
  have hvw (v : ℕ) (hv : v∈W) : d E v ≤ 1 := by
    have hm := (mem_sdiff.mp hv).2
    have hnot := hm
    simp only [K,mem_insert,mem_singleton] at hm
    have hnbr (u : ℕ) (e : bar v u ∈ E) : u=x ∨ u=y := by
      have hu : u ∈ K := by
        by_contra hu
        exact no_outer h hab he hn ax by' bx hxy e hnot hu
      simp only [K,mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | h' | h'
      · have := hA _ (reversed e)
        omega
      · have := hB _ (reversed e)
        omega
      · exact .inl h'
      exact .inr h'
    have hle := degree_le_two h hnbr
    by_contra! h'
    have := odd_at (x := v) h he (by omega) (by omega) (by omega)
    omega
  let O := W.biUnion (fun v => E.filter (hit v))
  have ho : O.card ≤ W.card := by
    calc
      _ ≤ ∑ v ∈ W, d E v := card_biUnion_le
      _ ≤ ∑ _ ∈ W, (1:ℕ) := sum_le_sum hvw
      _ = _ := by simp
  let A := E.filter (hit a)
  let B := E.filter (hit b)
  have hsub : E ⊆ ((A ∪ B) ∪ C) ∪ O := by
    intro e hem
    have hout (u : ℕ) (hu : hit u e) (hu' : u ∉ K) : e ∈ O :=
      mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨mem_range.mpr
        (bound_v h (dpos.mpr ⟨_,hem,hu⟩)),hu'⟩,mem_filter.mpr ⟨hem,hu⟩⟩
    by_cases h1 : e.1 ∈ K
    · by_cases h2 : e.2 ∈ K
      · apply mem_union_left
        by_cases h3 : hit a e
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hem,h3⟩))
        by_cases h4 : hit b e
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hem,h4⟩))
        apply mem_union_right
        simp only [K,mem_insert,mem_singleton] at h1 h2
        unfold hit at h3 h4
        have hlt := (h e hem).1
        unfold C
        rw [ite_eq_right (by omega : y≠a),mem_singleton]
        exact Prod.ext (by simp only [bar]; omega) (by simp only [bar]; omega)
      exact mem_union_right _ (hout _ (.inr rfl) h2)
    exact mem_union_right _ (hout _ (.inl rfl) h1)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le (A ∪ B) C
  have h3 := card_union_le A B
  have h4 : A.card ≤ 2 := degree_le_two h hA
  have h5 : B.card ≤ 2 := degree_le_two h hB
  omega

private lemma even_degree (he : x ∈ Ev n E) : d E x % 2 = 0 := (mem_filter.mp he).2

-- Choose two distinct neighbours outside the pair if possible. Any further
-- distinct choice would give the three forced edges of no_three. Thus
-- only a common pair of neighbours or a common single neighbour remains.
private lemma even_pair {a b : ℕ} (h : good n E) (hab : a ≠ b) (he : Ev n E = {a,b})
    (ha : 0 < d E a) (hb : 0 < d E b) : answer n E := by
  by_contra hn
  have ea := even_degree (show a ∈ Ev n E by simp [he])
  have eb := even_degree (show b ∈ Ev n E by simp [he])
  by_cases dis : ∃ x z, bar a x ∈ E ∧ bar b z ∈ E ∧ b ≠ x ∧ a ≠ z ∧ x ≠ z
  · obtain ⟨x,z,ax,bz,hbx,haz,hxz⟩ := dis
    have hax := (edge_bounds h ax).2.2
    have hbz := (edge_bounds h bz).2.2
    have hA (u : ℕ) (au : bar a u ∈ E) : u=x ∨ u=z := by
      by_contra! hv
      exact no_three h hab he hn ax au bz hbx haz hv.1.symm hxz hv.2
    have hB (u : ℕ) (bu : bar b u ∈ E) : u=x ∨ u=z := by
      by_contra! hv
      exact no_three h hab.symm (by rw [he,pair_comm]) hn bz bu ax haz hbx
        hv.2.symm hxz.symm hv.1
    obtain ⟨v,_,hv,av⟩ := choice h ha ea x
    obtain ⟨w,_,hw,bw⟩ := choice h hb eb z
    have az : bar a z ∈ E := (hA _ av).resolve_left hv ▸ av
    have bx : bar b x ∈ E := (hB _ bw).resolve_right hw ▸ bw
    have hc := few_edges h hab he hn ax bx bz hxz (.inr rfl) hA hB
    have hdx := degree_ge_two h (reversed ax) (reversed bx) hab
    have ho := odd_at h he hax hbx (by omega)
    apply hn
    apply one_negative h hc ax (by omega) (by omega)
    intro i hi hix
    rw [(hA _ hi).resolve_left hix]
    exact degree_ge_two h (reversed az) (reversed bz) hab
  obtain ⟨x,hxa,hxb,ax⟩ := choice h ha ea b
  obtain ⟨z,_,hza,bz⟩ := choice h hb eb a
  have heq : x=z := by
    by_contra h'
    exact dis ⟨x,z,ax,bz,hxb.symm,hza.symm,h'⟩
  subst z
  have hA (u : ℕ) (au : bar a u ∈ E) : u=x ∨ u=b := by
    by_contra! hv
    exact dis ⟨u,x,au,bz,hv.2.symm,hxa.symm,hv.1⟩
  have hB (u : ℕ) (bu : bar b u ∈ E) : u=x ∨ u=a := by
    by_contra! hv
    exact dis ⟨x,u,ax,bu,hxb.symm,hv.2.symm,hv.1.symm⟩
  obtain ⟨v,_,hv,av⟩ := choice h ha ea x
  have ab : bar a b ∈ E := (hA _ av).resolve_left hv ▸ av
  have hc := few_edges h hab he hn ax bz (reversed ab) hxa (.inl rfl) hA hB
  have hdx := degree_ge_two h (reversed ax) (reversed bz) hab
  have ho := odd_at h he hxa.symm hxb.symm (by omega)
  apply hn
  apply one_negative h hc ax (by omega) (by omega)
  intro i hi hix
  rw [(hA _ hi).resolve_left hix]
  omega

private lemma even_one {a : ℕ} (h : good n E) (ha : a ∈ Ev n E)
    (hp : 0 < d E a) (only : ∀ v ∈ Ev n E, 0 < d E v → v=a) : answer n E := by
  obtain ⟨x,hxa,_,ax⟩ := choice h hp (even_degree ha) a
  obtain ⟨y,hya,hyx,ay⟩ := choice h hp (even_degree ha) x
  let F := ({bar a x,bar a y} : Family)
  have hsub : F ⊆ E := insert_subset ax (singleton_subset_iff.mpr ay)
  have hne : bar a x ≠ bar a y := by rw [Ne,bar_eq]; omega
  have hxi : x ∉ Ev n E := fun he =>
    hxa (only _ he (dpos.mpr ⟨_,ax,hits.mpr (.inr rfl)⟩))
  have hyi : y ∉ Ev n E := fun he =>
    hya (only _ he (dpos.mpr ⟨_,ay,hits.mpr (.inr rfl)⟩))
  have hr : Ev n (E \ F) = insert x (insert y (Ev n E)) := by
    apply mark (rfl : Ev n E = Ev n E) hsub
    · intro v hv
      simp only [mem_insert] at hv
      rcases hv with rfl | rfl | hm
      · exact (edge_bounds h ax).2.1
      · exact (edge_bounds h ay).2.1
      exact mem_range.mp (mem_filter.mp hm).1
    intro v
    rw [show F = insert (bar a x) (insert (bar a y) ∅) from rfl,
      d_insert hxa.symm (by simpa using hne),d_insert hya.symm (notMem_empty _)]
    simp only [mem_insert,show d ∅ v = 0 by simp [d]]
    grind
  have hroot : rooted (E \ F) := by
    by_contra hn
    obtain ⟨A,hA⟩ := trapped h hn
    have hm (v : ℕ) (hv : v ∈ A) : v=x ∨ v=y ∨ v=a := by
      have hx := hA.mem v hv
      rw [hr,mem_insert,mem_insert] at hx
      obtain ⟨u,_,_,_,e,_⟩ := hA.next v hv v
      exact hx.imp_right (fun g => g.imp_right (fun hg =>
        only v hg (dpos.mpr ⟨_,e,hits.mpr (.inl rfl)⟩)))
    have ht (v : ℕ) (hv : v ∈ A) : v=a ∨ v=x ∨ v=y := by have := hm _ hv; omega
    exact (tri hA ht hxa.symm hya.symm).2.2 (by simp [F])
  refine force h hsub hroot ?_ ?_
  · have hpos : 0 < (Ev n E).card := card_pos.mpr ⟨_,ha⟩
    rw [hr,card_insert_of_notMem (show x ∉ insert y (Ev n E) by simp [hyx.symm,hxi]),card_insert_of_notMem hyi]
    have : F.card = 2 := by simp [F,hne]
    omega
  intro v hv he
  rw [only v hv he]
  exact dpos.mpr ⟨bar a x,by simp [F],hits.mpr (.inl rfl)⟩

private lemma sign_all (h : good n E) (h1 : 1 ≤ (Ev n E).card)
    (h2 : (Ev n E).card ≤ 2) : answer n E := by
  by_cases hp : ∃ a ∈ Ev n E, 0 < d E a
  · obtain ⟨a,ha,hp⟩ := hp
    by_cases hq : ∃ b ∈ Ev n E, 0 < d E b ∧ b≠a
    · obtain ⟨b,hb,hb',hne⟩ := hq
      have he : ({a,b} : Finset ℕ) = Ev n E := eq_of_subset_of_card_le
        (insert_subset ha (singleton_subset_iff.mpr hb)) (by simpa [hne.symm] using h2)
      exact even_pair h hne.symm he.symm hp hb'
    exact even_one h ha hp fun v hv he => by
      by_contra hn
      exact hq ⟨v,hv,he,hn⟩
  have hr : rooted (E \ ∅) := by
    by_contra hn
    obtain ⟨A,hA⟩ := trapped h hn
    obtain ⟨v,hv⟩ := hA.nonempty
    obtain ⟨u,_,_,_,he,_⟩ := hA.next v hv v
    exact hp ⟨v,by simpa using hA.mem v hv,dpos.mpr ⟨_,he,hits.mpr (.inl rfl)⟩⟩
  exact force h (empty_subset _) hr (by simpa using h1)
    (fun v hv he => (hp ⟨v,hv,he⟩).elim)

-- The union of the two incidence sets counts the tested edge just once.
private lemma inc_count (h : good n E) (e : Edge) (he : e.1 < e.2) :
    (E.filter (fun f => incident e f)).card + (if e ∈ E then 1 else 0) =
      d E e.1 + d E e.2 := by
  let A := E.filter (hit e.1)
  let B := E.filter (hit e.2)
  have hu : E.filter (fun f => incident e f) = A ∪ B := by
    ext f
    simp only [A,B,mem_filter,mem_union,hit,incident,Bool.or_eq_true,beq_iff_eq]
    grind
  have hi : A ∩ B = if e ∈ E then {e} else ∅ := by
    ext f
    have hf : f ∈ E → f.1 < f.2 := fun hm => (h _ hm).1
    by_cases hm : e ∈ E <;>
      simp only [A,B,mem_inter,mem_filter,hit,hm,ite_true,ite_false,mem_singleton,notMem_empty]
    · constructor
      · rintro ⟨⟨h',h₁⟩,_,h₂⟩
        have := hf h'
        exact Prod.ext (by omega) (by omega)
      · rintro rfl
        exact ⟨⟨hm,.inl rfl⟩,hm,.inr rfl⟩
    · rw [iff_false]
      rintro ⟨⟨h',h₁⟩,_,h₂⟩
      have := hf h'
      exact hm ((show f=e from Prod.ext (by omega) (by omega)) ▸ h')
  have hc : (A ∩ B).card = if e ∈ E then 1 else 0 := by rw [hi]; split <;> simp
  rw [hu,←hc,card_union_add_card_inter]
  rfl

private lemma domination (h : good n E) (hp : P ⊆ E)
    (hs : ∀ e ∈ E, d E e.1 + d E e.2 + (if e ∈ P then 2 else 0) ≤ 2*d P e.1 + 2*d P e.2)
    (e : Edge) (he : e ∈ E) :
    (E.filter (fun f => incident e f)).card < 2 * (P.filter (fun f => incident e f)).card := by
  have h1 := inc_count h e (h _ he).1
  have h2 := inc_count (E := P) (n := n) (fun _ hm => h _ (hp hm)) e (h _ he).1
  rw [ite_eq_left he] at h1
  have h3 := hs _ he
  by_cases h' : e ∈ P
  · rw [ite_eq_left h'] at h2 h3
    omega
  rw [ite_eq_right h'] at h2 h3
  omega

-- Connect the finite-set proof to the two nested bit-mask searches.
private def selected (L : List Edge) (m : ℕ) : List Edge :=
  (L.zipIdx.filter (fun (_,i) => m/2^i%2 == 1)).map Prod.fst

private lemma select_cons (e : Edge) (L : List Edge) (m : ℕ) :
    selected (e::L) m =
      if m%2=1 then e::selected L (m/2) else selected L (m/2) := by
  by_cases h : m%2=1 <;>
    simp [selected,List.zipIdx_cons,List.zipIdx_succ,h,List.filter_map,
      Function.comp_def,Nat.div_div_eq_div_mul,pow_succ']

private lemma selected_sub (L : List Edge) (m : ℕ) :
    (selected L m).Sublist L := by
  induction L generalizing m with
  | nil => simp [selected]
  | cons e L ih =>
    rw [select_cons]
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

private lemma select_mask (L : List Edge) (P : Family) :
    ∃ m < 2^L.length, selected L m = L.filter (fun e => e ∈ P) := by
  induction L with
  | nil => exact ⟨0,by simp,by simp [selected]⟩
  | cons e L ih =>
    obtain ⟨m,hm,he⟩ := ih
    rw [List.length_cons,pow_succ]
    by_cases h : e ∈ P
    · refine ⟨2*m+1,by omega,?_⟩
      rw [select_cons,show (2*m+1)%2=1 by omega,ite_eq_left rfl,
        show (2*m+1)/2=m by omega,he]
      simp [h]
    refine ⟨2*m,by omega,?_⟩
    rw [select_cons,ite_eq_right (show (2*m)%2≠1 by omega),
      show (2*m)/2=m by omega,he]
    simp [h]

private def potential (n : ℕ) : List Edge :=
  (List.range n).flatMap fun b => (List.range b).map (·,b)

private lemma potential_nodup (n : ℕ) : (potential n).Nodup := by
  unfold potential
  rw [List.flatMap_def,List.nodup_flatten,List.pairwise_map]
  constructor
  · intro L hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    exact List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
  apply List.nodup_range.pairwise_of_forall_ne
  intro x _ y _ h
  apply List.disjoint_left.mpr
  intro e he he'
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,_,heq⟩ := List.mem_map.mp he'
  exact h (congrArg Prod.snd heq.symm)

private lemma filtered_length (L : List Edge) (hn : L.Nodup) (p : Edge → Bool) :
    (L.filter p).length = (L.toFinset.filter (fun e => p e)).card := by
  rw [←List.toFinset_card_of_nodup (hn.filter p),List.toFinset_filter]

private lemma even_iff (L : List Edge) (hn : L.Nodup) (n : ℕ) :
    ((List.range n).filter fun v =>
      ((L.filter fun (a,b) => a == v || b == v).length)%2 == 0).length =
    (Ev n L.toFinset).card := by
  have he (v : ℕ) : (L.filter fun (a,b) => a == v || b == v).length = d L.toFinset v := by
    rw [filtered_length _ hn]
    unfold d
    apply congrArg Finset.card
    ext e
    simp [hit]
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter]
  apply congrArg Finset.card
  ext v
  simp [Ev,he]

private lemma check_one (L : List Edge) (hn : L.Nodup) (hg : good n L.toFinset) :
    checkGraph n L = true := by
  unfold checkGraph
  dsimp only
  rw [even_iff L hn n]
  split
  · rfl
  next he =>
    have hp : (Ev n L.toFinset).card = 1 ∨ (Ev n L.toFinset).card = 2 := by
      by_contra! h
      simp [h.1,h.2] at he
    obtain ⟨P,hP,hc,hs⟩ := sign_all hg (by omega) (by omega)
    obtain ⟨m,hm,hm'⟩ := select_mask L P
    let X := selected L m
    have hx : X.toFinset = P := by
      unfold X
      rw [hm',List.toFinset_filter]
      ext e
      simp only [mem_filter,decide_eq_true_eq]
      exact ⟨fun h => h.2,fun h => ⟨hP h,h⟩⟩
    have hn' : X.Nodup := (selected_sub L m).nodup hn
    have hx' : X.length = P.card := by rw [←List.toFinset_card_of_nodup hn',hx]
    apply List.any_eq_true.mpr
    refine ⟨m,List.mem_range.mpr hm,?_⟩
    change (decide (2*X.length ≤ n-1+L.length) && L.all (fun e =>
      decide (2*(X.filter (incident e)).length > (L.filter (incident e)).length))) = true
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    constructor
    · rw [hx']
      rw [List.toFinset_card_of_nodup hn] at hc
      omega
    intro e he
    rw [decide_eq_true_eq,filtered_length X hn',filtered_length L hn,hx]
    exact domination hg hP hs e (List.mem_toFinset.mpr he)

theorem prove_claim_1 : Audit.A2383.claim_1 := by
  intro n _
  change ((List.range (2^(potential n).length)).all fun m =>
    checkGraph n (selected (potential n) m)) = true
  apply List.all_eq_true.mpr
  intro m _
  have hs := selected_sub (potential n) m
  apply check_one _ (hs.nodup (potential_nodup n))
  intro e he
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp (hs.subset (List.mem_toFinset.mp he))
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hu,List.mem_range.mp hv⟩

end Sub.S8276
