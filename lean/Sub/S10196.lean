import Mathlib
import Audit.A3529

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10196

open Audit.A3529

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {C : Clutter V}

-- On at most three points a packing of sets of size at least two has size at most one.
private lemma packing_one {W : Type} [Fintype W] [DecidableEq W] {B : Clutter W}
    (hn : (univ : Finset W).card ≤ 3) (he : ∀ e ∈ B.edges, 2 ≤ e.card) :
    B.beta1 ≤ 1 := by
  unfold Clutter.beta1
  apply Finset.sup_le
  intro M hm
  simp only [mem_filter,mem_powerset] at hm
  obtain ⟨hsub,hd⟩ := hm
  apply card_le_one.mpr
  intro f hf g hg
  by_contra hn'
  have h1 := he f (hsub hf)
  have h2 := he g (hsub hg)
  have h3 := (card_le_card (subset_univ (f ∪ g))).trans hn
  rw [card_union_of_disjoint (hd f hf g hg hn')] at h3
  omega

-- Contract the common core K of three proposed bases and delete all
-- other points except a,b,c. The resulting triangle cannot have König's property.
private lemma no_triangle (hp : C.HasPacking) {K : Finset V} {a b c : V}
    (hs : ∀ e ∈ C.edges, e.card = K.card+2)
    (ha : a ∉ K) (hb : b ∉ K) (hc : c ∉ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : K ∪ {a,b} ∈ C.edges) (eac : K ∪ {a,c} ∈ C.edges)
    (ebc : K ∪ {b,c} ∈ C.edges) : False := by
  let T : Finset V := {a,b,c}
  let D := univ \ (K ∪ T)
  let W := {v : V // v ∉ D ∧ v ∉ K}
  have hk : ∀ e ∈ C.edges, ¬ e ⊆ K := by
    intro e he hsub
    have := card_le_card hsub
    rw [hs e he] at this
    omega
  let B := C.minor D K hk
  have ht : (univ : Finset W).card ≤ 3 := by
    have hw : (univ : Finset W).card ≤ T.card := by
      apply card_le_card_of_injOn (fun x : W => x.val) _ (fun _ _ _ _ h => Subtype.ext h)
      intro v _
      by_contra h
      exact v.property.1 (mem_sdiff.mpr ⟨mem_univ _,fun he =>
        h ((mem_union.mp he).resolve_left v.property.2)⟩)
    exact hw.trans (by simp [T,hab,hac,hbc])
  let raw := (C.edges.filter (fun e => Disjoint e D)).image (fun e => e \ K)
  have hraw (t : Finset V) (ht : t ∈ raw) :
      2 ≤ t.card ∧ ∀ v ∈ t, v ∉ D ∧ v ∉ K := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨he,hd⟩ := mem_filter.mp he
    refine ⟨?_,?_⟩
    · have hu := card_sdiff_add_card e K
      have hl := card_le_card (show e ⊆ e ∪ K from subset_union_left)
      rw [hs e he] at hl
      omega
    intro v hv
    obtain ⟨hv,hk⟩ := mem_sdiff.mp hv
    exact ⟨disjoint_left.mp hd hv,hk⟩
  have hcard (e : Finset W) (he : e ∈ B.edges) : 2 ≤ e.card := by
    obtain ⟨f,hf,_,heq⟩ := (C.mem_minor_edges_iff D K hk e).mp he
    obtain ⟨hf1,hf2⟩ := hraw f hf
    have hs : f ⊆ e.image (fun v : W => v.val) := by
      intro v hv
      refine mem_image.mpr ⟨⟨v,hf2 v hv⟩,?_,rfl⟩
      rw [← heq]
      exact mem_preimage.mpr hv
    exact hf1.trans ((card_le_card hs).trans card_image_le)
  have ho : B.alpha0 ≤ 1 := (hp D K hk).le.trans (packing_one ht hcard)
  obtain ⟨S,hS,hcS⟩ := B.exists_vertexCover_card_alpha0
  have hsmall : S.card ≤ 1 := hcS.le.trans ho
  have hits (u v : V) (hu : u ∈ T) (hv : v ∈ T) (hu' : u ∉ K) (hv' : v ∉ K)
      (hne : u ≠ v) (he : K ∪ {u,v} ∈ C.edges) :
      ∃ w ∈ S, w.val = u ∨ w.val = v := by
    let f : Finset V := {u,v}
    have hf : f ∈ raw := by
      refine mem_image.mpr ⟨K ∪ {u,v},mem_filter.mpr ⟨he,?_⟩,?_⟩
      · apply disjoint_left.mpr
        intro x hx hd
        apply (mem_sdiff.mp hd).2
        apply mem_union.mpr
        rcases mem_union.mp hx with h|h
        · exact .inl h
        · right
          rcases mem_insert.mp h with rfl|h
          · exact hu
          · exact mem_singleton.mp h ▸ hv
      ext x
      simp only [f,mem_sdiff,mem_union,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,h'⟩
        exact h.resolve_left h'
      intro h
      refine ⟨Or.inr h,?_⟩
      rcases h with rfl|rfl
      · exact hu'
      · exact hv'
    have hp' : f.preimage (fun x : W => x.val) (fun _ _ _ _ h => Subtype.ext h) ∈ B.edges := by
      apply (C.mem_minor_edges_iff D K hk _).mpr
      refine ⟨f,hf,?_,rfl⟩
      intro g hg hsub
      exact eq_of_subset_of_card_le hsub ((show f.card ≤ 2 by simp [f,hne]).trans (hraw g hg).1)
    obtain ⟨w,hw⟩ := hS _ hp'
    obtain ⟨hw,hf'⟩ := mem_inter.mp hw
    exact ⟨w,hw,by simpa only [f,mem_insert,mem_singleton] using mem_preimage.mp hf'⟩
  obtain ⟨x,hx,hx'⟩ := hits a b (by simp [T]) (by simp [T]) ha hb hab eab
  obtain ⟨y,hy,hy'⟩ := hits a c (by simp [T]) (by simp [T]) ha hc hac eac
  obtain ⟨z,hz,hz'⟩ := hits b c (by simp [T]) (by simp [T]) hb hc hbc ebc
  rw [card_le_one.mp hsmall y hy x hx] at hy'
  rw [card_le_one.mp hsmall z hz x hx] at hz'
  rcases hx' with hx'|hx'
  · exact hz'.elim (fun h => hab (hx'.symm.trans h)) (fun h => hac (hx'.symm.trans h))
  exact hy'.elim (fun h => hab (h.symm.trans hx')) (fun h => hbc (hx'.symm.trans h))

variable {M : Matroid V}

omit [Fintype V] in
private lemma equal_size (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    {B E : Finset V} (hb : B ∈ C.edges) (he : E ∈ C.edges) : B.card = E.card := by
  simpa only [Set.ncard_coe_finset] using ((hC B).mp hb).ncard_eq_ncard_of_isBase ((hC E).mp he)

-- Fundamental cocircuit at a base element, including the element itself.
private def partners (C : Clutter V) (B : Finset V) (x : V) :=
  univ.filter fun y => y ∉ B.erase x ∧ insert y (B.erase x) ∈ C.edges

private lemma meets_partners (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    {B E : Finset V} (hb : B ∈ C.edges) (he : E ∈ C.edges) (x : V) (hx : x ∈ B) :
    (E ∩ partners C B x).Nonempty := by
  by_cases h : x ∈ E
  · exact ⟨x,mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,
      by rwa [insert_erase hx]⟩⟩⟩
  obtain ⟨y,⟨hy,hy'⟩,hnew⟩ :=
    ((hC B).mp hb).exchange_mem ((hC E).mp he) hx h
  refine ⟨y,mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,fun h => hy' (mem_erase.mp h).2,?_⟩⟩⟩
  apply (hC _).mpr
  rwa [coe_insert,coe_erase]

private lemma partners_disjoint (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    (hp : C.HasPacking) {B : Finset V} (hb : B ∈ C.edges)
    {x z : V} (hx : x ∈ B) (hz : z ∈ B) (hxz : x ≠ z) :
    Disjoint (partners C B x) (partners C B z) := by
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨hyx,hbx⟩ := (mem_filter.mp hy).2
  obtain ⟨hyz,hbz⟩ := (mem_filter.mp hy').2
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hyz (mem_erase.mpr ⟨hxz,hx⟩)
  have hzy : z ≠ y := by
    intro h
    subst y
    exact hyx (mem_erase.mpr ⟨hxz.symm,hz⟩)
  let K := (B.erase x).erase z
  have hk : K.card + 2 = B.card := by
    have h1 := card_erase_add_one hx
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hxz.symm,hz⟩ : z ∈ B.erase x)
    unfold K
    omega
  have hx' : x ∉ K := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hz' : z ∉ K := notMem_erase _ _
  have hy' : y ∉ K := fun h => hyx (mem_erase.mp h).2
  have hzK : insert z K = B.erase x := insert_erase (mem_erase.mpr ⟨hxz.symm,hz⟩)
  have hxK : insert x K = B.erase z := by
    unfold K
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hxz,hx⟩)]
  have hu (a b : V) : K ∪ {a,b} = insert a (insert b K) := by
    ext v
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  apply no_triangle hp (fun e he => (equal_size hC he hb).trans hk.symm) hx' hz' hy' hxz hxy hzy
  · rwa [hu,hzK,insert_erase hx]
  · rwa [hu,insert_comm,hxK]
  · rwa [hu,insert_comm,hzK]

private lemma once_in_each (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    (hp : C.HasPacking) {B E : Finset V} (hb : B ∈ C.edges) (he : E ∈ C.edges) :
    ∀ x ∈ B, (E ∩ partners C B x).card = 1 := by
  let f := fun x => E ∩ partners C B x
  have hd : (B : Set V).PairwiseDisjoint f := by
    intro x hx z hz hxz
    exact Disjoint.mono inter_subset_right inter_subset_right (partners_disjoint hC hp hb hx hz hxz)
  have hs : B.biUnion f ⊆ E := by
    intro v hv
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp h).1
  have hle := card_le_card hs
  rw [card_biUnion hd,← equal_size hC hb he] at hle
  have hlo : ∀ x ∈ B, 1 ≤ (f x).card := fun x hx => card_pos.mpr (meets_partners hC hb he x hx)
  have hsum : (∑ _x ∈ B, 1) = ∑ x ∈ B, (f x).card := by
    exact le_antisymm (sum_le_sum hlo) (by simpa using hle)
  exact fun x hx => ((sum_eq_sum_iff_of_le hlo).mp hsum x hx).symm

-- A support missing every edge has a zero-cost cover meeting every edge
-- exactly once. Minimize the number of zeros in a base, then take the
-- fundamental cocircuit of one of its zero-weight elements.
private lemma blocked_cover (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    (hp : C.HasPacking) (α : V → ℕ) (h : ∀ E ∈ C.edges, ∃ v ∈ E, α v = 0) :
    ∃ X : Finset V, (∀ E ∈ C.edges, (E ∩ X).card = 1) ∧ ∑ v ∈ X, α v = 0 := by
  by_cases he : C.edges.Nonempty
  · let z := fun v => if α v = 0 then (1:ℕ) else 0
    obtain ⟨B,hb,hmin⟩ := C.edges.exists_min_image (fun E => ∑ v ∈ E, z v) he
    obtain ⟨x,hx,h0⟩ := h B hb
    refine ⟨partners C B x,fun E hE => once_in_each hC hp hb hE x hx,?_⟩
    apply sum_eq_zero
    intro y hy
    obtain ⟨hy,hn⟩ := (mem_filter.mp hy).2
    have hmy := hmin _ hn
    rw [sum_insert hy,← add_sum_erase B z hx] at hmy
    by_contra hny
    simp [z,h0,hny] at hmy
  exact ⟨∅,fun E hE => (he ⟨E,hE⟩).elim,sum_empty⟩

omit [Fintype V] in
private lemma unit_sum (E X : Finset V) :
    (∑ v ∈ X, if v ∈ E then 1 else 0) = (E ∩ X).card := by
  rw [sum_boole,filter_mem_eq_inter,inter_comm]
  rfl

private lemma pack_units (hC : ∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V))
    (hp : C.HasPacking) (m : ℕ) (α : V → ℕ) (hm : ∑ v, α v ≤ m) :
    ∃ (X : Finset V) (y : Finset V → ℕ), (∀ E ∈ C.edges, (E ∩ X).card = 1) ∧
      (∀ v, ∑ E ∈ C.edges.filter (fun E => v ∈ E), y E ≤ α v) ∧
      ∑ v ∈ X, α v = ∑ E ∈ C.edges, y E := by
  induction m using Nat.strong_induction_on generalizing α with
  | ind m ih =>
    by_cases h : ∀ E ∈ C.edges, ∃ v ∈ E, α v = 0
    · obtain ⟨X,hx,he⟩ := blocked_cover hC hp α h
      exact ⟨X,fun _ => 0,hx,by simp,by simpa using he⟩
    push Not at h
    obtain ⟨E,hE,hpos⟩ := h
    let β := fun v => if v ∈ E then α v - 1 else α v
    have heq (v : V) : α v = β v + if v ∈ E then 1 else 0 := by
      by_cases hv : v ∈ E
      · have := hpos v hv
        simp only [β,ite_eq_left hv]
        omega
      simp [β,hv]
    have hsum (X : Finset V) : (∑ v ∈ X, α v) = (∑ v ∈ X, β v) + (E ∩ X).card := by
      rw [← unit_sum,← sum_add_distrib]
      exact sum_congr rfl (fun v _ => heq v)
    have hlt : (∑ v, β v) < m := by
      have hsum' := hsum univ
      rw [inter_univ] at hsum'
      have := card_pos.mpr (C.nonempty_mem E hE)
      omega
    obtain ⟨X,y,hx,hy,hopt⟩ := ih _ hlt β le_rfl
    let y' := fun F => y F + if F = E then 1 else 0
    have hy' (S : Finset (Finset V)) :
        (∑ F ∈ S, y' F) = (∑ F ∈ S, y F) + if E ∈ S then 1 else 0 := by
      unfold y'
      rw [sum_add_distrib,sum_ite_eq' S E (fun _ => 1)]
    refine ⟨X,y',hx,?_,?_⟩
    · intro v
      rw [hy',heq]
      simp only [mem_filter,hE,true_and]
      exact Nat.add_le_add_right (hy v) _
    rw [hsum,hx E hE,hopt,hy',ite_eq_left hE]

theorem prove_claim_18 : Audit.A3529.claim_18 := by
  intro V _ _ M C _ hC hp α
  obtain ⟨X,y,hx,hy,hopt⟩ := pack_units hC hp (∑ v, α v) α le_rfl
  refine ⟨fun v => if v ∈ X then 1 else 0,y,?_,hy,?_⟩
  · intro E hE
    rw [unit_sum,inter_comm,hx E hE]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact hopt

end Sub.S10196
