import Mathlib
import Audit.A3635
import Audit.A3635s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s12

open Finset Audit.A3635 Audit.A3635s12

private def idx {X : Type} (f : X ↪ ℕ) : Finset X ↪ EFV := ⟨map f,map_injective f⟩

private theorem encode {X : Type} [Fintype X] (f : X ↪ ℕ) (E : Finset (Finset X)) :
    onV (univ.map f) (E.map (idx f)) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact map_subset_map.mpr (subset_univ a)

private theorem decode (V : EFV) (H : EFH) (h : onV V H) :
    ∃ E : Finset (Finset V), H = E.map (idx (Function.Embedding.subtype (· ∈ V))) := by
  classical
  let f := Function.Embedding.subtype (· ∈ V)
  refine ⟨univ.filter (fun e : Finset V => idx f e ∈ H),?_⟩
  ext x
  constructor
  · intro hx
    have e : idx f (x.subtype (· ∈ V)) = x := by
      ext i
      change i ∈ map f _ ↔ i ∈ x
      constructor
      · intro hi
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
        exact mem_subtype.mp hu
      · intro hi
        exact mem_map.mpr ⟨⟨i,h _ hx hi⟩,mem_subtype.mpr hi,rfl⟩
    exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ha).2

private theorem inter {X : Type} [DecidableEq X] (f : X ↪ ℕ) (a b : Finset X) :
    (idx f a ∩ idx f b).card = (a ∩ b).card := by
  change (map f a ∩ map f b).card = _
  rw [← map_inter,card_map]

private theorem lin {X : Type} [DecidableEq X] (f : X ↪ ℕ) (E : Finset (Finset X)) :
    linearH (E.map (idx f)) ↔ LinearEdgeSet E := by
  constructor
  · intro h a ha b hb hab
    rw [← inter f]
    exact h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) ((idx f).injective.ne hab)
  · intro h a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    rw [inter]
    exact h _ hx _ hy (fun e => hab (congrArg _ e))

private theorem colors {X : Type} [DecidableEq X] (f : X ↪ ℕ) (E : Finset (Finset X)) (k : ℕ) :
    doubleH (E.map (idx f)) k ↔ ProperEdgeColouringAtMostTwo E k := by
  classical
  have cnt (c : EFV → ℕ) (φ : ↥E → Fin k) (h : ∀ a : ↥E, c (idx f a.val) = (φ a).val) (t : Fin k) :
      (E.attach.filter (fun a => φ a = t)).card =
      ((E.map (idx f)).filter (fun a => c a = t.val)).card := by
    apply card_bij (fun a _ => idx f a.val)
    · intro a ha
      exact mem_filter.mpr ⟨mem_map_of_mem _ a.property, (h a).trans (congrArg Fin.val (mem_filter.mp ha).2)⟩
    · intro a _ b _ e
      exact Subtype.ext ((idx f).injective e)
    · intro b hb
      obtain ⟨hm,he⟩ := mem_filter.mp hb
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
      exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_attach _ _, Fin.ext ((h ⟨x,hx⟩).symm.trans he)⟩,rfl⟩
  constructor
  · rintro ⟨c,⟨hc,hl⟩,h2⟩
    let φ : ↥E → Fin k := fun a => ⟨c (idx f a.val),hl _ (mem_map_of_mem _ a.property)⟩
    refine ⟨φ,?_,fun t => (cnt c φ (fun _ => rfl) t).le.trans (h2 _)⟩
    intro a b ne meet he
    apply hc _ (mem_map_of_mem _ a.property) _ (mem_map_of_mem _ b.property)
      (fun t => ne (Subtype.ext ((idx f).injective t)))
    · exact fun dis => meet (disjoint_iff_inter_eq_empty.mp ((disjoint_map f).mp dis))
    · exact congrArg Fin.val he
  · rintro ⟨φ,hφ,h2⟩
    let c : EFV → ℕ := fun z => if h : ∃ e : ↥E, idx f e.val = z then (φ h.choose).val else 0
    have he (a : ↥E) : c (idx f a.val) = (φ a).val := by
      have ex : ∃ e : ↥E, idx f e.val = idx f a.val := ⟨a,rfl⟩
      have eq : ex.choose = a := Subtype.ext ((idx f).injective ex.choose_spec)
      simp only [c,dite_eq_left ex,eq]
    have lt (z) (hz : z ∈ E.map (idx f)) : c z < k := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      rw [he ⟨a,ha⟩]
      exact (φ _).isLt
    refine ⟨c,⟨?_,lt⟩,?_⟩
    · intro x hx y hy ne meet eq
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      apply hφ ⟨a,ha⟩ ⟨b,hb⟩ (fun t => ne (congrArg (fun z : ↥E => idx f z.val) t))
      · exact fun h => meet ((disjoint_map f).mpr (disjoint_iff_inter_eq_empty.mpr h))
      · exact Fin.ext (((he ⟨a,ha⟩).symm.trans eq).trans (he ⟨b,hb⟩))
    · intro i
      by_cases hi : i < k
      · exact (cnt c φ he ⟨i,hi⟩).symm.le.trans (h2 _)
      · have z : (E.map (idx f)).filter (fun a => c a = i) = ∅ := by
          apply filter_eq_empty_iff.mpr
          exact fun a ha e => hi (e ▸ lt a ha)
        rw [z,card_empty]
        omega

theorem solution : Audit.A3635.claim_12 ↔ Audit.A3635s12.claim_1 := by
  classical
  constructor
  · intro h X inst dec n hn E hE N hN hsize
    let f := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
    let p : Fin N.card → ↥N := N.equivFin.symm
    have shape (i) := hN.1 _ (p i).property
    have ex (i) := card_eq_two.mp (shape i).1
    choose a b hab he using ex
    have ha (i) : a i ∈ (p i).val := by rw [he];simp
    have hb (i) : b i ∈ (p i).val := by rw [he];simp
    have overlap {i j} {x y : Finset X} (hx : x ∈ (p i).val) (hy : y ∈ (p j).val)
        (e : idx f x = idx f y) : i = j := by
      apply N.equivFin.symm.injective
      apply Subtype.ext
      by_contra hne
      have z := hN.2 _ (p i).property _ (p j).property hne
      have hz : y ∈ (p i).val ∩ (p j).val := mem_inter.mpr ⟨(idx f).injective e ▸ hx,hy⟩
      rw [z] at hz
      exact notMem_empty _ hz
    apply (colors f E n).mp
    have hcard : (univ.map f).card = n := by rw [card_map,card_univ,hn]
    rw [← hcard]
    apply h _ _ (encode f E) ((lin f E).mpr hE)
    refine ⟨N.card,by rwa [hcard,card_map],fun i => idx f (a i),fun i => idx f (b i),?_,?_,?_,?_⟩
    · exact fun i j e => overlap (ha i) (ha j) e
    · exact fun i j e => overlap (hb i) (hb j) e
    · intro i j e
      have eq := overlap (ha i) (hb j) e
      subst j
      exact hab i ((idx f).injective e)
    · intro i
      exact ⟨mem_map_of_mem _ ((shape i).2.1 (ha i)),mem_map_of_mem _ ((shape i).2.1 (hb i)),
        (disjoint_map f).mpr (disjoint_iff_inter_eq_empty.mpr
          ((shape i).2.2 _ (ha i) _ (hb i) (hab i)))⟩
  · intro h V H hv hl hm
    obtain ⟨E,rfl⟩ := decode V H hv
    let f := Function.Embedding.subtype (· ∈ V)
    obtain ⟨t,ht,a,b,ha,hb,hab,hmem⟩ := hm
    rw [card_map] at ht
    have exA (i) : ∃ x ∈ E, idx f x = a i := mem_map.mp (hmem i).1
    have exB (i) : ∃ y ∈ E, idx f y = b i := mem_map.mp (hmem i).2.1
    choose A hA eA using exA
    choose B hB eB using exB
    have ne (i j) : A i ≠ B j := by
      intro he
      apply hab i j
      rw [← eA, ← eB, he]
    have dis (i) : A i ∩ B i = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      apply (disjoint_map f).mp
      change Disjoint (idx f (A i)) (idx f (B i))
      rw [eA,eB]
      exact (hmem i).2.2
    let P (i : Fin t) : Finset (Finset V) := {A i,B i}
    have same {i j x} (hx : x ∈ P i) (hy : x ∈ P j) : i = j := by
      simp only [P,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with e|e
      · exact ha (by rw [← eA,← eA j,e])
      · exact (ne _ _ e).elim
      · exact (ne _ _ e.symm).elim
      · exact hb (by rw [← eB,← eB j,e])
    have inj : Function.Injective P := by
      intro i j he
      exact same (show A i ∈ P i by simp [P]) (show A i ∈ P j by rw [← he];simp [P])
    let N := univ.image P
    have size : N.card = t := by unfold N;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    apply (colors f E V.card).mpr
    apply h V V.card (Fintype.card_coe V) E ((lin f E).mp hl) N _ (by rwa [size])
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      refine ⟨card_pair (ne i i),?_,?_⟩
      · intro e he
        simp only [P,mem_insert,mem_singleton] at he
        rcases he with rfl|rfl
        · exact hA i
        · exact hB i
      · intro e he d hd hed
        simp only [P,mem_insert,mem_singleton] at he hd
        rcases he with rfl|rfl <;> rcases hd with rfl|rfl
        · exact (hed rfl).elim
        · exact dis i
        · rw [inter_comm,dis]
        · exact (hed rfl).elim
    · intro p hp q hq hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr fun _ hi hj => hn (congrArg P (same hi hj))

end Sub.S3635s12
