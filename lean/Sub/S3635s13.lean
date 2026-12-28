import Mathlib
import Audit.A3635
import Audit.A3635s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s13

open Finset Audit.A3635 Audit.A3635s13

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
    linearH (E.map (idx f)) ↔ IsLinear E := by
  constructor
  · intro h a b ha hb hab
    rw [← inter f]
    exact h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) ((idx f).injective.ne hab)
  · intro h a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    rw [inter]
    exact h _ _ hx hy (fun e => hab (congrArg _ e))

private theorem colors {X : Type} [DecidableEq X] (f : X ↪ ℕ) (E : Finset (Finset X)) (k : ℕ) :
    doubleH (E.map (idx f)) k ↔ HasBoundedProperEdgeColouring E k := by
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
    · exact fun dis => meet (card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ((disjoint_map f).mp dis)))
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
      · exact fun h => meet ((disjoint_map f).mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)))
      · exact Fin.ext (((he ⟨a,ha⟩).symm.trans eq).trans (he ⟨b,hb⟩))
    · intro i
      by_cases hi : i < k
      · exact (cnt c φ he ⟨i,hi⟩).symm.le.trans (h2 _)
      · have z : (E.map (idx f)).filter (fun a => c a = i) = ∅ := by
          apply filter_eq_empty_iff.mpr
          exact fun a ha e => hi (e ▸ lt a ha)
        rw [z,card_empty]
        omega

private theorem meet {X : Type} [DecidableEq X] (f : X ↪ ℕ) (a b : Finset X) :
    (¬ Disjoint (idx f a) (idx f b)) ↔ (a ∩ b).card ≠ 0 := by
  change (¬ Disjoint (a.map f) (b.map f)) ↔ _
  rw [disjoint_map,disjoint_iff_inter_eq_empty,Ne,card_eq_zero]

private theorem neighbours {X : Type} [DecidableEq X] (f : X ↪ ℕ)
    (E : Finset (Finset X)) (a : Finset X) :
    nbrE (E.map (idx f)) (idx f a) = (hypergraphNeighbours E a).map (idx f) := by
  unfold nbrE hypergraphNeighbours
  rw [filter_map]
  congr 1
  apply filter_congr
  intro b _
  change (idx f b ≠ idx f a ∧ ¬ Disjoint (idx f a) (idx f b)) ↔ _
  rw [meet, (idx f).injective.ne_iff]

private theorem useful {X : Type} [DecidableEq X] (f : X ↪ ℕ) {E : Finset (Finset X)}
    (V : EFV) (n) (hn : V.card = n) {a b} (ha : a ∈ E) (hb : b ∈ E) :
    useEF V (E.map (idx f)) (idx f a) (idx f b) ↔ UsefulPair E n a b := by
  unfold useEF UsefulPair
  rw [neighbours,neighbours,← map_inter,card_map,hn,(idx f).injective.ne_iff, meet]
  simp only [ha,hb,true_and]

private theorem few {X : Type} [DecidableEq X] (E : Finset (Finset X)) (n) (h : E.card ≤ n) :
    HasBoundedProperEdgeColouring E n := by
  let c : ↥E ↪ Fin n := E.equivFin.toEmbedding.trans (Fin.castLEEmb h)
  refine ⟨c,fun _ _ h _ => c.injective.ne h,?_⟩
  intro i
  apply le_trans _ (show 1 ≤ 2 by decide)
  exact card_le_one.mpr fun x hx y hy =>
    c.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem solution : Audit.A3635.claim_13 ↔ Audit.A3635s13.claim_1 := by
  classical
  constructor
  · intro h n X inst dec hn E hE _ e hm hi hp hu
    let f := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
    have hcard : (univ.map f).card = n := by rw [card_map,card_univ,hn]
    let g := (Equiv.refl (Fin (E.card - n))).prodCongr finTwoEquiv.symm
    apply (colors f E n).mp
    have out := h _ _ (encode f E) ((lin f E).mpr hE) (E.card-n)
      (by rw [hcard,card_map]) (fun i b => idx f (e (g (i,b))))
    rw [hcard] at out
    apply out
    · exact fun i b => mem_map_of_mem _ (hm _)
    · exact (idx f).injective.comp (hi.comp g.injective)
    · intro i j b d ne
      exact (meet f _ _).mpr (hp _ _ (g.injective.ne ne))
    · intro i
      exact (useful f _ n hcard (hm (i,0)) (hm (i,1))).mpr (hu i)
  · intro h V H hv hl t ht a ha hi hp hu
    obtain ⟨E,rfl⟩ := decode V H hv
    let f := Function.Embedding.subtype (· ∈ V)
    apply (colors f E V.card).mpr
    by_cases hn : V.card ≤ E.card
    · rw [card_map] at ht
      subst t
      let g := (Equiv.refl (Fin (E.card - V.card))).prodCongr finTwoEquiv
      have ex (i : Fin (E.card - V.card) × Fin 2) :
          ∃ x ∈ E, idx f x = Function.uncurry a (g i) := mem_map.mp (ha _ _)
      choose e hm he using ex
      apply h V.card V (Fintype.card_coe _) E ((lin f E).mp hl) hn e hm
      · intro i j hij
        apply g.injective
        apply hi
        rw [← he,← he,hij]
      · rintro ⟨i,b⟩ ⟨j,d⟩ hne
        apply (meet f _ _).mp
        rw [he,he]
        exact hp i j (finTwoEquiv b) (finTwoEquiv d) (g.injective.ne hne)
      · intro i
        apply (useful f V _ rfl (hm _) (hm _)).mp
        rw [he,he]
        exact hu i
    · exact few E _ (le_of_not_ge hn)

end Sub.S3635s13
