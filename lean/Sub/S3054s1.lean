import Mathlib
import Audit.A3054
import Audit.A3054s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s1

open Audit.A3054 Audit.A3054s1 SimpleGraph
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem moveClique (e : G ≃g H) (n : ℕ) :
    (∃ s : Finset V, IsCliqueSet G s ∧ s.card = n) →
    ∃ s : Finset W, IsCliqueSet H s ∧ s.card = n := by
  rintro ⟨s,hs,rfl⟩
  refine ⟨s.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs u hu v hv (fun h => hxy (congrArg e h)))

private theorem sizeIso (e : G ≃g H) :
    Audit.A3054s1.cliqueNumber G = Audit.A3054s1.cliqueNumber H := by
  unfold Audit.A3054s1.cliqueNumber
  exact congrArg sSup (Set.ext fun n => ⟨moveClique e n, moveClique e.symm n⟩)

private theorem stable (G : SimpleGraph V) :
    stableNumber G = Audit.A3054s1.cliqueNumber Gᶜ := by
  unfold stableNumber Audit.A3054s1.cliqueNumber
  apply congrArg sSup
  ext n
  apply exists_congr
  intro s
  exact and_congr ⟨fun h x hx y hy ne => ⟨ne,h x hx y hy ne⟩,
    fun h x hx y hy ne => (h x hx y hy ne).2⟩ Iff.rfl

private theorem stableIso (e : G ≃g H) : stableNumber G = stableNumber H := by
  rw [stable,stable]
  have ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro x y
        change (e x ≠ e y ∧ ¬ H.Adj (e x) (e y)) ↔ (x ≠ y ∧ ¬ G.Adj x y)
        rw [e.map_adj_iff, e.injective.ne_iff] }
  exact sizeIso ec

private theorem perfectIso (e : G ≃g H) (h : IsPerfectGraph H) : IsPerfectGraph G := by
  intro s
  let t := s.map e.toEquiv.toEmbedding
  have bij : Set.BijOn e (s : Set V) (t : Set W) := by
    have ht : (t : Set W) = e '' (s : Set V) := Finset.coe_map e.toEquiv.toEmbedding s
    rw [ht]
    exact e.injective.injOn.bijOn_image
  let i := e.induce bij
  have hc := le_antisymm (chromaticNumber_mono_of_hom i.toHom)
    (chromaticNumber_mono_of_hom i.symm.toHom)
  exact hc.trans ((h t).trans (congrArg Nat.cast (sizeIso i).symm))

private theorem omegaSize [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Audit.A3054.cliqueNum G = Audit.A3054s1.cliqueNumber G := by
  classical
  unfold Audit.A3054.cliqueNum Audit.A3054s1.cliqueNumber
  refine le_antisymm (Finset.sup_le fun s _ => ?_) ?_
  · split
    · rename_i hs
      have bd : BddAbove {n : ℕ | ∃ s : Finset V, IsCliqueSet G s ∧ s.card = n} := by
        refine ⟨Fintype.card V, ?_⟩
        rintro _ ⟨t,_,rfl⟩
        exact Finset.card_le_univ t
      exact le_csSup bd ⟨s,fun _ hx _ hy ne => hs hx hy ne,rfl⟩
    · exact Nat.zero_le _
  · refine csSup_le ⟨0, ∅, by simp [IsCliqueSet], rfl⟩ ?_
    rintro _ ⟨s,hs,rfl⟩
    have hc : G.IsClique (s : Set V) := fun x hx y hy ne => hs x hx y hy ne
    apply Finset.le_sup_of_le (Finset.mem_univ s)
    simp [hc]

private theorem chiSize [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber = (chromNum G : ℕ∞) := by
  classical
  apply le_antisymm
  · obtain ⟨c,hc⟩ := Nat.find_spec (exists_properColoring G)
    exact (chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk c (fun h => hc _ _ h)⟩)
  · exact le_chromaticNumber_iff_coloring.mpr fun _ c =>
      Nat.find_min' (exists_properColoring G) ⟨c,fun _ _ h => c.valid h⟩

private theorem perfect [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsPerfect G ↔ IsPerfectGraph G := by
  classical
  unfold IsPerfect IsPerfectGraph
  apply forall_congr'
  intro s
  rw [chiSize, ← omegaSize, Nat.cast_inj]

theorem solution : Audit.A3054.claim_1 ↔ Audit.A3054s1.claim_1 := by
  classical
  constructor
  · intro h V inst G hp
    let n := Fintype.card V
    let e := (Fintype.equivFin V).symm
    let H := G.comap e
    let j : H ≃g G := Iso.comap e G
    have hz := h n H ((perfect H).mpr (perfectIso j hp))
    rw [show stabNum H = stableNumber H from
      (omegaSize Hᶜ).trans (stable H).symm,omegaSize,sizeIso j,stableIso j] at hz
    exact hz
  · intro h n G hp
    have hz := h (Fin n) G ((perfect G).mp hp)
    rw [Fintype.card_fin,stable,← omegaSize,← omegaSize] at hz
    exact hz

end Sub.S3054s1
