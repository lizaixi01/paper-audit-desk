import Mathlib
import Audit.A2824
import Audit.A2824s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s11

open Audit.A2824 Audit.A2824s11

private theorem uniformBound {X : Type} [MetricSpace X] [Nonempty X]
    (f g : ExtremalSpace X) (C : ℝ) :
    (∀ x : X, |f.1 x - g.1 x| ≤ C) ↔ dist f g ≤ C := by
  constructor
  · intro h
    rw [Audit.A2824.dist_extremal_def]
    exact ciSup_le h
  · exact fun h x => (Audit.A2824.abs_sub_le_dist_extremal f g x).trans h

private noncomputable def package {X : Type} [MetricSpace X] [Nonempty X]
    (B : Hull X → Hull X) (hb : Function.Bijective B)
    (hm : ∀ (f g : Hull X) (C : ℝ), (∀ x : X, |f.1 x - g.1 x| ≤ C) ↔
      ∀ x : X, |(B f).1 x - (B g).1 x| ≤ C) :
    ExtremalSpace X ≃ᵢ ExtremalSpace X := by
  let e : ExtremalSpace X ≃ ExtremalSpace X := Equiv.ofBijective B hb
  refine ⟨e, Isometry.of_dist_eq ?_⟩
  intro f g
  have hu : ∀ C : ℝ, @dist (ExtremalSpace X) _ f g ≤ C ↔ @dist (ExtremalSpace X) _ (B f) (B g) ≤ C :=
    fun C => (uniformBound f g C).symm.trans ((hm f g C).trans (uniformBound _ _ C))
  exact le_antisymm ((hu _).mp le_rfl) ((hu _).mpr le_rfl)

private theorem uniformIso {X : Type} [MetricSpace X] [Nonempty X]
    (L : ExtremalSpace X ≃ᵢ ExtremalSpace X) (f g : Hull X) (C : ℝ) :
    (∀ x : X, |f.1 x - g.1 x| ≤ C) ↔ ∀ x : X, |(L f).1 x - (L g).1 x| ≤ C := by
  exact (uniformBound f g C).trans
    ((show @dist (ExtremalSpace X) _ f g ≤ C ↔ dist (L f) (L g) ≤ C by
      exact Iff.of_eq (congrArg (fun t : ℝ => t ≤ C) (L.dist_eq f g).symm)).trans (uniformBound _ _ _).symm)

private theorem projectBound {X : Type} [MetricSpace X] [Nonempty X]
    (f g : Delta X) (C : ℝ) (h : ∀ x : X, |f.1 x - g.1 x| ≤ C) (x : X) :
    |dressPFun f.1 x - dressPFun g.1 x| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (h x)
  have hi := Audit.A2824.dressPFun_edist_le (f := f.1) (g := g.1) f.2 g.2
  have hi' : edist (dressPFun f.1 x) (dressPFun g.1 x) ≤ ENNReal.ofReal C := by
    refine le_trans (le_iSup (fun y : X => edist (dressPFun f.1 y) (dressPFun g.1 y)) x) (hi.trans (iSup_le fun y => ?_))
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h y)
  rwa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff h0] at hi'

theorem solution : Audit.A2824.claim_11 ↔ Audit.A2824s11.claim_1 := by
  constructor
  · intro H X _ _
    obtain ⟨⟨a, lift, coord, one, mul⟩, comm⟩ := H X
    let p : Delta X → Hull X := fun f =>
      ⟨dressPFun f.1, Audit.A2824.dressPFun_mem_extremal (f := f.1) f.2⟩
    refine ⟨fun L f => a L f, p, ?_, ?_, projectBound, ?_, one, ?_⟩
    · exact fun f => Audit.A2824.dressPFun_le (f := f.1) f.2
    · intro _ h d same
      apply Subtype.ext
      exact h.2.2 _ (p d).2.1 (fun x =>
        (Audit.A2824.dressPFun_le (f := d.1) d.2 x).trans (same x).le)
    · exact fun L M => mul M L
    intro L
    refine ⟨coord L, (a L).bijective, uniformIso (a L), ?_, ?_, ?_, ?_, ?_⟩
    · intro f y ef x
      have e : f = (embedX X y : Hull X) := Subtype.ext (funext ef)
      subst f
      exact congrArg (fun g : ExtremalSpace X => g.1 x) ((lift L).1 y)
    · intro B' bij bound face
      let M := package B' bij bound
      have em : M = a L := (lift L).2 M fun x =>
        Subtype.ext (funext (face (embedX X x) x (fun _ => rfl)))
      exact congrArg (fun F : ExtremalSpace X ≃ᵢ ExtremalSpace X => (F : ExtremalSpace X → ExtremalSpace X)) em
    · exact fun f => ((comm L).1 f).mp
    · intro f hf
      refine ⟨fun y => f (L y), ?_, fun x => congrArg f (L.apply_symm_apply x)⟩
      intro x y
      simpa only [L.dist_eq] using hf (L x) (L y)
    · intro f g e
      apply Subtype.ext
      funext x
      exact (coord L (p f) x).trans (((comm L).2 f.1 x f.2).trans
        (congrArg (fun w : X → ℝ => dressPFun w x) (funext e).symm))
  · intro H X _ _
    obtain ⟨B, _, _, _, _, mul, one, props⟩ := H X
    let a : (X ≃ᵢ X) → (ExtremalSpace X ≃ᵢ ExtremalSpace X) :=
      fun L => package (B L) (props L).2.1 (props L).2.2.1
    refine ⟨⟨a, ?_, fun L => (props L).1, one, fun L M => mul M L⟩, ?_⟩
    · intro L
      obtain ⟨_, _, _, face, uniq, _⟩ := props L
      refine ⟨fun y => Subtype.ext (funext (face (embedX X y) y (fun _ => rfl))), ?_⟩
      intro M h
      have eqn : (fun f : Hull X => (M f : Hull X)) = B L := by
        apply uniq _ M.bijective (uniformIso M)
        intro f y ef x
        have e : f = (embedX X y : Hull X) := Subtype.ext (funext ef)
        subst f
        exact congrArg (fun g : ExtremalSpace X => g.1 x) (h y)
      exact IsometryEquiv.ext (fun f => congrFun eqn f)
    · intro L
      obtain ⟨_, _, _, _, _, maps, onto, _⟩ := props L
      constructor
      · intro f
        refine ⟨maps f, fun h => ?_⟩
        obtain ⟨g, hg, eg⟩ := onto (fun x => f (L.symm x)) h
        have e : g = f := funext fun y => by
          simpa only [L.symm_apply_apply] using eg (L y)
        exact e ▸ hg
      · intro f x _
        -- The second statement quantifies over retractions. To recover the
        -- specified Dress retraction, commute each iterate before taking inf.
        unfold dressPFun
        apply congrArg iInf
        funext n
        exact congrFun (Audit.A2824.dressQ_iter_comp_isom L f (n + 1)) x

end Sub.S2824s11
