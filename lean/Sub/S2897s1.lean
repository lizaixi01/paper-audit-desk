import Mathlib
import Audit.A2897
import Audit.A2897s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2897s1

open Audit.A2897
universe u

private theorem degree {V W : Type*} {n s : ℕ} (e : W ≃ V) (G : Fin s → SimpleGraph V)
    (h : MinDegHalf (n := n) G) : MinDegHalf (n := n) (fun i => (G i).comap e) := by
  intro i v
  have eq : degOf (fun i => (G i).comap e) i v = degOf G i (e v) :=
    Nat.card_congr (e.subtypeEquiv (by intro a; rfl))
  rw [eq]
  exact h i (e v)

private theorem move {V W : Type*} {k s : ℕ} [NeZero k] (e : W ≃ V)
    {G : Fin s → SimpleGraph V} {x : Fin k → W} {c : Fin k → Fin s}
    (hx : CycleTrans (fun i => (G i).comap e) x c) : CycleTrans G (e ∘ x) c :=
  ⟨e.injective.comp hx.1, hx.2.1, hx.2.2⟩

theorem solution : Audit.A2897.claim_1.{u} ↔ Audit.A2897s1.claim_1 := by
  classical
  constructor
  · intro h n hn V _ hv G hd
    letI : NeZero n := ⟨by omega⟩
    let e : ULift.{u} V ≃ V := Equiv.ulift
    obtain ⟨x,c,hx,hv',hc⟩ := h n (ULift.{u} V) ((Fintype.card_congr e).trans hv)
      (fun i => (G i).comap e) hn (degree e G hd)
    let f := (ZMod.finEquiv n).symm
    let p := Equiv.ofBijective (e ∘ x) (e.bijective.comp hv')
    let a := Equiv.ofBijective c hc
    refine ⟨f.toEquiv.trans p, f.toEquiv.trans a, ?_⟩
    intro i
    change (G (c (f i))).Adj (e (x (f i))) (e (x (f (i + 1))))
    rw [map_add, map_one]
    exact hx.2.2 _
  · intro h n _ V _ _ hv G hn hd
    let e := (Fintype.equivFinOfCardEq hv).symm
    obtain ⟨p,a,hh⟩ := h n hn (Fin n) (Fintype.card_fin n) (fun i => (G i).comap e)
      (degree e G hd)
    let f := ZMod.finEquiv n
    let x := p ∘ f
    let c := a ∘ f
    have hx : CycleTrans (fun i => (G i).comap e) x c := by
      refine ⟨p.injective.comp f.injective, a.injective.comp f.injective, ?_⟩
      intro i
      change ((G (a (f i))).comap e).Adj (p (f i)) (p (f (i + 1)))
      rw [map_add, map_one]
      exact hh _
    exact ⟨e ∘ x, c, move e hx, e.bijective.comp (p.bijective.comp f.bijective),
      a.bijective.comp f.bijective⟩

end Sub.S2897s1
