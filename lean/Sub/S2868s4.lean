import Mathlib
import Audit.A2868
import Audit.A2868s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2868s4

theorem solution : Audit.A2868.claim_4 ↔ Audit.A2868s4.claim_1 := by
  classical
  constructor
  · intro H V hf hn E hs c hc Ψ hp
    letI : Fintype V := hf
    let : Nonempty V := hn
    let R := fun x y : ULift V => E x.down y.down
    let F := fun φ : ULift V → Fin c => Ψ (fun x => φ (ULift.up x))
    have hpF : Audit.A2868.ExpProper R F := by
      intro φ ψ ha
      refine hp _ _ ⟨?_, fun x y h => ha.2 (ULift.up x) (ULift.up y) h⟩
      exact fun h => ha.1 (funext fun x => congrFun h x.down)
    obtain ⟨G, _, gs⟩ := H R F hpF
    let a : Fin c → Fin c := fun i => Ψ (fun _ => i)
    let b : Fin c → Fin c := fun i => G (fun _ => i)
    have inj : Function.Injective a := by
      intro i j hij
      by_contra h
      apply hp (fun _ => i) (fun _ => j) _ hij
      exact ⟨fun he => h (congrFun he (Classical.choice hn)), fun _ _ _ => h⟩
    have injG : Function.Injective b := by
      intro i j h
      exact (gs i).symm.trans (h.trans (gs j))
    let e := Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)
    let d := Equiv.ofBijective b (Finite.injective_iff_bijective.mp injG)
    refine ⟨e.symm.trans d, ?_, ?_⟩
    · intro φ ψ ha
      exact (e.symm.trans d).injective.ne (hp _ _ ha)
    · intro i
      change d (e.symm (e i)) = i
      rw [e.symm_apply_apply]
      exact gs i
  · intro H V hf hd hn E c Ψ hp
    by_cases hc : 0 < c
    · let W := Fin (Fintype.card V)
      let e : V ≃ W := Fintype.equivFin V
      let R := fun x y : W => E (e.symm x) (e.symm y) ∨ E (e.symm y) (e.symm x)
      let G := fun φ : W → Fin c => Ψ (fun x => φ (e x))
      have hg : Audit.A2868s4.claimProperColoring R c G := by
        intro φ ψ ha
        refine hp _ _ ⟨?_, ?_⟩
        · exact fun h => ha.1 (funext fun x => by simpa using congrFun h (e.symm x))
        · intro x y h
          apply ha.2 (e x) (e y)
          exact Or.inl (by simpa using h)
      obtain ⟨π, hπ⟩ := H W inferInstance ⟨e (Classical.choice hn)⟩ R (fun _ _ h => Or.symm h) c hc G hg
      exact ⟨fun φ => π (Ψ φ), fun φ ψ ha => π.injective.ne (hp φ ψ ha), fun i => hπ.2 i⟩
    · exact ⟨Ψ, hp, fun i => (hc (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)).elim⟩

end Sub.S2868s4
