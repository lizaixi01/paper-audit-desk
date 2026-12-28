import Mathlib
import Audit.A2868
import Audit.A2868s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2868s1

theorem solution : Audit.A2868.claim_1 ↔ Audit.A2868s1.claim_1 := by
  classical
  let k (c : ℕ) : Fin c ≃ Audit.A2868s1.ECColor c :=
    { toFun := fun i => ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
      invFun := fun i => ⟨i.val - 1, by have hi := i.property; omega⟩
      left_inv := fun i => Fin.ext (Nat.add_sub_cancel _ _)
      right_inv := fun i => Subtype.ext (Nat.sub_add_cancel i.property.1) }
  constructor
  · intro H c hc V hf hn E hs Ψ hp hsuit φ
    let e := k c
    let R := fun x y : ULift V => E x.down y.down
    let D := fun f : ULift V → Fin c => fun v : V => e (f (ULift.up v))
    let F := fun f : ULift V → Fin c => e.symm (Ψ (D f))
    have hpF : Audit.A2868.ExpProper R F := by
      intro f g ha
      apply e.symm.injective.ne
      apply hp
      constructor
      · intro he
        exact ha.1 (funext fun x => e.injective (congrFun he x.down))
      · intro x y h
        exact e.injective.ne (ha.2 (ULift.up x) (ULift.up y) h)
    have hsF : Audit.A2868.Suited F := by
      intro i
      change e.symm (Ψ (fun _ => e i)) = i
      rw [hsuit (e i),e.symm_apply_apply]
    let f : ULift V → Fin c := fun x => e.symm (φ x.down)
    obtain ⟨x,hx⟩ := H R F hpF hsF f
    have hD : D f = φ := funext fun v => e.apply_symm_apply (φ v)
    change e.symm (φ x.down) = e.symm (Ψ (D f)) at hx
    rw [hD] at hx
    exact ⟨x.down, e.symm.injective hx⟩
  · intro H V hf hd hn E c Ψ hp hsuit φ
    let W := Fin (Fintype.card V)
    let e : V ≃ W := Fintype.equivFin V
    let b := k c
    let R := fun x y : W => E (e.symm x) (e.symm y) ∨ E (e.symm y) (e.symm x)
    let D := fun f : Audit.A2868s1.ECVertex W c => fun v : V => b.symm (f (e v))
    let G := fun f : Audit.A2868s1.ECVertex W c => b (Ψ (D f))
    have hg : Audit.A2868s1.IsProperECColoring R G := by
      intro f g ha
      apply b.injective.ne
      apply hp
      constructor
      · intro he
        apply ha.1
        funext x
        have t := b.symm.injective (congrFun he (e.symm x))
        simpa using t
      · intro x y h
        apply b.symm.injective.ne
        apply ha.2 (e x) (e y)
        exact Or.inl (by simpa using h)
    have hsG : Audit.A2868s1.IsSuitedECColoring G := by
      intro i
      change b (Ψ (fun _ => b.symm i)) = i
      rw [hsuit (b.symm i),b.apply_symm_apply]
    letI : Nonempty W := ⟨e (Classical.choice hn)⟩
    let f : Audit.A2868s1.ECVertex W c := fun x => b (φ (e.symm x))
    have hc : 0 < c := lt_of_le_of_lt (Nat.zero_le _) (Ψ φ).isLt
    obtain ⟨x,hx⟩ := H c hc W R (fun _ _ h => Or.symm h) G hg hsG f
    have hD : D f = φ := by funext v; simp [D,f]
    change b (φ (e.symm x)) = b (Ψ (D f)) at hx
    rw [hD] at hx
    exact ⟨e.symm x, b.injective hx⟩

end Sub.S2868s1
