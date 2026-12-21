import Mathlib
import Audit.A2687
import Audit.A2687s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s4

theorem solution : Audit.A2687.claim_4 ↔ Audit.A2687s4.claim_1 := by
  let fix0 (ψ : ℕ → ℝ) := fun n : ℕ => if n = 0 then 0 else ψ n
  have hm (f g : ℕ → ℝ) (he : ∀ q, 0 < q → f q = g q) :
      Audit.A2687.limHits f = Audit.A2687s4.recurrent g := by
    ext x
    apply and_congr Iff.rfl
    constructor
    · intro h N
      obtain ⟨q,hq,a,ha,haq,hpos,hg,ha'⟩ := h N
      have hq' : (0 : ℝ) < q := by exact_mod_cast hpos
      lift a to ℕ using (by omega : 0 ≤ a)
      refine ⟨q,hq,a,by omega,by omega,?_,?_⟩
      · simpa [Nat.Coprime, Int.gcd] using hg
      · rw [he q hpos] at ha'
        push_cast at ha'
        rw [sub_div, add_div]
        constructor <;> linarith [abs_le.mp ha']
    · intro h N
      obtain ⟨q,hq,a,ha,haq,hg,hl,hu⟩ := h N
      have hpos : 0 < q := by omega
      refine ⟨q,hq,(a : ℤ),by omega,by omega,hpos,?_,?_⟩
      · simpa [Nat.Coprime, Int.gcd] using hg
      · rw [sub_div] at hl
        rw [add_div] at hu
        rw [he q hpos]
        push_cast
        apply abs_le.mpr
        constructor <;> linarith
  have hfix (ψ : ℕ → ℝ) : Audit.A2687.limHits (fix0 ψ) = Audit.A2687s4.recurrent ψ :=
    hm _ _ (fun q h => if_neg (Nat.ne_of_gt h))
  have hnn (ψ : ℕ → ℝ) (hp : ∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q) : ∀ q, 0 ≤ fix0 ψ q := by
    intro q
    dsimp [fix0]
    split
    · exact le_rfl
    · exact hp q (by omega)
  constructor
  · intro h ψ hp
    rw [← hfix ψ]
    exact h _ (hnn ψ hp)
  · intro h ψ hp
    rw [hm ψ ψ (fun _ _ => rfl)]
    exact h ψ (fun q _ => hp q)

end Sub.S2687s4
