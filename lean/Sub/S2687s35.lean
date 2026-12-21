import Mathlib
import Audit.A2687
import Audit.A2687s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s35

theorem solution : Audit.A2687.claim_35 ↔ Audit.A2687s35.claim_1 := by
  let fix0 (ψ : ℕ → ℝ) := fun n : ℕ => if n = 0 then 0 else ψ n
  have hm (f g : ℕ → ℝ) (he : ∀ q, 0 < q → f q = g q) :
      Audit.A2687.limHits f = Audit.A2687s35.recurrent g := by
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
  have hfix (ψ : ℕ → ℝ) : Audit.A2687.limHits (fix0 ψ) = Audit.A2687s35.recurrent ψ :=
    hm _ _ (fun q h => if_neg (Nat.ne_of_gt h))
  have hnn (ψ : ℕ → ℝ) (hp : ∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q) : ∀ q, 0 ≤ fix0 ψ q := by
    intro q
    dsimp [fix0]
    split
    · exact le_rfl
    · exact hp q (by omega)
  have hw (ψ : ℕ → ℝ) : Audit.A2687.weight ψ = fun q => ψ q * (Nat.totient q : ℝ) / (q : ℝ) := by
    funext q
    exact congrArg (fun x : ℝ => x / q) (mul_comm _ _)
  have hw0 (ψ : ℕ → ℝ) : Audit.A2687.weight (fix0 ψ) = Audit.A2687.weight ψ := by
    funext q
    by_cases h : q = 0
    · simp [h, Audit.A2687.weight]
    · simp [Audit.A2687.weight,fix0,h]
  constructor
  · intro h ψ hp hs
    rw [← hfix ψ]
    apply h _ (hnn ψ hp)
    rwa [hw0, hw]
  · intro h ψ hp hs
    rw [hm ψ ψ (fun _ _ => rfl)]
    rw [hw] at hs
    exact h ψ (fun q _ => hp q) hs

end Sub.S2687s35
