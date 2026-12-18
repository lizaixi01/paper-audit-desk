import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star
import Audit.A4849

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6552

theorem solution : ¬ Audit.A4849.claim_14 := by
  intro h
  let V := ULift (Fin 2)
  let G : SimpleGraph V := ⊤
  let u : V := ULift.up 0
  let v : V := ULift.up 1
  have huv : u ≠ v := by
    intro heq
    exact Fin.zero_ne_one (congrArg ULift.down heq)
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  let e : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        change (Equiv.swap u v a ≠ Equiv.swap u v b) ↔ (a ≠ b)
        exact (Equiv.swap u v).injective.ne_iff }
  have he : e u = v := Equiv.swap_apply_left u v
  have hdeg : ∀ a : V, G.degree a = 1 := by
    intro a
    rw [SimpleGraph.degree]
    have hnf : G.neighborFinset a = Finset.univ.erase a := by
      ext b
      simp [G, SimpleGraph.mem_neighborFinset, ne_comm]
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
  have hmat : Audit.A4849.aMatrix G (1 : ℝ) = (1 : Matrix V V ℝ) := by
    unfold Audit.A4849.aMatrix
    simp only [one_smul, sub_self, zero_smul, add_zero]
    ext a b
    simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [hdeg a]
    · simp [hab]
  have heig : Audit.A4849.eigenSet (Audit.A4849.aMatrix G (1 : ℝ)) = {(1 : ℝ)} := by
    rw [hmat]
    ext μ
    simp only [Audit.A4849.eigenSet, Set.mem_setOf_eq, Set.mem_singleton_iff, Matrix.one_mulVec]
    constructor
    · rintro ⟨y, hy, hyeq⟩
      have hne : ∃ w : V, y w ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hy (funext hall)
      rcases hne with ⟨w, hw⟩
      have h1 : y w = μ * y w := by simpa [Pi.smul_apply] using congrFun hyeq w
      have h2 : (1 - μ) * y w = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 hw
    · rintro rfl
      refine ⟨fun _ => (1 : ℝ), ?_, by ext w; simp⟩
      intro hz
      have := congrFun hz u
      norm_num at this
  have hlmax : Audit.A4849.lambdaMaxG G (1 : ℝ) = 1 := by
    unfold Audit.A4849.lambdaMaxG Audit.A4849.lambdaMax
    rw [heig, csSup_singleton]
  let x : V → ℝ := fun w => if w = u then 1 else 0
  have hmul : (Audit.A4849.aMatrix G (1 : ℝ)).mulVec x =
      Audit.A4849.lambdaMaxG G (1 : ℝ) • x := by
    rw [hmat, hlmax, Matrix.one_mulVec, one_smul]
  have hxeq := h V inferInstance inferInstance G inferInstance (1 : ℝ)
    (by norm_num) (le_refl 1) hconn u v ⟨e, he⟩ x hmul
  have hx0 : x u = 1 := by simp [x]
  have hx1 : x v = 0 := by simp [x, Ne.symm huv]
  linarith

end Sub.S6552
