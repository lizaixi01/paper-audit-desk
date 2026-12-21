import Mathlib
import Audit.A5417

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9068

theorem refute_claim_15 : ¬ Audit.A5417.claim_15 := by
  intro h
  let G : SimpleGraph (ULift (Fin 2)) := ⊤
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab
      exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  let u : ULift (Fin 2) := ULift.up 0
  let v : ULift (Fin 2) := ULift.up 1
  have huv : u ≠ v := by
    intro heq
    have h01 : (0 : Fin 2) = 1 := congrArg ULift.down heq
    exact Fin.zero_ne_one h01
  let e : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        change Equiv.swap u v a ≠ Equiv.swap u v b ↔ a ≠ b
        exact (Equiv.swap u v).injective.ne_iff }
  have heu : e u = v := Equiv.swap_apply_left u v
  have hdeg : ∀ w : ULift (Fin 2), G.degree w = 1 := by
    intro w
    rcases w with ⟨w⟩
    fin_cases w
    · change G.degree u = 1
      have hne : G.neighborFinset u = {v} := by
        ext z
        rcases z with ⟨z⟩
        fin_cases z <;> simp [G, u, v]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hne]
      simp
    · change G.degree v = 1
      have hne : G.neighborFinset v = {u} := by
        ext z
        rcases z with ⟨z⟩
        fin_cases z <;> simp [G, u, v]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hne]
      simp
  have hmat : Audit.A5417.aMatrix G 1 = (1 : Matrix (ULift (Fin 2)) (ULift (Fin 2)) ℝ) := by
    ext a b
    simp [Audit.A5417.aMatrix, SimpleGraph.degMatrix, Matrix.diagonal, Matrix.one_apply, hdeg]
  have heig : Audit.A5417.eigenSet (Audit.A5417.aMatrix G 1) = {1} := by
    ext μ
    simp only [Audit.A5417.eigenSet, hmat, Matrix.one_mulVec, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx0, hx⟩
      have hne : ∃ w, x w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx0 (funext hall)
      rcases hne with ⟨w, hxw⟩
      have hw : x w = μ * x w := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx w
      have h1 : (1 - μ) * x w = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hμ | h0
      · linarith
      · exact False.elim (hxw h0)
    · rintro rfl
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 u
        norm_num at this
      · ext w
        simp
  have hlmax : Audit.A5417.lambdaMaxG G 1 = 1 := by
    simp [Audit.A5417.lambdaMaxG, Audit.A5417.lambdaMax, heig]
  let x : ULift (Fin 2) → ℝ := fun w => if w = u then 1 else 0
  have hx : (Audit.A5417.aMatrix G 1).mulVec x = Audit.A5417.lambdaMaxG G 1 • x := by
    rw [hmat, hlmax, Matrix.one_mulVec, one_smul]
  have hxy := h (ULift (Fin 2)) inferInstance inferInstance G inferInstance
    1 (by norm_num) (le_refl 1) hconn u v ⟨e, heu⟩ x hx
  simp [x, huv.symm] at hxy

end Sub.S9068
