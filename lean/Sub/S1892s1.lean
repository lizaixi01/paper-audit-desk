import Mathlib
import Audit.A1892
import Audit.A1892s1

set_option autoImplicit false

namespace Sub.S1892s1

theorem solution : Audit.A1892.claim_1 ↔ Audit.A1892s1.claim_1 := by
  constructor
  · intro hA
    exfalso
    have h := hA 2 3 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 : Audit.A1892.graphDegree 3 (Audit.A1892.starEdge 2) 0 = 2 := rfl
    omega
  · intro hS
    exfalso
    have hconn : (⊤ : SimpleGraph (Fin 3)).Preconnected := by
      intro u v
      rcases eq_or_ne u v with rfl | hne
      · exact ⟨SimpleGraph.Walk.nil⟩
      · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := by
          simp only [SimpleGraph.top_adj]
          exact hne
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
    have hstar : Audit.A1892s1.IsKStar 3 2 (⊤ : SimpleGraph (Fin 3)) := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [SimpleGraph.top_adj]
    haveI : DecidableRel ((⊤ : SimpleGraph (Fin 3)).Adj) :=
      fun x y => Classical.propDecidable _
    have hspec := hS 3 2 (by norm_num) (by norm_num) (by norm_num)
      (⊤ : SimpleGraph (Fin 3)) hconn hstar
    have h1 := hspec.1 1 (by norm_num) (by norm_num)
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree ⟨0, by norm_num⟩ = 2 := by
      show ((⊤ : SimpleGraph (Fin 3)).neighborFinset ⟨0, by norm_num⟩).card = 2
      have hneigh : (⊤ : SimpleGraph (Fin 3)).neighborFinset ⟨0, by norm_num⟩ =
          {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} := by
        ext x
        fin_cases x <;> simp [SimpleGraph.top_adj]
      rw [hneigh]
      simp
    have hcontra : (2 : Nat) = 1 := hdeg.symm.trans h1
    omega

end Sub.S1892s1
