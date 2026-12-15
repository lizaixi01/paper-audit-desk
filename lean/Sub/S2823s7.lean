import Mathlib
import Audit.A2823
import Audit.A2823s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s7

theorem solution : Audit.A2823.claim_7 ↔ Audit.A2823s7.claim_1 := by
  have key : ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ) (U : Submodule F (Fin k → F)),
      Module.finrank F (Audit.A2823.matSubspace m U) =
        Module.finrank F (Submodule.pi Set.univ (fun _ : Fin m => U)) := by
    intro F instF instT k m U
    let L : Matrix (Fin k) (Fin m) F ≃ₗ[F] (Fin m → Fin k → F) :=
      { toFun := fun M j i => M i j
        map_add' := fun A B => by funext j i; rfl
        map_smul' := fun c A => by funext j i; rfl
        invFun := fun N i j => N j i
        left_inv := fun A => by funext i j; rfl
        right_inv := fun N => by funext j i; rfl }
    have hmap : (Audit.A2823.matSubspace m U).map L.toLinearMap =
        Submodule.pi Set.univ (fun _ : Fin m => U) := by
      ext N
      rw [Submodule.mem_map, Submodule.mem_pi]
      constructor
      · rintro ⟨M, hM, rfl⟩
        intro j _
        have hM' : Audit.A2823.colsp M ≤ U := hM
        have hmem : (fun i => M i j) ∈ Audit.A2823.colsp M :=
          Submodule.subset_span ⟨j, rfl⟩
        exact hM' hmem
      · intro hN
        refine ⟨fun i j => N j i, ?_, ?_⟩
        · have hcol : Audit.A2823.colsp (fun i j => N j i) =
              Submodule.span F (Set.range fun j : Fin m => fun i : Fin k => (fun i j => N j i) i j) := rfl
          have hle : Audit.A2823.colsp (fun i j => N j i) ≤ U := by
            rw [hcol, Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact hN j (Set.mem_univ j)
          exact hle
        · funext j i
          rfl
    rw [← hmap]
    exact LinearEquiv.finrank_eq
      ((Audit.A2823.matSubspace m U).equivMapOfInjective L.toLinearMap L.injective)
  constructor
  · intro h7 q hq k m hk hm F instF instT hF U
    rw [← key F k m U]
    exact h7 F k m hk hm U
  · intro h1 F instF instT k m hk hm U
    rw [key F k m U]
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    exact h1 _ hcard k m hk hm F rfl U

end Sub.S2823s7
