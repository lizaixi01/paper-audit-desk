import Mathlib
import Audit.A3551
import Audit.A3551s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s10

open Audit.A3551 Finset

private def liftVec (j n : ℕ) : KGraphVec j n →ₗ[ℤ] (Finset (Fin n) → ℤ) where
  toFun v s := if h : s.card = j then v ⟨s, h⟩ else 0
  map_add' v w := by
    funext s
    by_cases h : s.card = j <;> simp [h]
  map_smul' c v := by
    funext s
    by_cases h : s.card = j <;> simp [h]

private theorem faithful (j n : ℕ) : Function.Injective (liftVec j n) := by
  intro v w h
  funext s
  simpa [liftVec, s.property] using congrFun h s.1

private def pair (j : ℕ) : Fin j × Fin 2 ≃ Fin j × Bool :=
  Equiv.prodCongr (Equiv.refl _) finTwoEquiv

private def binary {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) (x : Fin j × Fin 2) :=
  φ (pair j x)

private theorem inject {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) :
    Function.Injective (binary φ) := φ.injective.comp (pair j).injective

private def unpack {j n : ℕ} (ψ : Fin j × Fin 2 → Fin n) (h : Function.Injective ψ) :
    Fin j × Bool ↪ Fin n := ⟨ψ ∘ (pair j).symm, h.comp (pair j).symm.injective⟩

private theorem roundTrip {j n : ℕ} {ψ : Fin j × Fin 2 → Fin n} (h : Function.Injective ψ) :
    binary (unpack ψ h) = ψ := by
  funext p
  simp [binary, unpack]

private theorem liftOct {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) :
    liftVec j n (octVec j n φ) = Audit.A3551s10.octVec n j (binary φ) := by
  funext s
  have e : (∑ x : Fin j → Bool, if octEdge φ x = s then octSign x else 0) =
      Audit.A3551s10.octVec n j (binary φ) s := by
    unfold Audit.A3551s10.octVec
    apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm)
    intro x
    have hed : Audit.A3551s10.octEdge n j (binary φ) (fun i => finTwoEquiv.symm (x i)) =
        octEdge φ x := by
      simp [Audit.A3551s10.octEdge, binary, pair, octEdge]
    have hsg : Audit.A3551s10.octSign j (fun i => finTwoEquiv.symm (x i)) =
        octSign x := by
      unfold Audit.A3551s10.octSign octSign
      rw [card_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      change (finTwoEquiv.symm (x i)).val = if x i = true then 1 else 0
      cases x i <;> rfl
    change _ = if s = Audit.A3551s10.octEdge n j (binary φ) (fun i => finTwoEquiv.symm (x i))
      then Audit.A3551s10.octSign j (fun i => finTwoEquiv.symm (x i)) else 0
    rw [hed, hsg]
    simp only [eq_comm]
  rw [← e]
  by_cases hs : s.card = j
  · simp only [liftVec, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hs, octVec]
  · have hz : liftVec j n (octVec j n φ) s = 0 := dif_neg hs
    rw [hz]
    symm
    apply sum_eq_zero
    intro x _
    apply if_neg
    intro hx
    apply hs
    rw [← hx, octEdge, card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b hab
    exact congrArg Prod.fst (φ.injective hab)

private theorem allOct (n j : ℕ) :
    (liftVec j n) '' Set.range (octVec j n) = Audit.A3551s10.octSet n j := by
  ext v
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨binary φ, inject φ, liftOct φ⟩
  · rintro ⟨ψ, h, rfl⟩
    refine ⟨_, ⟨unpack ψ h, rfl⟩, ?_⟩
    rw [liftOct, roundTrip]

private theorem cyc {n : ℕ} (x : Fin n) (k : ℕ) :
    Audit.A3551s10.cycAdd n x k = cyclicShift x k := by
  unfold Audit.A3551s10.cycAdd cyclicShift
  rw [dif_neg (Fin.pos x).ne']

private theorem thin (n j : ℕ) :
    (liftVec j n) '' {v : KGraphVec j n | ∃ φ : Fin j × Bool ↪ Fin n,
      IsThinOct φ ∧ v = octVec j n φ} = Audit.A3551s10.thinOctSet n j := by
  ext v
  constructor
  · rintro ⟨_, ⟨φ, ⟨α, h⟩, rfl⟩, rfl⟩
    let f := fun i => φ (i, false)
    let a : Fin j → Fin (2 * j) := fun i => ⟨α i - 1, by
      have := (h i).1
      have := (h i).2.1
      omega⟩
    have hm : Audit.A3551s10.thinMap n j f a = binary φ := by
      funext ⟨i,b⟩
      fin_cases b
      · rfl
      · change Audit.A3551s10.cycAdd n (φ (i, false)) (α i - 1 + 1) = φ (i, true)
        rw [Nat.sub_add_cancel (h i).1, cyc, (h i).2.2]
    exact ⟨f, a, hm.symm ▸ inject φ, by rw [hm, liftOct]⟩
  · rintro ⟨f, a, h, rfl⟩
    let φ := unpack _ h
    have ht : IsThinOct φ := by
      refine ⟨fun i => (a i).val + 1, fun i => ⟨Nat.succ_pos _, (a i).isLt, ?_⟩⟩
      exact cyc (f i) ((a i).val + 1)
    refine ⟨_, ⟨φ, ht, rfl⟩, ?_⟩
    rw [liftOct, show binary φ = _ from roundTrip h]

theorem solution : Audit.A3551.claim_10 ↔ Audit.A3551s10.claim_1 := by
  constructor
  · intro h n j hj
    have he := congrArg (Submodule.map (liftVec j n)) (h j n hj)
    rw [Submodule.map_span, Submodule.map_span, thin, allOct] at he
    exact he
  · intro h j n hj
    apply Submodule.map_injective_of_injective (faithful j n)
    rw [Submodule.map_span, Submodule.map_span, thin, allOct]
    exact h n j hj

end Sub.S3551s10
