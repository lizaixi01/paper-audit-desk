import Mathlib
import Audit.A3522
import Audit.A3522s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s11

open Audit.A3522 Audit.A3522s11

private theorem dot {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

private theorem unit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ x.ofLp = 1 ↔ ‖x‖ = 1 := by
  rw [← dot,real_inner_self_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h,one_pow]


private theorem cxEq {d n : ℕ} (α : ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (X A : Finset (Fin n)) :
    C_X (assocGraph α (fun i => (v i).ofLp)) X A = cxSet α v X A := by
  ext i
  simp only [C_X,cxSet,Finset.mem_filter,Finset.mem_sdiff] <;> rfl

open scoped Classical in
private theorem degEq {d n : ℕ} (α : ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (i) :
    (S.filter fun j => (assocGraph α (fun a => (v a).ofLp)).Adj i j).card =
      degreeIn α v S i := by
  unfold degreeIn
  congr 1 <;> ext j <;> simp only [Finset.mem_filter] <;> rfl

theorem solution : Audit.A3522.claim_11 ↔ Audit.A3522s11.claim_1 := by
  constructor
  · intro h α ha small
    obtain ⟨a,b,pa,pb,h⟩ := h α ha small
    refine ⟨a,b,pa,pb,?_⟩
    intro d n v norm pair X ind size
    have eq : IsEquiangularVecs α (fun i => (v i).ofLp) :=
      ⟨fun i => (unit (v i)).mpr (norm i),fun i j ne => (abs_eq ha.le).mpr (pair i j ne)⟩
    have hn : (assocGraph α (fun i => (v i).ofLp)).IsIndepSet (↑X : Set (Fin n)) :=
      (SimpleGraph.isIndepSet_iff _).mpr (fun _ hi _ hj _ => ind _ hi _ hj)
    obtain ⟨left,right⟩ := h d n _ eq X hn size
    simp only [cxEq, degEq] at left right
    exact ⟨left,fun Y sub ne diff => right Y ne (Finset.ssubset_iff_subset_ne.mpr ⟨sub,diff⟩)⟩
  · intro h α ha small
    obtain ⟨a,b,pa,pb,h⟩ := h α ha small
    refine ⟨a,b,pa,pb,?_⟩
    intro d n v eq G X ind size
    let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (v i)
    have norm (i) : ‖w i‖ = 1 := (unit (w i)).mp (eq.1 i)
    have pair (i j) (ne : i ≠ j) : ip w i j = α ∨ ip w i j = -α :=
      (abs_eq ha.le).mp (eq.2 i j ne)
    have hn : ∀ i ∈ X, ∀ j ∈ X, ¬ adjE α w i j := by
      intro i hi j hj hadj
      exact (G.isIndepSet_iff.mp ind) hi hj hadj.1 hadj
    obtain ⟨left,right⟩ := h d n w norm pair X hn size
    have g : G = assocGraph α (fun i => (w i).ofLp) := rfl
    rw [g]
    simp only [cxEq,degEq]
    exact ⟨left,fun Y ne sub => right Y (Finset.ssubset_iff_subset_ne.mp sub).1
      ne (Finset.ssubset_iff_subset_ne.mp sub).2⟩

end Sub.S3522s11
