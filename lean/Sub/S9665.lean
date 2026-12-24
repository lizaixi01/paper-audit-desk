import Mathlib
import Audit.A9155

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9665

def aux636_a : ↥({1, 2} : Finset (ZMod 3)) := ⟨1, by decide⟩

def aux636_b : ↥({1, 2} : Finset (ZMod 3)) := ⟨2, by decide⟩

lemma aux636_ab : aux636_a ≠ aux636_b := by
  intro hcon
  have hval := congrArg Subtype.val hcon
  simp only [aux636_a, aux636_b] at hval
  exact absurd hval (by decide)

lemma aux636_xab (x : ↥({1, 2} : Finset (ZMod 3))) :
    x = aux636_a ∨ x = aux636_b := by
  have hx : x.1 = 1 ∨ x.1 = 2 := by
    have hx2 := x.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hx2
    exact hx2
  rcases hx with hxv | hxv
  · exact Or.inl (Subtype.ext hxv)
  · exact Or.inr (Subtype.ext hxv)

def aux636_equiv :
    (↥({1, 2} : Finset (ZMod 3)) → Fin 3) ≃ Fin 3 × Fin 3 where
  toFun e := (e aux636_a, e aux636_b)
  invFun p := fun x => if x = aux636_a then p.1 else p.2
  left_inv e := by
    funext x
    rcases aux636_xab x with rfl | rfl
    · simp
    · simp [Ne.symm aux636_ab]
  right_inv p := by
    apply Prod.ext <;> simp [aux636_ab, Ne.symm aux636_ab]

lemma aux636_hcomp :
    Audit.A9155.completeSymmetricSet ({1, 2} : Finset (ZMod 3)) 2 = 1 := by
  have huniv : (Finset.univ : Finset ↥({1, 2} : Finset (ZMod 3))) =
      {aux636_a, aux636_b} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact aux636_xab x
  have hattach : ({1, 2} : Finset (ZMod 3)).attach = {aux636_a, aux636_b} := by
    ext x
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact aux636_xab x
  have hsum_e : ∀ e : ↥({1, 2} : Finset (ZMod 3)) → Fin 3,
      (∑ x, (e x).val) = (e aux636_a).val + (e aux636_b).val := by
    intro e
    rw [huniv, Finset.sum_pair aux636_ab]
  have hprod_e : ∀ e : ↥({1, 2} : Finset (ZMod 3)) → Fin 3,
      (∏ x : ↥({1, 2} : Finset (ZMod 3)), (x : ZMod 3) ^ (e x).val) =
        (1 : ZMod 3) ^ (e aux636_a).val * (2 : ZMod 3) ^ (e aux636_b).val := by
    intro e
    rw [huniv, Finset.prod_pair aux636_ab]
    simp [aux636_a, aux636_b]
  unfold Audit.A9155.completeSymmetricSet
  refine (Finset.sum_bij
    (t := Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1.val + p.2.val = 2))
    (g := fun p : Fin 3 × Fin 3 =>
      (1 : ZMod 3) ^ p.1.val * (2 : ZMod 3) ^ p.2.val)
    (fun e _ => aux636_equiv e) ?_ ?_ ?_ ?_).trans (by decide)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hsum_e e ▸ he
  · intro e1 _ e2 _ heq
    exact aux636_equiv.injective heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨aux636_equiv.symm p, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsum_e]
    simp [aux636_equiv, aux636_ab]
    exact hp
  · intro e _
    rw [hprod_e e]
    rfl
theorem refute_claim_1 : ¬ Audit.A9155.claim_1 := by
  intro h
  unfold Audit.A9155.claim_1 at h
  have hp : Nat.Prime 3 := by norm_num
  have hodd : Odd 3 := by norm_num
  have hr : 0 < 1 := by norm_num
  have hq : 3 = 3 ^ 1 := by norm_num
  have hcardF : Fintype.card (ZMod 3) = 3 := by simp
  have hcardI : ({1, 2} : Finset (ZMod 3)).card = 2 := by decide
  have hnz : ∀ x ∈ ({1, 2} : Finset (ZMod 3)), x ≠ 0 := by decide
  have h2 := h 3 3 1 2 (ZMod 3) hp hodd hr hq hcardF {1, 2} hcardI hnz 2
  have hcontra := h2.mp (fun _ _ => by rw [aux636_hcomp]; norm_num)
  apply hcontra
  unfold Audit.A9155.elementarySymmetricSet
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  exfalso
  have hs0 : s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hx2 := hs.1 hx
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx2
    have hfilter : Finset.univ.filter (fun y : ZMod 3 => y ≠ 0) = {1, 2} := by
      decide
    have hx3 : x ∈ ({1, 2} : Finset (ZMod 3)) := by
      have hmem : x ∈ Finset.univ.filter (fun y : ZMod 3 => y ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2.1⟩
      rw [hfilter] at hmem
      exact hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hx3
    exact hx2.2 hx3
  rw [hs0] at hs
  simp at hs

end Sub.S9665
