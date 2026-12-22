import Audit.A8664
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9382

open Audit.A8664 Finset

theorem solution : Audit.A8664.claim_1 := by
  classical
  intro n M α r hr _ ha hm G hG recov
  let q := (M-1) / α
  let t := (M-1) / (r*α)
  have hp : 0 < r * α := Nat.mul_pos hr ha
  have ht : t * r ≤ q := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  let covers := fun (B S : Finset (Fin n)) =>
    ∀ x y, (∀ i ∈ B, G x i = G y i) → ∀ i ∈ S, G x i = G y i
  have fails (B S : Finset (Fin n)) (hc : covers B S) (hb : B.card ≤ q) :
      ¬ determines G S := by
    intro hin
    have inj : Function.Injective (fun x => fun i : B => G x i) := by
      intro x y e
      apply hin
      funext i
      exact hc x y (fun j hj => congrFun e ⟨j,hj⟩) i i.property
    have h := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, ← pow_mul] at h
    have hle := (Nat.le_div_iff_mul_le ha).mp hb
    rw [Nat.mul_comm] at hle
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show α * B.card < M by omega))) h
  have fresh (B S : Finset (Fin n)) (hc : covers B S) (hb : B.card ≤ q) :
      ∃ i, i ∉ S := by
    by_contra! h
    apply fails B S hc hb
    intro x y he
    apply hG
    funext i
    exact congrFun he ⟨i,h i⟩
  have build (k : ℕ) (hk : k ≤ t) :
      ∃ B S : Finset (Fin n), covers B S ∧ B.card ≤ k*r ∧ B.card + k ≤ S.card := by
    induction k with
    | zero => exact ⟨∅,∅,fun _ _ h => h,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨B,S,hc,hb,hs⟩ := ih (by omega)
      obtain ⟨i,hi⟩ := fresh B S hc (hb.trans ((Nat.mul_le_mul_right r (show k ≤ t by omega)).trans ht))
      obtain ⟨R,hR,he,g,hg⟩ := recov i
      have hn : i ∉ S ∪ R := by
        intro h
        exact (mem_erase.mp (hR ((mem_union.mp h).resolve_left hi))).1 rfl
      refine ⟨B ∪ (R \ S), insert i (S ∪ R), ?_, ?_, ?_⟩
      · intro x y hxy
        have hS := hc x y (fun j hj => hxy j (mem_union_left _ hj))
        have hR' (j) (hj : j ∈ R) : G x j = G y j := by
          by_cases h : j ∈ S
          · exact hS j h
          · exact hxy _ (mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩))
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · rw [hg,hg]
          exact congrArg g (funext fun l => hR' _ l.property)
        exact (mem_union.mp h).elim (hS _) (hR' _)
      · rw [Nat.succ_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add hb ((card_le_card sdiff_subset).trans he.le))
      · rw [card_insert_of_notMem hn]
        have h := card_union_le B (R \ S)
        have e := card_sdiff_add_card_eq_card (show S ⊆ S ∪ R from subset_union_left)
        rw [union_sdiff_left] at e
        omega
  obtain ⟨B,S,hc,hb,hs⟩ := build t le_rfl
  have extend (l : ℕ) (hl : B.card + l ≤ q) :
      ∃ U V : Finset (Fin n), covers U V ∧ U.card ≤ B.card + l ∧ S.card + l ≤ V.card := by
    induction l with
    | zero => exact ⟨B,S,hc,by simp,by simp⟩
    | succ l ih =>
      obtain ⟨U,V,hc',hu,hv⟩ := ih (by omega)
      obtain ⟨i,hi⟩ := fresh U V hc' (by omega)
      refine ⟨insert i U,insert i V,?_,?_,?_⟩
      · intro x y hxy j hj
        rcases mem_insert.mp hj with rfl | h
        · exact hxy _ (mem_insert_self _ _)
        exact hc' x y (fun z hz => hxy _ (mem_insert_of_mem hz)) _ h
      · have := card_insert_le i U
        omega
      · rw [card_insert_of_notMem hi]
        omega
  obtain ⟨U,V,hc',hu,hv⟩ := extend (q - B.card) (by omega)
  have hV : V.card ≤ nonDetMax G := by
    unfold nonDetMax
    have ei : (fun S : Finset (Fin n) => Classical.propDecidable (¬ determines G S)) =
        (inferInstance : DecidablePred (fun S => ¬ determines G S)) := Subsingleton.elim _ _
    rw [ei]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ V, fails U V hc' (by omega)⟩)
  have ceil (b : ℕ) (h : 0 < b) : (M+b-1)/b = (M-1)/b + 1 := by
    rw [show M+b-1 = M-1+b by omega, Nat.add_div_right _ h]
  rw [codeDist, ceil α ha, ceil _ hp]
  unfold q t at *
  omega

end Sub.S9382
