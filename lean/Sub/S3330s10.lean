import Mathlib
import Audit.A3330
import Audit.A3330s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s10

open Audit.A3330s10
universe u

theorem solution : Audit.A3330.claim_10 ↔ Audit.A3330s10.claim_1.{u} := by
  constructor
  · intro dec α inst r m hr V H Z b hm hg hl ht hz hi hb
    let e := Fintype.equivFin ↥V
    let g : Fin (Fintype.card ↥V) → α := fun i => (e.symm i).val
    let pull := fun S : Finset α => Finset.univ.filter fun i => g i ∈ S
    have sub : pull Z ⊆ pull V := fun i h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz (Finset.mem_filter.mp h).2⟩
    have inj : Function.Injective g := Subtype.val_injective.comp e.symm.injective
    have onto (S : Finset α) (hs : S ⊆ V) (x : α) (hx : x ∈ S) :
        ∃ i, ∃ _ : i ∈ pull S, g i = x := by
      let v : ↥V := ⟨x, hs hx⟩
      have eq : g (e v) = x := by simp [g, v]
      exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ hx⟩, eq⟩
    have sum (S : Finset α) (hs : S ⊆ V) (f : α → ℝ) :
        (∑ i ∈ pull S, f (g i)) = ∑ x ∈ S, f x := by
      apply Finset.sum_bij (fun i _ => g i)
      · exact fun _ h => (Finset.mem_filter.mp h).2
      · exact fun _ _ _ _ h => inj h
      · exact onto S hs
      · exact fun _ _ => rfl
    have card : ((pull Z).card : ℝ) = (Z.card : ℝ) := by
      simpa using sum Z hz (fun _ => (1 : ℝ))
    have sd : pull V \ pull Z = pull (V \ Z) := by ext i; simp [pull]
    let w := omegaP H r Z b
    let f := fun v => if v ∈ Z then Real.exp b else w v
    have total : (∑ v ∈ V, f v) = Real.exp b * (Z.card : ℝ) + ∑ v ∈ V \ Z, w v := by
      have t := dec _ (pull V) (pull Z) sub (w ∘ g) b
      rw [sd, card] at t
      rw [← sum V (Finset.Subset.refl V) f, ← sum (V \ Z) Finset.sdiff_subset w]
      simpa [Function.comp_apply, f, pull] using t
    have inside : (∑ v ∈ Z, f v) = Real.exp b * (Z.card : ℝ) := by
      calc
        _ = ∑ _v ∈ Z, Real.exp b := Finset.sum_congr rfl fun v hv => ite_eq_left hv
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have outside : (∑ v ∈ V \ Z, f v) = ∑ v ∈ V \ Z, w v :=
      Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_sdiff.mp hv).2
    exact ⟨total.trans (congrArg₂ (· + ·) inside.symm outside.symm), inside, outside⟩
  · intro dec n V Z sub w b
    let ι : Fin n ↪ ULift.{u} (Fin n) := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
    have t := dec (ULift.{u} (Fin n)) 2 (V.map ι).card (by decide)
      (V.map ι) ∅ (Z.map ι) 1 rfl (by simp [rPlusOneGraphP]) (by simp [linearGraphP])
      (by simp [triangleFreeP]) (Finset.map_subset_map.mpr sub) (by simp [indepSetP]) one_pos
    have base : (∑ v ∈ V, if v ∈ Z then Real.exp 1 else (0 : ℝ)) =
        Real.exp 1 * (Z.card : ℝ) := by
      have id := t.1.trans (congrArg₂ (· + ·) t.2.1 t.2.2)
      simpa [Finset.sum_map, Finset.mem_map', omegaP] using id
    have rest : (∑ v ∈ V, if v ∉ Z then w v else (0 : ℝ)) = ∑ v ∈ V \ Z, w v := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    let a := Real.exp b / Real.exp 1
    have scale : a * Real.exp 1 = Real.exp b := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    calc
      _ = ∑ v ∈ V, (a * (if v ∈ Z then Real.exp 1 else 0) +
                       (if v ∉ Z then w v else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ Z <;> simp [hv, scale]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, base, rest, ← mul_assoc, scale]

end Sub.S3330s10
