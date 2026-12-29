import Mathlib
import Audit.A10236
import Audit.A10236s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s36

open Audit.A10236 Audit.A10236s36

private def dec36 (m : ℕ) := m - 1

private theorem reach36 {p d : ℕ} (h : d ≤ p) : ∃ i : ℕ, dec36^[i] p = d := by
  induction p with
  | zero => exact ⟨0,(Nat.eq_zero_of_le_zero h).symm⟩
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact ⟨0,e.symm⟩
    · obtain ⟨i,h⟩ := ih (by omega)
      exact ⟨i+1,by rw [Function.iterate_succ_apply];exact h⟩

private theorem represent36 {n p d : ℕ} (hd : d < n) (hp : n < p) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ itrrsFinalSize δ 1 p = d ∧ n ≤ itrrsFinalSize δ 0 p := by
  have hd' : (d:ℝ) + 1 ≤ p := by exact_mod_cast (show d+1 ≤ p by omega)
  have pp : 0 < (p:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  let δ := ((d:ℝ)+1/2)/p
  have h0 : 0 < δ := by unfold δ;positivity
  refine ⟨δ,h0,(div_lt_iff₀ pp).mpr (by linarith),?_,?_⟩
  · unfold itrrsFinalSize δ
    rw [pow_one,div_mul_cancel₀ _ pp.ne',Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  · simpa [itrrsFinalSize] using hp.le

theorem solution : Audit.A10236.claim_36 ↔ Audit.A10236s36.claim_1 := by
  classical
  constructor
  · intro h n p k δ _ hp _ _ _ d hd _
    let a (i : ℕ) := dec36^[i] p
    have step (i : ℕ) : a (i+1) = a i - 1 := Function.iterate_succ_apply' dec36 i p
    have le (i : ℕ) : a i ≤ p := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => rw [step];omega
    let S (i : ℕ) := Finset.univ.map (Fin.castLEEmb (le i))
    have card (i) : (S i).card = a i := by simp [S]
    have hs : S 0 = Finset.univ := by
      exact Finset.eq_univ_of_card (S 0) (by rw [card,Fintype.card_fin];rfl)
    have ex : ∃ i, a i = d := reach36 (hd.trans hp).le
    let j := Nat.find ex
    have ej : a j = d := Nat.find_spec ex
    have positive (i) (hi : i < j) : 0 < a i := by
      by_contra! hz
      have z (l) (hl : i ≤ l) : a l = 0 := by
        induction l,hl using Nat.le_induction with
        | base => omega
        | succ l _ ih => rw [step,ih]
      have e : a i = d := (z i le_rfl).trans ((z j hi.le).symm.trans ej)
      exact (Nat.find_min ex hi) e
    have t : j = p-d := by
      refine h p n d j S hd hp hs ((card j).trans ej) ?_
      intro i hi
      rw [card,card,step]
      exact (Nat.sub_add_cancel (positive i hi)).symm
    rw [← t]
    exact ⟨ej,fun i hi => Nat.find_min' ex hi⟩
  · intro h p n d k S hd hp h0 hk hstep
    obtain ⟨δ,hδ,hδ',hd',hp'⟩ := represent36 hd hp
    have a := h n p 1 δ (by omega) hp one_pos hδ hδ'
    dsimp only at a
    rw [hd'] at a
    obtain ⟨exactTime,first⟩ := a hd hp'
    have v (i) (hi : i ≤ k) : (S i).card = dec36^[i] p := by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        rw [Function.iterate_succ_apply',← ih (by omega),dec36,hstep i (by omega)]
        simp
    have lo := first k ((v k le_rfl).symm.trans hk)
    have stop : (S (p-d)).card = d := (v _ lo).trans exactTime
    have all (i) (hi : i ≤ k) : d ≤ (S i).card := by
      induction hi using Nat.decreasingInduction with
      | self => exact hk.ge
      | of_succ i lt ih => rw [hstep i lt];omega
    by_contra ne
    have lt : p-d < k := by omega
    have e := hstep (p-d) lt
    have o := all (p-d+1) lt
    omega

end Sub.S10236s36
