import Audit.A5113
import Audit.A5113s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5663

open Audit.A5113 Audit.A5113s1 Filter Topology Finset
open scoped Classical

-- Match both Fourier conventions with the standard invertible DFT.
theorem dftEq17 {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    Audit.A5113.dft N f k = ZMod.dft f k := by
  rw [Audit.A5113.dft,ZMod.dft_apply]
  apply sum_congr rfl
  intro t _
  have hc := ZMod.stdAddChar_coe (N:=N) (-((t.val : ℤ) * k.val))
  push_cast at hc
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hc
  rw [smul_eq_mul,hc,mul_comm (f t)]
  congr 2
  ring

theorem fourEq17 {n : ℕ} (f : Signal n) (k : Fin (n+1)) :
    fourier f k = Audit.A5113.dft (n+1) f k := by
  unfold Audit.A5113s1.fourier Audit.A5113.dft
  apply sum_congr rfl
  intro t _
  congr 2
  change -Complex.I * (2 * (Real.pi : ℂ) * (k.val:ℂ) / ((n:ℂ)+1)) * (t.val:ℂ) =
    -2 * (Real.pi:ℂ) * Complex.I * (k.val:ℂ) * (t.val:ℂ) / ((↑(n+1 : ℕ)) : ℂ)
  push_cast
  ring

theorem event17 {n : ℕ} (f : Signal n) (Ω : Finset (Fin (n+1))) :
    tvUnique f Ω ↔ isUniqueTVMinimizer (n+1) Ω f := by
  have vv (a : Signal n) : variation a = tvNorm (N:=n+1) a := by rfl
  constructor
  · intro h g hg
    have he (k : Fin (n+1)) (hk : k ∈ Ω) : fourier g k = fourier f k := by
      exact (fourEq17 (n:=n) g k).trans ((hg k hk).trans (fourEq17 f k).symm)
    have key : tvNorm (N:=n+1) g ≤ tvNorm (N:=n+1) f → g = f := by
      exact h g he
    refine ⟨?_,fun hg' => key hg'.le⟩
    by_cases hle : tvNorm (N:=n+1) g ≤ tvNorm (N:=n+1) f
    · rw [key hle]
    · exact le_of_not_ge hle
  · intro h g hg hl
    have he (k : ZMod (n+1)) (hk : k ∈ Ω) :
        Audit.A5113.dft (n+1) g k = Audit.A5113.dft (n+1) f k := by
      exact (fourEq17 g k).symm.trans ((hg k hk).trans (fourEq17 f k))
    rw [vv,vv] at hl
    exact (h g he).2 (le_antisymm hl (h g he).1)

theorem prob17 {n : ℕ} (f : Signal n) (τ : ℝ) :
    success f τ = bernoulliProb (n+1) τ (fun Ω => isUniqueTVMinimizer (n+1) Ω f) := by
  unfold success bernoulliProb bernoulliProbabilityGeneric
  apply sum_congr rfl
  intro Ω _
  simp only [event17,ZMod.card]
  rfl


-- Dimension-by-dimension estimates, with no asymptotic assumptions.
-- Recovering zero uniquely requires observing DC. Observing all frequencies
-- suffices for any signal by Fourier injectivity.
variable {N : ℕ} [NeZero N]

noncomputable def recover17 (f : ZMod N → ℂ) (τ : ℝ) : ℝ :=
  bernoulliProb N τ (fun Ω => isUniqueTVMinimizer N Ω f)

theorem need17 (Ω : Finset (ZMod N))
    (h : isUniqueTVMinimizer N Ω (fun _ => 0)) : (0 : ZMod N) ∈ Ω := by
  by_contra hm
  have he (k : ZMod N) (hk : k ∈ Ω) :
      Audit.A5113.dft N (fun _ => 1) k = Audit.A5113.dft N (fun _ => 0) k := by
    have hn : k ≠ 0 := fun g => hm (g ▸ hk)
    rw [dftEq17,dftEq17,ZMod.dft_apply,ZMod.dft_apply]
    simp only [smul_eq_mul,mul_one,mul_zero,sum_const_zero,← mul_neg]
    rw [AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar N)]
    simp [hn]
  have heq := (h (fun _ => 1) he).2 (by simp [tvNorm,periodicDifference])
  exact one_ne_zero (congrFun heq 0)

theorem upper17 {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1) :
    recover17 (N:=N) (fun _ => 0) τ ≤ τ := by
  let s : Finset (ZMod N) := univ.erase 0
  have hz : (0 : ZMod N) ∉ s := notMem_erase _ _
  have hs : insert 0 s = univ := insert_erase (mem_univ _)
  have hc : Fintype.card (ZMod N) = s.card + 1 := by
    rw [← card_univ,← hs,card_insert_of_notMem hz]
  unfold recover17 bernoulliProb bernoulliProbabilityGeneric
  rw [← powerset_univ,← hs,sum_powerset_insert hz]
  have hnt (w : Finset (ZMod N)) (hw : w ∈ s.powerset) : (0 : ZMod N) ∉ w :=
    fun h => hz (mem_powerset.mp hw h)
  apply le_trans (b := 0 + τ * ∑ w ∈ s.powerset, τ ^ w.card * (1-τ)^(s.card-w.card))
  · apply add_le_add
    · apply le_of_eq
      refine sum_eq_zero ?_
      intro w hw
      exact ite_eq_right (fun h => hnt w hw (need17 w h))
    · rw [mul_sum]
      refine sum_le_sum ?_
      intro w hw
      split
      · rw [card_insert_of_notMem (hnt w hw),hc,Nat.add_sub_add_right,pow_succ]
        exact le_of_eq (by ring)
      · have : 0 ≤ 1-τ := sub_nonneg.mpr hu
        positivity
  · rw [sum_pow_mul_eq_add_pow]
    simp

theorem full17 (f : ZMod N → ℂ) : isUniqueTVMinimizer N univ f := by
  intro g hg
  have eq : g = f := by
    apply ZMod.dft.injective
    funext k
    rw [← dftEq17,← dftEq17]
    exact hg k (mem_univ _)
  subst g
  exact ⟨le_rfl,fun _ => rfl⟩

theorem lower17 (f : ZMod N → ℂ) {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1) :
    τ ^ N ≤ recover17 f τ := by
  let w (Ω : Finset (ZMod N)) := if isUniqueTVMinimizer N Ω f then
    τ ^ Ω.card * (1-τ) ^ (Fintype.card (ZMod N) - Ω.card) else 0
  have hn : ∀ Ω ∈ (univ : Finset (Finset (ZMod N))), 0 ≤ w Ω := by
    intro Ω _
    have : 0 ≤ 1-τ := sub_nonneg.mpr hu
    unfold w
    split <;> positivity
  have ha := single_le_sum hn (mem_univ (univ : Finset (ZMod N)))
  have hh : w univ = τ^N := by simp [w,full17 f,ZMod.card]
  rw [hh] at ha
  exact ha


-- Transport an actual probability bound. If the missing-frequency probability
-- grows by a factor at most r, union over the N frequencies costs N*r.
-- We use this finite estimate with the source exponent M+1.
theorem transferBound17 (f : ZMod N → ℂ) {M r C σ τ : ℝ}
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hr : 0 ≤ r) (hgap : 1 - τ ≤ r * (1 - σ))
    (h : 1 - C * (N:ℝ)^(-(M+1)) ≤ recover17 (N:=N) (fun _ => 0) σ) :
    1 - (r*C) * (N:ℝ)^(-M) ≤ recover17 f τ := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hp : 1-σ ≤ C * (N:ℝ)^(-(M+1)) := by linarith only [h.trans (upper17 hs hs')]
  have hb := hgap.trans (mul_le_mul_of_nonneg_left hp hr)
  have he : (N:ℝ)^(-M) = (N:ℝ) * (N:ℝ)^(-(M+1)) := by
    calc
      _ = (N:ℝ) ^ ((1:ℝ) + -(M+1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
  calc
    _ = 1 - (N:ℝ) * (r*(C*(N:ℝ)^(-(M+1)))) := by rw [he]; ring
    _ ≤ 1 - (N:ℝ) * (1-τ) := sub_le_sub_left (mul_le_mul_of_nonneg_left hb hn.le) _
    _ ≤ τ^N := by
      have hpow := one_add_mul_le_pow (show -2 ≤ τ - 1 by linarith) N
      rw [show 1+(τ-1)=τ by ring] at hpow
      linarith
    _ ≤ _ := lower17 f ht ht'

theorem toNew17 (H : Audit.A5113.claim_1) : Audit.A5113s1.claim_1 := by
  intro M hM
  obtain ⟨o,ho,h⟩ := H (M+1) (by positivity)
  have he := ho.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  obtain ⟨C,hC,hp⟩ := h (1/2) (by norm_num) (by norm_num)
  refine ⟨1,one_pos,2*C,by positivity,max 2 K,le_max_left _ _,?_⟩
  intro n hn τ ht hu f _ _
  have hv : -1 < o (n+1) := hK _ ((le_max_right _ _).trans hn)
  have hlog : 0 ≤ Real.log ((n+1 : ℕ):ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hm := hp (n+1) (fun _ => 0) (by simp [Audit.A5113.dft]) (by
    have : 0 ≤ 1 + o (n+1) := by linarith
    rw [filter_eq_empty_iff.mpr (fun _ _ hne => hne rfl),card_empty,Nat.cast_zero]
    positivity)
  rw [prob17,← Nat.cast_succ]
  exact transferBound17 (N:=n+1) f (σ:=1/2) (by norm_num) (by norm_num) ht.le hu.le
    (by norm_num) (by linarith) hm


theorem toOld17 (H : Audit.A5113s1.claim_1) : Audit.A5113.claim_1 := by
  intro M hM
  obtain ⟨α,hα,C,hC,K,hK,h⟩ := H (M+1) (by positivity)
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  intro τ ht hu
  refine ⟨max (1*C) ((K:ℝ)^M),lt_max_of_lt_left (by positivity),?_⟩
  intro N inst f _ _
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  by_cases hk : K ≤ N
  · cases N with
    | zero => omega
    | succ n =>
      have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have hp := h n hk τ ht hu (fun _ => 0) (by
        rw [jumps,filter_eq_empty_iff.mpr (fun _ _ hne => hne rfl),card_empty,Nat.cast_zero]
        positivity) (by simp [Audit.A5113s1.fourier])
      rw [prob17,← Nat.cast_succ] at hp
      have hq := transferBound17 (N:=n+1) f ht.le hu.le ht.le hu.le
        (r:=1) (M:=M) zero_le_one (by simp) hp
      apply le_trans _ hq
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _
  · have hsmall : (N:ℝ)^M ≤ max (1*C) ((K:ℝ)^M) :=
      (Real.rpow_le_rpow hn.le (by exact_mod_cast (le_of_not_ge hk)) hM.le).trans (le_max_right _ _)
    have he : 1 ≤ max (1*C) ((K:ℝ)^M) * (N:ℝ)^(-M) := by
      rw [Real.rpow_neg hn.le,← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr hsmall
    exact le_trans (sub_nonpos.mpr he) ((pow_nonneg ht.le N).trans (lower17 f ht.le hu.le))

theorem solution : Audit.A5113.claim_1 ↔ Audit.A5113s1.claim_1 := ⟨toNew17,toOld17⟩

end Sub.S5663
