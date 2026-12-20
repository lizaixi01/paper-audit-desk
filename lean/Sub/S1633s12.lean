import Mathlib
import Audit.A1633
import Audit.A1633s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1633s12

open Audit.A1633 Audit.A1633s12

set_option maxHeartbeats 100000 in
theorem char_bridge {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A1633.quadChar x = Audit.A1633s12.quadChar x := by
  unfold Audit.A1633.quadChar Audit.A1633s12.quadChar
  by_cases h : x = 0
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    have he : IsSquare x ↔ ∃ y : K, y ≠ 0 ∧ y^2=x := by
      constructor
      · rintro ⟨y,hy⟩
        refine ⟨y,?_,by rw [pow_two,← hy]⟩
        intro hh; apply h; rw [hy,hh,zero_mul]
      · rintro ⟨y,_,hy⟩
        exact ⟨y,by rw [← hy,pow_two]⟩
    simp only [he]

set_option maxHeartbeats 100000 in
theorem gamma_bridge (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    gammaProp1 K = GammaPN (K:=K) := by
  unfold gammaProp1 GammaPN
  exact Finset.sum_congr rfl fun x _ => char_bridge _

set_option maxHeartbeats 100000 in
theorem count_bridge {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) :
    diffCount F a b = deltaF F a b := by
  unfold diffCount deltaF
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 100000 in
theorem domain_bridge (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K)) =
      Finset.univ.filter (fun ab : K × K => ab.1 ≠ 0) := by
  ext ab
  simp only [Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and,and_true]

set_option maxHeartbeats 100000 in
theorem uniform_bridge {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) :
    diffUniformity F = deltaU F := by
  unfold diffUniformity deltaU
  apply Finset.sup_congr
  · ext ab
    simp only [Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and,and_true]
  · intro ab hab
    exact count_bridge F ab.1 ab.2

set_option maxHeartbeats 100000 in
theorem spec_bridge {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) :
    diffSpecCount F i = omegaI F i := by
  unfold diffSpecCount omegaI
  congr 1
  ext ab
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,and_true,count_bridge]

set_option maxHeartbeats 100000 in
theorem count_above {K : Type} [Field K] [Fintype K] (F : K → K) (i : ℕ)
    (hi : diffUniformity F < i) : diffSpecCount F i = 0 := by
  unfold diffSpecCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro ab hab he
  have hv : diffCount F ab.1 ab.2 ≤ diffUniformity F := by
    unfold diffUniformity
    exact Finset.le_sup (f:=fun p : K × K => diffCount F p.1 p.2) hab
  omega

set_option maxHeartbeats 100000 in
theorem spectrum_bridge {K : Type} [Field K] [Fintype K] (F G : K → K)
    (hu : diffUniformity F = diffUniformity G) :
    diffSpectrum F = diffSpectrum G ↔ ∀ i, diffSpecCount F i = diffSpecCount G i := by
  constructor
  · intro h i
    by_cases hi : i < diffUniformity F+1
    · have hj : i < diffUniformity G+1 := hu ▸ hi
      have he := congrArg (fun l : List ℕ => l[i]?) h
      simpa only [diffSpectrum,List.getElem?_ofFn,hi,hj,dite_true,Option.some.injEq] using he
    · rw [count_above F i (by omega),count_above G i (by omega)]
  · intro h
    apply List.ext_getElem?
    intro i
    simp only [diffSpectrum,List.getElem?_ofFn,hu]
    split
    · simp only [h,Fin.val_cast]
    · rfl

set_option maxHeartbeats 100000 in
theorem fu_bridge {K : Type} [Field K] [Fintype K] (p n : ℕ) (hc : Fintype.card K = p^n) (u : K) :
    fu (p:=p) (n:=n) u = genNessHelleseth u := by
  funext x
  unfold fu d1 d2 genNessHelleseth
  rw [hc]

set_option maxHeartbeats 100000 in
theorem parity_bridge (p n : ℕ) (hn : 0 < n) (hm : p^n % 4 = 3) : Odd p ∧ Odd n := by
  have hodd : Odd (p^n) := Nat.odd_iff.mpr (by omega)
  refine ⟨(Nat.odd_pow_iff hn.ne').mp hodd,?_⟩
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
  rw [hk,pow_add,Nat.mul_mod] at hm
  generalize he : p^k%4 = z at hm
  have hz : z < 4 := he ▸ Nat.mod_lt _ (by norm_num)
  interval_cases z <;> norm_num at hm

set_option maxHeartbeats 100000 in
theorem div_bridge (q u : ℕ) (hm : q%4=3) :
    (u:ℚ)=((q:ℚ)+1)/4 ↔ u=(q+1)/4 := by
  have h : 4*((q+1)/4) = q+1 := by omega
  have hcast : (((q+1)/4 : ℕ):ℚ) = ((q:ℚ)+1)/4 := by
    apply (eq_div_iff (by norm_num)).mpr
    exact_mod_cast (show ((q+1)/4)*4=q+1 from by omega)
  rw [← hcast,Nat.cast_inj]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1633.claim_12 ↔ Audit.A1633s12.claim_1 := by
  unfold Audit.A1633.claim_12 Audit.A1633s12.claim_1
  constructor
  · intro H p n hp K hK hf hdec hop hon hm hq hc
    let F := genNessHelleseth (1 : K)
    let G := genNessHelleseth (-1 : K)
    have hn : 0<n := by rcases hon with ⟨j,hj⟩; omega
    obtain ⟨hu,hs,hd,h0,h1,h2,hz,hl⟩ := H K p n hp.out hn hc hm hq
    dsimp only
    simp only [fu_bridge p n hc,← uniform_bridge,← spec_bridge,← gamma_bridge]
    refine ⟨hu,(spectrum_bridge F G hu).mp hs,?_,?_,?_,?_,hz,hl⟩
    · apply (div_bridge (p^n) _ hm).mp
      push_cast
      exact hd
    · have he : (8:ℚ)*(diffSpecCount F 0:ℚ) = ((p^n:ℚ)-1)*((p^n:ℚ)+1-(gammaProp1 K:ℚ)) := by linarith only [h0]
      exact_mod_cast he
    · have he : (4:ℚ)*(diffSpecCount F 1:ℚ) = ((p^n:ℚ)-1)*(2*(p^n:ℚ)-2+(gammaProp1 K:ℚ)) := by linarith only [h1]
      exact_mod_cast he
    · have he : (8:ℚ)*(diffSpecCount F 2:ℚ) = ((p^n:ℚ)-1)*((p^n:ℚ)+1-(gammaProp1 K:ℚ)) := by linarith only [h2]
      exact_mod_cast he
  · intro H K _ _ p n hp hn hc hm hq
    classical
    letI : Fact p.Prime := ⟨hp⟩
    let F := genNessHelleseth (1 : K)
    let G := genNessHelleseth (-1 : K)
    obtain ⟨hop,hon⟩ := parity_bridge p n hn hm
    have he := H p n K hop hon hm hq hc
    dsimp only at he
    simp only [fu_bridge p n hc,← uniform_bridge,← spec_bridge,← gamma_bridge] at he
    obtain ⟨hu,hs,hd,h0,h1,h2,hz,hl⟩ := he
    refine ⟨hu,(spectrum_bridge F G hu).mpr hs,?_,?_,?_,?_,hz,hl⟩
    · have h := (div_bridge (p^n) _ hm).mpr hd
      push_cast at h
      exact h
    · have h : (8:ℚ)*(diffSpecCount F 0:ℚ) = ((p^n:ℚ)-1)*((p^n:ℚ)+1-(gammaProp1 K:ℚ)) := by exact_mod_cast h0
      linarith only [h]
    · have h : (4:ℚ)*(diffSpecCount F 1:ℚ) = ((p^n:ℚ)-1)*(2*(p^n:ℚ)-2+(gammaProp1 K:ℚ)) := by exact_mod_cast h1
      linarith only [h]
    · have h : (8:ℚ)*(diffSpecCount F 2:ℚ) = ((p^n:ℚ)-1)*((p^n:ℚ)+1-(gammaProp1 K:ℚ)) := by exact_mod_cast h2
      linarith only [h]

end Sub.S1633s12
