import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10939

open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

theorem count25 (b : ℕ) : (seg b).card = b := by
  unfold seg
  rw [card_image_of_injective,card_range]
  intro i j e
  exact Nat.succ.inj (congrArg PNat.val e)

theorem ratio25 {a : ℕ → N} (ha : StrictMono a)
    (h : Tendsto (fun k => ((a k).val : ℝ) / (a (k+1)).val) atTop (𝓝 0)) (p q : ℝ) :
    Tendsto (fun k => (p*((a k).val+(1:ℝ))+q)/(a (k+1)).val) atTop (𝓝 0) := by
  have grow : StrictMono (fun k => (a (k+1)).val) := fun i j le => ha (Nat.succ_lt_succ le)
  have lim : Tendsto (fun k => ((a (k+1)).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow.tendsto_atTop
  have t := (h.const_mul p).add (lim.const_div_atTop (p+q))
  rw [mul_zero,zero_add] at t
  exact t.congr' (Eventually.of_forall fun k => by dsimp; ring)

theorem snDiff25 {a : ℕ → N} (ha : StrictMono a)
    (h : Tendsto (fun k => ((a k).val : ℝ) / (a (k+1)).val) atTop (𝓝 0))
    (u : CF N) (C : ℝ)
    (hs : ∀ k, (∑ n ∈ seg (a (k+1)).val, ‖u n‖^2) ≤ C*((a k).val + (1:ℝ))) :
    sn (fun k => seg (a k).val) u = 0 := by
  let F := fun k => seg (a k).val
  have t : Tendsto (energy F u) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (ratio25 ha h C 0)
    · unfold energy avgR
      positivity
    · simp only [energy,avgR,F,count25,add_zero]
      exact div_le_div_of_nonneg_right (hs k) (by positivity)
  have t' := ENNReal.tendsto_ofReal (t.sqrt)
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at t'
  exact t'.limsup_eq

theorem avgPhase25 {a : ℕ → N} (ha : StrictMono a)
    (h : Tendsto (fun k => ((a k).val : ℝ) / (a (k+1)).val) atTop (𝓝 0))
    (f : CF N) (z : ℂ) (p q : ℝ)
    (hs : ∀ k, ‖∑ n ∈ seg (a (k+1)).val, f n * z ^ n.val‖ ≤ p*((a k).val + (1:ℝ)) + q) :
    Tendsto (avr (fun k => seg (a k).val) (fun n => f n * z ^ n.val)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero_norm (fun k => ?_) (ratio25 ha h p q)
  simp only [avr,norm_div,Complex.norm_natCast,count25]
  exact div_le_div_of_nonneg_right (hs k) (by positivity)
open Audit.A3307 Finset Filter Topology
open scoped Classical ENNReal

theorem boundedInL25 {F : W N} {f : CF N} {M : ℝ}
    (m : 1 ≤ M) (bound : ∀ n, ‖f n‖ ≤ M) : inL F f := by
  unfold inL sn
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r:=M))
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun i => bot_le)) ?_
  refine Filter.Eventually.of_forall fun i => ENNReal.ofReal_mono ?_
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  unfold energy avgR
  by_cases h : (F i).card = 0
  · simp [h,sq_nonneg]
  have pos : (0:ℝ) < (F i).card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ pos]
  calc
    _ ≤ ∑ _n ∈ F i, M^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (bound n) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem base25 {a : ℕ → N} (ha : StrictMono a) :
    (∃ f, altBlocks a f) ∧ ∀ f, altBlocks a f →
    ∃ M : ℝ, 1 ≤ M ∧ (∀ n, ‖f n‖ ≤ M) ∧ inL (fun k => seg (a k).val) f := by
  have inc : StrictMono (fun k => (a k).val) :=
    fun _ _ lt => (PNat.coe_lt_coe _ _).mpr (ha lt)
  have existsAbove (n : N) : ∃ k : ℕ, n < a k := by
    refine ⟨n.val+1,(PNat.coe_lt_coe _ _).mp ?_⟩
    exact inc.id_le (n.val+1)
  constructor
  · -- On the unconstrained initial segment choose zero.
    let f : CF N := fun n =>
      if n < a 0 then 0 else
        if n.val < (a (Nat.find (existsAbove n))).val / 2 then
          (-1:ℂ)^n.val else -((-1:ℂ)^n.val)
    refine ⟨f,?_⟩
    intro k n l r
    have find : Nat.find (existsAbove n) = k+1 := by
      refine (Nat.find_eq_iff _).mpr ⟨r,?_⟩
      exact fun j lt => not_lt.mpr ((ha.monotone (Nat.le_of_lt_succ lt)).trans l)
    unfold f
    rw [ite_eq_right (not_lt.mpr ((ha.monotone (Nat.zero_le k)).trans l)),find]
  intro f blocks
  -- Allow arbitrary values before a 0 in the universal statement.
  let M := 1 + ∑ i ∈ range (a 0).val, ‖f (plu i)‖
  have one : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun i _ => norm_nonneg _)
  have bound (n : N) : ‖f n‖ ≤ M := by
    by_cases h : n < a 0
    · have lt := (PNat.coe_lt_coe _ _).mpr h
      have pn := n.pos
      have eq : plu (n.val-1) = n := PNat.eq (show n.val-1+1 = n.val by omega)
      have le := single_le_sum (s:=range (a 0).val) (f:=fun i => ‖f (plu i)‖)
        (fun i _ => norm_nonneg _) (mem_range.mpr (show n.val-1 < (a 0).val by omega))
      rw [eq] at le
      exact le.trans (le_add_of_nonneg_left zero_le_one)
    have r := Nat.find_spec (existsAbove n)
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Nat.find (existsAbove n) ≠ 0 from fun e => h (e ▸ r))
    rw [eq] at r
    have l : a k ≤ n := not_lt.mp (Nat.find_min (existsAbove n) (by omega))
    rw [blocks k n l r]
    split <;> simpa using one
  exact ⟨M,one,bound,boundedInL25 one bound⟩

theorem wave25 (θ : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ n : N, chi θ n = z^n.val) ∧
      ∀ n : N, star (chi θ n) = (star z)^n.val := by
  let z := Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)
  have wave (n : N) : chi θ n = z^n.val := by
    unfold chi z
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨z,Complex.norm_exp_ofReal_mul_I _,wave,?_⟩
  intro n
  rw [wave,star_pow]

open Audit.A3307 Finset

noncomputable def phaseG25 (w : ℂ) (b i : ℕ) : ℂ :=
  if i+1 < b/2 then w^(i+1) else -(w^(i+1))

noncomputable def partialG25 (w : ℂ) (k : ℕ) := ∑ i ∈ range k, w^(i+1)

theorem phaseIdG25 (w : ℂ) (b : ℕ) :
    (∑ i ∈ range b, phaseG25 w b i) =
      partialG25 w (b/2-1) + partialG25 w (b/2-1) - partialG25 w b := by
  have part : (range b).filter (fun i => i+1 < b/2) = range (b/2-1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  unfold partialG25
  rw [← part,sum_filter,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold phaseG25
  split <;> ring

-- At the exceptional frequency w=1, the sizes of the two pieces differ
-- by at most three. Else each initial sum is uniformly bounded.
theorem phaseBoundG25 (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖∑ i ∈ range b, phaseG25 w b i‖ ≤ C := by
  by_cases one : w = 1
  · subst w
    refine ⟨3,by norm_num,?_⟩
    intro b
    have partG (k : ℕ) : partialG25 1 k = (k:ℂ) := by simp [partialG25]
    rw [phaseIdG25,partG,partG]
    have eq : (↑(b/2-1) : ℂ) + ↑(b/2-1) - ↑b = -(↑(b-2*(b/2-1)) : ℂ) := by
      rw [Nat.cast_sub (show 2*(b/2-1) ≤ b by omega),Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [eq,norm_neg,Complex.norm_natCast]
    exact_mod_cast (show b-2*(b/2-1) ≤ 3 by omega)
  have partG (k : ℕ) : ‖partialG25 w k‖ ≤ 2 / ‖w-1‖ := by
    unfold partialG25
    simp only [pow_succ,←sum_mul,geom_sum_eq one,norm_mul,hw,mul_one,norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    have up := norm_sub_le (w^k) 1
    simpa [norm_pow,hw,one_add_one_eq_two] using up
  refine ⟨2/‖w-1‖+2/‖w-1‖+2/‖w-1‖,by positivity,?_⟩
  intro b
  rw [phaseIdG25]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (partG _) (partG _))) (partG _))

theorem geoSum25 (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → N) (f : CF N) (M : ℝ), altBlocks a f →
      (∀ n, ‖f n‖ ≤ M) → 1 ≤ M → ∀ k,
      ‖∑ n ∈ seg (a (k+1)).val, f n * z ^ n.val‖ ≤ (M+1)*((a k).val + (1:ℝ)) + C := by
  have wz : ‖-z‖ = 1 := by rw [norm_neg,hz]
  obtain ⟨C,pos,ub⟩ := phaseBoundG25 (-z) wz
  refine ⟨C,pos,?_⟩
  intro a f M alt bdF hm k
  let b := (a (k+1)).val
  let bad := insert (b-1) (range (a k).val)
  let err (i : ℕ) := f (plu i) * z ^ (plu i).val - phaseG25 (-z) b i
  -- Outside the old initial segment and the final point b we know the block exactly.
  have ok (i) (hi : i ∈ range b) (good : i ∉ bad) : err i = 0 := by
    simp only [bad,mem_insert,mem_range,not_or] at good
    have lt := mem_range.mp hi
    have low : a k ≤ plu i := by
      rw [← PNat.coe_le_coe]; change (a k).val ≤ i+1; omega
    have high : plu i < a (k+1) := by
      rw [← PNat.coe_lt_coe]; change i+1 < b; omega
    unfold err
    rw [alt k _ low high]
    change (if i+1 < b/2 then (-1:ℂ)^(i+1) else -((-1:ℂ)^(i+1))) *
      z^(i+1) - phaseG25 (-z) b i = 0
    unfold phaseG25
    split <;> simp [←mul_pow]
  have uniform (i : ℕ) : ‖err i‖ ≤ M+1 := by
    have wt : ‖phaseG25 (-z) b i‖ = 1 := by
      unfold phaseG25
      split <;> simp [norm_pow,hz]
    apply (norm_sub_le _ _).trans
    rw [wt,norm_mul,norm_pow,hz,one_pow,mul_one]
    exact add_le_add_left (bdF _) _
  have error : ‖∑ i ∈ range b, err i‖ ≤ (M+1)*((a k).val + (1:ℝ)) := by
    have eq : (∑ i ∈ range b ∩ bad, err i) = ∑ i ∈ range b, err i :=
      sum_subset inter_subset_left (fun i hi ex => ok i hi (fun t => ex (mem_inter.mpr ⟨hi,t⟩)))
    have card : (range b ∩ bad).card ≤ (a k).val + 1 := by
      exact (card_le_card inter_subset_right).trans (by simpa using card_insert_le (b-1) (range (a k).val))
    rw [←eq]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M+1) (fun i _ => uniform i)).trans ?_)
    rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by linarith)
  have inj : Function.Injective plu := by
    intro i j e
    exact Nat.succ.inj (congrArg PNat.val e)
  rw [seg,sum_image inj.injOn]
  have eq : (∑ i ∈ range b, f (plu i) * z ^ (plu i).val) =
      (∑ i ∈ range b, err i) + ∑ i ∈ range b, phaseG25 (-z) b i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => (sub_add_cancel _ _).symm
  exact eq.symm ▸ (norm_add_le _ _).trans (add_le_add error (ub b))


open Audit.A3307 Finset

-- Shifts of the same parity agree away from the initial segment
-- and two short windows at the midpoint and at the right endpoint.
theorem shiftSum25 {a : ℕ → N} {f : CF N} {M : ℝ} (hf : altBlocks a f)
    (bd : ∀ n, ‖f n‖ ≤ M) (pm : 1 ≤ M) (r s : ℕ) (par : r%2 = s%2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, (∑ n ∈ seg (a (k+1)).val,
      ‖f (⟨n.val+r,by have := n.pos;omega⟩ : N) -
       f (⟨n.val+s,by have := n.pos;omega⟩ : N)‖^2) ≤ C*((a k).val + (1:ℝ)) := by
  have two (t : ℕ) : (-1:ℂ)^t = (-1:ℂ)^(t%2) := by
    calc
      _ = (-1:ℂ)^(t%2 + 2*(t/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul];norm_num
  have same : (-1:ℂ)^r = (-1:ℂ)^s := (two r).trans (par ▸ (two s).symm)
  let w := r+s
  let u := (2*M)^2
  have un : 0 ≤ u := pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans pm)) 2
  refine ⟨u*(2*(w:ℝ)+2),mul_nonneg un (by positivity),?_⟩
  intro k
  let A := (a k).val
  let B := (a (k+1)).val
  let window (b : ℕ) := Icc (b-w) b
  let bad := range A ∪ window (B/2) ∪ window B
  let E := (seg B).filter (fun n => n.val ∈ bad)
  let step (n : N) (t : ℕ) : N := ⟨n.val+t,by have := n.pos;omega⟩
  let err (n : N) := ‖f (step n r) - f (step n s)‖^2
  have vanish (n : N) (mem : n ∈ seg B) (out : n ∉ E) : err n = 0 := by
    have bnd : n.val ≤ B := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_range.mp hi
    have clean : n.val ∉ bad := fun t => out (mem_filter.mpr ⟨mem,t⟩)
    simp only [bad,window,mem_union,mem_range,mem_Icc,w] at clean
    have inside (t : ℕ) (ht : t ≤ r+s) :
        a k ≤ step n t ∧ step n t < a (k+1) := by
      change A ≤ n.val+t ∧ n.val+t < B
      omega
    obtain ⟨rl,ru⟩ := inside r (by omega)
    obtain ⟨sl,su⟩ := inside s (by omega)
    have side : n.val+r < B/2 ↔ n.val+s < B/2 := by omega
    have eq : f (step n r) = f (step n s) := by
      rw [hf k _ rl ru,hf k _ sl su]
      have val (t : ℕ) : (step n t).val = n.val+t := rfl
      simp only [val,pow_add,same]
      rw [show (a (k+1)).val / 2 = B/2 from rfl]
      simp only [side]
    simp [err,eq]
  have bound (n : N) : err n ≤ u := by
    have le : ‖f (step n r) - f (step n s)‖ ≤ 2*M :=
      (norm_sub_le _ _).trans (by linarith only [bd (step n r),bd (step n s)])
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have c : E.card ≤ A + 2*w + 2 := by
    have win (b : ℕ) : (window b).card ≤ w+1 := by
      unfold window
      rw [Nat.card_Icc];omega
    have sub : E.card ≤ bad.card :=
      card_le_card_of_injOn (fun n : N => n.val) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ e => Subtype.ext e)
    have u1 := card_union_le (range A) (window (B/2))
    have u2 : bad.card ≤ (range A ∪ window (B/2)).card + (window B).card :=
      card_union_le _ _
    rw [card_range] at u1
    have wh := win (B/2)
    have we := win B
    omega
  have count : (E.card:ℝ) ≤ (2*(w:ℝ)+2)*((A:ℝ)+1) := by
    have t : (E.card:ℝ) ≤ A + 2*(w:ℝ) + 2 := by exact_mod_cast c
    nlinarith [Nat.cast_nonneg (α:=ℝ) A,mul_nonneg (Nat.cast_nonneg (α:=ℝ) A)
      (Nat.cast_nonneg (α:=ℝ) w)]
  calc
    _ = ∑ n ∈ E, err n := (sum_subset (filter_subset _ _) vanish).symm
    _ ≤ ∑ _n ∈ E, u := sum_le_sum (fun n _ => bound n)
    _ = u*(E.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left count un


-- [REPAIR] PROOF_COMPLETION: an arbitrary finite initial segment is harmless, even when the first cut point exceeds one. The two half-open blocks differ in length by a bounded amount after extending to the left. Only a vanishing proportion of indices can cross a boundary under any fixed shift.
theorem prove_claim_25 : Audit.A3307.claim_25 := by
  intro a ha ratio F
  have grow : StrictMono (fun k => (a k).val) := fun _ _ h => ha h
  have folF : fol F := by
    have g := prove_claim_51 (fun _ => 0) (fun k => (a k).val)
      (fun k => (a k).pos) (by simpa only [Nat.sub_zero] using grow.tendsto_atTop)
    simpa only [F,seg,range_eq_Ico] using g
  obtain ⟨exist,base⟩ := base25 ha
  refine ⟨folF,exist,?_⟩
  intro f hf
  obtain ⟨M,pm,b,mem⟩ := base f hf
  have phase (z : ℂ) (hz : ‖z‖ = 1) :
      Tendsto (avr F fun n => f n * z ^ n.val) atTop (𝓝 0) := by
    obtain ⟨C,_,e⟩ := geoSum25 z hz
    exact avgPhase25 ha ratio f z (M+1) C (e a f M hf b pm)
  refine ⟨⟨M,b⟩,?_,⟨mem,?_⟩,?_,⟨mem,?_⟩⟩
  · obtain ⟨C,_,e⟩ := shiftSum25 hf b pm 2 0 (by decide)
    apply snDiff25 ha ratio _ C
    exact e
  · intro ε ep
    refine ⟨2,?_⟩
    intro m
    let r : N := if m.val % 2 = 0 then 2 else 1
    have rr : r ≤ 2 ∧ m.val % 2 = r.val % 2 := by
      unfold r
      split
      · exact ⟨le_rfl,by change m.val % 2 = 0;assumption⟩
      exact ⟨by decide,by change m.val % 2 = 1;omega⟩
    obtain ⟨C,_,e⟩ := shiftSum25 hf b pm m.val r.val rr.2
    refine ⟨r,rr.1,?_⟩
    rw [snDiff25 ha ratio (shift f m - shift f r) C e]
    exact ENNReal.ofReal_pos.mpr ep
  · intro θ _ _
    obtain ⟨z,hz,_,hc⟩ := wave25 θ
    unfold ip
    simp_rw [hc]
    exact phase (star z) (by simpa using hz)
  · intro θ _ _
    obtain ⟨z,hz,hc,_⟩ := wave25 θ
    simp_rw [hc]
    exact phase z hz

end Sub.S10939
