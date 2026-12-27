import Mathlib
import Audit.A7865

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10399

open Audit.A7865 Finset Filter
open scoped Classical

variable {p : ℕ} [Fact (Nat.Prime p)]

def allP21 (n : ℕ) := (Ioc 0 n).filter Nat.Prime
def partP21 (a : ZMod p) (n : ℕ) : Finset ℕ := (allP21 n).filter fun (q : ℕ) => (q : ZMod p) = a
noncomputable def wtP21 (p : ℕ) [Fact (Nat.Prime p)] (i : ℕ) : ℤ :=
  legendreSym p (Nat.nth Nat.Prime i)

theorem eqP21 (n : ℕ) : (allP21 n).card = Nat.count Nat.Prime (n+1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [allP21, mem_filter,mem_Ioc,mem_range]
  exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨⟨h.2.pos,by omega⟩,h.2⟩⟩

theorem finiteP21 (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    win (wtP21 p) 0 (allP21 n).card =
    ∑ a : ZMod p, (partP21 a n).card * quadraticChar (ZMod p) a := by
  let χ := quadraticChar (ZMod p)
  have eq : win (wtP21 p) 0 (allP21 n).card =
      ∑ q ∈ allP21 n, χ q := by
    rw [win,eqP21]
    apply sum_bij' (fun i _ => Nat.nth Nat.Prime i) (fun q _ => Nat.count Nat.Prime q)
    · intro i hi
      have b := Nat.nth_lt_of_lt_count (mem_range.mp hi)
      have t := Nat.prime_nth_prime i
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨t.pos,by omega⟩,t⟩
    · intro q hq
      obtain ⟨h,hp⟩ := mem_filter.mp hq
      have t := (mem_Ioc.mp h).2
      apply mem_range.mpr
      by_contra! z
      have l := Nat.le_nth_count Nat.infinite_setOfPred_prime (n+1)
      have u := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone z
      rw [Nat.nth_count hp] at u
      exact (Nat.not_succ_le_self n) ((l.trans u).trans t)
    · intro i _
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    · intro q hq
      exact Nat.nth_count (mem_filter.mp hq).2
    · intro i hi
      simp [wtP21,legendreSym,χ]
  rw [eq,← sum_fiberwise_of_maps_to (s:=allP21 n) (t:=univ)
    (g:=fun q => (q:ZMod p)) (fun _ _ => mem_univ _) (fun q => χ q)]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _q ∈ partP21 a n, χ a := sum_congr rfl fun q h => congrArg χ (mem_filter.mp h).2
    _ = _ := by simp [χ]

theorem oneP21 (a : ZMod p) (nz : a ≠ 0) :
    Tendsto (fun n : ℕ => ((partP21 a n).card:ℝ)*Real.log n / n)
      atTop (nhds (p.totient:ℝ)⁻¹) := by
  have hp := Fact.out (p:=Nat.Prime p)
  have cop : a.val.Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact nz
  have f := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop cop).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine f.congr fun n => ?_
  simp only [Function.comp_apply,Nat.floor_natCast]
  have e : partP21 a n = ((Ioc 0 n).filter fun q => Nat.Prime q ∧ q ≡ a.val [MOD p] : Finset ℕ) := by
    ext q
    simp only [partP21,allP21,mem_filter,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,and_assoc]
  rw [e]

theorem meanP21 (hp : 3 ≤ p) :
    Tendsto (fun n : ℕ => (win (wtP21 p) 0 (allP21 n).card : ℝ)*Real.log n / n)
      atTop (nhds 0) := by
  let χ := quadraticChar (ZMod p)
  have z : (∑ a, (χ a:ℝ)) = 0 := by
    exact_mod_cast quadraticChar_sum_zero (show ringChar (ZMod p) ≠ 2 by
      rw [ZMod.ringChar_zmod_n]; omega)
  have l (a : ZMod p) :
      Tendsto (fun n : ℕ => ((partP21 a n).card:ℝ)*Real.log n / n * (χ a:ℝ))
        atTop (nhds ((p.totient:ℝ)⁻¹*(χ a:ℝ))) := by
    by_cases h : a = 0
    · subst a
      simp only [χ,MulChar.map_zero,Int.cast_zero,mul_zero]
      exact tendsto_const_nhds
    exact (oneP21 a h).mul_const _
  have w := tendsto_finsetSum (f:=fun a (n : ℕ) =>
    ((partP21 a n).card:ℝ)*Real.log n / n * (χ a:ℝ)) univ (fun a _ => l a)
  rw [← mul_sum,z,mul_zero] at w
  refine w.congr fun n => ?_
  rw [finiteP21]
  push_cast
  rw [sum_mul,Finset.sum_div]
  exact sum_congr rfl fun a _ => by dsimp [χ]; ring

theorem tailSign21 (p : ℕ) [Fact (Nat.Prime p)] (i : ℕ) (h : p < i) :
    wtP21 p i = -1 ∨ wtP21 p i = 1 := by
  have hp := Fact.out (p:=Nat.Prime p)
  apply Or.symm
  apply legendreSym.eq_one_or_neg_one p
  rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,(Nat.prime_nth_prime i).dvd_iff_eq hp.ne_one]
  have c := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le i
  exact ne_of_gt (h.trans_le c)

theorem discrepancy21 (f : SeqZ) (k A : ℕ) (hk : 2 ≤ k) (ev : k%2 = 0)
    (sg : ∀ i, A ≤ i → f i = -1 ∨ f i = 1) (bad : ∀ i, A ≤ i → win f i k ≠ 0) :
    ∃ c C : ℤ, ∀ n, A ≤ n → (n:ℤ) ≤ k * (c * win f 0 n) + C := by
  let g := fun j => f (A+j)
  have signs (n) : signSeq g n := fun j _ => sg _ (by omega)
  have no (x) : win g x k ≠ 0 := by
    simpa [win,g,add_assoc] using bad (A+x) (by omega)
  have stays (b : ℕ) : win g b k < 0 ↔ win g 0 k < 0 :=
    signsStay (signs (b+k)) 0 (by omega) (fun x _ => no x) b le_rfl
  obtain ⟨c,hc,side⟩ : ∃ c : ℤ, (c=1 ∨ c= -1) ∧ ∀ b, 1 ≤ c * win g b k := by
    by_cases z : win g 0 k < 0
    · refine ⟨-1,Or.inr rfl,fun b => ?_⟩
      have := (stays b).mpr z
      omega
    refine ⟨1,Or.inl rfl,fun b => ?_⟩
    have := (stays b).not.mpr z
    have := no b
    omega
  let u := fun i => c*g i
  have sw (a r) : win u a r = c * win g a r := by simp [win,u,mul_sum]
  have sc (n) : signSeq u n := by
    intro i hi
    unfold u
    rcases hc with rfl|rfl <;> rcases signs n i hi with e|e <;> simp [e]
  refine ⟨c,(A:ℤ)+k*((k:ℤ)+1)-k*(c*win f 0 A),?_⟩
  intro n hn
  let m := (n-A)/k
  let r := (n-A)%k
  have sep : n = A+(m*k+r) := by
    have := Nat.div_add_mod' (n-A) k
    unfold m r
    omega
  have left : (m:ℤ) ≤ win u 0 (m*k) := by
    have z := liftBlocks u k (m*k) 1 (fun b _ => (sw b k).symm ▸ side b) m le_rfl
    simpa using z
  have tail := (windowBound (sc (m*k+r)) (show m*k+r ≤ m*k+r from le_rfl)).1
  have rl : r < k := Nat.mod_lt _ (by omega)
  have ne : (n:ℤ) = A + ((m:ℤ)*k+r) := by exact_mod_cast sep
  have wf : c * win f 0 n = c * win f 0 A + win u 0 (m*k+r) := by
    rw [sep,splitWindow,zero_add,mul_add,sw]
    simp [win,g]
  rw [wf,splitWindow u,zero_add]
  nlinarith [mul_le_mul_of_nonneg_left (show (m:ℤ)-k ≤ win u 0 (m*k) + win u (m*k) r by omega)
    (Int.natCast_nonneg k),show (r:ℤ) < k by omega]

-- [REPAIR] Proof only L965-968. Use the two nonzero signs only beyond the exceptional prime p, whose symbol is zero by L960. Count residue classes by an upper bound on the prime itself. The sequence and quantified claim are unchanged.
-- In a tail with no zero
-- block the sliding sums would have constant sign and give linear drift.
-- Prime counts in the nonzero residue classes give zero normalized drift.
theorem prove_claim_21 : Audit.A7865.claim_21 := by
  intro p hp p3 k hk ev
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  change Set.Infinite {a : ℕ | win (wtP21 p) a k = 0}
  by_contra small
  obtain ⟨B,cap⟩ := (Set.not_infinite.mp small).bddAbove
  let A := B + p + 1
  obtain ⟨c,C,drift⟩ := discrepancy21 (wtP21 p) k A hk ev
    (fun i h => tailSign21 p i (by unfold A at h; omega)) (by
      intro i h e
      have : i ≤ B := cap (show i ∈ {a : ℕ | win (wtP21 p) a k = 0} from e)
      unfold A at h
      omega)
  have a := oneP21 (1:ZMod p) one_ne_zero
  have z : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have b := (((meanP21 p3).const_mul (c:ℝ)).const_mul (k:ℝ)).add (z.const_mul (C:ℝ))
  have absurdBound : (p.totient:ℝ)⁻¹ ≤ k*((c:ℝ)*0)+C*0 := by
    apply le_of_tendsto_of_tendsto a b
    filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime A),eventually_ge_atTop 1] with n hn h1
    have bn : A ≤ (allP21 n).card := by
      rw [eqP21]
      by_contra! h
      have f := (Nat.gc_count_nth Nat.infinite_setOfPred_prime _ _).mp h.le
      exact (Nat.not_succ_le_self n) (f.trans hn)
    have r : ((allP21 n).card:ℝ) ≤ k*((c:ℝ)*(win (wtP21 p) 0 (allP21 n).card:ℝ))+C := by
      exact_mod_cast drift _ bn
    have u : ((partP21 (1:ZMod p) n).card:ℝ) ≤ (allP21 n).card := by
      exact_mod_cast card_le_card (filter_subset (fun q : ℕ => (q:ZMod p)=1) (allP21 n))
    have y := mul_le_mul_of_nonneg_right (u.trans r)
      (div_nonneg (Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast h1)) (Nat.cast_nonneg n))
    convert y using 1 <;> ring
  have pos := inv_pos.mpr (show (0:ℝ) < p.totient by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  linarith

end Sub.S10399
