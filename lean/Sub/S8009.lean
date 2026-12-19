import Mathlib
import Audit.A2687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8009

open Audit.A2687

open Finset Filter
open scoped Classical

-- All three graphs have the same edge and strictly positive vertex weights.
-- The endpoints have p-adic valuation one, as does the added heavy vertex.
noncomputable def witnessWeight (p n : ℕ) : ℝ := if n = 2*p then p else 1

noncomputable def witnessGraph (p : ℕ) (V : Finset ℕ) (hp : p ∈ V)
    (hV : ∀ n ∈ V, 0 < n) : GCDGraph where
  μ := witnessWeight p
  V := V
  W := V
  E := {(p,p)}
  P := ∅
  f := fun _ => 0
  g := fun _ => 0
  μ_nonneg := by intro n; unfold witnessWeight; split <;> positivity
  V_pos := hV
  W_pos := hV
  E_sub := singleton_subset_iff.mpr (mem_product.mpr ⟨hp,hp⟩)
  P_prime := by simp
  dvd_V := by simp
  dvd_W := by simp
  gcd_E := by simp
  exact_V := by simp
  exact_W := by simp

theorem witnessSub {p : ℕ} {S T : Finset ℕ} {hs : p ∈ S} {ht : p ∈ T}
    {us : ∀ n ∈ S, 0 < n} {ut : ∀ n ∈ T, 0 < n} (h : S ⊆ T) :
    (witnessGraph p S hs us).IsSubgraph (witnessGraph p T ht ut) :=
  ⟨rfl,h,h,subset_rfl,subset_rfl,by simp [witnessGraph]⟩

theorem witnessPrime {p : ℕ} (hp : p.Prime) {V : Finset ℕ} {h : p ∈ V} {u : ∀ n ∈ V, 0 < n} :
    p ∈ (witnessGraph p V h u).R := by
  simp [witnessGraph,GCDGraph.R,hp.mem_primeFactors (dvd_refl _) hp.ne_zero]

theorem witnessSharp {p : ℕ} {V : Finset ℕ} {h : p ∈ V} {u : ∀ n ∈ V, 0 < n} :
    (witnessGraph p V h u).IsSharp p ↔
      ∃ k, (1-K40/p) * wsum (witnessWeight p) V ≤ wsum (witnessWeight p) (vslice V p k) := by
  simp only [GCDGraph.IsSharp,witnessGraph,and_self]

theorem prove_claim_31 : Audit.A2687.claim_31 := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (2*10^40+1)
  have hp2 : 2 < p := by omega
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hk : 1 < K40 := by norm_num [K40]
  have hlR : 2*K40 < (p:ℝ) := by
    unfold K40
    exact_mod_cast (show 2*10^40 < p by omega)
  have h₁ : 1/2 < 1-K40/(p:ℝ) := by
    have h : K40/(p:ℝ) < 1/2 := by rw [div_lt_iff₀ hpR]; linarith
    linarith
  have h₂ : 1-K40/(p:ℝ) ≤ 1 := by
    exact sub_le_self _ (div_nonneg (by linarith) hpR.le)
  have h₃ : (1-K40/(p:ℝ)) * (p+(1+1)) ≤ p+1 := by
    have h : 0 ≤ K40/(p:ℝ) := div_nonneg (by linarith) hpR.le
    linarith [div_mul_cancel₀ K40 hpR.ne']
  have hfp : (2*p).factorization p = 1 := by
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hp.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by
        intro hd; exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide : 0 < 2) hd)),
      hp.factorization_self,zero_add]
  have pp : p ≠ 2*p := by omega
  have po : (1:ℕ) ≠ p := by omega
  have pt : (1:ℕ) ≠ 2*p := by omega
  have ws : witnessWeight p p = 1 := ite_eq_right pp
  have wo : witnessWeight p 1 = 1 := ite_eq_right pt
  have wt : witnessWeight p (2*p) = p := ite_eq_left rfl
  let A := witnessGraph p {p} (by simp) (by simp [hp.pos])
  let B := witnessGraph p {1,p} (by simp) (by simp [hp.pos])
  let C := witnessGraph p {2*p,1,p} (by simp) (by simp [hp.pos])
  have ha : A.IsSharp p := by
    rw [witnessSharp]
    refine ⟨1,?_⟩
    simpa [wsum,vslice,sum_filter,ws,hp.factorization_self] using h₂
  have hb : ¬ B.IsSharp p := by
    rw [witnessSharp]
    rintro ⟨k,hk'⟩
    simp only [wsum,vslice,sum_filter,sum_insert (by simpa using po : 1 ∉ ({p} : Finset ℕ)),
      sum_singleton,ws,wo,hp.factorization_self,Nat.factorization_one,Finsupp.zero_apply] at hk'
    split_ifs at hk' <;> first | omega | linarith
  have hc : C.IsSharp p := by
    rw [witnessSharp]
    refine ⟨1,?_⟩
    have hx : 2*p ∉ ({1,p} : Finset ℕ) := by simp [Ne.symm pt,Ne.symm pp]
    simp only [wsum,vslice,sum_filter,sum_insert hx,
      sum_insert (by simpa using po : 1 ∉ ({p} : Finset ℕ)),sum_singleton,ws,wo,wt,hfp,
      hp.factorization_self,Nat.factorization_one,Finsupp.zero_apply,ite_true,zero_ne_one,
      ite_false,zero_add]
    exact h₃
  refine ⟨⟨B,C,witnessSub (by simp),?_⟩,⟨A,B,witnessSub (by simp),?_⟩⟩
  · intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨witnessPrime hp,hb⟩))).2 hc
  · intro h
    exact hb (mem_filter.mp (h (mem_filter.mpr ⟨witnessPrime hp,ha⟩))).2

def upperIndices (n : ℕ) := (Icc 1 n).filter (fun j : ℕ => n ≤ 2*j)

theorem indexFacts {n j : ℕ} (hj : j ∈ upperIndices n) :
    0 < j ∧ j ≤ n ∧ n ≤ 2*j ∧ j ∣ n.factorial := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨ha,hc⟩ := mem_Icc.mp hj
  exact ⟨ha,hc,hb,Nat.dvd_factorial ha hc⟩

theorem highFactor {n : ℕ} (hn : 2 ≤ n) :
    n.factorial = (n-2).factorial * (n*(n-1)) := by
  obtain ⟨t,ht⟩ : ∃ t, n = t + 2 := ⟨n-2,by omega⟩
  subst n
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.add_sub_cancel,
    show t+1+1-1 = t+1 by omega]
  ring

theorem chowPair {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (ha : a ∈ chow n) (hb : b ∈ chow n) :
    (n-2).factorial ≤ Nat.gcd a b := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨hj₀,hj₁,_,jd⟩ := indexFacts hj
  obtain ⟨hk₀,hk₁,_,kd⟩ := indexFacts hk
  have hl := Nat.lcm_dvd jd kd
  have hp : 0 < j.lcm k := Nat.lcm_pos hj₀ hk₀
  have hu : j.lcm k ≤ n*(n-1) := by
    rcases lt_trichotomy j k with h|h|h
    · rw [Nat.lcm_comm]
      exact le_trans (Nat.lcm_le_mul hk₀ hj₀) (Nat.mul_le_mul hk₁ (by omega))
    · rw [h,Nat.lcm_self]
      exact hk₁.trans (Nat.le_mul_of_pos_right _ (by omega))
    · exact le_trans (Nat.lcm_le_mul hj₀ hk₀) (Nat.mul_le_mul hj₁ (by omega))
  have low : (n-2).factorial ≤ n.factorial / j.lcm k := by
    rw [Nat.le_div_iff_mul_le hp]
    exact (Nat.mul_le_mul_left _ hu).trans_eq (highFactor hn).symm
  have dv (t : ℕ) (ht : t ∣ j.lcm k) : n.factorial / j.lcm k ∣ n.factorial / t := by
    rw [Nat.dvd_div_iff_mul_dvd (dvd_trans ht hl)]
    exact (mul_dvd_mul_right ht _).trans (dvd_of_eq (Nat.mul_div_cancel' hl))
  apply low.trans
  apply Nat.le_of_dvd
  · exact Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd n.factorial_pos jd) hj₀)
  exact Nat.dvd_gcd (dv _ (Nat.dvd_lcm_left _ _)) (dv _ (Nat.dvd_lcm_right _ _))

theorem indexCard (n : ℕ) : n ≤ 2*(chow n).card := by
  have hin : Set.InjOn (fun j => n.factorial / j) (↑(upperIndices n) : Set ℕ) := by
    intro j hj k hk heq
    obtain ⟨hj₀,_,_,hd⟩ := indexFacts hj
    obtain ⟨_,_,_,he⟩ := indexFacts hk
    apply Nat.mul_right_cancel (Nat.div_pos (Nat.le_of_dvd n.factorial_pos hd) hj₀)
    change n.factorial / j = n.factorial / k at heq
    rw [Nat.mul_div_cancel' hd,heq,Nat.mul_div_cancel' he]
  change n ≤ 2*((upperIndices n).image (fun j => n.factorial / j)).card
  rw [card_image_of_injOn hin]
  have hs : Icc (n/2+1) n ⊆ upperIndices n := by
    intro j hj
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hr⟩,by omega⟩
  have hi := card_le_card hs
  rw [Nat.card_Icc] at hi
  omega

-- The Vandermonde product of three divisors of N is divisible by
-- their product after multiplication by N.
theorem tripleDvd {x y z N : ℤ} (hx : x ∣ N) (hy : y ∣ N) (hz : z ∣ N) :
    x*y*z ∣ N*((x-y)*(y-z)*(z-x)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  refine ⟨c*(y-x)+a*(z-y)+b*(x-z),?_⟩
  linear_combination y*z*(z-y)*ha + z*x*(x-z)*hb + x*y*(y-x)*hc

theorem shortGap {x y M : ℕ} (hm : 0 < M) (he : x/M = y/M) :
    ((x:ℤ)-y).natAbs ≤ M := by
  have hb (j : ℕ) : j/M*M ≤ j ∧ j < j/M*M + M := by
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    simpa only [mul_add,add_mul,mul_one,one_mul,mul_comm M] using Nat.lt_mul_div_succ j hm
  have hx := hb x
  have hy := hb y
  rw [he] at hx
  omega

theorem blockBound {x y z N n M : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hx : x ∣ N) (hy : y ∣ N) (hz : z ∣ N)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (e₁ : x/M = y/M) (e₂ : x/M = z/M)
    (nx : n ≤ 2*x) (ny : n ≤ 2*y) (nz : n ≤ 2*z) :
    n^3 ≤ 8*N*M^3 := by
  have hd := tripleDvd (N:=(N:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ))
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)
  have h := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  have hxy : 0 < ((x:ℤ)-y).natAbs := by omega
  have hyz : 0 < ((y:ℤ)-z).natAbs := by omega
  have hzx : 0 < ((z:ℤ)-x).natAbs := by omega
  have hg : x*y*z ≤ N*(M*M*M) :=
    (Nat.le_of_dvd (by positivity) h).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (shortGap hm e₁) (shortGap hm (e₁.symm.trans e₂))) (shortGap hm e₂.symm)))
  calc
    n^3 = n*n*n := by ring
    _ ≤ 2*x*(2*y)*(2*z) := Nat.mul_le_mul (Nat.mul_le_mul nx ny) nz
    _ = 8*(x*y*z) := by ring
    _ ≤ 8*(N*(M*M*M)) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

theorem blockImpossible {n M d : ℕ} {A : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hd : A * ((n-2).factorial:ℝ) ≤ d) (hdv : d ∣ n.factorial)
    (large : 8*(M:ℝ)^3 < A*n) (h : n^3 ≤ 8*(n.factorial/d)*M^3) : False := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h₁ : (0:ℝ) < (n-2).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0:ℝ) ≤ (n.factorial/d:ℕ) := Nat.cast_nonneg _
  have hb : A*((n.factorial/d:ℕ):ℝ) ≤ (n:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ h₁
    calc
      _ = A*((n-2).factorial:ℝ) * ((n.factorial/d:ℕ):ℝ) := by ring
      _ ≤ d*((n.factorial/d:ℕ):ℝ) := mul_le_mul_of_nonneg_right hd h₂
      _ = (n.factorial:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdv
      _ ≤ _ := by
        exact_mod_cast (show n.factorial ≤ n^2 * (n-2).factorial by
          rw [highFactor hn,mul_comm,sq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have hc : (n:ℝ)^3 ≤ 8*((n.factorial/d:ℕ):ℝ)*M^3 := by exact_mod_cast h
  have ht := mul_le_mul_of_nonneg_left hc hA.le
  have hs := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*(M:ℝ)^3 by positivity)
  nlinarith only [ht,hs,mul_lt_mul_of_pos_right large (show 0 < (n:ℝ)^2 by positivity)]

-- For a fixed block length M, at most two relevant indices occur in
-- each block once n exceeds a bound depending only on M and A.
theorem sparseCard {A : ℝ} {n M d : ℕ} (hA : 0 < A) (hn : 2 ≤ n) (hm : 0 < M)
    (hd : A*((n-2).factorial:ℝ) ≤ d) (large : 8*(M:ℝ)^3 < A*n) :
    ((chow n).filter (fun v => d ∣ v)).card ≤ (n/M+1)*2 := by
  let S := (upperIndices n).filter (fun j => d ∣ (n.factorial/j))
  unfold chow
  rw [filter_image]
  apply (card_image_le (s:=S)).trans
  by_contra! hs
  have hmap : ∀ a ∈ S, a/M ∈ range (n/M+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (indexFacts (mem_filter.mp hj).1).2.1))
  obtain ⟨b,_,hblock⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    hmap (n:=2) (by rwa [card_range])
  obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃⟩ := two_lt_card_iff.mp hblock
  have hf (j : ℕ) (hj : j ∈ S.filter (fun t => t/M = b)) :
      j/M = b ∧ n ≤ 2*j ∧ d*j ∣ n.factorial := by
    obtain ⟨hu,he⟩ := mem_filter.mp hj
    obtain ⟨hi,hv⟩ := mem_filter.mp hu
    obtain ⟨_,_,hnj,hjd⟩ := indexFacts hi
    rw [Nat.dvd_div_iff_mul_dvd hjd,mul_comm] at hv
    exact ⟨he,hnj,hv⟩
  obtain ⟨ex,nx,dx⟩ := hf _ hx
  obtain ⟨ey,ny,dy⟩ := hf _ hy
  obtain ⟨ez,nz,dz⟩ := hf _ hz
  have hv : d ∣ n.factorial := dvd_trans (dvd_mul_right d x) dx
  have hp : 0 < n.factorial/d := Nat.div_pos (Nat.le_of_dvd n.factorial_pos hv)
    (Nat.pos_of_dvd_of_pos hv n.factorial_pos)
  exact blockImpossible hA hn hd hv large (blockBound hm hp
    ((Nat.dvd_div_iff_mul_dvd hv).mpr dx) ((Nat.dvd_div_iff_mul_dvd hv).mpr dy)
    ((Nat.dvd_div_iff_mul_dvd hv).mpr dz) h₁ h₂ h₃ (ex.trans ey.symm)
    (ex.trans ez.symm) nx ny nz)

theorem prove_claim_32 : Audit.A2687.claim_32 := by
  refine ⟨fun _ hn _ ha _ hb => chowPair hn ha hb,?_⟩
  intro A ε hA hε
  obtain ⟨M,hM⟩ := exists_nat_gt (8/ε)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  have hm : 0 < M := by exact_mod_cast hM'
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop M,
    ht.eventually (eventually_gt_atTop (8*(M:ℝ)^3/A))] with n hn hmn hlarge
  intro d hd
  have hl : 8*(M:ℝ)^3 < A*n := by rw [mul_comm A]; exact (div_lt_iff₀ hA).mp hlarge
  have hb := sparseCard hA hn hm hd hl
  have ha := indexCard n
  have hn' : 0 < (chow n).card := by omega
  have hc : ((chow n).filter (fun v => d ∣ v)).card * M ≤ 8*(chow n).card := by
    apply (Nat.mul_le_mul_right M hb).trans
    rw [show (n/M+1)*2*M = 2*(n/M*M+M) by ring]
    have := Nat.div_mul_le_self n M
    omega
  apply lt_of_mul_lt_mul_right _ hM'.le
  calc
    _ ≤ 8*((chow n).card:ℝ) := by exact_mod_cast hc
    _ < (M*ε)*((chow n).card:ℝ) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hM) (by exact_mod_cast hn')
    _ = _ := by ring

end Sub.S8009
