import Mathlib
import Audit.A6894

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7616

open Audit.A6894


theorem zero_representable (A : List ℕ) (pos : ∀ a ∈ A, 0 < a) : repCount2204 A 0 ≠ 0 := by
  induction A with
  | nil => simp [repCount2204]
  | cons a A ih =>
    have p := pos a (List.mem_cons_self ..)
    simpa [repCount2204,p.ne'] using ih (fun b h => pos b (List.mem_cons_of_mem _ h))

theorem add_initial {a n : ℕ} {A : List ℕ} (p : 0 < a)
    (ok : repCount2204 (a::A) n ≠ 0) (t : ℕ) :
    repCount2204 (a::A) (n+a*t) ≠ 0 := by
  rw [repCount2204,if_neg p.ne'] at ok ⊢
  obtain ⟨k,hk,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ok
  have mem : k+t ∈ Finset.range ((n+a*t)/a+1) := by
    rw [Nat.add_mul_div_left _ _ p,Finset.mem_range]
    rw [Finset.mem_range] at hk
    omega
  have le := Finset.single_le_sum (f:=fun i => repCount2204 A (n+a*t-a*i))
    (fun _ _ => Nat.zero_le _) mem
  rw [mul_add,Nat.add_sub_add_right] at le
  exact (lt_of_lt_of_le (Nat.pos_of_ne_zero ne) le).ne'

-- The residue minima are the thresholds for representability. They do not
-- require the first element of the list to be the smallest generator.
theorem threshold {a n : ℕ} {A : List ℕ} {m : ℕ → ℕ}
    (pos : ∀ z ∈ a::A, 0 < z) (res : IsMinRes (a::A) m) :
    repCount2204 (a::A) n ≠ 0 ↔ m (n % a) ≤ n := by
  have pa := pos a (List.mem_cons_self ..)
  have lt := Nat.mod_lt n pa
  by_cases z : n % a = 0
  · rw [z,res.1]
    have e := Nat.mod_add_div n a
    rw [z] at e
    exact iff_of_true (by
      have := add_initial pa (zero_representable _ pos) (n/a)
      rwa [e] at this) (Nat.zero_le _)
  obtain ⟨p,eq,ok,mn⟩ := res.2 (n%a) (by omega) lt
  constructor
  · exact mn n (by have := Nat.mod_le n a; omega) rfl
  intro le
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp (show m (n%a) ≡ n [MOD a] from eq)
  have e : n = m (n%a)+a*t := by omega
  exact e.symm ▸ add_initial pa ok t

theorem frobenius_threshold {a : ℕ} {A : List ℕ} {m : ℕ → ℕ}
    (pos : ∀ z ∈ a::A, 0 < z) (res : IsMinRes (a::A) m) :
    frobNum (a::A) = (((Finset.Icc 1 (a-1)).sup m : ℕ):ℤ) - (a:ℤ) := by
  let I := Finset.Icc 1 (a-1)
  let M := I.sup m
  have pa := pos a (List.mem_cons_self ..)
  have ub (i : ℕ) (hi : i < a) : m i ≤ M := by
    by_cases e : i = 0
    · rw [e,res.1]; exact Nat.zero_le _
    exact Finset.le_sup (f:=m) (show i ∈ I from Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have near : a-1 ≤ M := by
    by_cases h : a = 1
    · omega
    have e : m (a-1) % a = a-1 := (res.2 (a-1) (by omega) (show a-1 < a by omega)).2.1
    exact (e.ge.trans (Nat.mod_le _ _)).trans (ub _ (by omega))
  have maxM : ∃ i, i < a ∧ m i = M ∧ m i % a = i := by
    by_cases h : a = 1
    · subst a
      exact ⟨0,by decide,by simp [M,I,res.1],by exact Nat.mod_one _⟩
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup I
      ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩ m
    obtain ⟨lo,le⟩ := Finset.mem_Icc.mp hi
    exact ⟨i,by omega,eq.symm,(res.2 i lo (show i < a by omega)).2.1⟩
  unfold frobNum
  apply IsGreatest.csSup_eq
  constructor
  · change (if 0 ≤ (M:ℤ)-a then repCount2204 (a::A) ((M:ℤ)-a).toNat else 0) = 0
    split
    · rename_i l
      obtain ⟨i,hi,e,me⟩ := maxM
      have eq : ((M:ℤ)-a).toNat + a = m i := by omega
      have same : ((M:ℤ)-a).toNat % a = i := by
        rw [← eq,Nat.add_mod_right] at me
        exact me
      by_contra rep
      have t := (threshold pos res).mp rep
      rw [same] at t
      omega
    rfl
  intro z hz
  change (if 0 ≤ z then repCount2204 (a::A) z.toNat else 0) = 0 at hz
  change z ≤ (M:ℤ)-a
  by_cases l : 0 ≤ z
  · rw [if_pos l] at hz
    have lt : z.toNat < m (z.toNat % a) :=
      lt_of_not_ge fun he => (threshold pos res).mpr he hz
    have b := ub _ (Nat.mod_lt z.toNat pa)
    have nn : z.toNat % a ≠ 0 := by intro w; rw [w,res.1] at lt; omega
    have me : m (z.toNat%a) % a = z.toNat%a := (res.2 _ (by omega)
      (show z.toNat%a < a from Nat.mod_lt _ pa)).2.1
    have div := (Nat.modEq_iff_dvd' lt.le).mp (show z.toNat ≡ m (z.toNat%a) [MOD a] from me.symm)
    have := Nat.le_of_dvd (by omega) div
    omega
  omega

theorem gaps_finite {a : ℕ} {A : List ℕ} {m : ℕ → ℕ}
    (pos : ∀ z ∈ a::A, 0 < z) (res : IsMinRes (a::A) m) :
    (nrSet (a::A)).Finite := by
  have pa := pos a (List.mem_cons_self ..)
  apply (Set.finite_Iic ((Finset.range a).sup m)).subset
  intro n hn
  have l : n < m (n % a) := lt_of_not_ge fun h => (threshold pos res).mpr h hn.2
  exact l.le.trans (Finset.le_sup (f:=m) (Finset.mem_range.mpr (Nat.mod_lt n pa)))

-- Specialize the power sum theorem of this same audit at powers zero and one.
theorem recover (power : claim_2) : claim_1 := by
  intro A m ne pos gcd res
  cases A with
  | nil => exact False.elim (ne rfl)
  | cons a A =>
    have pa := pos a (List.mem_cons_self ..)
    have pa' : (a:ℚ) ≠ 0 := by positivity
    haveI : Fintype (nrSet (a::A)) := (gaps_finite pos res).fintype
    have p0 : sylvPowerSum (a::A) 0 = sylvNum (a::A) := by
      simp [sylvPowerSum,sylvNum,tsum_fintype,Set.ncard_def,Nat.card_eq_fintype_card]
    have p1 : sylvPowerSum (a::A) 1 = sylvSum (a::A) := by
      simp [sylvPowerSum,sylvSum]
    refine ⟨frobenius_threshold pos res,?_,?_⟩
    · have h := power (a::A) m 0 ne pos gcd res
      change (sylvNum (a::A) : ℚ) = (∑ i ∈ Finset.Icc 1 (a-1), (m i:ℚ)) / (a:ℚ) - ((a:ℚ)-1)/2
      rw [← p0,h]
      norm_num [Finset.sum_range_succ,bernoulli_one]
      <;> ring
    · have h := power (a::A) m 1 ne pos gcd res
      rw [← p1,h]
      norm_num [Finset.sum_range_succ,bernoulli_one,bernoulli_two]
      <;> ring

theorem solution : Audit.A6894.claim_1 := recover Audit.A6894.prove_claim_2

end Sub.S7616
