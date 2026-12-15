import Mathlib
import Audit.A3830
import Audit.A3830s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3830s2

theorem solution : Audit.A3830.claim_2 ↔ Audit.A3830s2.claim_1 := by
  have t_dvd_N : ∀ (s : ℕ) (p e : Fin s → ℕ) (N R : ℕ) (i : Fin s),
      (∀ j, Nat.Prime (p j)) → (∀ j, 1 ≤ e j) →
      (Finset.univ.lcm (fun j => Nat.totient (p j ^ e j))) = N * R →
      (p i - 1) / Nat.gcd (p i - 1) R ∣ N := by
    intro s p e N R i hp he hlcm
    set d := Nat.gcd (p i - 1) R with hd_def
    set t := (p i - 1) / d with ht_def
    set g := R / d with hg_def
    have hpi : 2 ≤ p i := (hp i).two_le
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left R (by omega)
    have ht_mul : t * d = p i - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hg_mul : g * d = R := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hcop : Nat.Coprime t g := Nat.coprime_div_gcd_div_gcd hdpos
    have hei : e i ≠ 0 := by have h := he i; omega
    have htot : Nat.totient (p i ^ e i) = p i ^ (e i - 1) * (p i - 1) :=
      Nat.totient_prime_pow (hp i) (Nat.pos_of_ne_zero hei)
    have hφdvd : Nat.totient (p i ^ e i) ∣ N * R := by
      rw [← hlcm]
      exact Finset.dvd_lcm (Finset.mem_univ i)
    have h1 : p i ^ (e i - 1) * t ∣ N * g := by
      apply (Nat.mul_dvd_mul_iff_right hdpos).mp
      have heq1 : (p i ^ (e i - 1) * t) * d = p i ^ (e i - 1) * (p i - 1) := by
        rw [← ht_mul]; ring
      have heq2 : (N * g) * d = N * R := by
        rw [← hg_mul]; ring
      rw [heq1, heq2, ← htot]
      exact hφdvd
    have ht_dvd : t ∣ N * g := dvd_trans ⟨p i ^ (e i - 1), by ring⟩ h1
    exact hcop.dvd_of_dvd_mul_right ht_dvd
  have transfer : ∀ (N K Zx : ℕ) (f : ZMod N → ZMod K),
      0 < N → 0 < K → Zx ≤ N →
      (Audit.A3830.IsLPNF N K Zx K f ↔ Audit.A3830s2.LPNF N K Zx K f) := by
    intro N K Zx f hNpos hKpos hZxN
    haveI : NeZero N := ⟨by omega⟩
    haveI : NeZero K := ⟨by omega⟩
    constructor
    · intro h a b ha0 hab hb x y hx hy
      have hbval : b.val < K := ZMod.val_lt b
      have hbKint : (b.val : ℤ) < (K : ℤ) := by exact_mod_cast hbval
      have hbKint' : (-(K : ℤ)) < (b.val : ℤ) := by omega
      rcases hab with hab | hab
      · have hvalpos : 0 < a.val := by
          by_contra hv
          have hv0 : a.val = 0 := by omega
          apply ha0
          have hcast_a : (((a.val : ℤ)) : ZMod N) = a := by simp
          rw [← hcast_a, hv0]
          simp
        have havalint : (0 : ℤ) < (a.val : ℤ) := by exact_mod_cast hvalpos
        have habint : (a.val : ℤ) < (Zx : ℤ) := by exact_mod_cast hab
        refine h (a.val : ℤ) (b.val : ℤ) ?_ ?_ ?_ ?_ ?_ x y ?_ ?_
        · omega
        · omega
        · omega
        · exact hbKint'
        · exact hbKint
        · simpa using hx
        · simpa using hy
      · have hvlt : a.val < N := ZMod.val_lt a
        have hvltint : (a.val : ℤ) < (N : ℤ) := by exact_mod_cast hvlt
        have habint : (N : ℤ) - (Zx : ℤ) < (a.val : ℤ) := by
          have h1 : N - Zx < a.val := hab
          have h2 : (N - Zx : ℕ) < a.val := h1
          have h3 : ((N - Zx : ℕ) : ℤ) < (a.val : ℤ) := by exact_mod_cast h2
          have h4 : ((N - Zx : ℕ) : ℤ) = (N : ℤ) - (Zx : ℤ) := by
            rw [Nat.cast_sub hZxN]
          omega
        refine h ((a.val : ℤ) - (N : ℤ)) (b.val : ℤ) ?_ ?_ ?_ ?_ ?_ x y ?_ ?_
        · omega
        · omega
        · omega
        · exact hbKint'
        · exact hbKint
        · simpa using hx
        · simpa using hy
    · intro h a b ha1 ha2 ha_ne hb1 hb2 x y hx hy
      have hbval : ((b : ZMod K)).val < K ∨ ((b : ZMod K)).val > K - K :=
        Or.inl (ZMod.val_lt _)
      have ha' : (a : ZMod N) ≠ 0 ∧
          (((a : ZMod N)).val < Zx ∨ ((a : ZMod N)).val > N - Zx) := by
        rcases lt_trichotomy a 0 with hneg | hzero | hpos
        · set c := (-a).toNat with hc_def
          have hcpos : 0 < c := by omega
          have hcZx : c < Zx := by omega
          have hcN : c < N := by omega
          have hsum : ((c : ℕ) : ZMod N) + (((N - c) : ℕ) : ZMod N) = 0 := by
            have hcc : c + (N - c) = N := by omega
            calc ((c : ℕ) : ZMod N) + (((N - c) : ℕ) : ZMod N)
                = (((c + (N - c)) : ℕ) : ZMod N) := by push_cast; ring
              _ = ((N : ℕ) : ZMod N) := by rw [hcc]
              _ = 0 := by simp
          have hcast_eq : (a : ZMod N) = (((N - c) : ℕ) : ZMod N) := by
            calc (a : ZMod N) = -(((c : ℕ)) : ZMod N) := by
                  have hai : a = -((c : ℤ)) := by omega
                  rw [hai]; simp
              _ = (((N - c) : ℕ) : ZMod N) := (eq_neg_of_add_eq_zero_right hsum).symm
          have hval_eq : ((a : ZMod N)).val = N - c := by
            rw [hcast_eq]
            exact ZMod.val_natCast_of_lt (by omega)
          refine ⟨?_, Or.inr ?_⟩
          · intro hz
            rw [hz] at hval_eq
            simp at hval_eq
            omega
          · omega
        · contradiction
        · have hcast_eq : (a : ZMod N) = (((a.toNat) : ℕ) : ZMod N) := by
            have hai : a = ((a.toNat : ℤ)) := by omega
            rw [hai]; simp
          have hval_eq : ((a : ZMod N)).val = a.toNat := by
            rw [hcast_eq]
            exact ZMod.val_natCast_of_lt (by omega)
          refine ⟨?_, Or.inl ?_⟩
          · intro hz
            rw [hz] at hval_eq
            simp at hval_eq
            omega
          · omega
      exact h (a : ZMod N) (b : ZMod K) ha'.1 ha'.2 hbval x y hx hy
  constructor
  · intro h
    intro s p e K N R Zx α hs hp hd hK hElet hN2 hE hα hle hex
    have hElcm : (Finset.univ.lcm (fun i => Nat.totient (p i ^ e i))) = N * R := hE
    have hp2 : ∀ i, Nat.Prime (p i) ∧ p i ≠ 2 := by
      intro i
      obtain ⟨hpr, hodd, _⟩ := hp i
      refine ⟨hpr, ?_⟩
      intro hpa2
      rw [hpa2] at hodd
      norm_num at hodd
    have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact hd i j hne hij
    have hStd : Audit.A3830.StdHyp s p e K N R :=
      ⟨hs, hinj, hp2, fun i => (hp i).2.2, hK, hElcm, hN2⟩
    obtain ⟨i0, hi0⟩ := hex
    have hZx_eq : Zx = (p i0 - 1) / Nat.gcd (p i0 - 1) R :=
      le_antisymm (hle i0) hi0
    have hIsZx : Audit.A3830.IsZx s p R Zx := ⟨⟨i0, hZx_eq⟩, hle⟩
    have hres := h s p e K N R hStd α hα Zx hIsZx
    have hNpos : 0 < N := by omega
    have hKpos : 0 < K := by
      rw [hK]
      apply Finset.prod_pos
      intro i _
      exact pow_pos (hp i).1.pos _
    have hZxN : Zx ≤ N := by
      rw [hZx_eq]
      exact Nat.le_of_dvd hNpos
        (t_dvd_N s p e N R i0 (fun j => (hp j).1) (fun j => (hp j).2.2) hElcm)
    have hfun : (fun x : ZMod N => ((α : ZMod K) ^ x.val)) =
        (fun x : ZMod N => (((α ^ x.val : (ZMod K)ˣ)) : ZMod K)) := by
      funext x
      rw [Units.val_pow_eq_pow_val]
    rw [hfun] at hres
    exact (transfer N K Zx _ hNpos hKpos hZxN).mp hres
  · intro h
    intro s p e K N R hStd α hα Zx hZx
    obtain ⟨hs, hinj, hp2, he, hK, hlcm, hN2⟩ := hStd
    obtain ⟨⟨i0, hi0eq⟩, hle⟩ := hZx
    have hNpos : 0 < N := by omega
    have hKpos : 0 < K := by
      rw [hK]
      apply Finset.prod_pos
      intro i _
      exact pow_pos (hp2 i).1.pos _
    have hZxN : Zx ≤ N := by
      rw [hi0eq]
      exact Nat.le_of_dvd hNpos
        (t_dvd_N s p e N R i0 (fun j => (hp2 j).1) he hlcm)
    have hodd : ∀ i, Odd (p i) := fun i => (hp2 i).1.odd_of_ne_two (hp2 i).2
    have hres := h s p e K N R Zx α hs
      (fun i => ⟨(hp2 i).1, hodd i, he i⟩)
      (fun i j hij hpij => hij (hinj hpij))
      hK hN2 hlcm hα hle ⟨i0, hi0eq.symm.le⟩
    have hfun : (fun x : ZMod N => ((α : ZMod K) ^ x.val)) =
        (fun x : ZMod N => (((α ^ x.val : (ZMod K)ˣ)) : ZMod K)) := by
      funext x
      rw [Units.val_pow_eq_pow_val]
    rw [hfun]
    exact (transfer N K Zx _ hNpos hKpos hZxN).mpr hres

end Sub.S3830s2
