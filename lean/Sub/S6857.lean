import Audit.A5831

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6857

open Audit.A5831 Equiv Equiv.Perm

theorem luo_member_order {n : ℕ} (u : Perm (Fin n)) (hu : IsCycle u)
    {k : ℕ} (hk : k ∈ (u^2).cycleType) : k = orderOf (u^2) := by
  apply Nat.dvd_antisymm (dvd_of_mem_cycleType hk)
  obtain ⟨c,t,he,hd,hc,hk'⟩ := mem_cycleType_iff.mp hk
  obtain ⟨x,hx,_⟩ := show IsCycle c from hc
  have ht : t x = x := (hd x).resolve_left hx
  have hx' : u x ≠ x := by
    intro h
    have hh : (u^2) x = x := by simp [sq, mul_apply, h]
    rw [he] at hh
    exact hx (hd.mul_apply_eq_iff.mp hh).1
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul]
  apply (hu.pow_eq_one_iff' hx').mpr
  have hck : c^k = 1 := by rw [← hk', ← hc.orderOf]; exact pow_orderOf_eq_one _
  rw [pow_mul, he, hd.commute.mul_pow, hck, one_mul]
  exact pow_apply_eq_self_of_apply_eq_self ht _

theorem prove_claim_1 : claim_1 := by
  intro n m _ hm hmn u hu
  have h1 : 1 ∉ u.cycleType := fun h => by
    have := two_le_of_mem_cycleType h
    omega
  unfold luoLengths at hu
  by_cases he : m = 1
  · subst m
    have hz : u.cycleType = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have hm' : x ∈ u.cycleType + Multiset.replicate (n-u.support.card) 1 :=
        Multiset.mem_add.mpr (.inl hx)
      rw [hu] at hm'
      have e : x = 1 := (Multiset.mem_add.mp hm').elim
        (fun h => Multiset.mem_singleton.mp h) Multiset.eq_of_mem_replicate
      exact h1 (e ▸ hx)
    rw [cycleType_eq_zero.mp hz] at hu ⊢
    simp only [one_pow, luoLengths]
    exact ⟨fun h => absurd h (by decide), fun _ => hu⟩
  have hsup : u.support.card = m := by
    have hcnt := congrArg (Multiset.count 1) hu
    simp [Multiset.count_eq_zero.mpr h1, Ne.symm he] at hcnt
    have hl : u.support.card ≤ n := by simpa using Finset.card_le_univ u.support
    omega
  rw [hsup] at hu
  have hc : u.cycleType = {m} := add_right_cancel hu
  have hcycle := card_cycleType_eq_one.mp (show u.cycleType.card = 1 by simp [hc])
  have ho : orderOf u = m := hcycle.orderOf.trans hsup
  by_cases htwo : m = 2
  · subst htwo
    have hh : u^2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
    constructor
    · intro _
      rw [hh, luoLengths]
      simp only [cycleType_one, support_one, Finset.card_empty, Nat.sub_zero, zero_add]
      conv_lhs => arg 1; rw [show n = 2 + (n-2) by omega]
      rw [Multiset.replicate_add]
      rfl
    · intro h
      exact absurd h (by decide)
  have hs := hcycle.support_pow_of_pos_of_lt_orderOf (n := 2) (by decide) (by omega)
  constructor
  · intro h
    have hd : 2 ∣ orderOf u := by rw [ho]; exact even_iff_two_dvd.mp h
    have hx : orderOf (u^2) = m/2 := by rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd, ho]
    have hr : (u^2).cycleType = Multiset.replicate (u^2).cycleType.card (m/2) :=
      Multiset.eq_replicate_card.mpr fun _ hk => (luo_member_order u hcycle hk).trans hx
    have hsum := sum_cycleType (u^2)
    rw [hr, Multiset.sum_replicate, smul_eq_mul, hs, hsup] at hsum
    have hcard : (u^2).cycleType.card = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m/2)
      rw [hsum, Nat.mul_div_cancel' (even_iff_two_dvd.mp h)]
    rw [hcard] at hr
    rw [luoLengths, hr, hs, hsup]
    rfl
  · intro h
    have hcy : IsCycle (u^2) := hcycle.pow_iff.mpr (by rw [ho]; exact Nat.coprime_two_left.mpr h)
    rw [luoLengths, hcy.cycleType, hs, hsup]

end Sub.S6857
