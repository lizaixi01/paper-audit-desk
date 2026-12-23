import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9347

open Finset Audit.A7603
open scoped Classical

theorem auxDistLe {n : ℕ} (G : Graph n) (u v : Fin n) :
    G.dist u v ≤ ecc G u :=
  le_sup (mem_univ v)

theorem auxEccTwo {n : ℕ} {G : Graph n} (hconn : G.Connected)
    {u : Fin n} (hu : ¬ universal G u) : 2 ≤ ecc G u := by
  obtain ⟨v, hv⟩ := not_forall.mp hu
  push_neg at hv
  obtain ⟨hvne, hnonadj⟩ := hv
  have hdist2 : 2 ≤ G.dist u v := by
    rcases Nat.lt_or_ge (G.dist u v) 2 with h | h
    · interval_cases hdist : G.dist u v
      · exact absurd (hconn.dist_eq_zero_iff.mp hdist) (Ne.symm hvne)
      · exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp hdist) hnonadj
    · exact h
  exact le_trans hdist2 (auxDistLe G u v)

theorem auxDegreeUniv {n : ℕ} {G : Graph n} {u : Fin n}
    (hu : universal G u) : G.degree u = n - 1 := by
  unfold SimpleGraph.degree
  have hset : G.neighborFinset u = univ.erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
    constructor
    · intro hadj hvu
      rw [hvu] at hadj
      exact G.irrefl hadj
    · intro hv
      exact hu v hv
  rw [hset, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]

theorem auxEccUniv {n : ℕ} (hn : 2 ≤ n) {G : Graph n} {u : Fin n}
    (hu : universal G u) : ecc G u = 1 := by
  apply le_antisymm
  · unfold ecc
    apply Finset.sup_le
    intro v _
    by_cases hv : v = u
    · rw [hv]
      simp
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hu v hv)]
  · have hle := auxDistLe G u ⟨1, by omega⟩
    by_cases h1 : (⟨1, by omega⟩ : Fin n) = u
    · have hle2 := auxDistLe G u ⟨0, by omega⟩
      have hne : (⟨0, by omega⟩ : Fin n) ≠ u := by
        intro h0
        have : (0 : ℕ) = 1 := by
          have e1 : u.val = 1 := by rw [← h1]
          have e0 : u.val = 0 := by rw [← h0]
          omega
        omega
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hu _ hne)] at hle2
      exact hle2
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hu _ h1)] at hle
      exact hle

theorem auxEccEqTwo {n : ℕ} {G : Graph n} (hconn : G.Connected)
    {u v : Fin n} (hu : universal G u) (hv : ¬ universal G v) :
    ecc G v = 2 := by
  apply le_antisymm _ (auxEccTwo hconn hv)
  unfold ecc
  apply Finset.sup_le
  intro w _
  by_cases hw : w = v
  · rw [hw]
    simp
  by_cases hadj : G.Adj v w
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    omega
  have hvu : v ≠ u := fun h => hv (h ▸ hu)
  have hwu : w ≠ u := by
    intro h
    apply hadj
    rw [h]
    exact (hu v hvu).symm
  have h1 : G.dist v u = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hu v hvu).symm
  have h2 : G.dist u w = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hu w hwu)
  have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
  omega

theorem auxXiUniv {n : ℕ} {G : Graph n} (hn : 2 ≤ n) (hconn : G.Connected)
    (hex : ∃ u, universal G u) :
    xi G + (univ.filter (universal G)).card * (n - 1) =
      2 * ∑ x : Fin n, G.degree x := by
  classical
  obtain ⟨u, hu⟩ := hex
  have hterm : ∀ x : Fin n, G.degree x * ecc G x +
      (if universal G x then n - 1 else 0) = 2 * G.degree x := by
    intro x
    by_cases hx : universal G x
    · rw [if_pos hx, auxDegreeUniv hx, auxEccUniv hn hx]
      omega
    · rw [if_neg hx, auxEccEqTwo hconn hu hx]
      ring
  have hsum : ∑ x : Fin n, (G.degree x * ecc G x +
      (if universal G x then n - 1 else 0)) = ∑ x : Fin n, 2 * G.degree x :=
    Finset.sum_congr rfl (fun x _ => hterm x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hif : ∑ x : Fin n, (if universal G x then n - 1 else 0) =
      (univ.filter (universal G)).card * (n - 1) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul]
  unfold xi
  omega

theorem auxXiNoUniv {n : ℕ} {G : Graph n} (hconn : G.Connected)
    (hno : ∀ u, ¬ universal G u) :
    2 * ∑ x : Fin n, G.degree x ≤ xi G := by
  have hterm : ∀ x : Fin n, 2 * G.degree x ≤ G.degree x * ecc G x :=
    fun x => by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (auxEccTwo hconn (hno x))
  have hle := Finset.sum_le_sum (s := univ) fun x _ => hterm x
  rw [← Finset.mul_sum] at hle
  unfold xi
  exact hle

theorem auxDegLower {n : ℕ} {G : Graph n} :
    (univ.filter (universal G)).card * (n - 1) +
      (n - (univ.filter (universal G)).card) *
        (univ.filter (universal G)).card ≤
      ∑ x : Fin n, G.degree x := by
  classical
  set t := (univ.filter (universal G)).card with ht
  have ht_le : t ≤ n := by
    have h := Finset.card_filter_le univ (universal G)
    rwa [card_univ, Fintype.card_fin] at h
  have hpoint : ∀ x : Fin n,
      (if universal G x then n - 1 else t) ≤ G.degree x := by
    intro x
    by_cases hx : universal G x
    · rw [if_pos hx, auxDegreeUniv hx]
    · rw [if_neg hx]
      have hsub : univ.filter (universal G) ⊆ G.neighborFinset x := by
        intro y hy
        rw [mem_filter] at hy
        rw [SimpleGraph.mem_neighborFinset]
        have hyx : y ≠ x := fun h => hx (h ▸ hy.2)
        exact (hy.2 x (Ne.symm hyx)).symm
      have h := Finset.card_le_card hsub
      unfold SimpleGraph.degree
      exact h
  have hsum := Finset.sum_le_sum (s := univ) fun x _ => hpoint x
  have hif : ∑ x : Fin n, (if universal G x then n - 1 else t) =
      t * (n - 1) + (n - t) * t := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (universal G)
      (fun x => if universal G x then n - 1 else t)]
    have h1 : ∑ x ∈ univ.filter (universal G),
        (if universal G x then n - 1 else t) = t * (n - 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => n - 1)
        (fun x hx => if_pos (mem_filter.mp hx).2)]
      rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ x ∈ univ.filter (fun x => ¬ universal G x),
        (if universal G x then n - 1 else t) = (n - t) * t := by
      rw [Finset.sum_congr rfl (g := fun _ => t)
        (fun x hx => if_neg (mem_filter.mp hx).2)]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      have hcard := Finset.card_filter_add_card_filter_not (s := univ) (universal G)
      rw [card_univ, Fintype.card_fin] at hcard
      omega
    rw [h1, h2]
  omega

theorem prove_claim_4 : Audit.A7603.claim_4 := by
  intro n m G hconn hedges hm1 hm2
  classical
  show 4 * m ≤ xi G + joinNum n m * (n - 1) ∧
    (xi G + joinNum n m * (n - 1) = 4 * m ↔ hasCliqueJoin G (joinNum n m))
  set a := joinNum n m with ha
  have hn3 : 3 ≤ n := by
    by_contra h
    push_neg at h
    interval_cases n <;> norm_num at hm1 hm2 <;> omega
  have h2m : 2 * m < n * (n - 1) := by
    have hchoose : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
    have hle : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
    omega
  have hsumdeg : ∑ x : Fin n, G.degree x = 2 * m := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
    unfold edges at hedges
    omega
  set t := (univ.filter (universal G)).card with ht
  have ht_le : t ≤ n := by
    have h := Finset.card_filter_le univ (universal G)
    rwa [card_univ, Fintype.card_fin] at h
  have hdeg := auxDegLower (G := G)
  rw [hsumdeg, ← ht] at hdeg
  have hm1R : (n : ℝ) - 1 ≤ m := by
    have h : ((n - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    linarith
  have h2mR : 2 * (m : ℝ) < n * (n - 1) := by
    have h : ((2 * m : ℕ) : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2m
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    linarith
  have hD : (0 : ℝ) ≤ (2 * n - 1) ^ 2 - 8 * m := by nlinarith
  have ha1 : 1 ≤ a := by
    rw [ha]
    unfold joinNum
    have hsqrt : Real.sqrt ((2 * (n : ℝ) - 1) ^ 2 - 8 * m) ≤ 2 * n - 3 := by
      rw [Real.sqrt_le_iff]
      constructor
      · have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      · nlinarith
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact Nat.floor_pos.mpr (by linarith)
  have hta : t ≤ a := by
    by_contra hcon
    push_neg at hcon
    have hnn : (0 : ℝ) ≤ (2 * (n : ℝ) - 1 -
        Real.sqrt ((2 * (n : ℝ) - 1) ^ 2 - 8 * m)) / 2 := by
      have hsqrt : Real.sqrt ((2 * (n : ℝ) - 1) ^ 2 - 8 * m) ≤ 2 * n - 1 := by
        rw [Real.sqrt_le_iff]
        constructor
        · have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        · nlinarith
      linarith
    have hreal : (2 * (n : ℝ) - 1 -
        Real.sqrt ((2 * (n : ℝ) - 1) ^ 2 - 8 * m)) / 2 < t := by
      have hfloor : a < t := hcon
      rw [ha] at hfloor
      unfold joinNum at hfloor
      exact (Nat.floor_lt hnn).mp hfloor
    have hlt : 2 * (n : ℝ) - 1 - 2 * t <
        Real.sqrt ((2 * (n : ℝ) - 1) ^ 2 - 8 * m) := by linarith
    by_cases htn : t = n
    · rw [htn] at hdeg
      simp at hdeg
      omega
    · have htlt : t ≤ n - 1 := by omega
      have hpos : (0 : ℝ) ≤ 2 * n - 1 - 2 * t := by
        have h1 : (t : ℝ) ≤ n - 1 := by
          have h2 : ((t : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast htlt
          rw [Nat.cast_sub (by omega : 1 ≤ n)] at h2
          push_cast at h2
          linarith
        linarith
      have hsq : (2 * (n : ℝ) - 1 - 2 * t) ^ 2 <
          (2 * (n : ℝ) - 1) ^ 2 - 8 * m :=
        (Real.lt_sqrt hpos).mp hlt
      have hdegR : (t : ℝ) * (n - 1) + (n - t) * t ≤ 2 * m := by
        have h : ((t * (n - 1) + (n - t) * t : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          exact_mod_cast hdeg
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht_le,
          Nat.cast_sub (by omega : 1 ≤ n)] at h
        push_cast at h
        linarith
      nlinarith
  have hmul_le : t * (n - 1) ≤ a * (n - 1) := Nat.mul_le_mul_right _ hta
  have hapos : 0 < a * (n - 1) := Nat.mul_pos ha1 (by omega)
  by_cases ht0 : t = 0
  · have hno : ∀ u, ¬ universal G u := by
      intro u hu
      have hmem : u ∈ univ.filter (universal G) := mem_filter.mpr ⟨mem_univ u, hu⟩
      have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    have hxi := auxXiNoUniv hconn hno
    rw [hsumdeg] at hxi
    refine ⟨by omega, ⟨fun heq => by omega, fun ⟨S, hScard, hSuniv⟩ => ?_⟩⟩
    have hsub : S ⊆ univ.filter (universal G) := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ u, hSuniv u hu⟩
    have hcard := Finset.card_le_card hsub
    omega
  · have hex : ∃ u, universal G u := by
      by_contra hcon
      push_neg at hcon
      have hfilter : univ.filter (universal G) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        exact hcon u (mem_filter.mp hu).2
      rw [hfilter] at ht
      simp at ht
      exact ht0 ht
    have hxi := auxXiUniv (by omega) hconn hex
    rw [hsumdeg, ← ht] at hxi
    refine ⟨by omega, ⟨fun heq => ?_, fun ⟨S, hScard, hSuniv⟩ => ?_⟩⟩
    · have hteq : t = a := by
        have hprod : t * (n - 1) = a * (n - 1) := by omega
        exact Nat.mul_right_cancel (by omega : 0 < n - 1) hprod
      exact ⟨univ.filter (universal G), by omega,
        fun u hu => (mem_filter.mp hu).2⟩
    · have hsub : S ⊆ univ.filter (universal G) := by
        intro u hu
        exact mem_filter.mpr ⟨mem_univ u, hSuniv u hu⟩
      have hcard := Finset.card_le_card hsub
      have hteq : t = a := by omega
      rw [hteq] at hxi
      omega

end Sub.S9347
