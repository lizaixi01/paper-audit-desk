import Mathlib
import Audit.A1730
import Audit.A1730s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1730s1

theorem solution : Audit.A1730.claim_1 ↔ Audit.A1730s1.claim_1 := by
  have hlist : ∀ {α : Type} [AddCommMonoid α] (f : Nat → α) (n : Nat),
      ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
    intro α inst f n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  have hIcc : ∀ {α : Type} [AddCommMonoid α] (g : Nat → α) (n : Nat),
      (∑ i ∈ Finset.Icc 1 n, g i) = ∑ j ∈ Finset.range n, g (j + 1) := by
    intro α inst g n
    induction n with
    | zero => simp
    | succ n ih =>
      simp [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), ih, Finset.sum_range_succ]
  have hzip : ∀ {K : Type} [Field K] (as : List Nat) (xs : List K) (n : Nat),
      as.length = xs.length →
        Audit.A1730s1.Ssum as xs n = Audit.A1730.harmonicSum (List.zip as xs) n := by
    intro K inst as
    induction as with
    | nil =>
      intro xs n hlen
      cases xs with
      | nil => rfl
      | cons x xs => simp at hlen
    | cons a as ih =>
      intro xs n hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        have hlen' : as.length = xs.length := by simpa using hlen
        show (∑ i ∈ Finset.Icc 1 n, (x ^ i / (i : K) ^ a) * Audit.A1730s1.Ssum as xs i) =
          ((List.range n).map (fun j =>
            x ^ (j + 1) / (((j + 1 : Nat) : K) ^ a) *
              Audit.A1730.harmonicSum (List.zip as xs) (j + 1))).sum
        rw [hlist, hIcc]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih xs (j + 1) hlen']
  have hzipmap : ∀ {K : Type} (xs : List (Nat × K)),
      List.zip (xs.map Prod.fst) (xs.map Prod.snd) = xs := by
    intro K xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | mk a x => simp [ih]
  have hmemzip : ∀ {K : Type} (as : List Nat) (xs : List K) (p : Nat × K),
      p ∈ List.zip as xs → p.1 ∈ as ∧ p.2 ∈ xs := by
    intro K as
    induction as with
    | nil =>
      intro xs p hp
      cases xs with
      | nil => simp at hp
      | cons x xs => simp at hp
    | cons a as ih =>
      intro xs p hp
      cases xs with
      | nil => simp at hp
      | cons x xs =>
        have hp' : p ∈ (a, x) :: List.zip as xs := hp
        rcases List.mem_cons.mp hp' with rfl | hp'
        · simp
        · have h1 := (ih xs p hp').1
          have h2 := (ih xs p hp').2
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem x h2⟩
  have hRHS : ∀ {K : Type} [Field K] (a b : Nat) (x y : K)
      (xs ys : List (Nat × K)) (n : Nat),
      Audit.A1730.rhsPrinted a b x y xs ys n =
        (∑ i ∈ Finset.Icc 1 n,
          ((a : K) ^ i / (i : K) ^ a) * Audit.A1730.harmonicSum xs i *
            Audit.A1730.harmonicSum ((b, y) :: ys) i) +
        (∑ i ∈ Finset.Icc 1 n,
          ((b : K) ^ i / (i : K) ^ b) * Audit.A1730.harmonicSum ((a, x) :: xs) i *
            Audit.A1730.harmonicSum ys i) -
        (∑ i ∈ Finset.Icc 1 n,
          (((a * b : Nat) : K) ^ i / (i : K) ^ (a + b)) * Audit.A1730.harmonicSum xs i *
            Audit.A1730.harmonicSum ys i) := by
    intro K inst a b x y xs ys n
    unfold Audit.A1730.rhsPrinted
    rw [hlist, hIcc, hIcc, hIcc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor
  · intro hA K instF instC a1 ak b1 bl x1 xk y1 yk n ha1 hak hb1 hbl hx1 hxk hy1 hyk hlen1 hlen2 hn
    have hv1 : Audit.A1730.validLetters ((a1, x1) :: List.zip ak xk) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.one_le_iff_ne_zero.mpr ha1, hx1⟩
      · have hp1 := (hmemzip ak xk p hp).1
        have hp2 := (hmemzip ak xk p hp).2
        exact ⟨Nat.one_le_iff_ne_zero.mpr (hak p.1 hp1), hxk p.2 hp2⟩
    have hv2 : Audit.A1730.validLetters ((b1, y1) :: List.zip bl yk) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.one_le_iff_ne_zero.mpr hb1, hy1⟩
      · have hp1 := (hmemzip bl yk p hp).1
        have hp2 := (hmemzip bl yk p hp).2
        exact ⟨Nat.one_le_iff_ne_zero.mpr (hbl p.1 hp1), hyk p.2 hp2⟩
    have h := hA K n a1 b1 x1 y1 (List.zip ak xk) (List.zip bl yk) (by omega) hv1 hv2
    rw [hRHS] at h
    have e1 : ∀ i, Audit.A1730.harmonicSum ((a1, x1) :: List.zip ak xk) i =
        Audit.A1730s1.Ssum (a1 :: ak) (x1 :: xk) i := by
      intro i
      exact (hzip (a1 :: ak) (x1 :: xk) i (by simp [hlen1])).symm
    have e2 : ∀ i, Audit.A1730.harmonicSum ((b1, y1) :: List.zip bl yk) i =
        Audit.A1730s1.Ssum (b1 :: bl) (y1 :: yk) i := by
      intro i
      exact (hzip (b1 :: bl) (y1 :: yk) i (by simp [hlen2])).symm
    have et1 : ∀ i, Audit.A1730.harmonicSum (List.zip ak xk) i =
        Audit.A1730s1.Ssum ak xk i := by
      intro i
      exact (hzip ak xk i hlen1).symm
    have et2 : ∀ i, Audit.A1730.harmonicSum (List.zip bl yk) i =
        Audit.A1730s1.Ssum bl yk i := by
      intro i
      exact (hzip bl yk i hlen2).symm
    simp only [e1, e2, et1, et2, Nat.cast_mul] at h
    simp only [Int.natAbs_natCast]
    exact h
  · intro hB K instF instC n a b x y xs ys hn hvx hvy
    have ha : a ≠ 0 := by
      have h1 := (hvx (a, x) (by simp)).1
      omega
    have hb : b ≠ 0 := by
      have h1 := (hvy (b, y) (by simp)).1
      omega
    have hx : x ≠ 0 := (hvx (a, x) (by simp)).2
    have hy : y ≠ 0 := (hvy (b, y) (by simp)).2
    have hak : ∀ a' ∈ xs.map Prod.fst, a' ≠ 0 := by
      intro a' ha'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha'
      have h1 := (hvx p (List.mem_cons_of_mem (a, x) hp)).1
      omega
    have hbl : ∀ b' ∈ ys.map Prod.fst, b' ≠ 0 := by
      intro b' hb'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb'
      have h1 := (hvy p (List.mem_cons_of_mem (b, y) hp)).1
      omega
    have hxk : ∀ x' ∈ xs.map Prod.snd, x' ≠ 0 := by
      intro x' hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      exact (hvx p (List.mem_cons_of_mem (a, x) hp)).2
    have hyk : ∀ y' ∈ ys.map Prod.snd, y' ≠ 0 := by
      intro y' hy'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy'
      exact (hvy p (List.mem_cons_of_mem (b, y) hp)).2
    have h := hB K a (xs.map Prod.fst) b (ys.map Prod.fst) x (xs.map Prod.snd)
      y (ys.map Prod.snd) n ha hak hb hbl hx hxk hy hyk (by simp) (by simp) (by omega)
    have e1 : ∀ i, Audit.A1730s1.Ssum (a :: xs.map Prod.fst) (x :: xs.map Prod.snd) i =
        Audit.A1730.harmonicSum ((a, x) :: xs) i := by
      intro i
      rw [hzip (a :: xs.map Prod.fst) (x :: xs.map Prod.snd) i (by simp)]
      congr 1
      simp [hzipmap]
    have e2 : ∀ i, Audit.A1730s1.Ssum (b :: ys.map Prod.fst) (y :: ys.map Prod.snd) i =
        Audit.A1730.harmonicSum ((b, y) :: ys) i := by
      intro i
      rw [hzip (b :: ys.map Prod.fst) (y :: ys.map Prod.snd) i (by simp)]
      congr 1
      simp [hzipmap]
    have et1 : ∀ i, Audit.A1730s1.Ssum (xs.map Prod.fst) (xs.map Prod.snd) i =
        Audit.A1730.harmonicSum xs i := by
      intro i
      rw [hzip (xs.map Prod.fst) (xs.map Prod.snd) i (by simp), hzipmap]
    have et2 : ∀ i, Audit.A1730s1.Ssum (ys.map Prod.fst) (ys.map Prod.snd) i =
        Audit.A1730.harmonicSum ys i := by
      intro i
      rw [hzip (ys.map Prod.fst) (ys.map Prod.snd) i (by simp), hzipmap]
    simp only [e1, e2, et1, et2, Int.natAbs_natCast] at h
    rw [hRHS]
    simp only [Nat.cast_mul]
    exact h

end Sub.S1730s1
