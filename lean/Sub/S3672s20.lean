import Mathlib
import Audit.A3672
import Audit.A3672s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3672s20

theorem solution : Audit.A3672.claim_20 ↔ Audit.A3672s20.claim_1 := by
  have heq : ∀ (n : ℕ) (i j : Fin n), i < j → ∀ k : ℕ, 1 ≤ k →
      Audit.A3672.tossMean (fun w : Audit.A3672.Toss n =>
        Audit.A3672.adjT w i j ^ (2 * k)) =
      Audit.A3672s20.Ex n (fun ω => (Audit.A3672s20.a n ω i j) ^ (2 * k)) := by
    intro n i j hij k hk
    have hne : (2 * k : ℕ) ≠ 0 := by omega
    have hl : Audit.A3672.tossMean (fun w : Audit.A3672.Toss n =>
        Audit.A3672.adjT w i j ^ (2 * k)) = 1 / 2 := by
      let p : Audit.A3672.Up n := ⟨(i, j), hij⟩
      have hadj : ∀ w : Audit.A3672.Toss n,
          Audit.A3672.adjT w i j = if w p then (1 : ℝ) else 0 := by
        intro w
        unfold Audit.A3672.adjT Audit.A3672.adjacency SimpleGraph.adjMatrix
        simp [Matrix.of_apply, p, Audit.A3672.graphOf,
          Audit.A3672.linked, hij]
      have hterm : ∀ w : Audit.A3672.Toss n,
          Audit.A3672.adjT w i j ^ (2 * k) = if w p then (1 : ℝ) else 0 := by
        intro w
        rw [hadj w]
        split_ifs with h
        · simp
        · simp [hne]
      let φ : Audit.A3672.Toss n → Audit.A3672.Toss n :=
        fun w => Function.update w p (!(w p))
      have hφeq : ∀ w : Audit.A3672.Toss n,
          φ w = Function.update w p (!(w p)) := by
        intro w
        rfl
      have hφinv : ∀ w : Audit.A3672.Toss n, φ (φ w) = w := by
        intro w
        funext x
        by_cases hx : x = p
        · subst hx
          simp [hφeq]
        · simp [hφeq, hx]
      have hbij : Function.Bijective φ := Function.Involutive.bijective hφinv
      have hsumflip : (∑ w : Audit.A3672.Toss n,
            Audit.A3672.adjT (φ w) i j ^ (2 * k)) =
          ∑ w : Audit.A3672.Toss n, Audit.A3672.adjT w i j ^ (2 * k) :=
        Fintype.sum_bijective φ hbij
          (fun w => Audit.A3672.adjT (φ w) i j ^ (2 * k))
          (fun w => Audit.A3672.adjT w i j ^ (2 * k)) (fun w => rfl)
      have hpair : ∀ w : Audit.A3672.Toss n,
          Audit.A3672.adjT w i j ^ (2 * k) +
            Audit.A3672.adjT (φ w) i j ^ (2 * k) = 1 := by
        intro w
        rw [hterm w, hterm (φ w), hφeq w]
        cases hw : w p <;> simp [hw, hne]
      have hsum1 : (∑ w : Audit.A3672.Toss n,
            Audit.A3672.adjT w i j ^ (2 * k)) +
          (∑ w : Audit.A3672.Toss n,
            Audit.A3672.adjT (φ w) i j ^ (2 * k)) =
          (Fintype.card (Audit.A3672.Toss n) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _w : Audit.A3672.Toss n, (1 : ℝ)
        · exact Finset.sum_congr rfl (fun w _ => hpair w)
        · simp
      rw [hsumflip] at hsum1
      have hc : (Fintype.card (Audit.A3672.Toss n) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
      unfold Audit.A3672.tossMean
      rw [div_eq_iff hc]
      linarith
    have hr : Audit.A3672s20.Ex n (fun ω =>
        (Audit.A3672s20.a n ω i j) ^ (2 * k)) = 1 / 2 := by
      have hadj : ∀ ω : Audit.A3672s20.Ωn n,
          Audit.A3672s20.a n ω i j = if ω i j then (1 : ℝ) else 0 := by
        intro ω
        simp [Audit.A3672s20.a, hij]
      have hterm : ∀ ω : Audit.A3672s20.Ωn n,
          (Audit.A3672s20.a n ω i j) ^ (2 * k) =
            if ω i j then (1 : ℝ) else 0 := by
        intro ω
        rw [hadj ω]
        split_ifs with h
        · simp
        · simp [hne]
      let φ : Audit.A3672s20.Ωn n → Audit.A3672s20.Ωn n :=
        fun ω => Function.update ω i (Function.update (ω i) j (!(ω i j)))
      have hφeq : ∀ ω : Audit.A3672s20.Ωn n,
          φ ω = Function.update ω i (Function.update (ω i) j (!(ω i j))) := by
        intro ω
        rfl
      have hφinv : ∀ ω : Audit.A3672s20.Ωn n, φ (φ ω) = ω := by
        intro ω
        funext x y
        by_cases hx : x = i
        · subst hx
          by_cases hy : y = j
          · subst hy
            simp [hφeq, Function.update_apply]
          · simp [hφeq, Function.update_apply, hy]
        · simp [hφeq, Function.update_apply, hx]
      have hbij : Function.Bijective φ := Function.Involutive.bijective hφinv
      have hsumflip : (∑ ω : Audit.A3672s20.Ωn n,
            (Audit.A3672s20.a n (φ ω) i j) ^ (2 * k)) =
          ∑ ω : Audit.A3672s20.Ωn n,
            (Audit.A3672s20.a n ω i j) ^ (2 * k) :=
        Fintype.sum_bijective φ hbij
          (fun ω => (Audit.A3672s20.a n (φ ω) i j) ^ (2 * k))
          (fun ω => (Audit.A3672s20.a n ω i j) ^ (2 * k)) (fun ω => rfl)
      have hpair : ∀ ω : Audit.A3672s20.Ωn n,
          (Audit.A3672s20.a n ω i j) ^ (2 * k) +
            (Audit.A3672s20.a n (φ ω) i j) ^ (2 * k) = 1 := by
        intro ω
        rw [hterm ω, hterm (φ ω), hφeq ω]
        cases hw : ω i j <;> simp [hw, hne, Function.update_apply]
      have hsum1 : (∑ ω : Audit.A3672s20.Ωn n,
            (Audit.A3672s20.a n ω i j) ^ (2 * k)) +
          (∑ ω : Audit.A3672s20.Ωn n,
            (Audit.A3672s20.a n (φ ω) i j) ^ (2 * k)) =
          (Fintype.card (Audit.A3672s20.Ωn n) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _ω : Audit.A3672s20.Ωn n, (1 : ℝ)
        · exact Finset.sum_congr rfl (fun ω _ => hpair ω)
        · simp
      rw [hsumflip] at hsum1
      have hc : (Fintype.card (Audit.A3672s20.Ωn n) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
      unfold Audit.A3672s20.Ex
      rw [div_eq_iff hc]
      linarith
    rw [hl, hr]
  constructor
  · intro h n i j hij k hk
    have h1 := h n i j hij k hk
    rw [heq n i j hij k hk] at h1
    exact h1
  · intro h n i j hij k hk
    have h1 := h n i j hij k hk
    rw [← heq n i j hij k hk] at h1
    exact h1

end Sub.S3672s20
