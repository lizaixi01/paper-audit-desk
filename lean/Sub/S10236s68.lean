import Mathlib
import Audit.A10236
import Audit.A10236s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s68

open Matrix Audit.A10236 Audit.A10236s68

private lemma rows_projector {n p : ℕ} (h : n ≤ p) :
    (firstRows h)ᵀ * firstRows h =
      diagonal (fun i : Fin p => if i.val < n then (1 : ℝ) else 0) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstRows, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i.val < n
  · let a : Fin n := ⟨i.val, hi⟩
    have ha : a.castLE h = i := Fin.ext rfl
    rw [Finset.sum_eq_single a]
    · simp [ha, hi]
    · intro b _ ne
      have hbi : b.castLE h ≠ i := fun e =>
        ne (Fin.castLE_injective h (e.trans ha.symm))
      simp [hbi]
    · simp
  · have hki (k : Fin n) : k.castLE h ≠ i := by
      rintro rfl
      exact hi k.isLt
    simp [hki, hi]

private lemma grass_same {n p : ℕ} (h : n ≤ p) (G : Design p p) :
    grass n G ↔ G ∈ grassmannManifold p n := by
  constructor
  · rintro ⟨hn, U, hu, e⟩
    exact ⟨U, hu, (by rw [← rows_projector hn]; exact e)⟩
  · rintro ⟨U, hu, e⟩
    exact ⟨h, U, hu, (by rw [rows_projector h]; exact e)⟩

private lemma closed_action {n p : ℕ} (Q : Design p p) (hq : Q ∈ orthogonalGroup p)
    (g : Design p p) (hg : g ∈ grassmannManifold p n) :
    Qᵀ * g * Q ∈ grassmannManifold p n := by
  rcases hg with ⟨U, hu, rfl⟩
  refine ⟨U * Q, ⟨?_, ?_⟩, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu.1,
      Matrix.one_mul, hq.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hq.2,
      Matrix.one_mul, hu.2]
  · simp only [transpose_mul, Matrix.mul_assoc]

private lemma zero_plane {p : ℕ} {G : Design p p} (h : grass 0 G) : G = 0 := by
  rcases h with ⟨le,U,_,e⟩
  rw [e, rows_projector le]
  simp

theorem solution : Audit.A10236.claim_68 ↔ Audit.A10236s68.claim_1 := by
  constructor
  · intro h n p _ hn
    refine ⟨fun Q hq g hg => closed_action Q hq g hg, ?_⟩
    intro G hg H hh
    exact h n p hn G H ((grass_same hn.le G).mpr hg) ((grass_same hn.le H).mpr hh)
  · intro h n p hn G H hg hh
    by_cases hz : n = 0
    · subst n
      refine ⟨1, by simp [orth], ?_⟩
      rw [zero_plane hg, zero_plane hh]
      simp
    exact (h n p (Nat.pos_of_ne_zero hz) hn).2 G ((grass_same hn.le G).mp hg)
      H ((grass_same hn.le H).mp hh)

end Sub.S10236s68
