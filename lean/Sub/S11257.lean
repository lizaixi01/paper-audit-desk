import Audit.A10219
import Audit.A10219s34
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11257

open Audit.A10219 Audit.A10219s34 Matrix Finset
open scoped Matrix
variable {m n : ℕ}

def pad34 (X : RMat m n) : RMat (m+n) (m+n) :=
  ((Matrix.of (fun (x : Fin (m+n)) (i : Fin m) =>
      if x = Fin.castAdd n i then (1:ℝ) else 0) : RMat (m+n) m) * X : RMat (m+n) n) *
    (Matrix.of (fun (j : Fin n) (y : Fin (m+n)) =>
      if Fin.natAdd m j = y then (1:ℝ) else 0) : RMat n (m+n))

theorem padAt34 (X : RMat m n) (i : Fin m) (j : Fin n) :
    pad34 X (Fin.castAdd n i) (Fin.natAdd m j) = X i j := by
  simp [pad34,Matrix.mul_apply,ite_mul,mul_ite]

theorem unpad34 (X : RMat m n) :
    (pad34 X).submatrix (Fin.castAdd n) (Fin.natAdd m) = X :=
  Matrix.ext (padAt34 X)

theorem rankPad34 (X : RMat m n) : (pad34 X).rank = X.rank := by
  refine le_antisymm ?_ ?_
  · unfold pad34
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · simpa only [unpad34] using
      Matrix.rank_submatrix_le (pad34 X) (Fin.castAdd n) (Fin.natAdd m)

def mask34 (S : Edges m n) : Set (Fin (m+n) × Fin (m+n)) :=
  {p | ∀ i j, p.1 = Fin.castAdd n i → p.2 = Fin.natAdd m j → (i,j) ∈ S}

theorem embed34 {S : Edges m n} {X Y : RMat m n} (hy : agrees S Y X) :
    fitsObserved (pad34 X) (mask34 S) (pad34 Y) := by
  intro u v ho
  unfold pad34
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : v = Fin.natAdd m j
  · apply congrArg (· * _)
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u = Fin.castAdd n i
    · rw [hy i j (ho i j hi hj)]
    · simp [hi]
  · simp [Ne.symm hj]

theorem restrict34 {S : Edges m n} {X : RMat m n} {Z : RMat (m+n) (m+n)}
    (hz : fitsObserved (pad34 X) (mask34 S) Z) :
    agrees S (Z.submatrix (Fin.castAdd n) (Fin.natAdd m)) X := by
  intro i j h
  rw [submatrix_apply,hz _ _ ?_,padAt34]
  intro i' j'
  simp
  rintro rfl rfl
  exact h

theorem solution : Audit.A10219.claim_34 ↔ Audit.A10219s34.claim_1 := by
  classical
  constructor
  · intro h n r M Ω hMr hu
    have ok : fitsObserved M Ω M := fun _ _ _ => rfl
    have unique : ∀ Y, agrees Ω.toFinset Y M → Y.rank ≤ r → Y = M := by
      intro Y hy hr
      exact hu.unique ⟨hr,fun i j hij => hy i j (Set.mem_toFinset.mpr hij)⟩ ⟨hMr.le,ok⟩
    obtain ⟨hmin,hrec⟩ := h n n Ω.toFinset M r hMr.le unique
    refine ⟨⟨ok,fun Y hy => hmin Y (fun i j hij => hy i j (Set.mem_toFinset.mp hij))⟩,?_⟩
    exact fun Y hy => hrec Y (fun i j hij => hy.1 i j (Set.mem_toFinset.mp hij)) (hy.2 M ok)
  · intro h m n S M r hm hu
    have hh : ∃! Z, Matrix.rank Z ≤ M.rank ∧ fitsObserved (pad34 M) (mask34 S) Z := by
      refine ⟨pad34 M,⟨(rankPad34 _).le,fun _ _ _ => rfl⟩,?_⟩
      rintro Z ⟨hz,hf⟩
      have he := hu _ (restrict34 hf)
        ((Matrix.rank_submatrix_le _ _ _).trans (hz.trans hm))
      ext u v
      by_cases hk : (u,v) ∈ mask34 S
      · exact hf u v hk
      · change ¬ ∀ i j, u = Fin.castAdd n i → v = Fin.natAdd m j → (i,j) ∈ S at hk
        push Not at hk
        obtain ⟨i,j,rfl,rfl,_⟩ := hk
        rw [padAt34]
        exact congrArg (fun X : RMat m n => X i j) he
    obtain ⟨hmin,huniq⟩ := h (m+n) M.rank (pad34 M) (mask34 S) (rankPad34 M) hh
    have hl (Y : RMat m n) (hy : agrees S Y M) : M.rank ≤ Y.rank := by
      simpa only [rankPad34] using hmin.2 _ (embed34 hy)
    refine ⟨hl,?_⟩
    intro Y hy hr
    have he := huniq (pad34 Y) ⟨embed34 hy,by
      intro Z hf
      exact (rankPad34 Y).le.trans (hr.trans ((rankPad34 M).ge.trans (hmin.2 Z hf)))⟩
    simpa only [unpad34] using congrArg (fun Z : RMat (m+n) (m+n) =>
      Z.submatrix (Fin.castAdd n) (Fin.natAdd m)) he

end Sub.S11257
