import Mathlib
import Audit.A3470
import Audit.A3470s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3470s1

theorem glt {n : Nat} (a : Fin n → ZMod 4) (i : Fin (2 * n)) (h : i.val < n) :
    Audit.A3470s1.grayMap a i = Audit.A3470s1.betaMap (a ⟨i.val, h⟩) := by
  unfold Audit.A3470s1.grayMap
  rw [dif_pos h]

theorem gge {n : Nat} (a : Fin n → ZMod 4) (i : Fin (2 * n)) (h : n ≤ i.val) :
    Audit.A3470s1.grayMap a i =
      Audit.A3470s1.gammaMap (a ⟨i.val - n, by have hi := i.isLt; omega⟩) := by
  unfold Audit.A3470s1.grayMap
  rw [dif_neg (Nat.not_lt.mpr h)]

theorem gcast {n : Nat} (a : Fin n → ZMod 4) (e : n + n = 2 * n) (i : Fin n) :
    Audit.A3470s1.grayMap a (Fin.cast e (Fin.castAdd n i)) =
      Audit.A3470s1.betaMap (a i) := by
  have hlt : (Fin.cast e (Fin.castAdd n i)).val < n := i.isLt
  have h1 := glt a (Fin.cast e (Fin.castAdd n i)) hlt
  simpa using h1

theorem gnat {n : Nat} (a : Fin n → ZMod 4) (e : n + n = 2 * n) (i : Fin n) :
    Audit.A3470s1.grayMap a (Fin.cast e (Fin.natAdd n i)) =
      Audit.A3470s1.gammaMap (a i) := by
  have hle : n ≤ (Fin.cast e (Fin.natAdd n i)).val := by
    show n ≤ n + i.val
    omega
  have h1 := gge a (Fin.cast e (Fin.natAdd n i)) hle
  simpa using h1

theorem auxBeta (x y : ZMod 4) :
    (if Audit.A3470s1.betaMap x ≠ Audit.A3470s1.betaMap y then 1 else 0) =
      Audit.A3470.hc (Audit.A3470.gyBeta x) (Audit.A3470.gyBeta y) := by
  fin_cases x <;> fin_cases y <;> decide

theorem auxGamma (x y : ZMod 4) :
    (if Audit.A3470s1.gammaMap x ≠ Audit.A3470s1.gammaMap y then 1 else 0) =
      Audit.A3470.hc (Audit.A3470.gyGamma x) (Audit.A3470.gyGamma y) := by
  fin_cases x <;> fin_cases y <;> decide

theorem auxLee (x y : ZMod 4) :
    Audit.A3470s1.leeWeight (x - y) = Audit.A3470.leeWt (x - y) := by
  fin_cases x <;> fin_cases y <;> decide

theorem hamEq {n : Nat} (a b : Fin n → ZMod 4) :
    Audit.A3470s1.hamDist (Audit.A3470s1.grayMap a) (Audit.A3470s1.grayMap b) =
      Audit.A3470.hamPair (Audit.A3470.grayPair a) (Audit.A3470.grayPair b) := by
  unfold Audit.A3470s1.hamDist Audit.A3470.hamPair Audit.A3470.grayPair
  have eeq : n + n = 2 * n := by omega
  rw [← Equiv.sum_comp (finCongr eeq)
    (fun i => if Audit.A3470s1.grayMap a i ≠ Audit.A3470s1.grayMap b i then 1 else 0)]
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hEq : finCongr eeq (Fin.castAdd n i) = Fin.cast eeq (Fin.castAdd n i) :=
      Fin.ext rfl
    rw [hEq, gcast a eeq i, gcast b eeq i]
    exact auxBeta (a i) (b i)
  · apply Finset.sum_congr rfl
    intro i _
    have hEq : finCongr eeq (Fin.natAdd n i) = Fin.cast eeq (Fin.natAdd n i) :=
      Fin.ext rfl
    rw [hEq, gnat a eeq i, gnat b eeq i]
    exact auxGamma (a i) (b i)

theorem distEq {n : Nat} (a b : Fin n → ZMod 4) :
    Audit.A3470s1.leeDist a b = Audit.A3470.leeDist a b := by
  unfold Audit.A3470s1.leeDist Audit.A3470.leeDist
  apply Finset.sum_congr rfl
  intro i _
  exact auxLee (a i) (b i)

theorem solution : Audit.A3470.claim_1 ↔ Audit.A3470s1.claim_1 := by
  constructor
  · intro h
    unfold Audit.A3470.claim_1 at h
    intro n a b
    rw [hamEq a b, distEq a b]
    exact h n a b
  · intro h
    unfold Audit.A3470s1.claim_1 at h
    intro n a b
    rw [← hamEq a b, ← distEq a b]
    exact h n a b

end Sub.S3470s1
