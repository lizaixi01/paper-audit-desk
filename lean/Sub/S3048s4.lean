import Mathlib
import Audit.A3048
import Audit.A3048s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3048s4

open scoped ComplexOrder Fin.CommRing
open Audit.A3048 Audit.A3048s4

private theorem cpos {I : Type} [Fintype I] {M : Matrix I I ℂ} :
    cPosSemidef M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun x => Complex.nonneg_iff.mpr ⟨b x,(a.im_star_dotProduct_mulVec_self x).symm⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun x => (Complex.nonneg_iff.mp (b x)).1⟩

variable {I : Type} [CommRing I] [Fintype I] [DecidableEq I]

private noncomputable def step (d : I) : Matrix I I ℂ :=
  fun i j => if i = j+d then 1 else 0

private theorem lm (d : I) (M : Matrix I I ℂ) (i j : I) :
    (step d * M) i j = M (i-d) j := by
  simp only [Matrix.mul_apply,step,ite_mul,one_mul,zero_mul]
  simp_rw [← sub_eq_iff_eq_add]
  simp

private theorem rm (d : I) (M : Matrix I I ℂ) (i j : I) :
    (M * step d) i j = M i (j+d) := by
  simp [Matrix.mul_apply,step,mul_ite]

private theorem step0 : step (0 : I) = 1 := by
  ext i j
  simp [step,Matrix.one_apply]

private theorem stepSum (a b : I) : step a * step b = step (a+b) := by
  ext i j
  rw [lm]
  simp [step,sub_eq_iff_eq_add,add_assoc,add_comm a b]

private theorem stepPow (k : ℕ) :
    (step (1 : I)) ^ k = step (k : I) := by
  induction k with
  | zero => simp [step0]
  | succ k ih => rw [pow_succ,ih,stepSum,Nat.cast_succ]

private theorem stepInv (k : ℕ) :
    ((step (1 : I))⁻¹) ^ k = step (-(k : I)) := by
  have v : (step (1 : I))⁻¹ = step (-1 : I) := by
    apply Matrix.inv_eq_right_inv
    rw [stepSum,add_neg_cancel,step0]
  induction k with
  | zero => simp [step0]
  | succ k ih => rw [pow_succ,ih,v,stepSum,Nat.cast_succ,neg_add]

private theorem reduceStep (k : ℕ) (M : Matrix I I ℂ) (i j : I) :
    ((step (1 : I)) ^ k * M * ((step (1 : I))⁻¹) ^ k) i j =
      M (i - (k : I)) (j - (k : I)) := by
  rw [stepPow,stepInv,rm,lm,sub_eq_add_neg j]

private theorem zval {p : ℕ} [NeZero p] (i : Fin p) :
    (ZMod.finEquiv p i).val = i.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => rfl

private theorem addOne {p : ℕ} [NeZero p] (i : Fin p) :
    (i+1).val = (i.val+1) % p := by
  have v := Fin.val_natCast 1 p
  rw [Nat.cast_one] at v
  rw [Fin.val_add,v,Nat.add_mod_mod]

private abbrev F (n : ℕ) := Fin (2*n-1)
private abbrev Z (n : ℕ) := ZMod (2*n-1)
private abbrev Dom (n : ℕ) := Z n → toeplitzSubmodule n
private abbrev Block (n : ℕ) := Matrix (F n × Fin n) (F n × Fin n) ℂ
variable {n : ℕ} [NeZero (2*n-1)]

private theorem shiftMatch (n : ℕ) [NeZero (2*n-1)] :
    shiftM n = step (1 : F n) := by
  ext i j
  simp only [shiftM,step,Fin.ext_iff,addOne]

private noncomputable def e (n : ℕ) [NeZero (2*n-1)] : F n ≃ Z n :=
  (ZMod.finEquiv (2*n-1)).toEquiv

private noncomputable def out (n : ℕ) [NeZero (2*n-1)] : F n ≃ Z n :=
  (e n).trans (Equiv.subRight 1)

private theorem renum (i k : F n) :
    e n (i - ((k.val+1 : ℕ) : F n)) = out n i - ((e n k).val : Z n) := by
  change ZMod.finEquiv (2*n-1) _ = ZMod.finEquiv (2*n-1) i - 1 - ((ZMod.finEquiv (2*n-1) k).val : Z n)
  rw [Nat.cast_succ,Fin.cast_val_eq_self,map_sub,map_add,map_one,ZMod.natCast_zmod_val]
  abel

private theorem padMatch (T : Matrix (Fin n) (Fin n) ℂ) (i j : F n) :
    toepPlus n T i j = padToeplitz T (e n i) (e n j) := by
  change _ = padToeplitz T (ZMod.finEquiv (2*n-1) i) (ZMod.finEquiv (2*n-1) j)
  by_cases a : i.val < n <;> by_cases b : j.val < n <;>
    simp [toepPlus,padToeplitz,zval,a,b]

private noncomputable def encode (x : Dom n) : Block n :=
  fun a b => if a.1 = b.1 then (x (e n a.1)).1 a.2 b.2 else 0

private theorem diag (x : Dom n) (k : F n) :
    (fun i j => encode x (k,i) (k,j)) = (x (e n k)).1 := by
  funext i j
  simp [encode]

private theorem encodeOK (x : Dom n) : encode x ∈ minTens n := by
  constructor
  · intro k l h i j
    simp [encode,h]
  · intro k
    rw [diag]
    intro i j a b h
    exact (x (e n k)).property i j a b (by omega)

private theorem encodeInj : Function.Injective (encode (n := n)) := by
  intro x y h
  funext g
  obtain ⟨k,rfl⟩ := (e n).surjective g
  apply Subtype.ext
  rw [← diag,← diag,h]

private theorem encodeOnto {Y : Block n} (h : Y ∈ minTens n) : ∃ x : Dom n, encode x = Y := by
  let t : F n → toeplitzSubmodule n := fun k =>
    ⟨(fun i j => Y (k,i) (k,j)), by
      intro i j a b v
      exact h.2 k i j a b (by omega)⟩
  refine ⟨fun g => t ((e n).symm g),?_⟩
  ext ⟨k,i⟩ ⟨l,j⟩
  by_cases v : k = l
  · subst l
    simp [encode,t]
  · simp [encode,v,h.1 k l v i j]

private theorem imagePhi (x : Dom n) (i j : F n) :
    phiMat n (encode x) i j = phiMap n x (out n i) (out n j) := by
  unfold phiMat
  change _ = (∑ k : Z n, step (1 : Z n) ^ k.val * padToeplitz (p := 2*n-1) (x k).1 *
      ((step (1 : Z n))⁻¹) ^ k.val : Matrix (Z n) (Z n) ℂ) (out n i) (out n j)
  rw [Matrix.sum_apply, Matrix.sum_apply, ← (e n).sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [diag,shiftMatch,reduceStep,reduceStep,padMatch,renum,renum]

private theorem phiB (n : ℕ) [NeZero (2*n-1)] :
    Function.Bijective (phiMap n) ↔ phiBijective n := by
  constructor
  · rintro ⟨inj,onto⟩
    constructor
    · intro X h Y k q
      obtain ⟨x,rfl⟩ := encodeOnto h
      obtain ⟨y,rfl⟩ := encodeOnto k
      apply congrArg encode
      apply inj
      ext a b
      obtain ⟨i,rfl⟩ := (out n).surjective a
      obtain ⟨j,rfl⟩ := (out n).surjective b
      rw [← imagePhi,← imagePhi,q]
    · intro M
      obtain ⟨x,h⟩ := onto (M.submatrix (out n).symm (out n).symm)
      refine ⟨encode x,encodeOK x,?_⟩
      ext i j
      rw [imagePhi,h]
      simp
  · rintro ⟨inj,onto⟩
    constructor
    · intro x y h
      apply encodeInj
      apply inj _ (encodeOK x) _ (encodeOK y)
      ext i j
      rw [imagePhi,imagePhi,h]
    · intro M
      obtain ⟨Y,h,q⟩ := onto (M.submatrix (out n) (out n))
      obtain ⟨x,rfl⟩ := encodeOnto h
      refine ⟨x,?_⟩
      ext a b
      obtain ⟨i,rfl⟩ := (out n).surjective a
      obtain ⟨j,rfl⟩ := (out n).surjective b
      rw [← imagePhi,q]
      rfl

variable {m : ℕ}

private noncomputable def full (X : Fin m → Fin m → Dom n) :
    Matrix (Fin m × Z n × Fin n) (Fin m × Z n × Fin n) ℂ :=
  fun a b => if a.2.1 = b.2.1 then (X a.1 b.1 a.2.1).1 a.2.2 b.2.2 else 0

private noncomputable def applied (X : Fin m → Fin m → Dom n) :
    Matrix (Fin m × Z n) (Fin m × Z n) ℂ :=
  fun a b => phiMap n (X a.1 b.1) a.2 b.2

private noncomputable def bundled (X : Fin m → Fin m → Dom n) :
    Matrix (Fin m × F n × Fin n) (Fin m × F n × Fin n) ℂ :=
  fun a b => encode (X a.1 b.1) a.2 b.2

private theorem inPos (X : Fin m → Fin m → Dom n) :
    cPosSemidef (bundled X) ↔ (full X).PosSemidef := by
  let d := (Equiv.refl (Fin m)).prodCongr ((e n).prodCongr (Equiv.refl (Fin n)))
  have v : bundled X = (full X).submatrix d d := by
    ext ⟨a,k,i⟩ ⟨b,l,j⟩
    simp [bundled,full,d,encode]
  rw [cpos,v,Matrix.posSemidef_submatrix_equiv]

private theorem outPos (X : Fin m → Fin m → Dom n) :
    cPosSemidef (phiAmpl n m (bundled X)) ↔ (applied X).PosSemidef := by
  let d := (Equiv.refl (Fin m)).prodCongr (out n)
  have v : phiAmpl n m (bundled X) = (applied X).submatrix d d := by
    ext ⟨a,i⟩ ⟨b,j⟩
    exact imagePhi (X a b) i j
  rw [cpos,v,Matrix.posSemidef_submatrix_equiv]

private theorem phiC (n : ℕ) [NeZero (2*n-1)] :
    (∀ (m : ℕ) (X : Fin m → Fin m → Dom n),
      (full X).PosSemidef → (applied X).PosSemidef) ↔ phiCompletelyPositive n := by
  constructor
  · intro h m Y hY yp
    choose X v using fun a b => encodeOnto (hY a b)
    have u : bundled X = Y := by
      ext ⟨a,i⟩ ⟨b,j⟩
      exact congrFun (congrFun (v a b) i) j
    rw [← u] at yp ⊢
    exact (outPos X).mpr (h m X ((inPos X).mp yp))
  · intro h m X xp
    exact (outPos X).mp (h m (bundled X) (fun a b => encodeOK (X a b)) ((inPos X).mpr xp))

theorem solution : Audit.A3048.claim_4 ↔ Audit.A3048s4.claim_1 := by
  constructor
  · intro h n hp
    letI : NeZero (2*n-1) := ⟨hp.ne_zero⟩
    exact ⟨(phiC n).mp (h n hp).2,(phiB n).mp (h n hp).1⟩
  · intro h n hp
    letI : NeZero (2*n-1) := ⟨hp.ne_zero⟩
    exact ⟨(phiB n).mpr (h n hp).2,(phiC n).mpr (h n hp).1⟩

end Sub.S3048s4
