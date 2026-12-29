import Audit.A10903
import Audit.A10903s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10980

open Audit.A10903 Matrix Real Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {m n r : ℕ}

private noncomputable def fDot (A B : RMat m n) : ℝ := ∑ i, ∑ j, A i j * B i j

private theorem rotProd {P Q : RMat r r} (p : rotM P) (q : rotM Q) : rotM (P*Q) := by
  unfold rotM
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P Q,
    p.1, Matrix.one_mul,q.1,Matrix.mul_assoc P Q, ← Matrix.mul_assoc Q Qᵀ,
    q.2,Matrix.one_mul,p.2]
  exact ⟨rfl,rfl⟩

private theorem rotateTrans {Q : RMat r r} (q : rotM Q) : rotM Qᵀ := by
  unfold rotM
  rw [transpose_transpose]
  exact ⟨q.2,q.1⟩

private theorem vSelf (X : RMat n r) (i : Fin n) : vSq (X i) = (X*Xᵀ) i i := by
  simp [vSq, Matrix.mul_apply,pow_two]

private noncomputable def rowIP (X Y : RMat n r) (i : Fin n) := ∑ j, X i j * Y i j

private theorem rowIP_change (X Y : RMat n r) {R : RMat r r} (p : rotM R) (i : Fin n) :
    rowIP (X*R) (Y*R) i = rowIP X Y i := by
  have s (A B : RMat n r) : rowIP A B i = (A*Bᵀ) i i := by
    simp only [rowIP, Matrix.mul_apply, transpose_apply]
  rw [s,s,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X R,p.2,Matrix.mul_one]

private theorem fSelf (X : RMat n r) : fSq X = fDot X X := by
  simp only [fSq,fDot,vSq,pow_two]

private theorem dotRight (X Y : RMat n r) {R : RMat r r} (p : rotM R) :
    fDot (X*R) (Y*R) = fDot X Y :=
  Finset.sum_congr rfl (fun i _ => rowIP_change X Y p i)

private theorem vSqNN (w : GridV n) : 0 ≤ vSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem fSqNN (X : RMat n r) : 0 ≤ fSq X :=
  Finset.sum_nonneg fun i _ => vSqNN (X i)

private theorem fLenSq (X : RMat n r) : (fLen X)^2 = fSq X :=
  Real.sq_sqrt (fSqNN X)

private theorem fLenNN (X : RMat n r) : 0 ≤ fLen X := Real.sqrt_nonneg _

private theorem dotTranspose (X Y : RMat n r) : fDot Xᵀ Yᵀ = fDot X Y := by
  simp only [fDot,transpose_apply]
  rw [Finset.sum_comm]

private theorem sqTranspose (X : RMat n r) : fSq Xᵀ = fSq X := by
  rw [fSelf,dotTranspose,← fSelf]

private theorem dotSumSq (X Y : RMat n r) :
    fSq (X-Y) = fSq X - 2*fDot X Y + fSq Y := by
  simp only [fSq,vSq,fDot,Matrix.sub_apply,sub_sq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]

private theorem sqDiag (x : GridV r) : fSq (diagonal x) = vSq x := by
  simp [fSq,vSq,diagonal_apply]

private theorem sqScale (X : RMat n r) (a : ℝ) : fSq (a • X) = a^2*fSq X := by
  simp only [fSq,vSq,Matrix.smul_apply,smul_eq_mul,mul_pow, ← Finset.mul_sum]

private theorem dotLeft (X Y : RMat r n) {R : RMat r r} (p : rotM R) :
    fDot (R*X) (R*Y) = fDot X Y := by
  rw [← dotTranspose,transpose_mul,transpose_mul,dotRight _ _ (rotateTrans p),dotTranspose]

private theorem halfDiff (t : ℝ) : cos t-1 = -1/2*(4*sin (t/2)^2) := by
  have q := Real.cos_two_mul' (t/2)
  rw [show (2:ℝ)*(t/2)=t by ring] at q
  linarith only [q,Real.sin_sq_add_cos_sq (t/2)]

private theorem dotTrace (X Y : RMat n r) : fDot X Y = (Xᵀ * Y).trace := by
  rw [fDot,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply,transpose_apply]

private theorem dotFlip (X Y : RMat n r) : fDot X Y = fDot Y X := by
  simp only [fDot, mul_comm]

private theorem dotL (X : RMat m r) (A : RMat r n) (Y : RMat m n) :
    fDot (X*A) Y = fDot A (Xᵀ*Y) := by
  rw [dotTrace,dotTrace,transpose_mul,Matrix.mul_assoc]

private theorem dotR (X : RMat m r) (A : RMat r n) (Y : RMat m n) :
    fDot (X*A) Y = fDot X (Y*Aᵀ) := by
  rw [← dotTranspose,transpose_mul,dotL,← transpose_mul,dotTranspose]

private theorem dotWeight (X Y : RMat n r) (t : ℝ) :
    fDot (t • X) Y = t * fDot X Y := by
  simp only [fDot,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

private theorem frameSq {X : RMat n r} (h : frame X) : fSq X = (n:ℝ)*r := by
  rw [fSelf,dotTrace,h]
  simp

private theorem frameMult {X : RMat m r} (h : frame X) (A : RMat r n) :
    fSq (X*A) = m*fSq A := by
  rw [fSelf,dotL,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.one_mul,dotFlip,
    dotWeight,← fSelf]

private theorem projectionGram (X Y : RMat n r) :
    fDot (X*Xᵀ) (Y*Yᵀ) = fSq (Xᵀ*Y) := by
  rw [dotL,← Matrix.mul_assoc,dotFlip,dotR,transpose_transpose,← fSelf]

private theorem projectionDiff (X Y : RMat n r) (h : frame X) (k : frame Y) :
    fSq (X*Xᵀ-Y*Yᵀ) = 2*((n:ℝ)^2*r-fSq (Xᵀ*Y)) := by
  rw [dotSumSq,projectionGram,frameMult h,frameMult k,
    sqTranspose,sqTranspose,frameSq h,frameSq k]
  ring

private theorem unitRows {Q : RMat r r} (p : rotM Q) (i : Fin r) :
    vSq (Q i) = 1 := by
  rw [vSelf,p.2,Matrix.one_apply_eq]

private theorem rowCrossLe {A B : RMat r r} (p : rotM A) (q : rotM B)
    (i : Fin r) : (∑ j,A i j * B i j) ≤ 1 := by
  have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (B i)
  change _ ≤ vSq (A i)*vSq (B i) at s
  rw [unitRows p,unitRows q] at s
  nlinarith only [s,sq_nonneg ((∑ j,A i j * B i j)-1)]

private theorem rotFrame {X : RMat n r} (h : frame X) {P : RMat r r} (p : rotM P) :
    frame (X*P) := by
  unfold frame
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,h,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,p.1]

private theorem principalCross {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) (A B : RMat r r) :
    fDot (X*A) (Y*B) =
      n * ∑ i, cos (w i) * ∑ j, (Pᵀ*A) i j * (Qᵀ*B) i j := by
  rw [dotL,← Matrix.mul_assoc,e,makeM,Matrix.smul_mul,dotFlip,dotWeight,dotFlip,
    Matrix.mul_assoc P _ Qᵀ,Matrix.mul_assoc,Matrix.mul_assoc (diagonal _),
    dotFlip,dotL,dotFlip]
  apply congrArg
  rw [fDot]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul]
  ring

private theorem chordShort {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (h : frame X) (k : frame Y) (p : rotM P) (q : rotM Q)
    (b : ∀ j, -(π/2) ≤ w j ∧ w j ≤ π/2)
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) :
    IsLeast (chords X Y) (fLen (X*P - Y*Q)) ∧
    fSq (X*P-Y*Q) = n * ∑ i,(2*sin (w i/2))^2 := by
  have same : fDot (X*P) (Y*Q)=n*∑ i,cos (w i) := by
    rw [principalCross e P Q,p.1,q.1]
    simp [Matrix.one_apply]
  have min : IsLeast (chords X Y) (fLen (X*P - Y*Q)) := by
    refine ⟨⟨P,Q,p,q,rfl⟩,?_⟩
    rintro z ⟨A,B,a,c,rfl⟩
    apply Real.sqrt_le_sqrt
    rw [dotSumSq,dotSumSq,frameSq (rotFrame h p),frameSq (rotFrame k q),
      frameSq (rotFrame h a),frameSq (rotFrame k c),same,principalCross e A B]
    have le : (∑ i, cos (w i) * ∑ j, (Pᵀ*A) i j * (Qᵀ*B) i j) ≤ ∑ i, cos (w i) := by
      refine Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right
        (Real.cos_nonneg_of_mem_Icc (b i)) ?_)
      exact rowCrossLe (rotProd (rotateTrans p) a) (rotProd (rotateTrans q) c) i
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  refine ⟨min,?_⟩
  have eq : (∑ i, (2*sin (w i/2))^2) = ∑ i, (2-2*cos (w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    linarith only [halfDiff (w i)]
  rw [dotSumSq,frameSq (rotFrame h p),frameSq (rotFrame k q),same,eq,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

private theorem projAngle {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (a : 0<n) (h : frame X) (k : frame Y) (p : rotM P) (q : rotM Q)
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) :
    dProj X Y ^ 2 = ∑ i, (sin (w i))^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast a
  have e1 : fSq (makeM P (fun j => cos (w j)) Q) = ∑ i, cos (w i)^2 := by
    rw [makeM,fSelf,dotRight _ _ (rotateTrans q),dotLeft _ _ p,← fSelf,sqDiag]; rfl
  have e2 : (∑ i, sin (w i)^2) + (∑ i, cos (w i)^2) = (r:ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp only [Real.sin_sq_add_cos_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [dProj,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),fLenSq,
    projectionDiff X Y h k,e,sqScale,e1]
  field_simp
  linarith only [e2]

private theorem readAngles {X Y : RMat n r} {w : GridV r}
    (a : 0 < n) (h : frame X) (k : frame Y) (hw : principal X Y w) :
    dChord X Y = √(∑ i, (2*sin (w i/2))^2) ∧ dProj X Y = √(∑ i, (sin (w i))^2) := by
  obtain ⟨b,P,Q,p,q,e⟩ := hw
  obtain ⟨t,u⟩ := chordShort h k p q b e
  have eq : dChord X Y ^ 2 = ∑ i, (2*sin (w i/2))^2 := by
    have np : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt a
    rw [dChord,t.csInf_eq,div_pow,fLenSq,u,Real.sq_sqrt (Nat.cast_nonneg _),
      mul_div_cancel_left₀ _ np]
  have c₀ : 0 ≤ dChord X Y := by
    rw [dChord,t.csInf_eq]
    exact div_nonneg (fLenNN _) (Real.sqrt_nonneg _)
  have p₀ : 0 ≤ dProj X Y := div_nonneg (fLenNN _) (by positivity)
  rw [← eq,← projAngle a h k p q e,Real.sqrt_sq c₀,Real.sqrt_sq p₀]
  exact ⟨rfl,rfl⟩

private noncomputable def planes (a b : GridV r) : RMat (r+r) r :=
  Matrix.of (fun i j => Fin.append (fun k => if k = j then √((r:ℝ)+r) * a j else 0)
                                   (fun k => if k = j then √((r:ℝ)+r) * b j else 0) i)

private theorem innerPlanes (a b c d : GridV r) :
    (planes a b)ᵀ * planes c d =
      (↑(r+r:ℕ):ℝ) • diagonal (fun i => a i * c i + b i * d i) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_add]
  simp only [Matrix.transpose_apply,planes,Matrix.of_apply,Fin.append_left,Fin.append_right,
    Matrix.smul_apply,smul_eq_mul, Matrix.diagonal_apply,Nat.cast_add]
  have eq : √((r:ℝ)+r)^2 = (r:ℝ)+r := Real.sq_sqrt (by positivity)
  by_cases e : i = j
  · subst j
    simp only [ite_true,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ]
    linear_combination (a i * c i + b i * d i) * eq
  · simp [ite_mul,e,Ne.symm e]

private theorem realize (w : GridV r) (hw : ∀ j, w j ∈ Set.Icc (-(π/2)) (π/2)) :
    ∃ X Y : RMat (r+r) r, frame X ∧ frame Y ∧ principal X Y w := by
  let c := fun i => Real.cos (w i)
  let s := fun i => Real.sin (w i)
  refine ⟨planes (fun _ => 1) (fun _ => 0), planes c s,?_,?_,hw,1,1,
    by simp [rotM],by simp [rotM],?_⟩
  · simp [frame,innerPlanes]
  · have h : (fun i => c i*c i + s i*s i) = (fun _ => 1) := by
      funext i
      simp only [c,s,← sq,Real.cos_sq_add_sin_sq]
    rw [frame,innerPlanes,h,diagonal_one]
  · simp [makeM,innerPlanes,c]

theorem solution : Audit.A10903.claim_10 ↔ Audit.A10903s10.claim_1 := by
  constructor
  · intro h r w hw
    by_cases hr : r = 0
    · subst r
      simp
    obtain ⟨X,Y,hx,hy,hp⟩ := realize w hw
    have hn : 0 < r+r := by omega
    have e := h (r+r) r X Y w hn (Nat.pos_of_ne_zero hr) (by omega) hx hy hp
    obtain ⟨a,b⟩ := readAngles hn hx hy hp
    rw [a,b] at e
    exact e
  · intro h n r X Y w hn _ _ hx hy hp
    obtain ⟨a,b⟩ := readAngles hn hx hy hp
    rw [a,b]
    exact h r w hp.1

end Sub.S10980
