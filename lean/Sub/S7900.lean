import Mathlib
import Audit.A1681

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7900

open Audit.A1681

open Matrix
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

-- Pair off the two orders of each off-diagonal entry.
theorem symmetric_even (f : Fin n → Fin n → ℤ)
    (sym : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0) :
    Even (∑ i, ∑ j, f i j) := by
  let g := fun i j => if i < j then f i j else 0
  have split (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with a|a|a
    · simp [g,a,a.not_gt]
    · subst j; simp [g,diag]
    simp [g,a,a.not_gt,sym i j]
  refine ⟨∑ i, ∑ j, g i j,?_⟩
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => split i j

theorem parity_trace (k : ℕ) : Even (G.adjMatrix ℤ ^ (k+1)).trace := by
  rw [pow_succ',Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply symmetric_even
  · intro i j
    rw [(G.isSymm_adjMatrix (α := ℤ)).apply i j,
      ((G.isSymm_adjMatrix (α := ℤ)).pow k).apply i j]
  intro i
  simp

-- Lemma 3.2. The total number of walks of positive length is even.
theorem prove_claim_9 : Audit.A1681.claim_9 := by
  intro n _ G dg l hl
  cases l with
  | zero => omega
  | succ k =>
    let M := G.adjMatrix ℤ ^ (k+1)
    have h : M.IsSymm := G.isSymm_adjMatrix.pow _
    have off : Even (∑ i, ∑ j, (M i j - if j=i then M i i else 0)) := by
      apply symmetric_even
      · intro i j
        by_cases e : i = j
        · subst j; rfl
        simp [e,Ne.symm e,h.apply i j]
      intro i; simp
    have diag : Even M.trace := parity_trace G k
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at off
    have t := off.add diag
    change Even ((∑ i, ∑ j, M i j) - (∑ i, M i i) + (∑ i, M i i)) at t
    rw [sub_add_cancel] at t
    simpa [dotProduct,Matrix.mulVec,M] using t

theorem gram_moment (i j : Fin n) :
    ((walkMatrix G)ᵀ * walkMatrix G) i j =
      (fun _ => (1:ℤ)) ⬝ᵥ G.adjMatrix ℤ ^ (i.val+j.val) *ᵥ (fun _ => 1) := by
  let u := fun _ : Fin n => (1:ℤ)
  let A := G.adjMatrix ℤ
  change (A^i.val *ᵥ u) ⬝ᵥ (A^j.val *ᵥ u) = u ⬝ᵥ (A^(i.val+j.val) *ᵥ u)
  rw [pow_add,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec u (A^i.val),← Matrix.mulVec_transpose,
    Matrix.transpose_pow,show Aᵀ = A from G.isSymm_adjMatrix]

theorem gram_even (hn : 1 ≤ n) (i j : Fin n) (h : Even n ∨ i.val+j.val ≠ 0) :
    Even (((walkMatrix G)ᵀ * walkMatrix G) i j) := by
  rw [gram_moment]
  by_cases zero : i.val+j.val = 0
  · have even := h.resolve_right (not_not.mpr zero)
    rw [zero,pow_zero,one_mulVec]
    simpa [dotProduct] using even
  exact prove_claim_9 n hn G _ (by omega)

noncomputable def binaryW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (walkMatrix G).map (Int.castRingHom (ZMod 2))

theorem gram_zero (hn : 1 ≤ n) (i j : Fin n) (h : Even n ∨ i.val+j.val ≠ 0) :
    ((binaryW G)ᵀ * binaryW G) i j = 0 := by
  let f := Int.castRingHom (ZMod 2)
  have e : (binaryW G)ᵀ * binaryW G = f.mapMatrix ((walkMatrix G)ᵀ * walkMatrix G) := by
    rw [map_mul]; rfl
  rw [e]
  change (((walkMatrix G)ᵀ * walkMatrix G) i j : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using even_iff_two_dvd.mp (gram_even G hn i j h)

-- Lemma 3.3. The binary Gram matrix has at most one nonzero entry.
theorem prove_claim_10 : Audit.A1681.claim_10 := by
  intro n hn G dg
  let W := binaryW G
  let z : Fin n := ⟨0,hn⟩
  let P := Wᵀ * W
  have e : P = vecMulVec (fun i => P i z) (fun j => if j=z then 1 else 0) := by
    ext i j
    rw [vecMulVec_apply]
    by_cases t : j = z
    · simp [t]
    have h : j.val ≠ 0 := fun e => t (Fin.ext e)
    simp [t,P,W,gram_zero G hn i j (Or.inr (by omega))]
  have b : P.rank ≤ 1 := e ▸ rank_vecMulVec_le _ _
  have r := rank_mul_ge Wᵀ W
  rw [rank_transpose,Fintype.card_fin] at r
  change W.rank + W.rank ≤ P.rank + n at r
  change W.rank ≤ (n+1)/2
  omega

-- Lemma 3.6. The chosen column space lies in the kernel and has its full dimension.
theorem prove_claim_13 : Audit.A1681.claim_13 := by
  intro n hn G dg _ rk cols _ avoid indep
  let W := binaryW G
  have spanKer :
      Submodule.span (ZMod 2) (Set.range fun j : Fin (n/2) => (fun i => W i (cols j))) ≤
        LinearMap.ker Wᵀ.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change (Wᵀ * W) i (cols j) = 0
    apply gram_zero _ hn
    rcases Nat.even_or_odd n with h|h
    · exact Or.inl h
    have t : (cols j).val ≠ 0 := fun e => avoid h j (Fin.ext e)
    exact Or.inr (by omega)
  apply Submodule.eq_of_le_of_finrank_le spanKer
  have dim := LinearMap.finrank_range_add_finrank_ker Wᵀ.mulVecLin
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  change (Wᵀ).rank + _ = n at dim
  rw [rank_transpose] at dim
  change W.rank = (n+1)/2 at rk
  have rr : LinearIndependent (ZMod 2)
      (fun j : Fin (n/2) => (fun i => W i (cols j))) := indep
  rw [finrank_span_eq_card rr,Fintype.card_fin]
  omega

theorem even_columns (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n))
    (h : ∀ i j, j ∈ S → Even (M i j)) : (2:ℤ)^S.card ∣ M.det := by
  let c := fun j => if j ∈ S then (2:ℤ) else 1
  have div (i j) : c j ∣ M i j := by
    by_cases a : j ∈ S
    · simpa [c,a] using even_iff_two_dvd.mp (h i j a)
    simp [c,a]
  choose p hp using div
  let N : Matrix (Fin n) (Fin n) ℤ := Matrix.of p
  have eq : M = Matrix.of (fun i j => c j * N i j) := by
    ext i j
    exact hp i j
  have e : ∏ i, c i = (2:ℤ)^S.card := by
    simp [c,Finset.prod_ite_mem]
  rw [eq,Matrix.det_mul_row c N,e]
  exact dvd_mul_right _ _

-- Lemma 3.4. Extract a factor two from every required column of WᵀW and
-- then use det(WᵀW) = det(W)².
theorem prove_claim_11 : Audit.A1681.claim_11 := by
  intro n hn G dg _
  rw [← Int.pow_dvd_pow_iff (by decide : 2 ≠ 0),← pow_mul,pow_two,
    ← Matrix.det_transpose (walkMatrix G)]
  let W := walkMatrix G
  have eq : Wᵀ.det * Wᵀ.det = (Wᵀ * W).det := by rw [Matrix.det_mul,Matrix.det_transpose]
  rw [eq]
  rcases Nat.even_or_odd n with even|odd
  · have p := even_columns (Wᵀ * W) Finset.univ
      (fun i j _ => gram_even G hn i j (Or.inl even))
    rw [Finset.card_univ,Fintype.card_fin] at p
    rw [Nat.even_iff] at even
    rw [show n/2*2 = n by omega]
    exact p
  let z : Fin n := ⟨0,hn⟩
  have e (i j : Fin n) (m : j ∈ Finset.univ.erase z) : Even ((Wᵀ * W) i j) := by
    have h : j.val ≠ 0 := fun t => (Finset.mem_erase.mp m).1 (Fin.ext t)
    exact gram_even G hn i j (Or.inr (by omega))
  have p := even_columns _ _ e
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at p
  rw [Nat.odd_iff] at odd
  rw [show n/2*2 = n-1 by omega]
  exact p

abbrev IntMat (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

def IntegralEq (M N : IntMat n) : Prop :=
  ∃ U V : IntMat n, IsUnit U ∧ IsUnit V ∧ N = U*M*V

theorem eq_refl (M : IntMat n) : IntegralEq M M :=
  ⟨1,1,isUnit_one,isUnit_one,by simp⟩

theorem eq_trans {M N P : IntMat n} (e : IntegralEq M N) (f : IntegralEq N P) :
    IntegralEq M P := by
  obtain ⟨U,V,u,v,rfl⟩ := e
  obtain ⟨R,S,r,s,rfl⟩ := f
  exact ⟨R*U,V*S,r.mul u,v.mul s,by simp [Matrix.mul_assoc]⟩

theorem eq_symm {M N : IntMat n} (e : IntegralEq M N) : IntegralEq N M := by
  obtain ⟨U,V,u,v,rfl⟩ := e
  obtain ⟨u,rfl⟩ := u
  obtain ⟨v,rfl⟩ := v
  refine ⟨↑u⁻¹,↑v⁻¹,u⁻¹.isUnit,v⁻¹.isUnit,?_⟩
  simp [← Matrix.mul_assoc]

theorem eq_tr {M N : IntMat n} (e : IntegralEq M N) : IntegralEq Mᵀ Nᵀ := by
  obtain ⟨U,V,u,v,rfl⟩ := e
  have t {Q : IntMat n} (h : IsUnit Q) : IsUnit Qᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
  exact ⟨Vᵀ,Uᵀ,t v,t u,by simp [Matrix.mul_assoc]⟩

theorem eq_nonsing {M N : IntMat n} (e : IntegralEq M N) (h : M.det ≠ 0) : N.det ≠ 0 := by
  obtain ⟨U,V,u,v,rfl⟩ := e
  rw [Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero h)
    ((Matrix.isUnit_iff_isUnit_det _).mp v).ne_zero

theorem eq_permute (M : IntMat n) (s t : Equiv.Perm (Fin n)) :
    IntegralEq M (M.submatrix s t) := by
  let U : IntMat n := Matrix.of fun i j => if s i = j then 1 else 0
  let V : IntMat n := Matrix.of fun i j => if i = t j then 1 else 0
  have u : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [U,Matrix.one_apply]
  have v : Vᵀ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [V,Matrix.one_apply,eq_comm]
  refine ⟨U,V,⟨⟨U,Uᵀ,u,mul_eq_one_comm.mp u⟩,rfl⟩,
      ⟨⟨V,Vᵀ,mul_eq_one_comm.mp v,v⟩,rfl⟩,?_⟩
  ext i j
  simp [U,V,Matrix.mul_apply]

-- Positive pivot chosen minimal over all integral changes of the two bases.
theorem least_entry (M : IntMat (n+1)) (h : M.det ≠ 0) :
    ∃ N, IntegralEq M N ∧ 0 < N 0 0 ∧
      ∀ B, IntegralEq M B → ∀ i j, 0 < B i j → N 0 0 ≤ B i j := by
  have ex : ∃ t : ℕ, 0 < t ∧ ∃ B, IntegralEq M B ∧ ∃ i j, B i j = t := by
    have nz : M ≠ 0 := by intro z; simp [z] at h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
    change M i j ≠ 0 at hj
    rcases lt_or_gt_of_ne hj with l|r
    · have neg : IntegralEq M (-M) := ⟨-1,1,isUnit_one.neg,isUnit_one,by simp⟩
      exact ⟨(-M i j).toNat,by omega,-M,neg,i,j,by rw [Matrix.neg_apply]; omega⟩
    exact ⟨(M i j).toNat,by omega,M,eq_refl _,i,j,by omega⟩
  obtain ⟨p,N,s,i,j,e⟩ := Nat.find_spec ex
  let X := N.submatrix (Equiv.swap 0 i) (Equiv.swap 0 j)
  have t : X 0 0 = Nat.find ex := by simp [X,e]
  refine ⟨X,eq_trans s (eq_permute N _ _),by omega,?_⟩
  intro B equiv a b pos
  have le := Nat.find_min' ex (m := (B a b).toNat) ⟨by omega,B,equiv,a,b,by omega⟩
  omega

def SmallestPivot (M : IntMat (n+1)) : Prop :=
  0 < M 0 0 ∧ ∀ B, IntegralEq M B → ∀ i j, 0 < B i j → M 0 0 ≤ B i j

theorem smaller_transport {M N : IntMat (n+1)} (m : SmallestPivot M)
    (e : IntegralEq M N) (z : N 0 0 = M 0 0) : SmallestPivot N := by
  unfold SmallestPivot
  rw [z]
  exact ⟨m.1,fun _ h => m.2 _ (eq_trans e h)⟩

theorem smallest_transpose {M : IntMat (n+1)} (m : SmallestPivot M) : SmallestPivot Mᵀ := by
  refine ⟨m.1,?_⟩
  intro B h i j p
  have t := eq_tr h
  rw [transpose_transpose] at t
  exact m.2 _ t j i p

-- Subtract integer multiples of the pivot column simultaneously. The
-- remainder in each entry of the first row must be zero by minimality.
theorem clear_first_row {M : IntMat (n+1)} (h : SmallestPivot M) :
    (∀ j, M 0 0 ∣ M 0 j) ∧
    ∃ B, IntegralEq M B ∧ (∀ i, B i 0 = M i 0) ∧ (∀ j, j ≠ 0 → B 0 j = 0) := by
  let q := fun j => if j = 0 then (0:ℤ) else M 0 j / M 0 0
  let F := vecMulVec (Pi.single (0 : Fin (n+1)) (1:ℤ)) q
  have nilp : F*F = 0 := by
    unfold F
    rw [Matrix.vecMulVec_mul_vecMulVec,dotProduct_single_one,show q 0 = 0 by simp [q],
        zero_smul,Matrix.vecMulVec_zero]
  have inv : (1-F)*(1+F) = 1 := by
    rw [sub_mul,Matrix.one_mul,mul_add,Matrix.mul_one,nilp]
    abel
  have unit : IsUnit (1-F) := ⟨⟨_,1+F,inv,mul_eq_one_comm.mp inv⟩,rfl⟩
  let B := M * (1-F)
  have equiv : IntegralEq M B := ⟨1,1-F,isUnit_one,unit,by rw [Matrix.one_mul]⟩
  have action (i j) : B i j = M i j - M i 0 * q j := by
    unfold B F
    rw [mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.mulVec_single_one]
    rfl
  have rem (j) (ne : j ≠ 0) : B 0 j = M 0 j % M 0 0 := by
    rw [action,Int.emod_def,show q j = M 0 j / M 0 0 by simp [q,ne]]
  have vanish (j) (ne : j ≠ 0) : B 0 j = 0 := by
    have nonneg : 0 ≤ B 0 j := (rem j ne).symm ▸ Int.emod_nonneg _ h.1.ne'
    rcases nonneg.eq_or_lt with e|e
    · exact e.symm
    exact ((Int.emod_lt_of_pos (M 0 j) h.1).not_ge
      ((h.2 B equiv 0 j e).trans (rem j ne).le)).elim
  refine ⟨?_,B,equiv,fun i => by simp [action,q],vanish⟩
  intro j
  by_cases e : j = 0
  · simp [e]
  exact Int.dvd_iff_emod_eq_zero.mpr ((rem j e).symm.trans (vanish j e))

theorem isolate_pivot (M : IntMat (n+1)) (nz : M.det ≠ 0) :
    ∃ B, IntegralEq M B ∧ 0 < B 0 0 ∧
      (∀ i, i ≠ 0 → B i 0 = 0) ∧ (∀ j, j ≠ 0 → B 0 j = 0) ∧ ∀ i j, B 0 0 ∣ B i j := by
  obtain ⟨A,e,pos,min⟩ := least_entry M nz
  have m : SmallestPivot A := ⟨pos,fun B p => min B (eq_trans e p)⟩
  obtain ⟨D,f,col,row⟩ := (clear_first_row m).2
  have md := smaller_transport m f (col 0)
  obtain ⟨E,g,col',row'⟩ := (clear_first_row (smallest_transpose md)).2
  have g' := eq_tr g
  rw [transpose_transpose] at g'
  have me := smaller_transport md g' (col' 0)
  let B := Eᵀ
  have z (j) (ne : j ≠ 0) : B 0 j = 0 := (col' j).trans (row j ne)
  refine ⟨B,eq_trans (eq_trans e f) g',me.1,row',z,?_⟩
  intro i j
  by_cases eq : i = 0
  · subst i; exact (clear_first_row me).1 j
  let F := Matrix.transvection 0 i (1:ℤ)
  have u : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transvection_of_ne _ _ (Ne.symm eq)]
    exact isUnit_one
  have op : IntegralEq B (F*B) := ⟨_,_,u,isUnit_one,by simp⟩
  have a : (F*B) 0 0 = B 0 0 := by
    rw [show F = Matrix.transvection 0 i (1:ℤ) from rfl,Matrix.transvection_mul_apply_same,
      show B i 0 = 0 from row' i eq,mul_zero,add_zero]
  have d := (clear_first_row (smaller_transport me op a)).1 j
  rw [a,show F = Matrix.transvection 0 i (1:ℤ) from rfl,Matrix.transvection_mul_apply_same,one_mul] at d
  exact (dvd_add_right ((clear_first_row me).1 j)).mp d

def border (a : ℤ) (B : IntMat n) : IntMat (n+1) :=
  Matrix.of (Fin.cases (Fin.cases a (fun _ => 0)) (fun i => Fin.cases 0 (fun j => B i j)))

theorem border_mul (a b : ℤ) (M N : IntMat n) :
    border a M * border b N = border (a*b) (M*N) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    rw [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [border,Matrix.mul_apply]

theorem det_border (a : ℤ) (B : IntMat n) : (border a B).det = a * B.det := by
  have sub : (border a B).submatrix Fin.succ Fin.succ = B := by
    ext i j; simp [border]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove_zero,sub]
  simp [border]

theorem lift_equiv (a : ℤ) {M N : IntMat n} (h : IntegralEq M N) :
    IntegralEq (border a M) (border a N) := by
  have unit {Q : IntMat n} (u : IsUnit Q) : IsUnit (border 1 Q) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_border,one_mul,← Matrix.isUnit_iff_isUnit_det]
    exact u
  obtain ⟨U,V,p,q,rfl⟩ := h
  exact ⟨_,_,unit p,unit q,by rw [border_mul,border_mul,one_mul,mul_one]⟩

theorem entry_divides {M N : IntMat n} {a : ℤ} (q : IntegralEq M N)
    (h : ∀ i j, a ∣ M i j) : ∀ i j, a ∣ N i j := by
  obtain ⟨U,V,_,_,rfl⟩ := q
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  apply dvd_mul_of_dvd_left
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun z _ => dvd_mul_of_dvd_right (h z k) _

theorem smith_chain (M : IntMat n) (nz : M.det ≠ 0) :
    ∃ d : Fin n → ℤ, IntegralEq M (diagonal d) ∧
      (∀ i, 0 < d i) ∧ ∀ i j, i ≤ j → d i ∣ d j := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    rw [Subsingleton.elim (diagonal _) M]
    exact eq_refl _
  | succ n ih =>
    obtain ⟨P,e,pos,col,row,div⟩ := isolate_pivot M nz
    let a := P 0 0
    let B := P.submatrix Fin.succ Fin.succ
    have shape : P = border a B := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [border,a,B,Matrix.submatrix_apply,col,row]
    have ns := eq_nonsing e nz
    rw [shape,det_border] at ns
    obtain ⟨d,q,positive,chain⟩ := ih B (right_ne_zero_of_mul ns)
    have first (i) : a ∣ d i := by
      have t := entry_divides (a := a) q (fun u v => div u.succ v.succ) i i
      simpa using t
    let c : Fin (n+1) → ℤ := Fin.cases a d
    have diagonal_eq : diagonal c = border a (diagonal d) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [c,border,Matrix.diagonal_apply]
      intro z
      exact (Fin.succ_ne_zero _ z.symm).elim
    refine ⟨c,?_,?_,?_⟩
    · rw [diagonal_eq]
      exact eq_trans e (shape.symm ▸ lift_equiv a q)
    · intro i
      cases i using Fin.cases
      · exact pos
      · exact positive _
    intro i j le
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact dvd_refl _
    · exact first _
    · simp at le
    exact chain _ _ (Fin.succ_le_succ_iff.mp le)

-- Theorem 2.3. At each size the positive pivot divides the remaining block.
-- Later unimodular changes of basis preserve this divisibility.
theorem prove_claim_4 : Audit.A1681.claim_4 := by
  intro n _ M nz
  obtain ⟨d,q,p,chain⟩ := smith_chain M nz
  obtain ⟨U,V,u,v,e⟩ := eq_symm q
  refine ⟨d,U,V,Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp v),
    p,fun i h => chain _ _ (by simp [Fin.le_iff_val_le_val]),e⟩

theorem smith_binary_rank {M : IntMat n} {d : Fin n → ℤ}
    (equiv : IntegralEq M (diagonal d)) :
    rank2 M = Fintype.card {i : Fin n // (d i : ZMod 2) ≠ 0} := by
  let f := Int.castRingHom (ZMod 2)
  obtain ⟨U,V,u,v,e⟩ := equiv
  have unit {B : IntMat n} (h : IsUnit B) : IsUnit (f.mapMatrix B).det := by
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).map f
  have a : f.mapMatrix (diagonal d) = diagonal (fun i => (d i : ZMod 2)) :=
    Matrix.diagonal_map (f := f) (map_zero _)
  have t := congrArg (fun B => (f.mapMatrix B).rank) e
  simp only [a,map_mul,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit v),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (unit u),Matrix.rank_diagonal] at t
  exact t.symm

theorem smith_product {M : IntMat n} {d : Fin n → ℤ}
    (equiv : IntegralEq M (diagonal d)) (p : ∀ i, 0 < d i) :
    ∏ i, d i = |M.det| := by
  obtain ⟨U,V,u,v,e⟩ := equiv
  have hu := Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have hv := Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp v)
  have h := congrArg (fun B => |B.det|) e
  simp only [Matrix.det_diagonal,Matrix.det_mul,abs_mul,hu,hv,mul_one,one_mul,
    abs_of_pos (Finset.prod_pos (s := Finset.univ) fun i _ => p i)] at h
  exact h

theorem has_twos {d : Fin n → ℤ} (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (rk : Fintype.card {i : Fin n // (d i : ZMod 2) ≠ 0} ≤ (n+1)/2)
    (j : Fin n) (big : (n+1)/2 ≤ j.val) : (2:ℤ) ∣ d j := by
  by_contra bad
  let f : Fin (j.val+1) → {i : Fin n // (d i : ZMod 2) ≠ 0} := fun u =>
    ⟨⟨u.val,by omega⟩,by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro a
      apply bad
      exact dvd_trans (by simpa using a) (chain _ j (by simp [Fin.le_iff_val_le_val]; omega))⟩
  have inj : Function.Injective f := by
    intro i k eq
    exact Fin.ext (congrArg (fun z => z.val.val) eq)
  have t := (Fintype.card_le_of_injective f inj).trans rk
  rw [Fintype.card_fin] at t
  omega

theorem factors_twos {d : Fin n → ℤ} {b : ℤ}
    (positive : ∀ i, 0 < d i) (ev : ∀ j : Fin n, (n+1)/2 ≤ j.val → 2 ∣ d j)
    (eq : ∏ i, d i = (2:ℤ)^(n/2)*b) :
    ∃ t : Fin n → ℤ, (∀ i, d i = (if (n+1)/2 ≤ i.val then 2 else 1)*t i) ∧
      (∀ i, 0 < t i) ∧ ∏ i, t i = b := by
  let c := (n+1)/2
  let u := fun i : Fin n => if c ≤ i.val then (2:ℤ) else 1
  have div (i) : u i ∣ d i := by
    by_cases a : c ≤ i.val
    · simpa [u,a] using ev i a
    simp [u,a]
  choose t ht using div
  let s := Finset.univ.filter (fun i : Fin n => i.val < c)
  have card : s.card = c := by
    have p : c ≤ n := by unfold c; omega
    calc
      s.card = (Finset.univ : Finset (Fin c)).card := by
        apply Finset.card_bij (fun i m => (⟨i.val,(Finset.mem_filter.mp m).2⟩ : Fin c))
        · simp
        · exact fun a _ b _ e => Fin.ext (congrArg (@Fin.val c) e)
        intro i _
        exact ⟨⟨i.val,by omega⟩,by simp,rfl⟩
      _ = c := by simp
  have prod : ∏ i, u i = (2:ℤ)^(n/2) := by
    have f : u = fun i => if i ∈ sᶜ then 2 else 1 := by
      funext i; simp [u,s]
    have j : sᶜ.card = n/2 := by
      rw [Finset.card_compl,Fintype.card_fin,card]; unfold c; omega
    rw [f,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const,j]
  refine ⟨t,ht,?_,?_⟩
  · intro i
    have h := positive i
    rw [ht i] at h
    unfold u at h
    split at h <;> omega
  simp_rw [ht] at eq
  rw [Finset.prod_mul_distrib,prod] at eq
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^(n/2) ≠ 0) eq

theorem small_units {d t : Fin n → ℤ} {b : ℤ}
    (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (factor : ∀ i, d i = (if (n+1)/2 ≤ i.val then 2 else 1) * t i)
    (positive : ∀ i, 0 < t i) (product : ∏ i, t i = b) (odd : ¬ 2 ∣ b)
    (sf : Squarefree b) (i : Fin n) (hi : i.val + 1 < n) : t i = 1 := by
  let j := (⟨i.val+1,hi⟩ : Fin n)
  have ij : i ≤ j := by simp [Fin.le_iff_val_le_val,j]
  have tdiv : t i ∣ 2 * t j := by
    have q := chain i j ij
    rw [factor i,factor j] at q
    have w := dvd_trans (dvd_mul_left _ _) q
    by_cases big : (n+1)/2 ≤ j.val
    · simpa [big] using w
    simp [big] at w
    exact dvd_mul_of_dvd_right w 2
  have pair : t i * t j ∣ b := by
    rw [← product,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
      ⟨by simp [j,Fin.ext_iff],Finset.mem_univ _⟩))
  have sq : t i * t i ∣ 2*b :=
    (mul_dvd_mul_left _ tdiv).trans (by rw [mul_left_comm]; exact mul_dvd_mul_left _ pair)
  have good : Squarefree (2*b) := squarefree_mul_iff.mpr
    ⟨(Int.prime_two.irreducible.coprime_iff_not_dvd.mpr odd).isRelPrime,
      Int.prime_two.irreducible.squarefree,sf⟩
  have e := Int.isUnit_iff.mp (good (t i) sq)
  have := positive i
  omega

theorem first_rank {d : Fin n → ℤ} (low : ∀ i, i.val < (n+1)/2 → d i = 1) :
    (n+1)/2 ≤ Fintype.card {i : Fin n // (d i : ZMod 2) ≠ 0} := by
  let f : Fin ((n+1)/2) → {i : Fin n // (d i : ZMod 2) ≠ 0} :=
    fun i => ⟨⟨i.val,by omega⟩,by rw [low _ i.isLt]; norm_num⟩
  have inj : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun z => z.val.val) h)
  simpa using Fintype.card_le_of_injective f inj

-- Lemma 3.5. Strip one factor 2 from the later invariant factors.
-- Divisibility and squarefreeness force every remaining factor but the last to be 1.
theorem prove_claim_12 : Audit.A1681.claim_12 := by
  intro n hn G dg family
  obtain ⟨nz,b,odd,sf,eq⟩ := family
  obtain ⟨d,e,pos,chain⟩ := smith_chain (walkMatrix G) nz
  have form : isSNF (walkMatrix G) d := by
    obtain ⟨U,V,u,v,p⟩ := eq_symm e
    exact ⟨U,V,Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp u),
      Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp v),pos,
      fun i _ => chain _ _ (by simp [Fin.le_iff_val_le_val]),p⟩
  have rank := prove_claim_10 n hn G
  rw [smith_binary_rank e] at rank ⊢
  have det : ∏ i, d i = (2:ℤ)^(n/2) * |b| := by
    rw [smith_product e pos,eq,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^(n/2))]
  have odd' : ¬ 2 ∣ |b| := fun t => odd (dvd_trans t (abs_dvd_self b))
  have sf' : Squarefree |b| := sf.squarefree_of_dvd (abs_dvd_self b)
  obtain ⟨t,fac,pt,prod⟩ := factors_twos pos (has_twos chain rank) det
  have small := small_units chain fac pt prod odd' sf'
  have low (i : Fin n) (hi : i.val < (n+1)/2) : d i = 1 := by
    by_cases h : i.val+1 < n
    · rw [fac,ite_eq_right hi.not_ge,one_mul,small i h]
    have one : n = 1 := by omega
    subst n
    have v := smith_product e pos
    simp [walkMatrix] at v
    simpa [Subsingleton.elim i 0] using v
  refine ⟨⟨|b|,d,abs_pos.mpr sf.ne_zero,odd',sf',form,?_⟩,rank.antisymm (first_rank low)⟩
  intro i
  refine ⟨low i,?_,?_⟩
  · intro q h
    rw [fac,ite_eq_left q,small i h,mul_one]
  intro large hi
  have last : t i = |b| := by
    rw [← prod]
    symm
    apply Finset.prod_eq_single
    · intro j _ ne; exact small j (by omega)
    simp
  rw [fac,ite_eq_left (by omega),last]

end Sub.S7900
