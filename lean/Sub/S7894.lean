import Mathlib
import Audit.A3908

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7894

open Audit.A3908 Filter Topology Finset Matrix
open scoped Classical Matrix

abbrev Point (N p : ℕ) := Fin (N*p+1) → ℝ
abbrev Idx (N p : ℕ) := Fin (N*p+1)
variable {N p E : ℕ} {u η : ℝ}

-- Each coordinate has two incident differences. At the two endpoints
-- the missing neighbor is zero. A block owns each of its incident edges.
noncomputable def left (x : Point N p) (i : Idx N p) :=
  ∑ j : Idx N p, if j.val+1=i.val then x j else 0
noncomputable def right (x : Point N p) (i : Idx N p) :=
  ∑ j : Idx N p, if i.val+1=j.val then x j else 0

theorem leftEq {i j : Idx N p} (h : j.val+1=i.val) (x : Point N p) :
    left x i = x j := by
  rw [left,sum_eq_single j]
  · exact ite_eq_left h
  · intro k _ ne
    exact ite_eq_right (by intro e;exact ne (Fin.ext (by omega)))
  · simp

theorem rightEq {i j : Idx N p} (h : i.val+1=j.val) (x : Point N p) :
    right x i = x j := by
  rw [right,sum_eq_single j]
  · exact ite_eq_left h
  · intro k _ ne
    exact ite_eq_right (by intro e;exact ne (Fin.ext (by omega)))
  · simp

theorem leftChoice (i : Idx N p) :
    (∀ x, left x i = 0) ∨ ∃ j, j.val+1=i.val ∧ ∀ x, left x i = x j := by
  by_cases h : i.val = 0
  · left;intro x; simp [left,h]
  · exact Or.inr ⟨⟨i.val-1,by omega⟩,by simp;omega,leftEq (by simp;omega)⟩

theorem rightChoice (i : Idx N p) :
    (∀ x, right x i = 0) ∨ ∃ j, i.val+1=j.val ∧ ∀ x, right x i = x j := by
  by_cases h : i.val = N*p
  · left;intro x; apply sum_eq_zero; intro j _; exact ite_eq_right (by omega)
  · exact Or.inr ⟨⟨i.val+1,by omega⟩,rfl,rightEq rfl⟩

def ownsL (k : Fin N) (i : Idx N p) :=
  (k.val*p < i.val ∧ i.val ≤ (k.val+1)*p) ∨ (k.val=0 ∧ i.val=0)
def ownsR (k : Fin N) (i : Idx N p) :=
  (k.val*p ≤ i.val ∧ i.val < (k.val+1)*p) ∨ (k.val+1=N ∧ i.val=N*p)

theorem blockEntry (hp : 1 < p) (k : Fin N) (i j : Idx N p) :
    blockA N p k i j =
      (if ownsL k i then (if i=j then 1 else 0) - (if j.val+1=i.val then 1 else 0) else 0) +
      (if ownsR k i then (if i=j then 1 else 0) - (if i.val+1=j.val then 1 else 0) else 0) := by
  have le : (k.val+1)*p ≤ N*p := Nat.mul_le_mul_right p k.isLt
  have lt : k.val*p < (k.val+1)*p := by rw [Nat.succ_mul];omega
  have at0 : k.val=0 → k.val*p=0 := by intro e;rw [e,zero_mul]
  have last : k.val+1=N → (k.val+1)*p=N*p := by intro e;rw [e]
  unfold blockA blockB ownsL ownsR
  by_cases h : i=j
  · subst j
    simp only [ite_true,Nat.succ_ne_self,ite_false,sub_zero]
    split_ifs <;> first | omega | norm_num
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [h,ite_false]
    split_ifs <;> first | omega | norm_num

theorem blockRow (hp : 1 < p) (k : Fin N) (i : Idx N p) (x : Point N p) :
    (blockA N p k *ᵥ x) i =
      (if ownsL k i then x i-left x i else 0) +
      (if ownsR k i then x i-right x i else 0) := by
  rw [Matrix.mulVec,dotProduct]
  simp only [blockEntry hp,add_mul,ite_mul,sub_mul,one_mul,zero_mul]
  rw [sum_add_distrib]
  by_cases hl : ownsL k i <;> by_cases hr : ownsR k i <;>
    simp [hl,hr,left,right,sum_sub_distrib]

theorem triEntry (i j : Idx N p) : triA (N*p+1) i j =
    (if i=j then 2 else 0) - (if j.val+1=i.val then 1 else 0) -
    (if i.val+1=j.val then 1 else 0) := by
  unfold triA
  split_ifs <;> first | omega | norm_num

theorem triRow (i : Idx N p) (x : Point N p) :
    (triA (N*p+1) *ᵥ x) i = 2*x i-left x i-right x i := by
  rw [Matrix.mulVec,dotProduct]
  simp_rw [triEntry,sub_mul,ite_mul,one_mul,zero_mul]
  simp [left,right,sum_sub_distrib]

theorem intervalOwner (hp : 1 < p) (j : ℕ) (lt : j < N*p) :
    ∃! k : Fin N, k.val*p ≤ j ∧ j < (k.val+1)*p := by
  have pos : 0 < p := by omega
  have inside (k : ℕ) : k*p ≤ j ∧ j < (k+1)*p ↔ j/p = k := by
    rw [←Nat.le_div_iff_mul_le pos,←Nat.div_lt_iff_lt_mul pos]
    omega
  exact ⟨⟨j/p,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩,(inside _).mpr rfl,
    fun k h => Fin.ext ((inside _).mp h).symm⟩

theorem allLeft (hn : 1<N) (hp : 1<p) (i : Idx N p) : ∃! k : Fin N, ownsL k i := by
  by_cases zero : i.val = 0
  · exact ⟨⟨0,by omega⟩,Or.inr ⟨rfl,zero⟩,fun k hk => Fin.ext (by
      dsimp;unfold ownsL at hk;omega)⟩
  obtain ⟨k,hk,uniq⟩ := intervalOwner (N:=N) hp (i.val-1) (by omega)
  exact ⟨k,Or.inl (by omega),fun j hj => uniq _ (by unfold ownsL at hj;omega)⟩

theorem allRight (hn : 1<N) (hp : 1<p) (i : Idx N p) : ∃! k : Fin N, ownsR k i := by
  by_cases last : i.val = N*p
  · refine ⟨⟨N-1,by omega⟩,Or.inr ⟨by dsimp;omega,last⟩,?_⟩
    intro k hk
    have le : (k.val+1)*p ≤ N*p := Nat.mul_le_mul_right p k.isLt
    unfold ownsR at hk
    exact Fin.ext (by dsimp;omega)
  obtain ⟨k,hk,uniq⟩ := intervalOwner (N:=N) hp i.val (by omega)
  exact ⟨k,Or.inl hk,fun j hj => uniq _ (hj.resolve_right (fun h => last h.2))⟩

theorem sumOne {P : Fin N → Prop} [DecidablePred P] (h : ∃! k, P k) (a : ℝ) :
    (∑ k, if P k then a else 0) = a := by
  obtain ⟨i,hi,uniq⟩ := h
  rw [sum_eq_single i]
  · exact ite_eq_left hi
  · exact fun j _ hji => ite_eq_right (fun hj => hji (uniq _ hj))
  · simp

theorem blockSum (hn : 1 < N) (hp : 1 < p) (x : Point N p) (i : Idx N p) :
    (∑ k : Fin N, (blockA N p k *ᵥ x) i) = (triA (N*p+1) *ᵥ x) i := by
  simp_rw [blockRow hp]
  rw [sum_add_distrib,sumOne (allLeft hn hp i),sumOne (allRight hn hp i),triRow]
  ring

noncomputable def localH (u : ℝ) (k : Fin N) (x : Point N p) :=
  (blockA N p k *ᵥ x) + u • x

noncomputable def gradAt (u : ℝ) (k : Fin N) (x : Point N p) :=
  localH u k x - (if k.val = 0 then rhs (N*p+1) else 0)

theorem stepGrad (k : Fin N) (x : Point N p) :
    quadStep N p u η k x = x - η • gradAt u k x := by
  funext i
  by_cases h : k.val=0 <;> simp [gradAt,localH,quadStep,h] <;> ring

theorem gradSub (k : Fin N) (x y : Point N p) :
    gradAt u k x - gradAt u k y = localH u k (x-y) := by
  simp only [gradAt,localH,mulVec_sub,smul_sub]
  abel

noncomputable def side (x : Point N p) (k : Fin N) (i : Idx N p) :=
  (if ownsL k i then left x i else x i) + (if ownsR k i then right x i else x i)

theorem coord (x : Point N p) (i : Idx N p) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x i

theorem sideBound (x : Point N p) (k : Fin N) (i : Idx N p) :
    |side x k i| ≤ 2*‖x‖ := by
  rw [side,two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · split
    · rcases leftChoice i with h|⟨j,_,h⟩
      · rw [h,abs_zero];exact norm_nonneg _
      · rw [h];exact coord _ _
    · exact coord _ _
  · split
    · rcases rightChoice i with h|⟨j,_,h⟩
      · rw [h,abs_zero];exact norm_nonneg _
      · rw [h];exact coord _ _
    · exact coord _ _

theorem localRow (hp : 1<p) (k : Fin N) (i : Idx N p) (x : Point N p) :
    localH u k x i = (2+u)*x i-side x k i := by
  simp only [localH,Pi.add_apply,Pi.smul_apply,smul_eq_mul,blockRow hp,side]
  split_ifs <;> ring

theorem rhoBound (hu : 0 < u) (he : 0 < η) (hs : η < 1/(2+u)) :
    0 ≤ 1-η*(2+u) ∧ 0 ≤ 1-η*u ∧ 1-η*u < 1 := by
  have le := (lt_div_iff₀ (by positivity : 0 < 2+u)).mp hs
  exact ⟨by linarith,by nlinarith,by nlinarith⟩

theorem oneContract (hp : 1<p) (hu : 0 < u) (he : 0<η) (hs : η < 1/(2+u))
    (k : Fin N) (x y : Point N p) :
    ‖quadStep N p u η k x - quadStep N p u η k y‖ ≤ (1-η*u)*‖x-y‖ := by
  obtain ⟨nn,np,_⟩ := rhoBound hu he hs
  rw [stepGrad,stepGrad,sub_sub_sub_comm,←smul_sub,gradSub]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg np (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,localRow hp,Real.norm_eq_abs]
  let z := x-y
  change |z i - η*((2+u)*z i-side z k i)| ≤ _
  rw [show z i - η*((2+u)*z i-side z k i) =
    (1-η*(2+u))*z i + η*side z k i by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg nn,abs_of_pos he]
  exact (add_le_add (mul_le_mul_of_nonneg_left (coord z i) nn)
    (mul_le_mul_of_nonneg_left (sideBound z k i) he.le)).trans_eq (by unfold z;ring)

theorem iterateBound (hp : 1<p) (hu : 0 < u) (he : 0<η) (hs : η < 1/(2+u))
    (k : Fin N) (x y : Point N p) (e : ℕ) :
    ‖(quadStep N p u η k)^[e] x - (quadStep N p u η k)^[e] y‖ ≤
      (1-η*u)^e * ‖x-y‖ := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (oneContract hp hu he hs _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (rhoBound hu he hs).2.1)

theorem roundLimit (hn : 1<N) (hp : 1<p) (hu : 0<u) (he : 0<η)
    (hs : η < 1/(2+u)) (e : ℕ) (pe : 0<e) :
    ∃ z, quadRound N p e u η z = z ∧
      ∀ x, Tendsto (fun t : ℕ => (quadRound N p e u η)^[t] x) atTop (𝓝 z) := by
  obtain ⟨_,nn,lt⟩ := rhoBound hu he hs
  have npos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  let C : NNReal := ⟨(1-η*u)^e,pow_nonneg nn _⟩
  have h : ContractingWith C (quadRound N p e u η) := by
    refine ⟨show (1-η*u)^e < (1:ℝ) from pow_lt_one₀ nn lt pe.ne',?_⟩
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    let d := (1-η*u)^e * ‖x-y‖
    change _ ≤ d
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ d from mul_nonneg C.coe_nonneg (norm_nonneg _))).mpr
    intro i
    simp only [Pi.sub_apply,quadRound,← mul_sub,←sum_sub_distrib,Real.norm_eq_abs]
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(N:ℝ))]
    have bd (k : Fin N) :
        |(quadStep N p u η k)^[e] x i - (quadStep N p u η k)^[e] y i| ≤ d :=
      (coord _ _).trans (iterateBound hp hu he hs k x y e)
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => bd k)) (by positivity))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,one_div_mul_cancel npos.ne',one_mul]
  exact ⟨_,h.fixedPoint_isFixedPt,h.tendsto_iterate_fixedPoint⟩

theorem gradSum (hn : 1 < N) (hp : 1 < p) (x : Point N p) (i : Idx N p) :
    (∑ k : Fin N, gradAt u k x i) =
      (triA (N*p+1) *ᵥ x) i + N*u*x i - rhs (N*p+1) i := by
  have base (k : Fin N) : gradAt u k x i =
      (blockA N p k *ᵥ x) i + u*x i - (if k.val = 0 then rhs (N*p+1) i else 0) := by
    simp [gradAt,localH,ite_apply]
  have uniq : ∃! k : Fin N, k.val=0 :=
    ⟨⟨0,by omega⟩,rfl,fun _ e => Fin.ext e⟩
  simp_rw [base]
  rw [sum_sub_distrib,sum_add_distrib,blockSum hn hp,sumOne uniq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_assoc]

def balanced (u : ℝ) (w : Point N p) :=
  ∀ i, (triA (N*p+1) *ᵥ w) i + N*u*w i = rhs (N*p+1) i

theorem fixedBalance (hn : 1<N) (hp : 1<p) (he : 0<η)
    {w : Point N p} (fix : quadRound N p 1 u η w = w) : balanced u w := by
  have npos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  intro i
  have eq := congrFun fix i
  simp only [quadRound,Function.iterate_one,stepGrad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    gradSum hn hp] at eq
  field_simp at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show η * ((triA (N*p+1) *ᵥ w) i + N*u*w i - rhs (N*p+1) i) = 0 by linarith)).resolve_left he.ne')

theorem transfer (x y : Point N p) :
    (∑ i, left x i * y i) = ∑ i, x i * right y i := by
  simp only [left,right,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]

theorem leftSquare (x : Point N p) :
    ∑ i, (left x i)^2 ≤ ∑ i, (x i)^2 := by
  let y := fun i => x i ^ 2
  have h (i) : (left x i)^2 = left y i := by
    rcases leftChoice i with e|⟨j,_,e⟩
    · simp [e]
    · rw [e,e]
  have le (i : Idx N p) : right (fun _ => 1) i ≤ 1 := by
    rcases rightChoice i with e|⟨j,_,e⟩ <;> rw [e] <;> norm_num
  calc
    _ = ∑ i, left y i * (1:ℝ) := by simp [h]
    _ ≤ _ := by
      rw [transfer y (fun _ => 1)]
      exact sum_le_sum (fun i _ => mul_le_of_le_one_right (sq_nonneg _) (le i))

theorem triNonneg (x : Point N p) : 0 ≤ x ⬝ᵥ (triA (N*p+1) *ᵥ x) := by
  have sq : 0 ≤ ∑ i, (x i-left x i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have eq : (∑ i, x i * left x i) = ∑ i, x i * right x i :=
    (sum_congr rfl (fun i _ => mul_comm _ _)).trans (transfer x x)
  simp only [sub_sq,sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum] at sq
  unfold dotProduct
  simp only [triRow,mul_sub,sum_sub_distrib]
  simp_rw [show ∀ a : ℝ, a * (2*a) = 2*a^2 by intro a;ring,←mul_sum]
  linarith [leftSquare x]

theorem triSym (x y : Point N p) :
    x ⬝ᵥ (triA (N*p+1) *ᵥ y) = y ⬝ᵥ (triA (N*p+1) *ᵥ x) := by
  have sym : (triA (N*p+1))ᵀ = triA (N*p+1) := by
    ext i j
    simp [triA,eq_comm,or_comm]
  rw [←dotProduct_transpose_mulVec (triA (N*p+1)) y x,sym]

theorem globalMinimum (hn : 1<N) (hu : 0<u) {w : Point N p} (eq : balanced u w) :
    IsMinOn (quadF N p u) Set.univ w := by
  intro y _
  let z := y-w
  let A := triA (N*p+1)
  let b := rhs (N*p+1)
  have hw : A *ᵥ w + ((N:ℝ)*u) • w = b := funext eq
  have lin : z ⬝ᵥ (A *ᵥ w) + (N:ℝ)*u*(z ⬝ᵥ w) = b ⬝ᵥ z := by
    rw [←hw,dotProduct_comm _ z,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have ul : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  change 1/(2*(N:ℝ))*(w ⬝ᵥ (A *ᵥ w) - 2*(b ⬝ᵥ w))+u/2*(∑ i,w i^2) ≤
    1/(2*(N:ℝ))*(y ⬝ᵥ (A *ᵥ y) - 2*(b ⬝ᵥ y))+u/2*(∑ i,y i^2)
  have norm (a : Point N p) : ∑ i, a i^2 = a ⬝ᵥ a := by simp [dotProduct,sq]
  rw [norm,norm,show y=w+z by unfold z;abel]
  simp only [mulVec_add,add_dotProduct,dotProduct_add]
  rw [dotProduct_comm w z,show w ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (A *ᵥ w) from triSym w z]
  have pos : 0 ≤ z ⬝ᵥ z := sum_nonneg (s:=univ) (fun i _ => mul_self_nonneg (z i))
  have pa : 0 ≤ z ⬝ᵥ (A *ᵥ z) := triNonneg z
  field_simp
  linarith [mul_nonneg (mul_pos ul hu).le pos]

-- A discrete maximum principle for the regularized system.
theorem minimumPositive (hn : 1<N) (hu : 0<u) {w : Point N p} (eq : balanced u w)
    (j : Idx N p) : 0 ≤ w j := by
  obtain ⟨i,_,small⟩ := exists_min_image univ w ⟨j,mem_univ _⟩
  suffices 0 ≤ w i from this.trans (small j (mem_univ _))
  by_contra! neg
  have l : w i ≤ left w i := by
    rcases leftChoice i with h | ⟨k,_,h⟩
    · rw [h];exact neg.le
    · rw [h];exact small _ (mem_univ _)
  have r : w i ≤ right w i := by
    rcases rightChoice i with h | ⟨k,_,h⟩
    · rw [h];exact neg.le
    · rw [h];exact small _ (mem_univ _)
  have b : 0 ≤ rhs (N*p+1) i := by unfold rhs;split <;> norm_num
  have h := eq i
  rw [triRow] at h
  have q : 0 < (N:ℝ)*u := mul_pos (by exact_mod_cast Nat.zero_lt_of_lt hn) hu
  linarith [mul_neg_of_pos_of_neg q neg]

theorem decreasing (hn : 1<N) (hu : 0<u) {w : Point N p} (eq : balanced u w)
    {i j : Idx N p} (e : i.val+1=j.val) : w j ≤ w i := by
  by_contra! lt
  let S := univ.filter (fun k : Idx N p => j.val ≤ k.val)
  obtain ⟨k,hk,big⟩ := exists_max_image S w ⟨j,by simp [S]⟩
  have hj := (mem_filter.mp hk).2
  have better : w i < w k := lt.trans_le (big j (by simp [S]))
  have pos := (minimumPositive hn hu eq i).trans_lt better
  have l : left w k ≤ w k := by
    rcases leftChoice k with h|⟨a,ha,h⟩
    · rw [h];exact pos.le
    rw [h]
    by_cases he : a.val=i.val
    · rw [Fin.ext he];exact better.le
    · exact big _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have r : right w k ≤ w k := by
    rcases rightChoice k with h|⟨a,ha,h⟩
    · rw [h];exact pos.le
    · rw [h];exact big _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hk0 : k.val ≠ 0 := by omega
  have b := eq k
  rw [triRow,rhs,ite_eq_right hk0] at b
  have q : 0 < (N:ℝ)*u := mul_pos (by exact_mod_cast Nat.zero_lt_of_lt hn) hu
  linarith [mul_pos q pos]

def first (hn : 1<N) : Fin N := ⟨0,by omega⟩
def second (hn : 1<N) : Fin N := ⟨1,hn⟩

theorem row0 (hn : 1<N) (hp : 1<p) (x : Point N p) (i : Idx N p) (hi : i.val < p) :
    (blockA N p 0 *ᵥ x) i = (triA (N*p+1) *ᵥ x) i := by
  rw [show blockA N p 0 = blockA N p (first hn) from rfl,blockRow hp,triRow]
  have l : ownsL (first hn) i := by
    rcases Nat.eq_zero_or_pos i.val with h|h
    · exact Or.inr ⟨rfl,h⟩
    · left;simpa [first] using And.intro h hi.le
  have r : ownsR (first hn) i := by simp [ownsR,first,hi]
  rw [ite_eq_left l,ite_eq_left r]
  ring

theorem rowLater (hp : 1<p) (k : Fin N) (x : Point N p) (i : Idx N p)
    (hi : i.val < p) (hk : k.val ≠ 0) : (blockA N p k *ᵥ x) i = 0 := by
  have p1 : p ≤ k.val*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ k.val by omega)
  have p2 : p ≤ N*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ N by omega)
  have nl : ¬ownsL k i := by unfold ownsL;omega
  have nr : ¬ownsR k i := by unfold ownsR;omega
  rw [blockRow hp,ite_eq_right nl,ite_eq_right nr,add_zero]

theorem edge0 (hn : 1<N) (hp : 1<p) (x : Point N p) (b : Idx N p) (hb : b.val=p) :
    (blockA N p 0 *ᵥ x) b = x b-left x b := by
  have l : ownsL (first hn) b := by simp [ownsL,first,hb];omega
  have r : ¬ownsR (first hn) b := by simp [ownsR,first,hb];omega
  rw [show blockA N p 0 = blockA N p (first hn) from rfl,blockRow hp,
    ite_eq_left l,ite_eq_right r,add_zero]

theorem edge1 (hn : 1<N) (hp : 1<p) (x : Point N p) (b : Idx N p) (hb : b.val=p) :
    (blockA N p 1 *ᵥ x) b = x b-right x b := by
  have l : ¬ ownsL (second hn) b := by simp [ownsL,second,hb]
  have r : ownsR (second hn) b := by simp [ownsR,second,hb];omega
  rw [show blockA N p 1 = blockA N p (second hn) from rfl,blockRow hp,
    ite_eq_right l,ite_eq_left r,zero_add]

-- Inspect the row immediately preceding the first shared endpoint.
-- Keeping μ in both the minimizer and each local update yields an
-- additional nonnegative term at that row.
theorem crossNorm (hn : 1<N) (hp : 1<p) (w : Point N p)
    {a b c : Idx N p} (ha : a.val+1=b.val) (hb : b.val=p) (hc : b.val+1=c.val)
    (nn : 0 ≤ w b-w c) :
    euclidNorm (blockA N p 0 *ᵥ (blockA N p 1 *ᵥ w)) ≤ (3/2)*(w b-w c) := by
  let Y := blockA N p 1 *ᵥ w
  let Z := blockA N p 0 *ᵥ Y
  let β := w b-w c
  have onset : Y b = β := by unfold Y β;rw [edge1 hn hp w b hb,rightEq hc]
  have zero (i : Idx N p) (hi : i.val<p) : Y i = 0 :=
    rowLater hp (second hn) _ _ hi (by simp [second])
  have vanish (i : Idx N p) (hi : i.val≤p) : left Y i=0 := by
    rcases leftChoice i with h|⟨j,hj,h⟩
    · exact h _
    rw [h,zero j (by omega)]
  have ab : a ≠ b := by intro e; subst b;omega
  have onA : Z a = -β := by
    unfold Z
    rw [row0 hn hp Y a (by omega),triRow,zero a (by omega),vanish a (by omega),rightEq ha,onset]
    ring
  have onB : Z b = β := by
    unfold Z
    rw [edge0 hn hp Y b hb,onset,vanish _ (by omega),sub_zero]
  have off (i) (ne : i ≠ a) (ne' : i ≠ b) : Z i = 0 := by
    have na : i.val ≠ a.val := fun h => ne (Fin.ext h)
    have nb : i.val ≠ b.val := fun h => ne' (Fin.ext h)
    by_cases h : i.val < p
    · have r : right Y i = 0 := by
        rcases rightChoice i with e|⟨j,hj,e⟩
        · exact e _
        rw [e,zero j (by omega)]
      unfold Z
      rw [row0 hn hp Y i h,triRow,zero i h,vanish i h.le,r]
      ring
    · have l : ¬ownsL (first hn) i := by
        unfold ownsL
        change ¬ ((0*p < i.val ∧ i.val ≤ (0+1)*p) ∨ (0=0 ∧ i.val=0))
        simp only [zero_mul,zero_add,one_mul];omega
      have r : ¬ownsR (first hn) i := by
        unfold ownsR first
        simp only [zero_mul,zero_add,one_mul];omega
      unfold Z
      rw [show blockA N p 0 = blockA N p (first hn) from rfl,blockRow hp,
        ite_eq_right l,ite_eq_right r,add_zero]
  have energy (i) : ‖Z i‖^2 = (if i=a then β^2 else 0) + (if i=b then β^2 else 0) := by
    by_cases hi : i=a
    · subst i;simp [onA,ab]
    by_cases hj : i=b
    · subst i;simp [onB,ab.symm]
    simp [hi,hj,off i hi hj]
  change ‖WithLp.toLp 2 Z‖ ≤ 3/2*β
  rw [EuclideanSpace.norm_eq,WithLp.ofLp_toLp]
  simp_rw [energy]
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) nn,by nlinarith [sq_nonneg β]⟩

theorem boundaryForce (hn : 1<N) (hp : 1<p) {w : Point N p} (bal : balanced u w)
    {a b c : Idx N p} (ha : a.val+1=b.val) (hb : b.val=p) (hc : b.val+1=c.val) :
    (∑ k : Fin N, localH u k (gradAt u k w) a) =
      (w b-w c) + (N-1:ℝ)*N*u^2*w a := by
  let g := gradAt u (first hn) w
  let f := fun j : Fin N => (blockA N p j *ᵥ (gradAt u j w)) a
  have only : ∑ j, f j = f (first hn) := by
    apply sum_eq_single (first hn)
    · intro j _ h
      exact rowLater hp j _ _ (by omega) (fun e => h (Fin.ext e))
    · simp
  have prev (i) (hi : i.val < p) : g i = -((N:ℝ)-1)*u*w i := by
    change (blockA N p 0 *ᵥ w) i + u * w i - rhs (N*p+1) i = _
    rw [row0 hn hp w i hi,←bal i]
    ring
  have l : left g a = -((N:ℝ)-1)*u*left w a := by
    rcases leftChoice a with h | ⟨j,hj,h⟩
    · rw [h,h,mul_zero]
    rw [h,h,prev _ (by omega)]
  have gb : g b = -((N:ℝ)-1)*u*w b - (w b-w c) := by
    change (blockA N p 0 *ᵥ w) b + u * w b - rhs (N*p+1) b = _
    rw [edge0 hn hp w b hb,←bal b,triRow,rightEq hc]
    ring
  have e := bal a
  rw [triRow,rightEq ha,rhs,ite_eq_right (show a.val ≠ 0 by omega)] at e
  have z : (∑ k, gradAt u k w a) = 0 := by rw [gradSum hn hp,bal a,sub_self]
  change ∑ k, (f k + u * gradAt u k w a) = _
  rw [sum_add_distrib,←mul_sum,z,mul_zero,add_zero,only]
  change (blockA N p 0 *ᵥ g) a = _
  rw [row0 hn hp g a (by omega),triRow,l,rightEq ha,prev a (by omega),gb]
  linear_combination ((N:ℝ)-1)*(-u)*e

-- Divide the update by η algebraically before taking the limit. Both
-- recursions are continuous even at η=0, so no inverse at a singular
-- parameter and no asymptotic matrix expansions are required.
noncomputable def steps (u η : ℝ) (k : Fin N) (x : Point N p) : ℕ → Point N p
  | 0 => 0
  | e+1 => steps u η k x e + gradAt u k ((quadStep N p u η k)^[e] x)

noncomputable def correction (u η : ℝ) (k : Fin N) (x : Point N p) : ℕ → Point N p
  | 0 => 0
  | e+1 => correction u η k x e + localH u k (steps u η k x e)

theorem Hscale (k : Fin N) (x : Point N p) (r : ℝ) :
    localH u k (r • x) = r • localH u k x := by
  rw [localH,localH,mulVec_smul,smul_add,smul_comm u r x]

theorem trajectory (k : Fin N) (x : Point N p) (e : ℕ) :
    (quadStep N p u η k)^[e] x = x - η • steps u η k x e := by
  induction e with
  | zero => simp [steps]
  | succ e ih =>
    rw [Function.iterate_succ_apply',stepGrad,steps,smul_add,ih]
    abel

theorem expansion (k : Fin N) (x : Point N p) (e : ℕ) :
    steps u η k x e = (e:ℝ) • gradAt u k x - η • correction u η k x e := by
  induction e with
  | zero => simp [steps,correction]
  | succ e ih =>
    have h : gradAt u k x - gradAt u k ((quadStep N p u η k)^[e] x) =
        η • localH u k (steps u η k x e) := by
      rw [gradSub,trajectory,sub_sub_cancel,Hscale]
    rw [steps,correction,smul_add,←h,ih,Nat.cast_succ,add_smul,one_smul]
    abel

theorem continuousCorrection (u : ℝ) (k : Fin N) (x : Point N p) (e : ℕ) :
    Continuous (fun η => correction u η k x e) := by
  have cont : Continuous (localH u k (p:=p)) := by unfold localH;fun_prop
  induction e with
  | zero => simp only [correction];fun_prop
  | succ e ih =>
    simp only [correction,expansion]
    exact ih.add (cont.comp (continuous_const.sub (continuous_id.smul ih)))

theorem correctionZero (k : Fin N) (x : Point N p) (e : ℕ) :
    correction u 0 k x e =
      ((e:ℝ)*(e-1:ℝ)/2) • localH u k (gradAt u k x) := by
  induction e with
  | zero => simp [correction]
  | succ e ih =>
    rw [correction,expansion,zero_smul,sub_zero,Hscale,ih,←add_smul,Nat.cast_succ]
    congr 1
    ring

theorem stopRule (hn : 1<N) (he : 0<η) (i : Idx N p) {z : Point N p}
    (eq : quadRound N p E u η z = z) :
    (∑ k : Fin N, steps u η k z E i) = 0 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have h := congrFun eq i
  simp only [quadRound,trajectory,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
  field_simp at h
  exact (mul_eq_zero.mp (show η * (∑ k, steps u η k z E i) = 0 by linarith)).resolve_left he.ne'

theorem deviation (hn : 1<N) (hp : 1<p) (he : 0<η) (i : Idx N p) {w z : Point N p}
    (bal : balanced u w) (fix : quadRound N p E u η z = z) :
    (∑ k : Fin N, (steps u η k z E i - steps u η k w E i)) =
      η * ∑ k : Fin N, correction u η k w E i := by
  have f (k) : steps u η k w E i = (E:ℝ)*gradAt u k w i - η*correction u η k w E i := by
    rw [expansion];rfl
  rw [sum_sub_distrib,stopRule hn he i fix]
  simp_rw [f]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,gradSum hn hp,bal i,sub_self]
  ring

noncomputable def sensitivity (u : ℝ) (k : Fin N) := (if k.val=0 then 4 else 0) + u

theorem sensitivityNonneg (hu : 0 < u) (k : Fin N) : 0 ≤ sensitivity u k := by
  unfold sensitivity; split <;> linarith

theorem Hbound (hp : 1<p) (hu : 0<u) {i : Idx N p} (hi : i.val<p)
    (k : Fin N) (x : Point N p) :
    |localH u k x i| ≤ sensitivity u k * ‖x‖ := by
  by_cases z : k.val=0
  · rw [localRow hp,sensitivity,ite_eq_left z]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2+u)]
    linarith [mul_le_mul_of_nonneg_left (coord x i) (by positivity : 0 ≤ 2+u),sideBound x k i]
  · rw [localH,Pi.add_apply,rowLater hp k x i hi z,zero_add,Pi.smul_apply,smul_eq_mul,
      sensitivity,ite_eq_right z,zero_add,abs_mul,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left (coord x _) hu.le

theorem stepsBound (hp : 1<p) (hu : 0<u) (he : 0<η)
    (hs : η < 1/(2+u)) {i : Idx N p} (hi : i.val<p) (k : Fin N) (x y : Point N p) (e : ℕ) :
    |steps u η k x e i - steps u η k y e i| ≤ (e:ℝ)*sensitivity u k * ‖x-y‖ := by
  induction e with
  | zero => simp [steps]
  | succ e ih =>
    have bounds := iterateBound hp hu he hs k x y e
    obtain ⟨_,nn,lt⟩ := rhoBound hu he hs
    have le := bounds.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ nn lt.le))
    rw [steps,steps,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    rw [←Pi.sub_apply (gradAt u k _) (gradAt u k _),gradSub]
    apply le_trans (add_le_add ih ((Hbound hp hu hi k _).trans
      (mul_le_mul_of_nonneg_left le (sensitivityNonneg hu _))))
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem supBelowL2 (x : Point N p) : ‖x‖ ≤ euclidNorm x := by
  have pos : 0 ≤ euclidNorm x := norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg pos).mpr
  intro i
  rw [euclidNorm,EuclideanSpace.norm_eq,WithLp.ofLp_toLp]
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem sensitivityBound (hn : 1<N) (hp : 1<p) (hu : 0<u) (he : 0<η)
    (hs : η < 1/(2+u)) {i : Idx N p} (hi : i.val<p) {w z : Point N p}
    (bal : balanced u w) (fix : quadRound N p E u η z = z) :
    η * (∑ k : Fin N, correction u η k w E i) ≤
      (E:ℝ)*(4+N*u)*euclidNorm (z-w) := by
  have sum : ∑ k : Fin N, sensitivity u k = 4+N*u := by
    have uniq : ∃! k : Fin N, k.val=0 := ⟨⟨0,by omega⟩,rfl,fun _ h => Fin.ext h⟩
    unfold sensitivity
    rw [sum_add_distrib,sumOne uniq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←deviation hn hp he i bal fix]
  calc
    _ ≤ ∑ k : Fin N, (E:ℝ)*sensitivity u k * ‖z-w‖ :=
      sum_le_sum (fun k _ => (le_abs_self _).trans (stepsBound hp hu he hs hi k _ _ _))
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum,sum]
      exact mul_le_mul_of_nonneg_left (supBelowL2 _) (by positivity)

-- The factor on the right of the paper's bound really is nonzero, also
-- for the regularized minimizer (as opposed to the unregularized formula).
theorem strictlyPositive (hn : 1<N) (hu : 0<u) {w : Point N p} (bal : balanced u w)
    (i : Idx N p) : 0 < w i := by
  by_contra! le
  have eq := le_antisymm le (minimumPositive hn hu bal i)
  let Z := univ.filter (fun j : Idx N p => w j = 0)
  obtain ⟨j,hj,firstZero⟩ := exists_min_image Z (fun j => j.val) ⟨i,by simp [Z,eq]⟩
  have zero : w j = 0 := (mem_filter.mp hj).2
  have nr : 0 ≤ right w j := by
    rcases rightChoice j with e|⟨a,_,e⟩
    · rw [e]
    · rw [e];exact minimumPositive hn hu bal a
  have h := bal j
  rw [triRow,zero] at h
  by_cases origin : j.val=0
  · have nl : left w j = 0 := by simp [left,origin]
    rw [rhs,ite_eq_left origin] at h
    linarith
  let a : Idx N p := ⟨j.val-1,by omega⟩
  have ha : a.val+1=j.val := by unfold a;dsimp;omega
  rw [leftEq ha,rhs,ite_eq_right origin] at h
  have z : w a = 0 := le_antisymm (by linarith) (minimumPositive hn hu bal a)
  have := firstZero a (mem_filter.mpr ⟨mem_univ _,z⟩)
  omega

theorem strictEdge (hn : 1<N) (hu : 0<u) {w : Point N p} (bal : balanced u w)
    {b c : Idx N p} (hc : b.val+1=c.val) : 0 < w b-w c := by
  have pos := strictlyPositive hn hu bal c
  have small : right w c ≤ w c := by
    rcases rightChoice c with e | ⟨a,ha,e⟩
    · rw [e];exact pos.le
    · rw [e];exact decreasing hn hu bal ha
  have eq := bal c
  rw [triRow,leftEq hc,rhs,ite_eq_right (show c.val ≠ 0 by omega)] at eq
  have npos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  linarith [mul_pos (mul_pos npos hu) pos]

theorem forcePositive (hn : 1 < N) (u : ℝ) {β r : ℝ}
    (pos : 0 < β) (le : β ≤ r) :
    (3:ℝ) * (4+N*u) * β < 16 * (β + (N-1:ℝ)*N*u^2*r) := by
  have n : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have enough : ((N:ℝ)*u)^2/2 ≤ (N-1:ℝ)*N*u^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ)*(N-2) by nlinarith) (sq_nonneg u)]
  have eq := mul_le_mul enough le pos.le (by nlinarith [sq_nonneg ((N:ℝ)*u)])
  have gap : 0 < 8*((N:ℝ)*u)^2 - 3*(N*u) + 4 := by
    nlinarith [sq_nonneg ((N:ℝ)*u-3/16)]
  linarith [mul_pos gap pos]

noncomputable def crossSize (w : Point N p) :=
  euclidNorm (blockA N p 0 *ᵥ (blockA N p 1 *ᵥ w))

theorem biasNear (hn : 1<N) (hp : 1<p) (hu : 0<u) (hE : 1<E)
    {w : Point N p} (bal : balanced u w) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z, quadRound N p E u η z = z →
      ((E:ℝ)-1)*η/16 * crossSize w ≤ euclidNorm (z-w) := by
  have span : 2*p ≤ N*p := Nat.mul_le_mul_right p hn
  let a : Idx N p := ⟨p-1,by omega⟩
  let b : Idx N p := ⟨p,by omega⟩
  let c : Idx N p := ⟨p+1,by omega⟩
  have ha : a.val+1=b.val := by unfold a b;dsimp;omega
  have hb : b.val=p := rfl
  have hc : b.val+1=c.val := rfl
  have epos : 1 < (E:ℝ) := by exact_mod_cast hE
  have e1 : 0 < (E:ℝ)-1 := by linarith
  have e0 : 0 < (E:ℝ) := by linarith
  have strict := strictEdge hn hu bal hc
  have upper : crossSize w ≤ 3/2*(w b-w c) := crossNorm hn hp w ha hb hc strict.le
  have rightη : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  let g := fun η : ℝ => ∑ k : Fin N, correction u η k w E a
  have cont : Continuous g :=
    continuous_finsetSum _ (fun k _ => (continuous_apply a).comp (continuousCorrection u k w E))
  have value : g 0 = ((E:ℝ)*(E-1:ℝ)/2) * ((w b-w c) + (N-1:ℝ)*N*u^2*w a) := by
    unfold g
    simp_rw [correctionZero,Pi.smul_apply,smul_eq_mul]
    rw [←mul_sum,boundaryForce hn hp bal ha hb hc]
  have cmp : w b-w c ≤ w a :=
    (sub_le_self _ (minimumPositive hn hu bal _)).trans (decreasing hn hu bal ha)
  have strict0 : (E:ℝ)*(4+N*u)*(((E:ℝ)-1)/16 * crossSize w) < g 0 := by
    rw [value]
    have h1 := forcePositive hn u strict cmp
    have h2 : 0 < (4:ℝ)+N*u := by positivity
    have h3 := mul_le_mul_of_nonneg_left upper h2.le
    have gap : (4+N*u)*crossSize w < 8*((w b-w c) + (N-1:ℝ)*N*u^2*w a) := by linarith
    linarith [mul_lt_mul_of_pos_left gap (mul_pos e0 e1)]
  have near : ∀ᶠ η in 𝓝[>] (0:ℝ),
      (E:ℝ)*(4+N*u)*(((E:ℝ)-1)/16 * crossSize w) < g η :=
    eventually_nhdsWithin_of_eventually_nhds (cont.continuousAt.eventually (lt_mem_nhds strict0))
  have small : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/(2+u) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [rightη,near,small] with η he sep sm
  intro z fix
  have bd := sensitivityBound hn hp hu he sm (i:=a) (by omega) bal fix
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (E:ℝ)*(4+N*u))
  apply le_trans _ bd
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left sep.le he.le)

theorem prove_claim_12 : Audit.A3908.claim_12 := by
  intro N p hn hp u hu E hE
  let η := 1/(2*(2+u))
  have lo : 0 < η := by unfold η;positivity
  have hi : η < 1/(2+u) := by
    unfold η
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  obtain ⟨w,eq,_⟩ := roundLimit hn hp hu lo hi 1 one_pos
  have bal := fixedBalance hn hp lo eq
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/(2+u) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  obtain ⟨δ,pos,all⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (small.and (biasNear hn hp hu hE bal))
  refine ⟨δ,pos,?_⟩
  intro t ht lt
  obtain ⟨sm,bound⟩ := all (show t ∈ Set.Ioo 0 δ from ⟨ht,lt⟩)
  obtain ⟨z,fix,converges⟩ := roundLimit hn hp hu ht sm E (by omega)
  exact ⟨w,z,globalMinimum hn hu bal,converges,bound z fix⟩

theorem prove_claim_10 : Audit.A3908.claim_10 := by
  intro N p hn hp u hu
  refine ⟨prove_claim_12 N p hn hp u hu,1/(2+u),by positivity,?_⟩
  intro t ht lt
  obtain ⟨w,fix,converges⟩ := roundLimit hn hp hu ht lt 1 one_pos
  exact ⟨w,globalMinimum hn hu (fixedBalance hn hp ht fix),converges⟩

end Sub.S7894
