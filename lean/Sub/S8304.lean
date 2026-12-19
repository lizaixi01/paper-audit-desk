import Mathlib
import Audit.A2380

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8304

open Audit.A2380

open Finset PowerSeries
open scoped Classical
abbrev PS := PowerSeries ℤ

-- Specialize the two-sided theta sum to step p and residue r.
def good (p r : ℕ) := 0 < p ∧ r ≤ p
def quadratic (p r : ℕ) (i : ℤ) := (p:ℤ)*i*(i-1)+2*r*i
def E (p r : ℕ) (i : ℤ) : ℕ := (quadratic p r i / 2).toNat

variable {p r : ℕ}

theorem quadraticBound (h : 0 < r ∧ r < p) (i : ℤ) :
    2*|i| ≤ quadratic p r i := by
  have pos : (1:ℤ) ≤ r := by exact_mod_cast h.1
  have gap : (r:ℤ) < p := by exact_mod_cast h.2
  have pp : 0 ≤ (p:ℤ) := by omega
  unfold quadratic
  rcases le_or_gt i 0 with le|gt
  · rw [abs_of_nonpos le]
    by_cases z : i=0
    · subst i;simp
    nlinarith [mul_nonneg pp (mul_nonneg (neg_nonneg.mpr le) (show 0 ≤ -i-1 by omega)),
      mul_nonneg (show 0 ≤ (p:ℤ)-r-1 by omega) (neg_nonneg.mpr le)]
  · rw [abs_of_pos gt]
    nlinarith [mul_nonneg (mul_nonneg pp gt.le) (show 0 ≤ i-1 by omega),
      mul_nonneg (show 0 ≤ (r:ℤ)-1 by omega) gt.le]

theorem doubleE (h : good p r) (i : ℤ) : 2*(E p r i:ℤ)=quadratic p r i := by
  have pos : 0 ≤ quadratic p r i := by
    have pp : 0 ≤ (p:ℤ) := by positivity
    have gap : (r:ℤ) ≤ p := by exact_mod_cast h.2
    unfold quadratic
    rcases lt_or_ge i 0 with neg|lo
    · nlinarith [mul_nonneg pp (mul_nonneg (neg_nonneg.mpr neg.le) (show 0 ≤ -i-1 by omega)),
        mul_nonneg (sub_nonneg.mpr gap) (neg_nonneg.mpr neg.le)]
    · by_cases z : i=0
      · subst i;simp
      nlinarith [mul_nonneg (mul_nonneg pp lo) (show 0 ≤ i-1 by omega),
        mul_nonneg (Int.natCast_nonneg r) lo]
  have even : 2∣i*(i-1) := by
    rcases (show i%2=0 ∨ (i-1)%2=0 by omega) with a|b
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero a) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero b) _
  have e : 2 ∣ quadratic p r i := by
    unfold quadratic
    rw [mul_assoc (p:ℤ)]
    exact dvd_add (dvd_mul_of_dvd_right even _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  unfold E
  omega

theorem lowerE (h : 0 < r ∧ r < p) (i : ℤ) : |i| ≤ (E p r i:ℤ) := by
  have := doubleE (p:=p) (r:=r) ⟨h.1.trans h.2,h.2.le⟩ i
  have := quadraticBound h i
  omega

theorem dualGood (h : good p r) : good p (p-r) := by unfold good at *;omega
theorem flipE (h : good p r) (i : ℤ) : E p (p-r) (-i) = E p r i := by
  unfold E quadratic
  rw [Nat.cast_sub h.2]
  ring_nf

theorem stepE (h : good p r) {a b i : ℕ} (le : i ≤ a+b) :
    E p r ((i:ℤ)-b)+(r+p*a) = E p r (((i+1:ℕ):ℤ)-b)+p*(a+b-i) := by
  have u := doubleE h ((i:ℤ)-b)
  have v := doubleE h (((i+1:ℕ):ℤ)-b)
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le,Nat.cast_add]
  unfold quadratic at u v
  push_cast at v ⊢
  linarith only [u,v]

noncomputable def geom (d : ℕ) : PS := PowerSeries.mk (fun n => if d∣n then 1 else 0)

theorem geomUnit {d : ℕ} (pd : 0 < d) : (1-X^d)*geom d=1 := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',geom,coeff_mk,coeff_mk,coeff_one]
  by_cases z : n=0
  · subst n;simp [pd.ne']
  · by_cases lo : d ≤ n
    · simp [lo,Nat.dvd_sub_iff_left lo (dvd_refl d),z]
    · have no : ¬d∣n := fun h => lo (Nat.le_of_dvd (Nat.pos_of_ne_zero z) h)
      simp [no,z,lo]


noncomputable def D (p : ℕ) : ℕ → PS
  | 0 => 1
  | j+1 => (1-X^(p*(j+1)))*D p j
noncomputable def U (p : ℕ) : ℕ → PS
  | 0 => 1
  | j+1 => geom (p*(j+1))*U p j

theorem stripUnit (hp : 0 < p) (j : ℕ) : (1-X^(p*(j+1)))*U p (j+1)=U p j := by
  rw [U,←mul_assoc,geomUnit (by positivity),one_mul]

theorem cancelDU (hp : 0 < p) (j : ℕ) : D p j*U p j=1 := by
  induction j with
  | zero => simp [D,U]
  | succ j ih =>
    rw [D,mul_comm _ (D p j),mul_assoc,stripUnit hp,ih]

noncomputable def gaussian (p n i : ℕ) := D p n * U p i * U p (n-i)
theorem gZero (hp : 0 < p) (n : ℕ) : gaussian p n 0=1 := by
  rw [gaussian,U,mul_one,Nat.sub_zero,cancelDU hp]
theorem gSelf (hp : 0 < p) (n : ℕ) : gaussian p n n=1 := by
  rw [gaussian,Nat.sub_self,U,mul_one,cancelDU hp]
theorem gMirror (p n i : ℕ) (hi : i ≤ n) : gaussian p n (n-i)=gaussian p n i := by
  rw [gaussian,gaussian,Nat.sub_sub_self hi,mul_right_comm]

theorem gStep (hp : 0 < p) {i n : ℕ} (lt : i < n) :
    gaussian p (n+1) (i+1)=gaussian p n (i+1)+X^(p*(n-i))*gaussian p n i := by
  have a : U p (n-(i+1))=(1-X^(p*(n-i)))*U p (n-i) := by
    simpa only [show n-(i+1)+1=n-i by omega] using (stripUnit hp (n-(i+1))).symm
  unfold gaussian
  rw [Nat.add_sub_add_right,D,a,←stripUnit hp i,
    show p*(n+1)=p*(n-i)+p*(i+1) by rw [←mul_add];congr 1;omega,pow_add]
  ring

noncomputable def cut (N : ℕ) : Ideal PS := Ideal.span {X^(N+1)}
noncomputable def reduceAt (N : ℕ) := Ideal.Quotient.mk (cut N)

theorem high {N k : ℕ} (le : N < k) : reduceAt N (X^k)=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (pow_dvd_pow _ (show N+1 ≤ k from le)))

theorem sameCoeff {a b : PS} {N j : ℕ} (le : j≤N) (e : reduceAt N a=reduceAt N b) :
    coeff j a=coeff j b := by
  have div : (X:PS)^(N+1) ∣ a-b := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  have v := X_pow_dvd_iff.mp div j (by omega)
  rwa [map_sub,sub_eq_zero] at v

theorem stableD {N m : ℕ} (hp : 0 < p) (le : N ≤ m) :
    reduceAt N (D p m)=reduceAt N (D p N) := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [D,map_mul,map_sub,high (by nlinarith : N < p*(m+1)),map_one,sub_zero,one_mul,ih]

theorem stableU {N m : ℕ} (hp : 0 < p) (le : N ≤ m) :
    reduceAt N (U p m)=reduceAt N (U p N) := by
  have cancel (i : ℕ) : reduceAt N (D p i)*reduceAt N (U p i)=1 := by
    rw [←map_mul,cancelDU hp,map_one]
  calc
    _ = reduceAt N (D p N)*reduceAt N (U p N)*reduceAt N (U p m) := by rw [cancel,one_mul]
    _ = _ := by rw [mul_right_comm,←stableD hp le,cancel,one_mul]

theorem stableG {N n i : ℕ} (hp : 0 < p) (lo : N ≤ i) (hi : N ≤ n-i) :
    reduceAt N (gaussian p n i)=reduceAt N (U p N) := by
  have eq := congrArg (reduceAt N) (cancelDU hp N)
  rw [map_mul,map_one] at eq
  rw [gaussian,map_mul,map_mul,stableD hp (show N ≤ n by omega),stableU hp lo,stableU hp hi,eq,one_mul]

-- A weighted finite Gaussian sum. The Pascal identity with arbitrary
-- weights also yields the convolution used later.
noncomputable def M (p n : ℕ) (f : ℕ → PS) :=
  ∑ i∈range (n+1), f i * gaussian p n i

theorem Mcongr {f g : ℕ → PS} {p n : ℕ} (eq : ∀ i ≤ n, f i=g i) : M p n f=M p n g :=
  sum_congr rfl fun i hi => by rw [eq _ (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem Mstep (hp : 0 < p) (n : ℕ) (f : ℕ → PS) :
    M p (n+1) f = M p n f + M p n (fun i => X^(p*(n-i))*f (i+1)) := by
  let u := fun i => f i*gaussian p n i
  let v := fun i => X^(p*(n-i))*f (i+1)*gaussian p n i
  let w := fun i => f i*gaussian p (n+1) i
  have a : w 0=u 0 := by simp [w,u,gZero hp]
  have b : w (n+1)=v n := by simp [w,v,gSelf hp]
  have step (j) (hj : j∈range n) : w (j+1)=u (j+1)+v j := by
    unfold w u v
    rw [gStep hp (mem_range.mp hj)]
    ring
  change (∑ i∈range (n+1+1),w i)=(∑ i∈range (n+1),u i)+(∑ i∈range (n+1),v i)
  rw [sum_range_succ',sum_range_succ (fun i => w (i+1)),sum_congr rfl step,
    sum_add_distrib,a,b,sum_range_succ' u,sum_range_succ v]
  ring

theorem Mmirror (p n : ℕ) (f : ℕ → PS) :
    M p n f=M p n (fun i => f (n-i)) := by
  unfold M
  conv_lhs => rw [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel,gMirror _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem madd (p n : ℕ) (f g : ℕ → PS) :
    M p n f+M p n g=M p n (fun i => f i+g i) := by simp [M,add_mul,sum_add_distrib]
theorem mmul (p n : ℕ) (a : PS) (f : ℕ → PS) :
    a*M p n f=M p n (fun i => a*f i) := by simp [M,mul_sum,mul_assoc]

noncomputable def J (p r a b : ℕ) (f : ℤ → ℤ) :=
  M p (a+b) (fun i => C (f ((i:ℤ)-b))*X^(E p r ((i:ℤ)-b)))

theorem leftStep (h : good p r) (a b : ℕ) (f : ℤ → ℤ) :
    J p r (a+1) b f=J p r a b f+X^(r+p*a)*J p r a b (fun i => f (i+1)) := by
  unfold J
  rw [show a+1+b=a+b+1 by omega,Mstep h.1,mmul]
  congr 1
  apply Mcongr
  intro i hi
  have e := congrArg (fun d => (X:PS)^d) (stepE h hi)
  simp only [show (i:ℤ)-b+1=↑(i+1:ℕ)-b by omega]
  linear_combination -C (f (↑(i+1:ℕ)-b))*e

theorem Jmirror (h : good p r) (a b : ℕ) (f : ℤ → ℤ) :
    J p r a b f=J p (p-r) b a (fun i => f (-i)) := by
  unfold J
  rw [Mmirror,Nat.add_comm b a]
  apply Mcongr
  intro i hi
  have eq : ((a+b-i:ℕ):ℤ)-b= -((i:ℤ)-a) := by omega
  rw [eq]
  have e := flipE h (-((i:ℤ)-a))
  rw [neg_neg] at e
  rw [e]

theorem rightStep (h : good p r) (a b : ℕ) (f : ℤ → ℤ) :
    J p r a (b+1) f=J p r a b f+X^(p-r+p*b)*J p r a b (fun i => f (i-1)) := by
  rw [Jmirror h,leftStep (dualGood h),Jmirror h a b f,Jmirror h a b (fun i => f (i-1))]
  simp only [show ∀ i : ℤ, -(i+1)= -i-1 by intro i;ring]

theorem Jadd (p r a b : ℕ) (f g : ℤ → ℤ) :
    J p r a b f+J p r a b g=J p r a b (fun i => f i+g i) := by
  unfold J
  rw [madd]
  simp only [map_add,add_mul]

theorem Jinit (p r : ℕ) (f : ℤ → ℤ) (hp : 0 < p) :
    J p r 0 0 f=C (f 0) := by
  simp [J,M,gZero hp,E,quadratic]

-- The six-periodic weights have neighboring sum equal to the
-- middle weight. This accounts for the numerator 1+x^j+x^(2j).
def tint (z : ℤ) : ℤ := if z%3=1 then 0 else if (z+1)%6<3 then 1 else -1
theorem neighbors (z : ℤ) : tint (z+1)+tint (z-1)=tint z := by
  unfold tint;split_ifs <;> omega
theorem opposite (z : ℤ) : tint (-z)+tint (z+1)=tint z := by
  unfold tint;split_ifs <;> omega

noncomputable def numerator (a : ℕ) : PS :=
  ∏ j∈range a, (1+X^(j+1)+X^(2*(j+1)))

theorem good1 : good 1 0 := ⟨one_pos,zero_le_one⟩

theorem coloredSum (a : ℕ) : numerator a=J 1 0 (a+1) a tint := by
  induction a with
  | zero =>
    rw [leftStep good1 0 0,Jinit _ _ _ one_pos,Jinit _ _ _ one_pos]
    norm_num [numerator,tint]
  | succ a ih =>
    have step : numerator (a+1)=numerator a*(1+X^(a+1)+X^(2*(a+1))) := prod_range_succ _ _
    have n := Jadd 1 0 (a+1) a (fun i => tint (i+1)) (fun i => tint (i-1))
    simp only [neighbors] at n
    rw [step,ih,rightStep good1 (a+1+1),leftStep good1 (a+1),leftStep good1 (a+1)]
    simp only [add_sub_cancel_right,Nat.sub_zero,one_mul,zero_add]
    linear_combination -X^(a+1)*n

def T (i : ℕ) := E 1 0 (-(i:ℤ))
theorem twiceT (i : ℕ) : 2*T i=i*(i+1) := by
  have e := doubleE good1 (-(i:ℤ))
  unfold quadratic at e
  unfold T
  apply Int.ofNat_inj.mp
  push_cast at *
  linarith only [e]

theorem pairedE (i : ℕ) : E 1 0 ((i:ℤ)+1)=T i := by
  have a := doubleE good1 (-(i:ℤ))
  have b := doubleE good1 ((i:ℤ)+1)
  unfold quadratic at a b
  push_cast at a b
  unfold T
  apply Int.ofNat_inj.mp
  linarith only [a,b]

theorem expansion (a : ℕ) :
    numerator a = ∑ i∈range (a+1), C (tint i)*X^(T i)*gaussian 1 (2*a+1) (a-i) := by
  rw [coloredSum,J,M,show a+1+a=2*a+1 by omega,show 2*a+1+1=a+1+(a+1) by omega,
    sum_range_add]
  conv_lhs => lhs;rw [←sum_range_reflect]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := mem_range.mp hi
  rw [Nat.add_sub_cancel,show ((a-i:ℕ):ℤ)-a= -(i:ℤ) by omega,
    show ((a+1+i:ℕ):ℤ)-a=(i:ℤ)+1 by omega,pairedE,
    show gaussian 1 (2*a+1) (a+1+i)=gaussian 1 (2*a+1) (a-i) by
      rw [←gMirror 1 _ (a+1+i) (by omega),show 2*a+1-(a+1+i)=a-i by omega],
    ←T,←add_mul,←add_mul,←map_add,opposite]

-- Finite q-Vandermonde, followed by its rectangular Durfee limit
-- at the single degree of interest.
theorem convolution (a b : ℕ) (f : ℕ → PS) :
    M 1 (a+b) f =
      M 1 b (fun v => M 1 a (fun u => X^(v*(a-u))*f (u+v))) := by
  induction b generalizing f with
  | zero => simp [M,gZero one_pos]
  | succ b ih =>
    rw [←Nat.add_assoc,Mstep one_pos,Mstep one_pos b,ih,ih]
    congr 1
    apply Mcongr
    intro v hv
    rw [mmul]
    apply Mcongr
    intro u hu
    rw [←mul_assoc,←pow_add,←mul_assoc,←pow_add]
    simp only [one_mul,←Nat.add_assoc]
    rw [show v*(a-u)+(a+b-(u+v))=(b-v)+(v+1)*(a-u) by rw [Nat.succ_mul];omega]

theorem durfee (m d : ℕ) :
    gaussian 1 (m+d+m) m =
    ∑ j∈range (m+1), X^(j*(j+d))*gaussian 1 (m+d) (m-j)*gaussian 1 m j := by
  have eq := convolution (m+d) m (fun i => if i=m then 1 else 0)
  unfold M at eq
  dsimp only at eq
  rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)),ite_eq_left rfl,one_mul] at eq
  · rw [eq]
    apply sum_congr rfl
    intro j hj
    have le := mem_range.mp hj
    rw [sum_eq_single_of_mem (m-j) (mem_range.mpr (by omega)),ite_eq_left (by omega),mul_one,
      show m+d-(m-j)=j+d by omega]
    intro i _ ne
    rw [ite_eq_right (show i+j≠m by omega),mul_zero,zero_mul]
  · intro i _ ne
    simp [ne]

theorem partialG {n i N : ℕ} (hi : N ≤ n-i) :
    reduceAt N (gaussian 1 n i)=reduceAt N (U 1 i) := by
  have e := congrArg (reduceAt N) (cancelDU one_pos N)
  rw [map_mul,map_one] at e
  rw [gaussian,map_mul,map_mul,stableD one_pos (show N ≤ n by omega),
    stableU one_pos hi,mul_right_comm,e,one_mul]

theorem durfeeLimit (N d : ℕ) :
    reduceAt N (∑ j∈range (N+1), X^(j*(j+d))*U 1 j*U 1 (j+d)) =
    reduceAt N (U 1 N) := by
  let m := 2*N+1
  have ne : N ≤ m := by unfold m;omega
  have eq := stableG (n:=m+d+m) (i:=m) one_pos ne (by omega)
  rw [durfee,map_sum] at eq
  rw [←eq,map_sum]
  refine (sum_congr (s₂:=range (N+1)) rfl ?_).trans
    (sum_subset (range_mono (Nat.succ_le_succ ne)) ?_)
  · intro j hj
    have le := mem_range.mp hj
    have a := partialG (n:=m) (i:=j) (N:=N) (by unfold m;omega)
    have b := partialG (n:=m+d) (i:=j+d) (N:=N) (by unfold m;omega)
    rw [←gMirror 1 (m+d) (m-j) (by omega),show m+d-(m-j)=j+d by omega]
    simp only [map_mul,a,b]
    ring
  · intro j _ out
    have gt : N < j := by simp at out;omega
    rw [map_mul,map_mul,high (by nlinarith : N < j*(j+d)),zero_mul,zero_mul]

noncomputable def mainTerm (a : ℕ) : PS :=
  X^(a*(a+1))*numerator a*U 1 (2*a+1)
noncomputable def middle (i : ℕ) : PS := C (tint i)*X^(3*T i)
noncomputable def cell (i j : ℕ) : PS :=
  middle i*(X^(j*(j+(2*i+1)))*U 1 j*U 1 (j+(2*i+1)))

theorem indices (i j : ℕ) :
    (i+j)*(i+j+1)+T i=3*T i+j*(j+(2*i+1)) := by
  nlinarith [twiceT i]

theorem oneCell {a i : ℕ} (hi : i≤a) :
    X^(a*(a+1))*(C (tint i)*X^(T i)*gaussian 1 (2*a+1) (a-i))*U 1 (2*a+1) =
    cell i (a-i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  let n := 2*(i+j)+1
  have e : gaussian 1 n j*U 1 n=U 1 j*U 1 (j+(2*i+1)) := by
    rw [gaussian,show n-j=j+(2*i+1) by unfold n;omega]
    calc
      _ = D 1 n*U 1 n*(U 1 j*U 1 (j+(2*i+1))) := by ring
      _ = _ := by rw [cancelDU one_pos,one_mul]
  rw [Nat.add_sub_cancel_left]
  unfold cell middle
  calc
    _ = C (tint i)*X^((i+j)*(i+j+1)+T i)*(gaussian 1 n j*U 1 n) := by unfold n;ring
    _ = _ := by rw [e,indices];ring

theorem rowExpansion (a : ℕ) : mainTerm a=∑ i∈range (a+1), cell i (a-i) := by
  rw [mainTerm,expansion,mul_sum,sum_mul]
  exact sum_congr rfl fun i hi => oneCell (Nat.le_of_lt_succ (mem_range.mp hi))

theorem cellVanishing {i j N : ℕ} (hi : N < i+j) : reduceAt N (cell i j)=0 := by
  have gt : N < (i+j)*(i+j+1) := by nlinarith
  have eq := oneCell (a:=i+j) (i:=i) (by omega)
  rw [Nat.add_sub_cancel_left] at eq
  rw [←eq,map_mul,map_mul,high gt,zero_mul,zero_mul]

theorem reorder (N : ℕ) :
    reduceAt N (∑ a∈range (N+1), mainTerm a)=
      reduceAt N (∑ i∈range (N+1), ∑ j∈range (N+1), cell i j) := by
  rw [map_sum,map_sum]
  have row (a) (ha : a∈range (N+1)) :
      reduceAt N (mainTerm a)=∑ i∈range (N+1),
        if i≤a then reduceAt N (cell i (a-i)) else 0 := by
    have bound := mem_range.mp ha
    have eq : (range (N+1)).filter (fun i => i≤a)=range (a+1) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [rowExpansion,map_sum,←sum_filter,eq]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro i hi
  have le := mem_range.mp hi
  rw [map_sum]
  conv_lhs => rw [show N+1=i+(N-i+1) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range i) (by
    intro a ha
    exact ite_eq_right (not_le.mpr (mem_range.mp ha))),zero_add]
  have sub : range (N-i+1) ⊆ range (N+1) := range_mono (by omega)
  refine (sum_congr rfl ?_).trans (sum_subset sub ?_)
  · intro a _
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro a _ miss
    apply cellVanishing
    simp at miss;omega

theorem transform (N : ℕ) :
    reduceAt N (∑ a∈range (N+1), mainTerm a) =
    reduceAt N ((∑ i∈range (N+1), middle i)*U 1 N) := by
  rw [reorder,sum_mul,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  unfold cell
  rw [←mul_sum,map_mul,map_mul,durfeeLimit]

-- A finite specialization of the triple product at residues 9,18
-- modulo 27. Both steps change the parity of the summation index.
def parity (i : ℤ) : ℤ := if i%2=0 then 1 else -1
theorem good27 : good 27 9 := ⟨by decide,by decide⟩

theorem Jminus (a b : ℕ) :
    J 27 9 a b (fun i => -parity i) = -J 27 9 a b parity := by
  simp [J,M,sum_neg_distrib]

theorem Jleft (a b : ℕ) :
    J 27 9 (a+1) b parity=(1-X^(9+27*a))*J 27 9 a b parity := by
  have eq : (fun i => parity (i+1))=(fun i => -parity i) := by
    funext i;unfold parity;split_ifs <;> omega
  rw [leftStep good27,eq,Jminus]
  ring

theorem Jright (a b : ℕ) :
    J 27 9 a (b+1) parity=(1-X^(18+27*b))*J 27 9 a b parity := by
  have eq : (fun i => parity (i-1))=(fun i => -parity i) := by
    funext i;unfold parity;split_ifs <;> omega
  rw [rightStep good27,eq,Jminus,show 27-9=18 by decide]
  ring

theorem ninth (m : ℕ) : D 27 m*J 27 9 m m parity=D 9 (3*m) := by
  induction m with
  | zero => rw [Jinit _ _ _ (by decide)];norm_num [D,parity]
  | succ m ih =>
    rw [Jleft,Jright,show 3*(m+1)=3*m+1+1+1 by omega,D,D,D,D,←ih]
    rw [show 9*(3*m+1+1+1)=27*(m+1) by omega,
      show 9*(3*m+1+1)=18+27*m by omega,show 9*(3*m+1)=9+27*m by omega]
    ring

noncomputable def pent (i : ℤ) : PS := C (parity i)*X^(E 27 9 i)
noncomputable def sectionSum (N : ℕ) := ∑ i∈Icc (-(N:ℤ)) (N:ℤ),pent i

theorem pairedSigns (j : ℕ) : middle (3*j+1)=0 ∧
    middle (3*j+2)=pent ((j:ℤ)+1) ∧ middle (3*j+3)=pent (-((j:ℤ)+1)) := by
  have first : tint (↑(3*j+1:ℕ))=0 := by unfold tint;split_ifs <;> omega
  have second : tint (↑(3*j+2:ℕ))=parity ((j:ℤ)+1) := by unfold tint parity;split_ifs <;> omega
  have third : tint (↑(3*j+3:ℕ))=parity (-((j:ℤ)+1)) := by unfold tint parity;split_ifs <;> omega
  have low : 3*T (3*j+2)=E 27 9 ((j:ℤ)+1) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (twiceT (3*j+2))
    have e := doubleE good27 ((j:ℤ)+1)
    unfold quadratic at e
    apply Int.ofNat_inj.mp
    push_cast at h e ⊢
    linarith only [h,e]
  have high : 3*T (3*j+3)=E 27 9 (-((j:ℤ)+1)) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (twiceT (3*j+3))
    have e := doubleE good27 (-((j:ℤ)+1))
    unfold quadratic at e
    apply Int.ofNat_inj.mp
    push_cast at h e ⊢
    linarith only [h,e]
  simp only [middle,pent,first,second,third,low,high,map_zero,zero_mul,and_self]

theorem regroup (N : ℕ) : (∑ i∈range (3*N+1),middle i)=sectionSum N := by
  induction N with
  | zero => norm_num [sectionSum,middle,pent,parity,tint,T,E,quadratic]
  | succ n ih =>
    have eq : Icc (-(↑(n+1:ℕ):ℤ)) ↑(n+1:ℕ)=
        insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (Icc (-(n:ℤ)) n)) := by
      ext i;simp only [mem_insert,mem_Icc];omega
    rw [show 3*(n+1)+1=3*n+1+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      ih,(pairedSigns n).1,(pairedSigns n).2.1,(pairedSigns n).2.2]
    unfold sectionSum
    rw [eq,sum_insert (by simp;omega),sum_insert (by simp)]
    ring

theorem pentSpectrum (N : ℕ) :
    reduceAt N (J 27 9 (2*N) (2*N) parity) =
    reduceAt N (sectionSum N*U 27 N) := by
  rw [J,M,sectionSum,sum_mul,map_sum,map_sum]
  let B := range (2*N+2*N+1)
  let L := B.filter (fun i => N ≤ i ∧ i ≤ 3*N)
  have sub : L ⊆ B := filter_subset _ _
  rw [←sum_subset sub]
  · refine sum_bij' (fun i _ => (i:ℤ)-(2*N:ℕ)) (fun z _ => (z+2*N).toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have b := (mem_filter.mp hi).2
      rw [mem_Icc]
      omega
    · intro z hz
      have := mem_Icc.mp hz
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    · intro i hi
      omega
    · intro z hz
      have := mem_Icc.mp hz
      omega
    · intro i hi
      have b := (mem_filter.mp hi).2
      rw [map_mul,map_mul (reduceAt N) (pent _),stableG (by decide : 0 < 27) b.1 (by omega)]
      rfl
  · intro i hi miss
    have bad : N < E 27 9 ((i:ℤ)-(2*N:ℕ)) := by
      have out : ¬(N ≤ i ∧ i ≤ 3*N) := fun e => miss (mem_filter.mpr ⟨hi,e⟩)
      have := abs_le.mp (lowerE (p:=27) (r:=9) (by decide) ((i:ℤ)-(2*N:ℕ)))
      omega
    rw [map_mul,map_mul,high bad,mul_zero,zero_mul]

theorem pentLimit (N : ℕ) : reduceAt N (sectionSum N)=reduceAt N (D 9 N) := by
  have eq := congrArg (reduceAt N) (ninth (2*N))
  rw [map_mul,pentSpectrum,stableD (by decide : 0 < 27) (by omega),
    stableD (by decide : 0 < 9) (by omega),map_mul,
    mul_left_comm,←map_mul (reduceAt N) (D 27 N),cancelDU (by decide),map_one,mul_one] at eq
  exact eq

theorem dyson (N : ℕ) :
    reduceAt N (∑ a∈range (N+1), mainTerm a)=reduceAt N (D 9 N*U 1 N) := by
  have eq : reduceAt N (∑ i∈range (N+1), middle i)=reduceAt N (sectionSum N) := by
    rw [←regroup,map_sum,map_sum]
    apply sum_subset (range_mono (by omega))
    intro i _ out
    have h : N < i := by simp at out;omega
    have hi : N < 3*T i := by nlinarith [twiceT i]
    rw [middle,map_mul,high hi,mul_zero]
  rw [transform,map_mul,eq,pentLimit,←map_mul]

-- Verify the list algorithm itself. Its reversed accumulator reads
-- d−1 positions back, hence the newly appended coefficient uses the
-- output at index length−d, as required by a geometric factor.
def slot (a : List ℕ) (i : ℕ) := a[i]?.getD 0
def matchesPS (a : List ℕ) (f : PS) := ∀ i < a.length, (slot a i:ℤ)=coeff i f

def reversed (a : List ℕ) (d : ℕ) :=
  a.zipIdx.foldl (fun z (old,k) => (old+(if k < d then 0 else z[d-1]?.getD 0))::z) []
def update (a : List ℕ) (d : ℕ) := (reversed a d).reverse

theorem appendUpdate (a : List ℕ) (d b : ℕ) :
    update (a++[b]) d=update a d ++
      [b+if a.length < d then 0 else slot (reversed a d) (d-1)] := by
  simp [update,reversed,List.zipIdx_append,slot]

theorem updateLength (a : List ℕ) (d : ℕ) : (update a d).length=a.length := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih => rw [appendUpdate];simp [ih]

theorem geomCoeff {d : ℕ} (pd : 0 < d) (i : ℕ) (f : PS) :
    coeff i (geom d*f)=coeff i f+if d ≤ i then coeff (i-d) (geom d*f) else 0 := by
  have eq : (1-X^d)*(geom d*f)=f := by rw [←mul_assoc,geomUnit pd,one_mul]
  rw [sub_mul,one_mul] at eq
  have h := congrArg (coeff i) eq
  rw [map_sub,coeff_X_pow_mul'] at h
  exact sub_eq_iff_eq_add.mp h

theorem stepValid {a : List ℕ} {f : PS} (ok : matchesPS a f) {d : ℕ} (pd : 0 < d) :
    matchesPS (update a d) (geom d*f) := by
  induction a using List.reverseRecOn with
  | nil => simp [matchesPS,updateLength]
  | append_singleton a b ih =>
    have old := ih (by
      intro i hi
      have v := ok i (by simp;omega)
      rwa [slot,List.getElem?_append_left hi] at v)
    intro i hi
    rw [updateLength,List.length_append,List.length_singleton] at hi
    rw [appendUpdate]
    have len := updateLength a d
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [slot,List.getElem?_append_left (by omega : i<(update a d).length)]
      exact old i (by omega)
    have head := ok a.length (by simp)
    rw [slot,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
      Option.getD_some] at head
    rw [slot,List.getElem?_append_right len.le,len,Nat.sub_self,List.getElem?_cons_zero,
      Option.getD_some,Nat.cast_add,head,geomCoeff pd]
    congr 1
    split
    · rename_i bad
      rw [ite_eq_right (by omega)]
      rfl
    · rename_i high
      rw [ite_eq_left (by omega)]
      have eq : slot (reversed a d) (d-1)=slot (update a d) (a.length-d) := by
        have rev : (update a d).reverse=reversed a d := List.reverse_reverse _
        rw [←rev,slot,List.getElem?_reverse (by omega),show (update a d).length-1-(d-1)=a.length-d by omega]
        rfl
      rw [eq,old _ (by omega)]

theorem initValid (N : ℕ) : matchesPS (1::List.replicate N 0) 1 := by
  intro i hi
  simp only [List.length_cons,List.length_replicate] at hi
  cases i with
  | zero => simp [slot,coeff_one]
  | succ i => simp [slot,coeff_one,show i < N by omega]

theorem assembly (N : ℕ) (parts : List ℕ) (ok : ∀ d∈parts, 0 < d) :
    (unrestrictedRow N parts).length=N+1 ∧
      matchesPS (unrestrictedRow N parts) (parts.map geom).prod := by
  induction parts using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [unrestrictedRow],initValid N⟩
  | append_singleton a d ih =>
    have pos := ok d (by simp)
    obtain ⟨len,good⟩ := ih (fun x hx => ok x (by simp [hx]))
    have eq : unrestrictedRow N (a++[d])=update (unrestrictedRow N a) d := by
      rw [unrestrictedRow,List.foldl_append];rfl
    rw [eq,updateLength,len,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_comm]
    exact ⟨rfl,stepValid good pos⟩

theorem positives (m : ℕ) (d : ℕ) (h : d∈positiveParts m) : 0 < d := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.succ_pos _

theorem positiveStep (m) : positiveParts (m+1)=positiveParts m++[m+1] := by
  simp [positiveParts,List.range_succ]

theorem allParts (m : ℕ) : ((positiveParts m).map geom).prod=U 1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [positiveStep,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      ih,U,one_mul,mul_comm]

def addFactor (N d : ℕ) (a : List ℕ) :=
  (List.range (N+1)).map fun k =>
    slot a k+(if d ≤ k then slot a (k-d) else 0)+(if 2*d ≤ k then slot a (k-2*d) else 0)

theorem factorValid {a : List ℕ} {N : ℕ} {f : PS}
    (len : a.length=N+1) (ok : matchesPS a f) (d : ℕ) :
    matchesPS (addFactor N d a) ((1+X^d+X^(2*d))*f) := by
  intro i hi
  simp only [addFactor,List.length_map,List.length_range] at hi
  unfold slot addFactor
  rw [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
    add_mul,add_mul,one_mul,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul']
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_zero,ok _ (by omega : i < a.length),
    ok (i-d) (by omega),ok (i-2*d) (by omega)]

theorem assembledNumerator (N j : ℕ) {a : List ℕ} {f : PS}
    (len : a.length=N+1) (ok : matchesPS a f) :
    (withDysonNumerator N j a).length=N+1 ∧
    matchesPS (withDysonNumerator N j a) (numerator j * f) := by
  induction j with
  | zero => simpa [numerator,withDysonNumerator] using And.intro len ok
  | succ j ih =>
    have eq : withDysonNumerator N (j+1) a = addFactor N (j+1) (withDysonNumerator N j a) := by
      rw [withDysonNumerator,List.range_succ (n:=j),List.map_append,List.foldl_append]
      rfl
    rw [eq,numerator,prod_range_succ,mul_comm _ (1+X^(j+1)+X^(2*(j+1))),mul_assoc]
    exact ⟨by simp [addFactor],factorValid ih.1 ih.2 (j+1)⟩

noncomputable def permitted (N : ℕ) := (positiveParts N).filter (fun d => d%9!=0)

theorem removeNinths (n : ℕ) : ((permitted n).map geom).prod=D 9 (n/9)*U 1 n := by
  induction n with
  | zero => simp [permitted,positiveParts,D,U]
  | succ n ih =>
    have eq : permitted (n+1)=permitted n++([n+1].filter (fun d => d%9!=0)) := by
      rw [permitted,positiveStep,List.filter_append];rfl
    rw [eq,List.map_append,List.prod_append,ih,U,one_mul]
    by_cases div : (n+1)%9=0
    · have split : (n+1)/9=n/9+1 := by omega
      rw [split,D,show 9*(n/9+1)=n+1 by omega]
      simp only [List.filter_cons,div,bne_self_eq_false,Bool.false_eq_true,ite_false,List.filter_nil,
        List.map_nil,List.prod_nil,mul_one]
      have p := geomUnit (show 0 < n+1 by omega)
      linear_combination -D 9 (n/9)*U 1 n*p
    · rw [show (n+1)/9=n/9 by omega]
      simp [div]
      ring

theorem rightSide (N : ℕ) :
    (productCoefficient N:ℤ)=coeff N (D 9 N*U 1 N) := by
  obtain ⟨len,ok⟩ := assembly N (permitted N)
    (fun _ h => positives N _ (List.mem_filter.mp h).1)
  have v := ok N (by omega)
  rw [removeNinths] at v
  apply v.trans
  apply sameCoeff le_rfl
  rw [map_mul,map_mul]
  congr 1
  have le : N/9 ≤ N := Nat.div_le_self _ _
  generalize heq : N/9=m at le ⊢
  suffices ∀ j, m≤j → j≤N → reduceAt N (D 9 j)=reduceAt N (D 9 m) from (this N le le_rfl).symm
  intro j lo hi
  induction j,lo using Nat.le_induction with
  | base => rfl
  | succ j lo ih =>
    rw [D,map_mul,map_sub,high (show N < 9*(j+1) by omega),map_one,sub_zero,one_mul]
    exact ih (by omega)

def contribution (n j : ℕ) :=
  let d := j*(j+1)
  if n < d then 0 else slot
    (withDysonNumerator (n-d) j (unrestrictedRow (n-d) (positiveParts (2*j+1)))) (n-d)

theorem oneContribution (n j : ℕ) :
    (contribution n j:ℤ)=coeff n (mainTerm j) := by
  rw [mainTerm,mul_assoc,coeff_X_pow_mul']
  unfold contribution
  dsimp only
  by_cases hi : n < j*(j+1)
  · rw [ite_eq_left hi,ite_eq_right hi.not_ge,Nat.cast_zero]
  rw [ite_eq_right hi,ite_eq_left (le_of_not_gt hi)]
  obtain ⟨len,ok⟩ := assembly (n-j*(j+1)) (positiveParts (2*j+1)) (positives _)
  rw [allParts] at ok
  obtain ⟨size,valid⟩ := assembledNumerator _ j len ok
  exact valid _ (by omega)

theorem leftSide (N : ℕ) : (dysonCoefficient N:ℤ) =
    coeff N (∑ i∈range (N+1), mainTerm i) := by
  change (((List.range (N+1)).map (contribution N)).sum:ℤ)=_
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,map_sum]
  exact sum_congr rfl fun i _ => oneContribution N i

theorem prove_claim_1 : Audit.A2380.claim_1 := by
  intro n
  apply Int.ofNat_inj.mp
  rw [leftSide,rightSide]
  exact sameCoeff le_rfl (dyson n)

end Sub.S8304
