import Mathlib
import Audit.A2382

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8296

open Audit.A2382

open Finset PowerSeries
open scoped Classical
abbrev PS := PowerSeries ℤ

-- Specialize the two-sided theta sum to step p and residue r.
def good (p r : ℕ) := 0 < r ∧ r < p
def quadratic (p r : ℕ) (i : ℤ) := (p:ℤ)*i*(i-1)+2*r*i
def E (p r : ℕ) (i : ℤ) : ℕ := (quadratic p r i / 2).toNat

variable {p r : ℕ}

theorem quadraticBound (h : good p r) (i : ℤ) :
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
  have pos : 0 ≤ quadratic p r i := (by positivity : 0 ≤ 2*|i|).trans (quadraticBound h i)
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

theorem lowerE (h : good p r) (i : ℤ) : |i| ≤ (E p r i:ℤ) := by
  have := doubleE h i
  have := quadraticBound h i
  omega

theorem dualGood (h : good p r) : good p (p-r) := by unfold good at *;omega
theorem flipE (h : good p r) (i : ℤ) : E p (p-r) (-i) = E p r i := by
  unfold E quadratic
  rw [Nat.cast_sub h.2.le]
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

-- A finite two-sided form of the triple product. There is no
-- use of analytic convergence or division by formal Laurent series.
def eps (c i : ℤ) : ℤ := if i%2=0 then 1 else c
noncomputable def progression (p r : ℕ) (c : ℤ) (m : ℕ) : PS :=
  ∏ j∈range m, (1+C c*X^(r+p*j))
noncomputable def term (p r : ℕ) (c : ℤ) (i : ℤ) : PS := C (eps c i)*X^(E p r i)
noncomputable def strip (p r : ℕ) (c : ℤ) (n b i : ℕ) :=
  term p r c ((i:ℤ)-b)*gaussian p n i
noncomputable def poly (p r : ℕ) (c : ℤ) (a b : ℕ) :=
  ∑ i∈range (a+b+1), strip p r c (a+b) b i

variable {c : ℤ}
theorem epsNext (hc : c*c=1) (z : ℤ) : c*eps c z=eps c (z+1) := by
  unfold eps
  split_ifs <;> omega

theorem moveTerm (h : good p r) (hc : c*c=1) {a b i : ℕ} (le : i ≤ a+b) :
    C c*X^(r+p*a)*strip p r c (a+b) b i =
      term p r c (((i+1:ℕ):ℤ)-b)*(X^(p*(a+b-i))*gaussian p (a+b) i) := by
  have e : eps c (((i+1:ℕ):ℤ)-b)=c*eps c ((i:ℤ)-b) := by
    rw [epsNext hc,show (((i+1:ℕ):ℤ)-b)=(i:ℤ)-b+1 by omega]
  have pow : (X:PS)^(E p r ((i:ℤ)-b))*X^(r+p*a)=
      X^(E p r (((i+1:ℕ):ℤ)-b))*X^(p*(a+b-i)) := by rw [←pow_add,←pow_add,stepE h le]
  unfold strip term
  rw [e,map_mul]
  linear_combination C c*C (eps c ((i:ℤ)-b))*gaussian p (a+b) i*pow

theorem polyStep (h : good p r) (hc : c*c=1) (a b : ℕ) :
    poly p r c (a+1) b = (1+C c*X^(r+p*a))*poly p r c a b := by
  have hp := lt_trans h.1 h.2
  let n := a+b
  let old := strip p r c n b
  let new := strip p r c (n+1) b
  let z := C c*X^(r+p*a)
  have zero : new 0=old 0 := by simp only [old,new,strip,gZero hp]
  have last : new (n+1)=z*old n := by
    have eq := moveTerm h hc (a:=a) (b:=b) (i:=a+b) le_rfl
    unfold old new z n
    rw [eq]
    simp only [strip,gSelf hp,Nat.sub_self,mul_zero,pow_zero,one_mul]
  have mid (i) (hi : i∈range n) : new (i+1)=old (i+1)+z*old i := by
    have lt := mem_range.mp hi
    have shift := moveTerm h hc (a:=a) (b:=b) lt.le
    unfold new old z n
    rw [shift,strip,strip,gStep hp lt,mul_add]
  have split :
      (∑ i∈range (n+1+1),new i)= (1+z)*∑ i∈range (n+1),old i := by
    rw [add_mul,one_mul,mul_sum,sum_range_succ',sum_range_succ (fun i => new (i+1)),
      sum_congr rfl mid,sum_add_distrib,zero,last,
      sum_range_succ' old,sum_range_succ (fun i => z*old i)]
    ring
  unfold poly
  rw [show a+1+b=a+b+1 by omega]
  exact split

theorem extendLeft (h : good p r) (hc : c*c=1) (a b : ℕ)
    (base : progression p (p-r) c b = poly p r c 0 b) :
    progression p r c a * progression p (p-r) c b = poly p r c a b := by
  induction a with
  | zero => simpa [progression] using base
  | succ a ih =>
    rw [polyStep h hc,←ih]
    unfold progression
    rw [prod_range_succ];ring

theorem oneSide (h : good p r) (hc : c*c=1) (a : ℕ) :
    progression p r c a=poly p r c a 0 := by
  have zero : progression p (p-r) c 0=poly p r c 0 0 := by
    simp [progression,poly,strip,gZero (lt_trans h.1 h.2),term,E,quadratic,eps]
  simpa [progression] using extendLeft h hc a 0 zero

theorem productEq (h : good p r) (hc : c*c=1) (a b : ℕ) :
    progression p r c a * progression p (p-r) c b = poly p r c a b := by
  apply extendLeft h hc
  rw [oneSide (dualGood h) hc]
  unfold poly
  rw [Nat.add_zero,Nat.zero_add]
  conv_rhs => rw [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have sign : eps c (-(i:ℤ))=eps c i := by unfold eps;split_ifs <;> omega
  rw [Nat.add_sub_cancel,strip,strip,gMirror p b i le,Nat.cast_zero,sub_zero,
    show ((b-i:ℕ):ℤ)-b= -(i:ℤ) by omega]
  unfold term
  rw [show (i:ℤ)= -(-(i:ℤ)) from (neg_neg _).symm,flipE h,neg_neg,sign]
  rfl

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

def spanI (N : ℕ) := Icc (-(N:ℤ)) (N:ℤ)
noncomputable def theta (N p r : ℕ) (c : ℤ) : PS :=
  ∑ i∈spanI N, term p r c i

theorem tripleProduct (h : good p r) (hc : c*c=1) (N : ℕ) :
    reduceAt N (progression p r c (2*N)*progression p (p-r) c (2*N)) =
    reduceAt N (theta N p r c*U p N) := by
  rw [productEq h hc,poly,theta,sum_mul,map_sum,map_sum]
  let T := range (2*N+2*N+1)
  let L := T.filter (fun i => N ≤ i ∧ i ≤ 3*N)
  have sub : L ⊆ T := filter_subset _ _
  rw [←sum_subset sub]
  · refine sum_bij' (fun i _ => (i:ℤ)-(2*N:ℕ)) (fun z _ => (z+2*N).toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have b := (mem_filter.mp hi).2
      rw [spanI,mem_Icc]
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
      rw [strip,map_mul,map_mul,stableG (lt_trans h.1 h.2) b.1 (by omega)]
  · intro i hi miss
    have bad : N < E p r ((i:ℤ)-(2*N:ℕ)) := by
      have out : ¬(N ≤ i ∧ i ≤ 3*N) := fun e => miss (mem_filter.mpr ⟨hi,e⟩)
      have := abs_le.mp (lowerE h ((i:ℤ)-(2*N:ℕ)))
      omega
    rw [strip,term,map_mul,map_mul,high bad,mul_zero,zero_mul]

-- Relate the finite list algorithm to multiplication of power series.
def agrees (N : ℕ) (a : List ℤ) (f : PS) :=
  a.length=N+1 ∧ ∀ i ≤ N, a[i]?=some (coeff i f)

theorem baseList (N : ℕ) : agrees N (1::List.replicate N 0) 1 := by
  refine ⟨by simp,?_⟩
  intro i le
  cases i with
  | zero => simp [coeff_one]
  | succ i => simp [coeff_one,show i < N by omega]

theorem multiply {N : ℕ} {a : List ℤ} {f : PS} (ok : agrees N a f) (d : ℕ) (c : ℤ) :
    agrees N (Audit.A2382.mul d c a) ((1+C c*X^d)*f) := by
  unfold Audit.A2382.mul
  refine ⟨by simp [ok.1],?_⟩
  intro i le
  rw [List.getElem?_zipWith,ok.2 _ le,add_mul,one_mul,map_add,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul']
  by_cases bound : d ≤ i
  · rw [ite_eq_left bound,List.getElem?_append_right (show (List.replicate d (0:ℤ)).length ≤ i by simpa using bound),List.length_replicate,
      List.getElem?_map,ok.2 _ (by omega)]
    rfl
  · rw [ite_eq_right bound,List.getElem?_append_left (show i < (List.replicate d (0:ℤ)).length by simp;omega),List.getElem?_replicate,ite_eq_left (by omega),
      mul_zero]

def pass (p r m d : ℕ) (c : ℤ) (a : List ℤ) :=
  if d%p==r || d%p==p-r then
    (List.range m).foldl (fun t _ => Audit.A2382.mul d c t) a else a
noncomputable def factor (p r : ℕ) (c : ℤ) (j : ℕ) : PS :=
  if (j+1)%p==r || (j+1)%p==p-r then 1+C c*X^(j+1) else 1
noncomputable def pieces (p r : ℕ) (c : ℤ) (n : ℕ) :=
  ∏ j∈range n, factor p r c j

theorem repeatPass {N : ℕ} {a : List ℤ} {f : PS} (ok : agrees N a f)
    (p r m j : ℕ) (c : ℤ) :
    agrees N (pass p r m (j+1) c a) (factor p r c j ^ m * f) := by
  unfold pass factor
  split
  · induction m with
    | zero => simpa using ok
    | succ m ih =>
      rw [List.range_succ,List.foldl_append,pow_succ',mul_assoc]
      exact multiply ih _ _
  · simpa using ok

def stage (h : Bool) (r s : ℕ) (a : List ℤ) (j : ℕ) :=
  pass 10 s (if h then 3 else 1) (j+1) (-1)
    (pass 5 r (if h then 1 else 3) (j+1) 1 a)

noncomputable def together (h : Bool) (u v : PS) := if h then v^3*u else u^3*v

theorem listProd (N m : ℕ) (h : Bool) (r s : ℕ) :
    agrees N ((List.range m).foldl (stage h r s) (1::List.replicate N 0))
      (together h (pieces 5 r 1 m) (pieces 10 s (-1) m)) := by
  induction m with
  | zero => cases h <;> simpa [together,pieces] using baseList N
  | succ m ih =>
    rw [List.range_succ,List.foldl_append]
    have both := repeatPass (repeatPass ih 5 r (if h then 1 else 3) m 1)
      10 s (if h then 3 else 1) m (-1)
    convert both using 1
    · rfl
    cases h <;> simp [pieces,prod_range_succ,together] <;> ring

theorem algorithm (n : ℕ) (h : Bool) (r s : ℕ) :
    coefficient h r s n = coeff n (together h (pieces 5 r 1 n) (pieces 10 s (-1) n)) := by
  change (((List.range n).foldl (stage h r s) (1::List.replicate n 0))[n]?).getD 0=_
  rw [(listProd n n h r s).2 n le_rfl];rfl

noncomputable def oneClass (p r : ℕ) (c : ℤ) (n : ℕ) : PS :=
  ∏ j∈range n, if (j+1)%p=r then 1+C c*X^(j+1) else 1

theorem splitPair (neq : r≠p-r) (c : ℤ) (N : ℕ) :
    pieces p r c N=oneClass p r c N*oneClass p (p-r) c N := by
  unfold pieces oneClass
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold factor
  simp only [Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> first | omega | ring

theorem oneClassProgression (h : good p r) (c : ℤ) (N : ℕ) :
    reduceAt N (oneClass p r c N)=reduceAt N (progression p r c (2*N)) := by
  have hp := lt_trans h.1 h.2
  let L := (range (2*N)).filter (fun j => r+p*j ≤ N)
  have bound (j) (le : r+p*j ≤ N) : j < 2*N := by
    have := Nat.le_mul_of_pos_left j hp
    have := h.1
    omega
  rw [oneClass,←prod_filter,progression,map_prod,map_prod]
  conv_rhs => rw [←prod_subset (show L⊆range (2*N) from filter_subset _ _)
    (by
      intro j hj miss
      have hi : N < r+p*j := lt_of_not_ge (fun e => miss (mem_filter.mpr ⟨hj,e⟩))
      rw [map_add,map_one,map_mul,high hi,mul_zero,add_zero])]
  refine prod_bij' (fun d _ => (d+1)/p) (fun j _ => r+p*j-1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨mem,res⟩ := mem_filter.mp hd
    have eq := Nat.mod_add_div (d+1) p
    have le : r+p*((d+1)/p) ≤ N := by have := mem_range.mp mem;omega
    exact mem_filter.mpr ⟨mem_range.mpr (bound _ le),le⟩
  · intro j hj
    have lim := (mem_filter.mp hj).2
    have := h.1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.2]⟩
  · intro d hd
    have := (mem_filter.mp hd).2
    have := Nat.mod_add_div (d+1) p
    omega
  · intro j _
    have := h.1
    rw [Nat.sub_add_cancel (by omega),Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h.2,zero_add]
  · intro d hd
    rw [←(mem_filter.mp hd).2,Nat.mod_add_div]

theorem fullProduct (h : good p r) (neq : r≠p-r) (hc : c*c=1) (N : ℕ) :
    reduceAt N (pieces p r c N)=reduceAt N (theta N p r c*U p N) := by
  rw [splitPair neq,map_mul,oneClassProgression h,oneClassProgression (dualGood h),
    ←map_mul,tripleProduct h hc]

theorem stablePieces {n N : ℕ} (le : n ≤ N) (p r : ℕ) (c : ℤ) :
    reduceAt n (pieces p r c n)=reduceAt n (pieces p r c N) := by
  rw [pieces,pieces,map_prod,map_prod]
  apply prod_subset (range_mono le)
  intro j _ miss
  have gt : n < j+1 := by simp at miss;omega
  unfold factor
  split
  · rw [map_add,map_one,map_mul,high gt,mul_zero,add_zero]
  · rw [map_one]

def suits (r s : ℕ) := good 5 r ∧ r≠5-r ∧ good 10 s ∧ s≠10-s
noncomputable def common (N : ℕ) (h : Bool) := together h (U 5 N) (U 10 N)
def supported (f : PS) := ∀ n : ℕ, ¬ 5 ∣ n → coeff n f=0

theorem supportMul {f g : PS} (hf : supported f) (hg : supported g) : supported (f*g) := by
  intro n out
  rw [coeff_mul]
  apply sum_eq_zero
  intro a ha
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  by_cases le : 5 ∣ a.1
  · have miss : ¬ 5 ∣ a.2 := fun m => out (eq ▸ dvd_add le m)
    rw [hg _ miss,mul_zero]
  · rw [hf _ le,zero_mul]

theorem supportU (hp : 5∣p) (n : ℕ) : supported (U p n) := by
  induction n with
  | zero =>
    intro j hj
    have nz : j≠0 := by intro e;subst j;simp at hj
    rw [U,coeff_one,ite_eq_right nz]
  | succ n ih =>
    rw [U]
    refine supportMul ?_ ih
    intro i miss
    rw [geom,coeff_mk,ite_eq_right (fun h => miss ((dvd_mul_of_dvd_left hp _).trans h))]

theorem supportCommon (N : ℕ) (h : Bool) : supported (common N h) := by
  have a := supportU (p:=5) (by decide) N
  have b := supportU (p:=10) (by decide) N
  cases h <;> simp [common,together,pow_succ] <;> repeat' first | assumption | apply supportMul

theorem coeffTheta {n N s : ℕ} (le : n ≤ N) (h : Bool) (fit : suits r s) :
    coefficient h r s n=coeff n (common N h * together h (theta N 5 r 1) (theta N 10 s (-1))) := by
  obtain ⟨good₁,neq₁,good₂,neq₂⟩ := fit
  rw [algorithm]
  apply Eq.trans (b:=coeff n (together h (pieces 5 r 1 N) (pieces 10 s (-1) N)))
  · apply sameCoeff (le_refl n)
    cases h <;> simp only [together,Bool.false_eq_true,ite_false,ite_true,map_mul,map_pow,
      stablePieces le]
  apply sameCoeff le
  have left := fullProduct good₁ neq₁ (by decide : (1:ℤ)*1=1) N
  have right := fullProduct good₂ neq₂ (by decide : (-1:ℤ)*(-1)=1) N
  cases h <;> simp only [common,together,Bool.false_eq_true,ite_false,ite_true,map_mul,map_pow,
    left,right] <;> ring

-- Four coordinates, in the order of the cubed factor followed by
-- the single factor. A term has one nonnegative degree and one sign.
abbrev Four := ℤ × ℤ × ℤ × ℤ
def box (N : ℕ) : Finset Four := spanI N ×ˢ (spanI N ×ˢ (spanI N ×ˢ spanI N))

def deg (h : Bool) (r s : ℕ) : Four → ℕ
  | (a,b,c,v) => if h then E 10 s a + E 10 s b + E 10 s c + E 5 r v
    else E 5 r a + E 5 r b + E 5 r c + E 10 s v
def parity (h : Bool) : Four → ℤ
  | (a,b,c,v) => if h then a+b+c else v

theorem epsAdd (a b : ℤ) : eps (-1) (a+b)=eps (-1) a*eps (-1) b := by
  unfold eps
  split_ifs <;> omega

theorem packets (h : Bool) (N r s : ℕ) :
    together h (theta N 5 r 1) (theta N 10 s (-1)) =
      ∑ w∈box N, C (eps (-1) (parity h w))*X^(deg h r s w) := by
  have plus (i : ℤ) : eps 1 i=1 := by simp [eps]
  cases h <;> simp only [together,Bool.false_eq_true,ite_false,ite_true] <;>
    rw [mul_comm] <;>
    simp only [theta,pow_succ,pow_zero,
      one_mul,box,sum_product,sum_mul,mul_sum] <;>
    apply sum_congr rfl <;> intro a _ <;>
    apply sum_congr rfl <;> intro b _ <;>
    apply sum_congr rfl <;> intro c _ <;>
    apply sum_congr rfl <;> intro v _ <;>
    simp [term,deg,parity,plus,epsAdd,pow_add] <;> ring

def validTerms (N : ℕ) (h : Bool) (r s d : ℕ) :=
  (box N).filter (fun w => deg h r s w ≤ d ∧ deg h r s w % 5=d%5)

theorem insideBox {h : Bool} {r s d N : ℕ} {w : Four} (fit : suits r s)
    (le : d ≤ N) (ok : deg h r s w ≤ d) : w∈box N := by
  obtain ⟨a,b,c,v⟩ := w
  have low (y : ℤ) := abs_le.mp (lowerE fit.1 y)
  have high (y : ℤ) := abs_le.mp (lowerE fit.2.2.1 y)
  simp only [box,spanI,mem_product,mem_Icc]
  cases h
  · have := low a;have := low b;have := low c;have := high v
    simp only [deg,Bool.false_eq_true,ite_false] at ok
    omega
  · have := high a;have := high b;have := high c;have := low v
    simp only [deg,ite_true] at ok
    omega

theorem weighted {N d r s : ℕ} (h : Bool) (fit : suits r s) (le : d≤N) :
    coefficient h r s d =
      ∑ w∈validTerms N h r s d,
        eps (-1) (parity h w)*coeff (d-deg h r s w) (common N h) := by
  rw [coeffTheta le h fit,packets,mul_sum,map_sum]
  let A := validTerms N h r s d
  have sub : A ⊆ box N := filter_subset _ _
  rw [←sum_subset sub]
  · apply sum_congr rfl
    intro w hw
    have ok := (mem_filter.mp hw).2
    rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow',ite_eq_left ok.1]
  · intro w hw miss
    rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow']
    by_cases ok : deg h r s w ≤ d
    · have ne : deg h r s w%5 ≠ d%5 := fun e => miss (mem_filter.mpr ⟨hw,ok,e⟩)
      rw [ite_eq_left ok,supportCommon N h _ (by omega),mul_zero]
    · rw [ite_eq_right ok,mul_zero]

def score (h : Bool) (r s : ℕ) : Four → ℤ
  | (a,b,c,v) => if h then
      quadratic 10 s a + quadratic 10 s b + quadratic 10 s c + quadratic 5 r v
    else quadratic 5 r a + quadratic 5 r b + quadratic 5 r c + quadratic 10 s v

def linear (h : Bool) (r s : ℕ) : Four → ℤ
  | (a,b,c,v) => if h then s*(a+b+c)+r*v else r*(a+b+c)+s*v

variable {h : Bool} {s t α β : ℕ}
theorem scoreEq (fit : suits r s) (h : Bool) (w : Four) :
    2*(deg h r s w:ℤ)=score h r s w := by
  obtain ⟨a,b,c,v⟩ := w
  cases h <;> simp [deg,score,mul_add,doubleE fit.1,doubleE fit.2.2.1]

theorem residue (fit : suits r s) (h : Bool) (w : Four) :
    ((deg h r s w:ℤ)%5)=linear h r s w%5 := by
  have eq := scoreEq fit h w
  obtain ⟨a,b,c,v⟩ := w
  have div : ∃ y : ℤ, score h r s (a,b,c,v) = 2*linear h r s (a,b,c,v)+5*y := by
    cases h
    · refine ⟨a*(a-1)+b*(b-1)+c*(c-1)+2*v*(v-1),?_⟩
      simp [score,linear,quadratic];ring
    · refine ⟨2*a*(a-1)+2*b*(b-1)+2*c*(c-1)+v*(v-1),?_⟩
      simp [score,linear,quadratic];ring
  obtain ⟨y,e⟩ := div
  omega

-- On each specified residue class the following quotient is exact.
-- Substituting the quotient for one coordinate converts preservation
-- of the adjusted degree to a polynomial identity in four integers.
structure Change where
  scale : ℤ
  base : ℤ
  side : ℤ
  off : ℤ
  other : ℤ
  slope : ℤ
  last : ℤ

def arg (F : Change) (a b c v : ℤ) := a+b+c+F.scale*v-F.base
def act (F : Change) (u : ℤ) : Four → Four
  | (a,b,c,v) =>
    (F.side*(a-2*u)+F.off,F.side*(b-2*u)+F.off,F.side*(c-2*u)+F.off,
      F.other*v+F.slope*u+F.last)
def move (F : Change) : Four → Four
  | (a,b,c,v) => act F (arg F a b c v / 5) (a,b,c,v)

structure Certificate (h : Bool) (s t α β : ℕ) (e : ℤ) (F J : Change) : Prop where
  source : ∀ a b c v : ℤ, linear h 1 s (a,b,c,v)%5=α →
    arg F a b c v %5=0 ∧ move J (move F (a,b,c,v))=(a,b,c,v) ∧
    parity h (a,b,c,v)%2=(e+parity h (move F (a,b,c,v)))%2
  target : ∀ a b c v : ℤ, linear h 2 t (a,b,c,v)%5=β →
    move F (move J (a,b,c,v))=(a,b,c,v) ∧ linear h 1 s (move J (a,b,c,v))%5=α
  polynomial : ∀ a b v u : ℤ,
    let w := (a,b,5*u+F.base-a-b-F.scale*v,v)
    score h 2 t (act F u w)+2*α=score h 1 s w+2*β

variable {e : ℤ} {F J : Change}

theorem moveFacts (src : suits 1 s) (dst : suits 2 t)
    (cert : Certificate h s t α β e F J) {w : Four} (mod : linear h 1 s w%5=α) :
    deg h 2 t (move F w)+α=deg h 1 s w+β ∧ move J (move F w)=w ∧
      eps (-1) (parity h w)=eps (-1) e*eps (-1) (parity h (move F w)) := by
  obtain ⟨a,b,c,v⟩ := w
  obtain ⟨exactDiv,inv,sign⟩ := cert.source _ _ _ _ mod
  refine ⟨?_,inv,?_⟩
  · let u := arg F a b c v / 5
    have eq : 5*u+F.base-a-b-F.scale*v=c := by unfold u arg;unfold arg at exactDiv;omega
    have diff := cert.polynomial a b v u
    dsimp only at diff
    rw [eq] at diff
    have lo := scoreEq src h (a,b,c,v)
    have hi := scoreEq dst h (act F u (a,b,c,v))
    change deg h 2 t (act F u (a,b,c,v))+α=_
    omega
  · rw [←epsAdd]
    unfold eps
    rw [sign]

theorem relate (src : suits 1 s) (dst : suits 2 t) (pa : α<5) (pb : β<5)
    (cert : Certificate h s t α β e F J) (n : ℕ) :
    coefficient h 1 s (5*n+α)=eps (-1) e*coefficient h 2 t (5*n+β) := by
  let N := 5*n+4
  let L := validTerms N h 1 s (5*n+α)
  let R := validTerms N h 2 t (5*n+β)
  have lo : 5*n+α ≤ N := by unfold N;omega
  have hi : 5*n+β ≤ N := by unfold N;omega
  have fromL (w : Four) (hw : w∈L) : linear h 1 s w%5=α := by
    have m := (mem_filter.mp hw).2.2
    rw [←residue src]
    omega
  have fromR (w : Four) (hw : w∈R) : move F (move J w)=w ∧
      linear h 1 s (move J w)%5=α := by
    obtain ⟨a,b,c,v⟩ := w
    apply cert.target
    have m := (mem_filter.mp hw).2.2
    rw [←residue dst]
    omega
  rw [weighted h src lo,weighted h dst hi,mul_sum]
  refine sum_bij' (fun w _ => move F w) (fun w _ => move J w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have eq := (moveFacts src dst cert (fromL _ hw)).1
    obtain ⟨le,res⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨insideBox (h:=h) dst hi (by omega),by omega⟩
  · intro w hw
    obtain ⟨inv,mod⟩ := fromR w hw
    have eq := (moveFacts src dst cert mod).1
    rw [inv] at eq
    obtain ⟨le,res⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨insideBox (h:=h) src lo (by omega),by omega⟩
  · exact fun w hw => (moveFacts src dst cert (fromL w hw)).2.1
  · exact fun w hw => (fromR w hw).1
  · intro w hw
    obtain ⟨eq,_,sign⟩ := moveFacts src dst cert (fromL _ hw)
    rw [sign,show 5*n+α-deg h 1 s w=5*n+β-deg h 2 t (move F w) by omega,mul_assoc]

theorem rel1 : Certificate false 2 4 1 2 0
    ⟨2,1,1,0,1,-2,0⟩ ⟨2,1,1,0,1,-2,0⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel2 : Certificate false 2 4 3 4 1
    ⟨2,3,-1,1,-1,2,1⟩ ⟨2,2,-1,1,-1,2,1⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel3 : Certificate false 3 1 0 0 0
    ⟨-2,0,1,0,1,2,0⟩ ⟨-2,0,1,0,1,2,0⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel4 : Certificate false 3 1 2 2 0
    ⟨-2,2,-1,1,-1,-2,0⟩ ⟨-2,1,-1,1,-1,-2,0⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel5 : Certificate true 1 3 0 2 0
    ⟨1,0,-1,0,1,-4,1⟩ ⟨-1,-1,-1,0,1,4,-1⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel6 : Certificate true 1 3 1 3 0
    ⟨1,1,1,0,-1,4,0⟩ ⟨-1,1,1,0,-1,-4,0⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel7 : Certificate true 4 2 1 0 0
    ⟨-1,-1,-1,0,1,4,-1⟩ ⟨1,0,-1,0,1,-4,1⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem rel8 : Certificate true 4 2 2 1 1
    ⟨-1,-2,1,1,-1,-4,2⟩ ⟨1,3,1,-1,-1,4,2⟩ := by
  constructor
  · intro a b c v h
    norm_num [linear,arg,move,act,parity] at h ⊢
    omega
  · intro a b c v h
    norm_num [linear,arg,move,act] at h ⊢
    omega
  · intro a b v u
    norm_num [linear,arg,act,score,quadratic]
    ring

theorem prove_claim_1 : Audit.A2382.claim_1 := by
  intro n
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [eps] using relate (s:=2) (t:=4) (α:=1) (β:=2)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel1 n
  · simpa [eps] using relate (s:=2) (t:=4) (α:=3) (β:=4)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel2 n
  · simpa [eps] using relate (s:=3) (t:=1) (α:=0) (β:=0)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel3 n
  · simpa [eps] using relate (s:=3) (t:=1) (α:=2) (β:=2)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel4 n
  · simpa [eps] using relate (s:=1) (t:=3) (α:=0) (β:=2)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel5 n
  · simpa [eps] using relate (s:=1) (t:=3) (α:=1) (β:=3)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel6 n
  · simpa [eps] using relate (s:=4) (t:=2) (α:=1) (β:=0)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel7 n
  · simpa [eps] using relate (s:=4) (t:=2) (α:=2) (β:=1)
      (by norm_num [suits,good]) (by norm_num [suits,good])
      (by decide) (by decide) rel8 n

end Sub.S8296
