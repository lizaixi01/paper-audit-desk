import Mathlib
import Audit.A10265
import Audit.A10265s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s12

open Audit.A10265 Audit.A10265s12 Matrix Filter
open scoped Topology

variable {n m h d : ℕ}

private def ren12 (p : Equiv.Perm (Fin d)) (i : ℕ) : ℕ :=
  if u : i < d then (p ⟨i,u⟩).val else i

private theorem ren_left12 (p : Equiv.Perm (Fin d)) (i : ℕ) :
    ren12 p.symm (ren12 p i) = i := by
  by_cases hi : i < d
  · simp [ren12,hi]
  · simp [ren12,hi]

private def lift12 (p : Equiv.Perm (Fin d)) (hd : d ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨ren12 p i.val,by
    unfold ren12
    split
    · exact lt_of_lt_of_le (Fin.isLt _) hd
    · exact i.isLt⟩
  invFun i := ⟨ren12 p.symm i.val,by
    unfold ren12
    split
    · exact lt_of_lt_of_le (Fin.isLt _) hd
    · exact i.isLt⟩
  left_inv i := Fin.ext (ren_left12 p i.val)
  right_inv i := Fin.ext (ren_left12 p.symm i.val)

private theorem sv12 (s : Col n) (i : Fin m) (j : Fin n) :
    modeSingularEntry n m s i j = if i.val = j.val then s j else 0 := by
  unfold modeSingularEntry
  split
  · rename_i hi
    split
    · rename_i e
      exact congrArg s (Fin.ext e)
    · rfl
  · rename_i hi
    rw [if_neg (by omega)]

private theorem arrange12 (Z : Design m n) (hz : diagRect Z) :
    ∃ (s : Col n) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (u : Col m),
      (∀ j, 0 ≤ s j) ∧ Antitone s ∧ (∀ i, u i * u i = 1) ∧
      ∀ i j, modeSingularEntry n m s i j = u i * Z (q i) (p j) := by
  let k := min m n
  have km : k ≤ m := min_le_left _ _
  have kn : k ≤ n := min_le_right _ _
  let z (i : Fin k) := Z (Fin.castLE km i) (Fin.castLE kn i)
  let a (i : Fin k) := |z i|
  let b := Tuple.sortDesc a
  let p := lift12 b kn
  let q := lift12 b km
  let s (j : Fin n) := if t : j.val < k then a (b ⟨j.val,t⟩) else 0
  let u (i : Fin m) := if t : i.val < k then
    if 0 ≤ z (b ⟨i.val,t⟩) then (1:ℝ) else -1 else 1
  refine ⟨s,p,q,u,?_,?_,?_,?_⟩
  · intro j
    unfold s
    split
    · exact abs_nonneg _
    · exact le_rfl
  · intro j l hj
    by_cases hl : l.val < k
    · have hm := lt_of_le_of_lt (show j.val ≤ l.val from hj) hl
      rw [show s l = a (b ⟨l.val,hl⟩) from dif_pos hl,
        show s j = a (b ⟨j.val,hm⟩) from dif_pos hm]
      exact (Tuple.antitone_sortDesc a) (show (⟨j.val,hm⟩ : Fin k) ≤ ⟨l.val,hl⟩ from hj)
    · unfold s
      rw [dif_neg hl]
      split
      · exact abs_nonneg _
      · exact le_rfl
  · intro i
    unfold u
    split_ifs <;> norm_num
  · intro i j
    rw [sv12]
    by_cases e : i.val = j.val
    · have hi : i.val < k := lt_min i.isLt (by rw [e];exact j.isLt)
      have hj : j.val < k := by rwa [← e]
      have eq : (⟨i.val,hi⟩ : Fin k) = ⟨j.val,hj⟩ := Fin.ext e
      have ei : q i = Fin.castLE km (b ⟨i.val,hi⟩) := Fin.ext (dif_pos hi)
      have ej : p j = Fin.castLE kn (b ⟨j.val,hj⟩) := Fin.ext (dif_pos hj)
      rw [if_pos e,ei,ej]
      unfold s u a
      rw [dif_pos hi,dif_pos hj,eq]
      change |z _| = _ * z _
      split
      · rename_i hu
        rw [abs_of_nonneg hu,one_mul]
      · rename_i hu
        rw [abs_of_neg (lt_of_not_ge hu),neg_one_mul]
    · have ne : (q i).val ≠ (p j).val := by
        intro he
        exact e (Function.LeftInverse.injective (ren_left12 b) he)
      rw [if_neg e,hz _ _ ne,mul_zero]

private abbrev Pair12 (n h m : ℕ) := Design h n × Design m h
private abbrev Modes12 (n h m : ℕ) :=
  (Fin n → Fin h → ℝ) × (Fin m → Fin h → ℝ)

private def pack12 (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (u : Col m)
    (w : Pair12 n h m) : Modes12 n h m :=
  (fun j k => w.1 k (p j), fun i k => u i * w.2 (q i) k)

private theorem onto12 {p : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin m)} {u : Col m}
    (hu : ∀ i, u i*u i = 1) : Function.Surjective (pack12 (h:=h) p q u) := by
  intro x
  refine ⟨(fun k j => x.1 (p.symm j) k,fun i k => u (q.symm i) * x.2 (q.symm i) k),?_⟩
  ext i k <;> simp [pack12,← mul_assoc,hu]

private theorem energy12 {Z : Design m n} {s : Col n} {p : Equiv.Perm (Fin n)}
    {q : Equiv.Perm (Fin m)} {u : Col m} (hu : ∀ i, u i*u i = 1)
    (hz : ∀ i j, modeSingularEntry n m s i j = u i * Z (q i) (p j))
    (τ : ℝ) (w : Pair12 n h m) :
    modeEnergy n h m τ s (pack12 p q u w) = 1/(2*τ) * lossPair Z w := by
  unfold modeEnergy lossPair errSq ips
  congr 1
  rw [← Equiv.sum_comp q (fun i => ∑ j, (Z-w.2*w.1) i j * (Z-w.2*w.1) i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp p (fun j => (Z-w.2*w.1) (q i) j * (Z-w.2*w.1) (q i) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : modeDot h ((pack12 p q u w).2 i) ((pack12 p q u w).1 j) =
      u i * (w.2*w.1) (q i) (p j) := by
    simp [modeDot,pack12,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  rw [he,hz,← mul_sub,pow_two,mul_mul_mul_comm,hu,one_mul,Matrix.sub_apply]

private theorem critical12 {Z : Design m n} {s : Col n} {p : Equiv.Perm (Fin n)}
    {q : Equiv.Perm (Fin m)} {u : Col m} (hu : ∀ i, u i*u i = 1)
    (hz : ∀ i j, modeSingularEntry n m s i j = u i * Z (q i) (p j))
    (w : Pair12 n h m) :
    IsCriticalPoint n h m s (pack12 p q u w) ↔ atRest Z w.1 w.2 := by
  let x := pack12 p q u w
  let a (i : Fin m) (j : Fin n) := modeSingularEntry n m s i j - modeDot h (x.2 i) (x.1 j)
  have e (i : Fin m) (j : Fin n) : a i j = u i * (Z-w.2*w.1) (q i) (p j) := by
    simp [a,modeDot,x,pack12,Matrix.mul_apply,hz,Finset.mul_sum,mul_sub,mul_assoc]
  have l (j : Fin n) (k : Fin h) :
      (∑ i, a i j • x.2 i) k = leftF Z w.1 w.2 k (p j) := by
    rw [leftF,Matrix.mul_apply,← Equiv.sum_comp q (fun i => w.2ᵀ k i * (Z - w.2 * w.1) i (p j)),Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,e]
    change _ * (u i * w.2 (q i) k) = _
    rw [mul_mul_mul_comm,hu,one_mul,Matrix.transpose_apply,mul_comm]
  have r (i : Fin m) (k : Fin h) :
      (∑ j, a i j • x.1 j) k = u i * rightF Z w.1 w.2 (q i) k := by
    rw [rightF,Matrix.mul_apply,← Equiv.sum_comp p (fun j => (Z - w.2 * w.1) (q i) j * w.1ᵀ j k),Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,e,mul_assoc]
    rfl
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · ext k j
      obtain ⟨j,rfl⟩ := p.surjective j
      exact (l j k).symm.trans (congrFun (hl j) k)
    · ext i k
      obtain ⟨i,rfl⟩ := q.surjective i
      have H : u i * rightF Z w.1 w.2 (q i) k = 0 := (r i k).symm.trans (congrFun (hr i) k)
      have ne : u i ≠ 0 := by intro hu0; simpa [hu0] using hu i
      exact (mul_eq_zero.mp H).resolve_left ne
  · rintro ⟨ha,hb⟩
    constructor
    · intro j
      funext k
      exact (l j k).trans (by rw [ha];rfl)
    · intro i
      funext k
      exact (r i k).trans (by rw [hb,Matrix.zero_apply,mul_zero];rfl)

private def box12 (δ : ℝ) (w v : Pair12 n h m) : Prop :=
  (∀ k j, |w.1 k j - v.1 k j| < δ) ∧
  (∀ i k, |w.2 i k - v.2 i k| < δ)

private theorem near12 {p : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin m)} {u : Col m}
    (hu : ∀ i, u i*u i = 1) (δ : ℝ) (w v : Pair12 n h m) :
    modeNear n h m δ (pack12 p q u v) (pack12 p q u w) ↔ box12 δ w v := by
  have au (i : Fin m) : |u i| = 1 := by
    have e : u i = 1 ∨ u i = -1 := by
      apply or_iff_not_imp_left.mpr
      intro h
      have z : (u i-1)*(u i+1) = 0 := by nlinarith [hu i]
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr h))
    rcases e with e|e <;> simp [e]
  simp only [modeNear,pack12,← mul_sub,abs_mul,au,one_mul,box12]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro k j
      obtain ⟨l,rfl⟩ := p.surjective j
      exact a l k
    · intro i k
      obtain ⟨l,rfl⟩ := q.surjective i
      exact b l k
  · rintro ⟨a,b⟩
    exact ⟨fun j k => a k (p j),fun i k => b (q i) k⟩

private theorem enon12 (X Y : Design n m) : 0 ≤ errSq X Y := by
  unfold errSq ips
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem elt12 (X Y : Design n m) {r : ℝ} (hr : 0 < r)
    (he : errSq X Y < r^2) (i : Fin n) (j : Fin m) : |X i j - Y i j| < r := by
  have h : |X i j - Y i j| ^ 2 ≤ errSq X Y := by
    rw [sq_abs,pow_two]
    unfold errSq ips
    exact le_trans (Finset.single_le_sum (f := fun k => (X-Y) i k * (X-Y) i k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun a => ∑ b, (X-Y) a b * (X-Y) a b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (h.trans_lt he)

private theorem closer12 {r : ℝ} {w v : Pair12 n h m} (hr : 0 < r)
    (he : errSq v.1 w.1 + errSq v.2 w.2 < r^2) : box12 r w v := by
  constructor
  · intro i j
    rw [abs_sub_comm]
    exact elt12 _ _ hr (by linarith [enon12 v.2 w.2]) i j
  · intro i j
    rw [abs_sub_comm]
    exact elt12 _ _ hr (by linarith [enon12 v.1 w.1]) i j

private theorem bound12 (X Y : Design n m) (t : ℝ) (a : ∀ i j, |Y i j-X i j| < t) :
    errSq X Y ≤ n*(m*t^2) := by
  have h : errSq X Y ≤ ∑ _i : Fin n, ∑ _j : Fin m, t^2 := by
    unfold errSq ips
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.sub_apply,← pow_two,← sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (a i j).le _
  simpa using h

private theorem radius12 (n h m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ ∀ w v : Pair12 n h m, box12 t w v →
      errSq v.1 w.1 + errSq v.2 w.2 < r^2 := by
  let C := (h:ℝ)*n + m*(h:ℝ)
  have cn : 0 ≤ C := by unfold C; positivity
  have cp : 0 < C+1 := by linarith
  let t := r / Real.sqrt (C+1)
  have tp : 0 < t := div_pos hr (Real.sqrt_pos.mpr cp)
  have ep : (C+1)*t^2 = r^2 := by
    unfold t
    rw [div_pow,Real.sq_sqrt cp.le,mul_div_cancel₀ _ cp.ne']
  refine ⟨t,tp,?_⟩
  rintro w v ⟨a,b⟩
  refine lt_of_le_of_lt (add_le_add (bound12 _ _ t a) (bound12 _ _ t b)) ?_
  rw [← ep]
  unfold C
  nlinarith [sq_pos_of_pos tp]

private theorem line12 (R D : Design m n) :
    HasDerivAt (fun t : ℝ => ips (R-t • D) (R-t • D)) (-2 * ips R D) 0 := by
  unfold ips
  simp only [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have d := (hasDerivAt_const (0:ℝ) (R i j)).sub ((hasDerivAt_id' 0).mul_const (D i j))
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  convert d.mul d using 1
  simp
  ring

private theorem smallStep12 (A D : Design n m) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, |A i j - (A + t • D) i j| < r := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have c : Continuous (fun t : ℝ => |A i j - (A i j + t * D i j)|) := by fun_prop
  exact c.continuousAt.eventually (gt_mem_nhds (show |A i j - (A i j + 0 * D i j)| < r by simpa using hr))

private theorem rest12 (Z : Design m n) (A : Design h n) (B : Design m h)
    {δ : ℝ} (hp : 0 < δ)
    (loc : ∀ v, box12 δ (A,B) v → lossPair Z (A,B) ≤ lossPair Z v) :
    atRest Z A B := by
  let R := Z - B*A
  have a (D : Design h n) : ips R (B*D) = 0 := by
    have hm : IsLocalMin (fun t : ℝ => ips (R-t • (B*D)) (R-t • (B*D))) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0, ips (R-(0:ℝ) • (B*D)) (R-(0:ℝ) • (B*D)) ≤ _
      filter_upwards [smallStep12 A D hp] with t ht
      have g := loc (A+t • D,B) ⟨ht,by intro i j;simpa using hp⟩
      simp only [lossPair,errSq,Matrix.mul_add,Matrix.mul_smul,← sub_sub] at g
      simpa only [zero_smul,sub_zero,R] using g
    exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (line12 R (B*D)))).resolve_left (by norm_num)
  have b (D : Design m h) : ips R (D*A) = 0 := by
    have hm : IsLocalMin (fun t : ℝ => ips (R-t • (D*A)) (R-t • (D*A))) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0, ips (R-(0:ℝ) • (D*A)) (R-(0:ℝ) • (D*A)) ≤ _
      filter_upwards [smallStep12 B D hp] with t ht
      have g := loc (A,B+t • D) ⟨by intro i j;simpa using hp,ht⟩
      simp only [lossPair,errSq,Matrix.add_mul,Matrix.smul_mul,← sub_sub] at g
      simpa only [zero_smul,sub_zero,R] using g
    exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (line12 R (D*A)))).resolve_left (by norm_num)
  constructor
  · ext k j
    change (Bᵀ * R) k j = 0
    rw [← a (Matrix.single k j 1),ips,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j,Matrix.mul_single_apply_same,Matrix.transpose_apply,mul_one,mul_comm]
    · intro t _ ht
      rw [Matrix.mul_single_apply_of_ne 1 k j i t ht B,mul_zero]
    · simp
  · ext i k
    change (R * Aᵀ) i k = 0
    rw [← b (Matrix.single i k 1),ips,Matrix.mul_apply,Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.single_mul_apply_same,Matrix.transpose_apply,one_mul]
    · intro t _ ht
      exact Finset.sum_eq_zero fun j _ => by rw [Matrix.single_mul_apply_of_ne 1 i k t j ht A,mul_zero]
    · simp

private def both12 (Z : Design m n) (w : Pair12 n h m) : Prop :=
  ∀ r : ℝ, 0 < r →
    (∃ v : Pair12 n h m, errSq v.1 w.1 + errSq v.2 w.2 < r^2 ∧ lossPair Z v < lossPair Z w) ∧
    (∃ v : Pair12 n h m, errSq v.1 w.1 + errSq v.2 w.2 < r^2 ∧ lossPair Z w < lossPair Z v)

private theorem bridge12 {Z : Design m n} {s : Col n} {p : Equiv.Perm (Fin n)}
    {q : Equiv.Perm (Fin m)} {u : Col m} {τ : ℝ} (ht : 0 < τ) (hu : ∀ i, u i*u i = 1)
    (hz : ∀ i j, modeSingularEntry n m s i j = u i * Z (q i) (p j))
    (w : Pair12 n h m) :
    (IsGlobalMinimum n h m (modeEnergy n h m τ s) (pack12 p q u w) ↔
       IsMinOn (lossPair (h:=h) Z) Set.univ w) ∧
    (IsSaddlePoint n h m (modeEnergy n h m τ s) (pack12 p q u w) ↔ both12 Z w) := by
  let F := pack12 (h:=h) p q u
  let E := modeEnergy n h m τ s
  have hp : 0 < 1 / (2 * τ) := by positivity
  have en (v : Pair12 n h m) : E (F v) = 1/(2*τ) * lossPair Z v := energy12 hu hz τ v
  have lt (v t : Pair12 n h m) : E (F v) < E (F t) ↔ lossPair Z v < lossPair Z t := by
    rw [en,en,mul_lt_mul_iff_right₀ hp]
  have onto : Function.Surjective F := onto12 hu
  constructor
  · rw [isMinOn_iff]
    constructor
    · intro a v _
      exact le_of_not_gt fun h => (not_lt_of_ge (a (F v))) ((lt v w).mpr h)
    · intro a y
      obtain ⟨v,rfl⟩ := onto y
      exact le_of_not_gt fun h => (not_lt_of_ge (a v trivial)) ((lt v w).mp h)
  · constructor
    · rintro ⟨a,b⟩ r hr
      obtain ⟨t,ht',hs⟩ := radius12 n h m r hr
      obtain ⟨l,hl,hl'⟩ := a t ht'
      obtain ⟨v,rfl⟩ := onto l
      obtain ⟨k,hk,hk'⟩ := b t ht'
      obtain ⟨z,rfl⟩ := onto k
      exact ⟨⟨v,hs w v ((near12 (p:=p) (q:=q) hu t w v).mp hl),(lt v w).mp hl'⟩,
        ⟨z,hs w z ((near12 (p:=p) (q:=q) hu t w z).mp hk),(lt w z).mp hk'⟩⟩
    · intro b
      constructor
      · intro r hr
        obtain ⟨v,hv,hv'⟩ := (b r hr).1
        exact ⟨F v,(near12 (p:=p) (q:=q) hu r w v).mpr (closer12 hr hv),(lt v w).mpr hv'⟩
      · intro r hr
        obtain ⟨v,hv,hv'⟩ := (b r hr).2
        exact ⟨F v,(near12 (p:=p) (q:=q) hu r w v).mpr (closer12 hr hv),(lt w v).mpr hv'⟩

theorem solution : Audit.A10265.claim_12 ↔ Audit.A10265s12.claim_1 := by
  constructor
  · intro a n h m hh hn hm τ ht s _ _ _ _ _ _ _ _
    let Z := rectangularDiagonal m n s
    have hz : diagRect Z := by
      intro i j e
      change modeSingularEntry n m s i j = 0
      rw [sv12,if_neg e]
    let p : Equiv.Perm (Fin n) := Equiv.refl _
    let q : Equiv.Perm (Fin m) := Equiv.refl _
    let u : Col m := fun _ => 1
    have hu : ∀ i, u i*u i = 1 := fun i => one_mul _
    have he : ∀ i j, modeSingularEntry n m s i j = u i * Z (q i) (p j) :=
      fun _ _ => (one_mul _).symm
    let F := pack12 (h:=h) p q u
    have onto : Function.Surjective F := onto12 hu
    have step : ∀ w : Pair12 n h m, atRest Z w.1 w.2 →
        IsGlobalMinimum n h m (modeEnergy n h m τ s) (F w) ∨
        IsSaddlePoint n h m (modeEnergy n h m τ s) (F w) := by
      intro w hw
      have br := bridge12 ht hu he w
      exact (a n m h Z w.1 w.2 hh hn hm hz hw).imp br.1.mpr br.2.mpr
    constructor
    · rintro x ⟨δ,hδ,loc⟩
      obtain ⟨w,rfl⟩ := onto x
      have rest : atRest Z w.1 w.2 := by
        refine rest12 Z w.1 w.2 hδ ?_
        intro v hv
        have l := loc (F v) ((near12 (p:=p) (q:=q) hu δ w v).mpr hv)
        unfold F at l
        rw [energy12 hu he,energy12 hu he] at l
        exact (mul_le_mul_iff_right₀ (by positivity : 0 < 1/(2*τ))).mp l
      rcases step w rest with b|b
      · exact b
      · obtain ⟨v,hv,hv'⟩ := b.1 δ hδ
        exact (not_lt_of_ge (loc v hv) hv').elim
    · intro x hc
      obtain ⟨w,rfl⟩ := onto x
      exact step w ((critical12 hu he w).mp hc)
  · intro b n m h Z A B hh hn hm hz at0
    obtain ⟨s,p,q,u,hs,sort,hu,he⟩ := arrange12 Z hz
    have orth (k : ℕ) : IsOrthogonalMatrix k (1 : Design k k) := by
      simp [IsOrthogonalMatrix]
    have st := (b n h m hh hn hm 1 one_pos s (rectangularDiagonal m n s)
      1 1 (orth m) (orth n) (by simp) hs (fun _ _ e => sort e)).2
    have v := st (pack12 p q u (A,B)) ((critical12 hu he (A,B)).mpr at0)
    have br := bridge12 one_pos hu he (A,B)
    exact v.imp br.1.mp br.2.mp

end Sub.S10265s12
