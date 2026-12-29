import Audit.A10859
import Audit.A10859s1
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10864

open Audit.A10859 Audit.A10859s1
open scoped BigOperators ENNReal
variable {n : ℕ → ℕ} {N : RlNet n} {I : RlBox n}

private theorem pb131 {d : ℕ} (c x : RlVec d) (p : Option ℝ) (hp : ∀ r, p = some r → 1 ≤ r)
    {ε : ℝ} (e : 0 ≤ ε) :
    x ∈ rlBall (p.elim ∞ ENNReal.ofReal) c ε ↔ inBall131 p c ε x := by
  cases p with
  | none =>
    change ‖(WithLp.toLp ∞ (x-c) : PiLp ∞ (fun _ : Fin d => ℝ))‖ ≤ ε ↔ ∀ a, |x a - c a| ≤ ε
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg e]
    simp [Real.norm_eq_abs]
  | some r =>
    have h : 0 < r := lt_of_lt_of_le zero_lt_one (hp r rfl)
    have hr := ENNReal.toReal_ofReal h.le
    change ‖(WithLp.toLp (ENNReal.ofReal r) (x-c) :
      PiLp (ENNReal.ofReal r) (fun _ : Fin d => ℝ))‖ ≤ ε ↔ (∑ a, |x a - c a| ^ r) ≤ ε ^ r
    rw [PiLp.norm_eq_sum (hr.symm ▸ h)]
    simp only [hr, Pi.sub_apply, Real.norm_eq_abs, one_div]
    exact Real.rpow_inv_le_iff_of_pos (by positivity) e h

private theorem bounds131 (N : RlNet n) {p : ENNReal} (hp : 1 ≤ p)
    (c : RlVec (n 0)) (ε : ℝ) (h : ℕ) : ∃ I, rlValid N h I (rlBall p c ε) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let S := rlBall p c ε
  have step (k : ℕ) (b : RlVec (n k))
      (hh : ∀ x ∈ S, ∀ i, |rlPhi N x k i| ≤ b i) :
      ∃ w : RlVec (n (k+1)), ∀ x ∈ S, ∀ r, |rlOut N k x r| ≤ w r := by
    refine ⟨fun r => (∑ i, |N.w k r i| * b i) + |N.b k r|, ?_⟩
    intro x hx r
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    unfold rlDot
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh x hx i) (abs_nonneg _)
  have stage : ∀ k, ∃ w : RlVec (n (k+1)), ∀ x ∈ S, ∀ r, |rlOut N k x r| ≤ w r := by
    intro k
    induction k with
    | zero =>
      apply step 0 (fun i => ε + |c i|)
      intro x hx i
      have v := PiLp.norm_apply_le (WithLp.toLp p (x - c) : PiLp p (fun _ : Fin (n 0) => ℝ)) i
      have t : |x i - c i| ≤ ε := by simpa [Real.norm_eq_abs] using (le_trans v hx)
      simpa [rlPhi] using (abs_add_le (x i - c i) (c i)).trans (add_le_add_left t |c i|)
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      apply step (k+1) b
      intro x hx i
      rw [rlPhi,abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hb x hx i)) ((abs_nonneg _).trans (hb x hx i))
  choose w hw using stage
  refine ⟨⟨fun k i => -(w k i),w,fun _ _ => false⟩,?_⟩
  exact fun x hx k _ r => abs_le.mp (hw k x hx r)

private noncomputable def raw131 (N : RlNet n) (I : RlBox n) (h : ℕ)
    (j : Fin (n (h+1))) (k : ℕ) : RlVec (n k) :=
  if _e : k < h then rlPull N k (rlA I k (raw131 N I h j (k+1)))
  else if t : h = k then (t ▸ N.w h j : RlVec (n k)) else 0
termination_by h-k

private noncomputable def sl131 (I : RlBox n) : (k : ℕ) → RlVec (n k)
  | 0 => fun _ => 1
  | k+1 => fun r => rlSlope (I.lo k r) (I.hi k r) (I.tie k r)

private noncomputable def co131 (N : RlNet n) (I : RlBox n) (h k : ℕ)
    (j : Fin (n (h+1))) (i : Fin (n k)) :=
  raw131 N I h j k i * sl131 I k i

private theorem push131 (N : RlNet n) (I : RlBox n) (h : ℕ)
    (j : Fin (n (h+1))) : raw131 N I h j h = N.w h j := by
  rw [raw131, dite_eq_right (lt_irrefl h), dite_eq_left rfl]

private theorem shift131 (up : Bool) (l u a : ℝ) :
    rlShift up l u a = offset131 up l u a := by
  cases up <;> simp [rlShift,offset131,ite_and]

private noncomputable def net131 (W : (k : ℕ) → Fin (n (k+1)) → RlVec (n k))
    (b : (k : ℕ) → RlVec (n k)) : RlNet n := ⟨W,fun k => b (k+1)⟩

private theorem forward131 (W : (k : ℕ) → Fin (n (k+1)) → RlVec (n k))
    (b : (k : ℕ) → RlVec (n k)) (x : RlVec (n 0)) (k : ℕ) :
    rlPhi (net131 W b) x k = hidden131 W b x k := by
  induction k with
  | zero => rw [rlPhi,hidden131]
  | succ k ih => rw [rlPhi,hidden131,ih]; rfl

private theorem out131 (W : (k : ℕ) → Fin (n (k+1)) → RlVec (n k))
    (b : (k : ℕ) → RlVec (n k)) (x : RlVec (n 0)) (k : ℕ) :
    rlOut (net131 W b) k x = pre131 W b x k := by
  unfold rlOut pre131
  rw [forward131]
  rfl

private theorem unroll131 (N : RlNet n) (I : RlBox n) (h : ℕ) (j : Fin (n (h+1)))
    (up : Bool) (x : RlVec (n 0)) (k : ℕ) (lt : k ≤ h) :
    rlBackward N I up x k (raw131 N I h j k) =
      (∑ i, co131 N I h 0 j i * x i) +
        ∑ t ∈ Finset.range k, rlBias N I t (co131 N I h (t+1) j) up := by
  induction k with
  | zero => simp [rlBackward,rlDot,co131,sl131]
  | succ k ih =>
    rw [rlBackward, Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
    have he : raw131 N I h j k = rlPull N k (rlA I k (raw131 N I h j (k+1))) := by
      rw [raw131,dite_eq_left (show k < h from lt)]
    rw [he]
    rfl

private def bx131 (l u : (k : ℕ) → RlVec (n k)) : RlBox n :=
  ⟨fun k => l (k+1), fun k => u (k+1),fun _ _ => true⟩

private theorem translate131 (W : (k : ℕ) → Fin (n (k+1)) → RlVec (n k))
    (b l u : (k : ℕ) → RlVec (n k)) (h : ℕ) (up : Bool) :
    rlExplicit (net131 W b) h (bx131 l u) up =
      explicit131 h b l u (co131 (net131 W b) (bx131 l u) h) up := by
  funext x j
  unfold rlExplicit explicit131
  have he := unroll131 (net131 W b) (bx131 l u) h j up x h le_rfl
  rw [push131] at he
  rw [he, add_right_comm]
  simp only [rlBias,shift131]
  rfl

private theorem selector131 {l u : ℝ} (ok : l ≤ u) :
    allowed131 l u (rlSlope l u true) := by
  unfold allowed131 rlSlope
  by_cases c : l < 0 ∧ 0 < u
  · exact Or.inl ⟨c.1,c.2,by simp [c]⟩
  rw [ite_eq_right c]
  by_cases s : 0 ≤ l
  · exact Or.inr (Or.inl ⟨s,ok,by simp [s]⟩)
  · exact Or.inr (Or.inr ⟨ok,le_of_not_gt (fun w => c ⟨not_le.mp s,w⟩),by simp [s]⟩)

private theorem toExplicit131 (s : Audit.A10859.claim_1) : Audit.A10859s1.claim_1 := by
  intro h n W b l u p c ε _ hp ep hv
  let N := net131 W b
  let I := bx131 l u
  let r := p.elim ∞ ENNReal.ofReal
  have hr : 1 ≤ r := by
    cases p with
    | none => exact le_top
    | some t => exact ENNReal.one_le_ofReal.mpr (hp t rfl)
  have : Fact (1 ≤ r) := ⟨hr⟩
  have valid : rlValid N h I (rlBall r c ε) := by
    intro x hx k hk j
    unfold N
    rw [out131]
    exact hv k hk j x ((pb131 c x p hp ep).mp hx)
  obtain ⟨f,g,rfl,rfl,gh⟩ := (s n N h r hr c ε ep).2 I valid
  refine ⟨sl131 I,co131 N I h,_,_,?_,?_,?_,?_,translate131 W b l u h false,
      translate131 W b l u h true,?_⟩
  · intro i
    rw [sl131]
  · intro k hk j
    have a : c ∈ rlBall r c ε := by
      change ‖(WithLp.toLp r (c-c) : PiLp r (fun _ : Fin (n 0) => ℝ))‖ ≤ ε
      simpa using ep
    have t := valid c a k hk j
    rw [sl131]
    exact selector131 (t.1.trans t.2)
  · intro j i
    unfold co131
    rw [push131]
    rfl
  · intro k hk j i
    unfold co131
    rw [raw131,dite_eq_left hk]
    rfl
  · intro j x hx
    have t := gh j x ((pb131 c x p hp ep).mpr hx)
    unfold N at t
    rw [out131] at t
    exact t

private theorem scalar131 (s : Audit.A10859s1.claim_1) (z l u w : ℝ) (t : Bool)
    (lb : l ≤ z) (ub : z ≤ u) :
    let a := w * rlSlope l u t
    a * (z - rlShift false l u a) ≤ w * max z 0 ∧
      w * max z 0 ≤ a * (z - rlShift true l u a) := by
  let W := fun (k : ℕ) (_ _ : Fin 1) => if k = 1 then w else (0 : ℝ)
  let b := fun (k : ℕ) (_ : Fin 1) => if k = 1 then z else (0 : ℝ)
  have m := s 1 (fun _ => 1) W b (fun _ _ => l) (fun _ _ => u) none (fun _ => 0) 0
    (fun _ _ => Nat.zero_lt_succ _) (by simp) le_rfl
  have hv : ∀ k < 1, ∀ r : Fin 1, ∀ x : Fin 1 → ℝ, inBall131 none 0 0 x →
      l ≤ pre131 (n := fun _ => 1) W b x k r ∧
      pre131 (n := fun _ => 1) W b x k r ≤ u := by
    intro k hk r x _
    obtain rfl : k = 0 := by omega
    simpa [pre131,W,b] using And.intro lb ub
  obtain ⟨D,A,F,G,_,hd,ha,_,rfl,rfl,R⟩ := m hv
  have d0 := hd 0 zero_lt_one 0
  have e := R 0 0 (by simp [inBall131])
  have e0 := ha 0 0
  simp [explicit131,pre131,hidden131,W,b] at e e0
  rw [e0] at e
  by_cases both : l = 0 ∧ u = 0
  · obtain ⟨rfl,rfl⟩ := both
    obtain rfl := le_antisymm lb ub
    simp [rlShift]
  have sd : D 1 0 = rlSlope l u t := by
    rcases d0 with ⟨a,q,g⟩|⟨a,q,g⟩|⟨a,q,g⟩
    · exact g.trans (by simp [rlSlope,a,q])
    · have y : u ≠ 0 := fun hu => both ⟨le_antisymm (q.trans hu.le) a,hu⟩
      exact g.trans (by simp [rlSlope,not_lt.mpr a,a,y])
    · have y : ¬0 ≤ l := fun hh => both ⟨le_antisymm (a.trans q) hh,le_antisymm q (hh.trans a)⟩
      exact g.trans (by simp [rlSlope,y,not_lt.mpr q])
  rw [sd] at e
  simp only [shift131]
  exact e

private theorem bias131 (N : RlNet n) (I : RlBox n) (x : RlVec (n 0))
    (k : ℕ) (a : RlVec (n (k+1))) (up : Bool) :
    rlDot (rlPull N k a) (rlPhi N x k) + rlBias N I k a up =
      ∑ r, a r * (rlOut N k x r - rlShift up (I.lo k r) (I.hi k r) (a r)) := by
  unfold rlPull rlDot rlBias rlOut
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [rlDot,mul_assoc,← Finset.mul_sum]
  ring

private theorem toBack131 (s : Audit.A10859s1.claim_1) : Audit.A10859.claim_1 := by
  intro n N h p hp c ε _
  refine ⟨bounds131 N hp c ε h,?_⟩
  intro I ok
  refine ⟨_,_,rfl,rfl,?_⟩
  intro j x hx
  have step : ∀ k ≤ h, ∀ w : RlVec (n k),
      rlBackward N I false x k w ≤ rlDot w (rlPhi N x k) ∧
      rlDot w (rlPhi N x k) ≤ rlBackward N I true x k w := by
    intro k hk w
    induction k with
    | zero => simp [rlBackward,rlPhi]
    | succ k ih =>
      let a := rlA I k w
      obtain ⟨left,right⟩ := ih (by omega) (rlPull N k a)
      have q (r : Fin (n (k+1))) :=
        scalar131 s _ _ _ (w r) (I.tie k r) (ok x hx k hk r).1 (ok x hx k hk r).2
      rw [rlBackward,rlBackward]
      refine ⟨le_trans (add_le_add_left left (rlBias N I k a false)) ?_,
        le_trans ?_ (add_le_add_left right (rlBias N I k a true))⟩
      · rw [bias131, rlPhi]
        exact Finset.sum_le_sum (fun r _ => (q r).1)
      · rw [bias131, rlPhi]
        exact Finset.sum_le_sum (fun r _ => (q r).2)
  exact ⟨add_le_add_left (step h le_rfl (N.w h j)).1 _, add_le_add_left (step h le_rfl (N.w h j)).2 _⟩

theorem solution : Audit.A10859.claim_1 ↔ Audit.A10859s1.claim_1 :=
  ⟨toExplicit131, toBack131⟩

end Sub.S10864
