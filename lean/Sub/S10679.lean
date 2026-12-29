import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10679

/-
约定与边界
counts w.1 w.2 依冻结定义计数原文的 B(1;2,3,3;ℓ,n)，即和为 n 的 ℓ 个正整数，
按不增顺序排列。模二的允许余数为零和一，只有偶数可重复。相隔两个位置时，
前项至少比后项大二，前项为偶数时严格大于后项加二。至多两个部件不超过二。
空分拆计一次。取 a = N₁ − N₂ 和 b = N₂，两个 evenFac 分别为原文下标 a 和 b 的
有限 q² 阶乘。无穷积 (−xq^(1+2N₂);q²)∞ 由 HasProd 指定其值 P b。
x 和 q 都取复数，‖q‖ < 1，两个二重和用 HasSum 显式要求收敛至同一个 z。
以下按部件一和二的重数建立递推，直接验证右侧级数满足相同递推。
-/

open scoped Classical
open Filter Topology

def ordP (a : List ℕ) : Prop :=
  (∀ z ∈ a, 0 < z) ∧ a.Pairwise (fun x y => y ≤ x ∧ (x = y → x % 2 = 0))

def testW (k z : ℕ) : Bool := decide (2*k ≤ z ∧ z ≤ 2*k+2)

def win (k : ℕ) (a : List ℕ) := (a.filter (testW k)).length

def gapP (a : List ℕ) : Prop :=
  ∀ i, ∀ h : i+2 < a.length, a[i+2] + 2 + (1-a[i]%2) ≤ a[i]

lemma ordTail {x : ℕ} {a : List ℕ} (h : ordP (x::a)) : ordP a :=
  ⟨fun z hz => h.1 z (by simp [hz]), (List.pairwise_cons.mp h.2).2⟩

lemma headBound {x : ℕ} {a : List ℕ} (h : ordP (x::a)) (z : ℕ) (hz : z ∈ a) :
    z ≤ x := ((List.pairwise_cons.mp h.2).1 z hz).1

lemma gapTail {x : ℕ} {a : List ℕ} (h : gapP (x::a)) : gapP a := by
  intro i hi
  simpa only [show i+1+2 = i+2+1 by omega, List.getElem_cons_succ] using h (i+1) (by simp; omega)

lemma windowBound {a : List ℕ} (o : ordP a) (h : gapP a) (k : ℕ) : win k a ≤ 2 := by
  induction a with
  | nil => simp [win]
  | cons x l ih =>
    by_cases hx : testW k x = true
    · cases l with
      | nil => simp [win, hx]
      | cons y l =>
        cases l with
        | nil => exact (List.length_filter_le _ _).trans (by simp)
        | cons z l =>
          have h0 : z + 2 + (1-x%2) ≤ x := h 0 (by simp)
          simp only [testW, decide_eq_true_eq] at hx
          have hz : z < 2*k := by omega
          have he : (z::l).filter (testW k) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro t ht
            have ht' : t ≤ z := by
              rcases List.mem_cons.mp ht with rfl | ht
              · exact le_rfl
              · exact headBound (ordTail (ordTail o)) t ht
            simp only [testW, decide_eq_true_eq]
            omega
          unfold win
          rw [List.filter_cons, List.filter_cons, he]
          split_ifs <;> simp
    · simpa [win, List.filter_cons, hx] using ih (ordTail o) (gapTail h)

lemma gapWindow {a : List ℕ} (o : ordP a) (h : ∀ k, win k a ≤ 2) : gapP a := by
  induction a with
  | nil => simp [gapP]
  | cons x l ih =>
    have ht (k : ℕ) : win k l ≤ 2 := by
      have hb := h k
      unfold win at *
      rw [List.filter_cons] at hb
      split at hb
      · simp only [List.length_cons] at hb; omega
      · exact hb
    rintro (_|i) hi
    · cases l with
      | nil => simp at hi
      | cons y l =>
        cases l with
        | nil => simp at hi
        | cons z l =>
          change z + 2 + (1-x%2) ≤ x
          by_contra bad
          have hxy := headBound o y (by simp)
          have hyz := headBound (ordTail o) z (by simp)
          have hx := o.1 x (by simp)
          let k := (x-1)/2
          have mem (t : ℕ) (ht : z ≤ t) (ht' : t ≤ x) : testW k t = true := by
            simp only [testW, decide_eq_true_eq, k]
            omega
          have hb := h k
          simp [win, mem x (by omega) le_rfl, mem y hyz hxy, mem z le_rfl (by omega)] at hb
    · simpa using ih (ordTail o) ht i (by simp at hi; omega)

def allowed (i : ℕ) (a : List ℕ) : Prop :=
  ordP a ∧ win 0 a ≤ i ∧ ∀ k, win (k+1) a ≤ 2

lemma winZero (a : List ℕ) : win 0 a = (a.filter (· ≤ 2)).length := by
  simp [win, show testW 0 = fun z => decide (z ≤ 2) by funext z; simp [testW]]

lemma allWin {a : List ℕ} {i : ℕ} (hi : i ≤ 2) (h : allowed i a) (k : ℕ) :
    win k a ≤ 2 := by
  cases k with
  | zero => exact h.2.1.trans hi
  | succ k => exact h.2.2 k

lemma allowedTwo (a : List ℕ) : allowed 2 a ↔ Audit.A8199.b33 a := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, gapWindow h.1 (allWin le_rfl h), winZero a ▸ h.2.1⟩
  · rintro ⟨p,o,g,b⟩
    exact ⟨⟨p,o⟩, by rwa [winZero], fun k => windowBound ⟨p,o⟩ g _⟩

abbrev PartP (i : ℕ) := {a : List ℕ // allowed i a}

lemma countBound {i : ℕ} (hi : i ≤ 2) (a : PartP i) (t : ℕ) : a.val.count t ≤ 2 := by
  have H := allWin hi a.property (t/2)
  refine le_trans ?_ H
  unfold win
  have eq : testW (t/2) t = true := by simp only [testW, decide_eq_true_eq]; omega
  suffices ∀ l : List ℕ, l.count t ≤ (l.filter (testW (t/2))).length from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = t
    · subst x; simpa [eq] using ih
    · rw [List.count_cons_of_ne hx, List.filter_cons]
      split
      · simp only [List.length_cons]; omega
      · exact ih

def codeP {i : ℕ} (a : PartP i) :=
  (a.val.toFinset, a.val.toFinset.filter fun t => a.val.count t = 2)

lemma codeInj {i : ℕ} (hi : i ≤ 2) : Function.Injective (codeP (i := i)) := by
  intro a b e
  apply Subtype.ext
  refine List.Perm.eq_of_pairwise (le := fun x y => y ≤ x ∧ (x=y → x%2=0))
    (fun x y _ _ h g => le_antisymm g.1 h.1) a.property.1.2 b.property.1.2 ?_
  refine List.perm_iff_count.mpr fun t => ?_
  have h := congrArg (fun p : Finset ℕ × Finset ℕ => t ∈ p.1) e
  have g := congrArg (fun p : Finset ℕ × Finset ℕ => t ∈ p.2) e
  simp [codeP, ← List.count_pos_iff] at h g
  have := countBound hi a t
  have := countBound hi b t
  omega

def wtP (x q : ℂ) (l : List ℕ) := x^l.length * q^l.sum

lemma wtProd (x q : ℝ) (l : List ℕ) :
    (l.map (fun i => x*q^i)).prod = x^l.length * q^l.sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ, pow_add]
    ring

lemma wtSummable {i : ℕ} (hi : i ≤ 2) (x q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun a : PartP i => wtP x q a.val) := by
  let f (n : ℕ) := ‖x‖ * ‖q‖ ^ n
  have hf : Summable f :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hg := summable_finsetProd_of_summable_nonneg (fun n => show 0 ≤ f n by unfold f; positivity) hf
  have hs := hg.mul_of_nonneg hg (fun s => Finset.prod_nonneg fun j _ => by unfold f; positivity)
    (fun s => Finset.prod_nonneg fun j _ => by unfold f; positivity)
  apply summable_norm_iff.mp
  refine (hs.comp_injective (codeInj hi)).congr fun a => ?_
  simp only [Function.comp_apply, codeP, wtP, norm_mul, norm_pow, ← wtProd, f,
    Finset.prod_list_map_count, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro n hn
  have hn' := List.count_pos_iff.mpr (List.mem_toFinset.mp hn)
  have hn'' := countBound hi a n
  rcases (show a.val.count n = 1 ∨ a.val.count n = 2 by omega) with h|h <;> simp [h, sq]

noncomputable def leftP (i : ℕ) (q x : ℂ) := ∑' a : PartP i, wtP x q a.val

lemma leftCont {i : ℕ} (hi : i ≤ 2) (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (leftP i q) (𝓝 0) (𝓝 1) := by
  have h0 : leftP i q 0 = 1 := by
    let e : PartP i := ⟨[], by simp [allowed, ordP, win]⟩
    unfold leftP
    rw [tsum_eq_single e]
    · simp [wtP, e]
    intro b hb
    have hh : b.val.length ≠ 0 := fun h => hb (Subtype.ext (List.length_eq_zero_iff.mp h))
    simp [wtP, zero_pow hh]
  rw [← h0]
  apply tendsto_tsum_of_dominated_convergence (wtSummable hi 1 q hq).norm
  · intro k
    unfold wtP
    exact (tendsto_id.pow _).mul tendsto_const_nhds
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with x hx a
    simp only [Metric.mem_ball, dist_zero_right] at hx
    simp only [wtP, norm_mul, norm_pow, one_pow, one_mul]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)

abbrev fibP (w : ℕ × ℕ) :=
  {a : List ℕ // Audit.A8199.b33 a ∧ a.length = w.1 ∧ a.sum = w.2}

def fibMap (u : (w : ℕ × ℕ) × fibP w) : PartP 2 :=
  ⟨u.2.val, (allowedTwo _).mpr u.2.property.1⟩

lemma leftCounts (x q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun w : ℕ × ℕ => (Audit.A8199.counts w.1 w.2 : ℂ) * x^w.1 * q^w.2)
      (leftP 2 q x) := by
  let e : ((w : ℕ × ℕ) × fibP w) ≃ PartP 2 := {
    toFun := fibMap
    invFun := fun a => ⟨(a.val.length,a.val.sum), a.val, (allowedTwo _).mp a.property, rfl, rfl⟩
    left_inv := by
      rintro ⟨⟨l,n⟩,a,ha,hl,hn⟩
      dsimp at hl hn
      subst l n
      rfl
    right_inv := fun a => rfl }
  have hs : HasSum (fun a : PartP 2 => wtP x q a.val) (leftP 2 q x) :=
    (wtSummable (i := 2) (by decide) x q hq).hasSum
  rw [← e.hasSum_iff] at hs
  refine hs.sigma fun w => ?_
  have hc (a : fibP w) : wtP x q (e ⟨w,a⟩).val = x^w.1 * q^w.2 := by
    change wtP x q a.val = _
    rw [wtP, a.property.2.1, a.property.2.2]
  simp only [Function.comp_apply, hc, Audit.A8199.counts, mul_assoc]
  change HasSum (fun _ : fibP w => x^w.1 * q^w.2) ((Nat.card (fibP w) : ℂ) * _)
  have hh := hs.summable.sigma_factor w
  simp only [Function.comp_apply, hc] at hh
  rw [hh.hasSum_iff, tsum_const, nsmul_eq_mul]

abbrev EndP (i : ℕ) := {t : List ℕ // ordP t ∧ (∀ z ∈ t, z ≤ 2) ∧ t.length ≤ i}

def joinP (a t : List ℕ) := a.map (· + 2) ++ t

lemma joinOrd {a t : List ℕ} (p : ∀ z ∈ a, 0 < z) (o : ordP t) (b : ∀ z ∈ t, z ≤ 2) :
    ordP (joinP a t) ↔ ordP a := by
  have H : ∀ z ∈ joinP a t, 0 < z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      omega
    · exact o.1 z h
  have E : (fun x y : ℕ => y+2 ≤ x+2 ∧ (x+2=y+2 → (x+2)%2=0)) =
      (fun x y : ℕ => y ≤ x ∧ (x=y → x%2=0)) := by
    funext x y; apply propext; omega
  unfold ordP
  rw [and_iff_right H, and_iff_right p, joinP, List.pairwise_append, List.pairwise_map, E]
  refine and_iff_left ⟨o.2, ?_⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have := p z hz
  have := b y hy
  omega

lemma joinZero {a t : List ℕ} (p : ∀ z ∈ a, 0 < z) (b : ∀ z ∈ t, z ≤ 2) :
    (joinP a t).filter (· ≤ 2) = t := by
  rw [joinP, List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append, List.filter_eq_self.mpr]
  · intro z h; exact decide_eq_true (b z h)
  · intro z h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have := p v hv
    simp; omega

lemma joinWin {a t : List ℕ} (b : ∀ z ∈ t, z ≤ 2) (k : ℕ) :
    win (k+1) (joinP a t) = win k a + if k = 0 then t.count 2 else 0 := by
  have he : (testW (k+1)) ∘ (fun z => z + 2) = testW k := by
    funext z
    simp only [Function.comp_apply, testW, decide_eq_decide]
    omega
  simp only [win, joinP, List.filter_append, List.length_append, List.filter_map, he, List.length_map]
  congr 1
  induction t with
  | nil => simp
  | cons x t ih =>
    have hx := b x (by simp)
    have ht := ih (fun z h => b z (by simp [h]))
    rw [List.filter_cons, List.count_cons]
    by_cases hk : k = 0
    · subst k
      by_cases h : x = 2
      · subst x; simpa [testW] using ht
      · have he : testW (0+1) x = false := by simp [testW]; omega
        simp only [he, Bool.false_eq_true, ↓reduceIte, show (x == 2) = false from beq_eq_false_iff_ne.mpr h, add_zero]
        simpa using ht
    · have he : testW (k+1) x = false := by simp [testW]; omega
      simp [he, hk] at ht ⊢
      exact ht

lemma joinAllowed {i : ℕ} (hi : i ≤ 2) (t : EndP i) (a : List ℕ) (p : ∀ z ∈ a, 0 < z) :
    allowed i (joinP a t.val) ↔ allowed (2 - t.val.count 2) a := by
  have hb := t.property.2.1
  have ht : t.val.count 2 ≤ 2 := by
    exact List.count_le_length.trans (t.property.2.2.trans hi)
  simp only [allowed, joinOrd p t.property.1 hb, winZero (joinP _ _), joinZero p hb,
    t.property.2.2, true_and, joinWin hb]
  constructor
  · rintro ⟨o,H⟩
    have h0 := H 0
    simp only [ite_true] at h0
    exact ⟨o, by omega, fun k => by simpa using H (k+1)⟩
  · rintro ⟨o,h0,H⟩
    refine ⟨o, fun k => ?_⟩
    cases k with
    | zero => simp; omega
    | succ k => simpa using H k

abbrev Pieces (i : ℕ) := (t : EndP i) × PartP (2 - t.val.count 2)

def assemble {i : ℕ} (hi : i ≤ 2) (u : Pieces i) : PartP i :=
  ⟨joinP u.2.val u.1.val, (joinAllowed hi u.1 _ u.2.property.1.1).mpr u.2.property⟩

lemma decompose {a : List ℕ} (o : ordP a) :
    ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ joinP l (a.filter (· ≤ 2)) = a := by
  induction a with
  | nil => exact ⟨[], by simp [joinP]⟩
  | cons x a ih =>
    by_cases hx : x ≤ 2
    · have h : (x::a).filter (· ≤ 2) = x::a := by
        apply List.filter_eq_self.mpr
        intro z hz
        apply decide_eq_true
        rcases List.mem_cons.mp hz with rfl|h
        · exact hx
        · exact (headBound o z h).trans hx
      exact ⟨[], by simp [h, joinP]⟩
    obtain ⟨l,p,e⟩ := ih (ordTail o)
    refine ⟨(x-2)::l, ?_, ?_⟩
    · simp only [List.forall_mem_cons]; exact ⟨by omega,p⟩
    · simp [joinP, hx, show x-2+2 = x by omega, show l.map (·+2) ++ a.filter (· ≤ 2) = a from e]

lemma assembleBij {i : ℕ} (hi : i ≤ 2) : Function.Bijective (assemble hi) := by
  constructor
  · rintro ⟨t,a⟩ ⟨u,b⟩ e
    have he : joinP a.val t.val = joinP b.val u.val := congrArg Subtype.val e
    have et : t = u := by
      apply Subtype.ext
      rw [← joinZero a.property.1.1 t.property.2.1, he, joinZero b.property.1.1 u.property.2.1]
    subst u
    unfold joinP at he
    have hm := List.append_cancel_right he
    have ha : a = b := Subtype.ext (List.map_injective_iff.mpr (fun x y h => by omega) hm)
    rw [ha]
  · intro a
    obtain ⟨l,p,e⟩ := decompose a.property.1
    let t : EndP i := ⟨a.val.filter (· ≤ 2),
      ⟨fun z hz => a.property.1.1 z (List.mem_filter.mp hz).1,
        a.property.1.2.filter _⟩,
      fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2,
      by rw [← winZero]; exact a.property.2.1⟩
    have h : allowed (2 - t.val.count 2) l := (joinAllowed hi t l p).mp
      (show allowed i (joinP l (a.val.filter (· ≤ 2))) from e.symm ▸ a.property)
    exact ⟨⟨t, l, h⟩, Subtype.ext e⟩

lemma wtJoin (x q : ℂ) (a t : List ℕ) :
    wtP x q (joinP a t) = wtP x q t * wtP (x * q^2) q a := by
  have hs : (a.map (· + 2)).sum = a.sum + 2*a.length := by
    induction a with
    | nil => simp
    | cons z l ih => simp [ih]; omega
  simp only [wtP, joinP, List.length_append, List.length_map, List.sum_append, hs,
    pow_add, pow_mul, mul_pow]
  ring

lemma leftSplit {i : ℕ} (hi : i ≤ 2) (x q : ℂ) (hq : ‖q‖ < 1) :
    leftP i q x = ∑' t : EndP i, wtP x q t.val * leftP (2 - t.val.count 2) q (x*q^2) := by
  have hs : HasSum (fun a : PartP i => wtP x q a.val) (leftP i q x) :=
    (wtSummable hi x q hq).hasSum
  let e := Equiv.ofBijective (assemble hi) (assembleBij hi)
  rw [← e.hasSum_iff] at hs
  symm
  apply HasSum.tsum_eq
  refine hs.sigma fun t => ?_
  change HasSum (fun a : PartP (2-t.val.count 2) => wtP x q (joinP a.val t.val)) _
  simp only [wtJoin]
  exact (wtSummable (Nat.sub_le 2 (t.val.count 2)) (x*q^2) q hq).hasSum.mul_left _


lemma endCases {i : ℕ} (hi : i ≤ 2) (t : EndP i) :
    t.val = [] ∨ t.val = [1] ∨ t.val = [2] ∨ t.val = [2,1] ∨ t.val = [2,2] := by
  rcases t with ⟨l,⟨p,o⟩,b,h⟩
  dsimp only
  match l with
  | [] => simp
  | [x] =>
    have := p x (by simp)
    have := b x (by simp)
    simp; omega
  | [x,y] =>
    have := p x (by simp)
    have := p y (by simp)
    have := b x (by simp)
    simp at o ⊢
    omega
  | x::y::z::l => simp at h; omega

lemma left0 (x q : ℂ) (hq : ‖q‖ < 1) :
    leftP 0 q x = leftP 2 q (x*q^2) := by
  rw [leftSplit (by decide : 0 ≤ 2) x q hq]
  let t0 : EndP 0 := ⟨[], by simp [ordP]⟩
  let s : Finset (EndP 0) := {t0}
  rw [tsum_eq_sum (s := s)]
  · simp [s, t0, wtP]
    
  intro b hb
  exfalso
  apply hb
  have h := endCases (by decide : 0 ≤ 2) b
  have hl := b.property.2.2
  simp only [s, Finset.mem_singleton, Subtype.ext_iff, t0]
  rcases h with h|h|h|h|h <;> simp [h] at hl ⊢

lemma left1 (x q : ℂ) (hq : ‖q‖ < 1) :
    leftP 1 q x = (1+x*q)*leftP 2 q (x*q^2) + (x*q^2)*leftP 1 q (x*q^2) := by
  rw [leftSplit (by decide : 1 ≤ 2) x q hq]
  let t0 : EndP 1 := ⟨[], by simp [ordP]⟩
  let t1 : EndP 1 := ⟨[1], by simp [ordP]⟩
  let t2 : EndP 1 := ⟨[2], by simp [ordP]⟩
  let s : Finset (EndP 1) := {t0, t1, t2}
  rw [tsum_eq_sum (s := s)]
  · simp [s, t0, t1, t2, wtP, Finset.sum_insert]
    ring
  intro b hb
  exfalso
  apply hb
  have h := endCases (by decide : 1 ≤ 2) b
  have hl := b.property.2.2
  simp only [s, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, t0, t1, t2]
  rcases h with h|h|h|h|h <;> simp [h] at hl ⊢

lemma left2 (x q : ℂ) (hq : ‖q‖ < 1) :
    leftP 2 q x = (1+x*q)*leftP 2 q (x*q^2) + (1+x*q)*(x*q^2)*leftP 1 q (x*q^2) + (x*q^2)^2*leftP 0 q (x*q^2) := by
  rw [leftSplit (by decide : 2 ≤ 2) x q hq]
  let t0 : EndP 2 := ⟨[], by simp [ordP]⟩
  let t1 : EndP 2 := ⟨[1], by simp [ordP]⟩
  let t2 : EndP 2 := ⟨[2], by simp [ordP]⟩
  let t3 : EndP 2 := ⟨[2,1], by simp [ordP]⟩
  let t4 : EndP 2 := ⟨[2,2], by simp [ordP]⟩
  let s : Finset (EndP 2) := {t0, t1, t2, t3, t4}
  rw [tsum_eq_sum (s := s)]
  · simp [s, t0, t1, t2, t3, t4, wtP, Finset.sum_insert]
    ring
  intro b hb
  exfalso
  apply hb
  have h := endCases (by decide : 2 ≤ 2) b
  have hl := b.property.2.2
  simp only [s, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, t0, t1, t2, t3, t4]
  rcases h with h|h|h|h|h <;> simp [h] at hl ⊢



lemma qSmall {q : ℂ} (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

lemma facStep (q : ℂ) (n : ℕ) : Audit.A8199.evenFac q (n+1) =
    Audit.A8199.evenFac q n * (1 - (q^2)^(n+1)) := by
  rw [Audit.A8199.evenFac, Finset.prod_range_succ, pow_mul]; rfl

lemma facUnit {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : 1 - (q^2)^(n+1) ≠ 0 := by
  have h : ‖(q^2)^(n+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (qSmall hq) (by omega)
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

lemma facNZ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : Audit.A8199.evenFac q n ≠ 0 := by
  induction n with
  | zero => simp [Audit.A8199.evenFac]
  | succ n ih => rw [facStep]; exact mul_ne_zero ih (facUnit hq n)

lemma facBound {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(Audit.A8199.evenFac q n)⁻¹‖ ≤ C := by
  let f := fun n : ℕ => -((q^2)^(n+1))
  have hs : Summable (fun n => ‖f n‖) := by
    simp only [f, norm_neg]
    exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one (qSmall hq))).norm
  have hn := tprod_one_add_ne_zero_of_summable (fun n => show 1+f n ≠ 0 from facUnit hq n) hs
  have ht := ((multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat.inv₀ hn).norm
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  have h (n : ℕ) : ‖(Audit.A8199.evenFac q n)⁻¹‖ ≤ C := by
    simp only [Audit.A8199.evenFac, pow_mul, sub_eq_add_neg]
    exact hC (Set.mem_range_self n)
  exact ⟨C, (norm_nonneg _).trans (h 0), h⟩

noncomputable def coreP (q u : ℂ) := ∏' j : ℕ, (1 + u * (q^2)^j)

lemma coreMult {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable (fun j : ℕ => 1 + u * (q^2)^j) :=
  multipliable_one_add_of_summable ((summable_geometric_of_norm_lt_one (qSmall hq)).mul_left u).norm

lemma coreStep {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    coreP q u = (1+u) * coreP q (u*q^2) := by
  have he : (fun j : ℕ => 1 + u * (q^2)^(j+1)) =
      (fun j : ℕ => 1 + u*q^2 * (q^2)^j) := by
    funext j; rw [pow_succ]; ring
  unfold coreP
  rw [tprod_eq_zero_mul' (f := fun j : ℕ => 1+u*(q^2)^j) (by rw [he]; exact coreMult hq _)]
  rw [he, pow_zero, mul_one]

lemma coreCont {q : ℂ} (hq : ‖q‖ < 1) : Continuous (coreP q) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hs := ((summable_geometric_of_norm_lt_one (qSmall hq)).norm).mul_left (‖u‖+1)
  refine tendsto_tprod_one_add_of_dominated_convergence
    (f := fun v j => v*(q^2)^j) (g := fun j => u*(q^2)^j) hs
    (fun j => tendsto_id.mul tendsto_const_nhds) ?_
  filter_upwards [Metric.ball_mem_nhds u one_pos] with v hv j
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hd : dist v u < 1 := hv
  rw [dist_eq_norm] at hd
  linarith [norm_sub_norm_le v u]

noncomputable def prodP (q x : ℂ) (b : ℕ) := coreP q (x*q*(q^2)^b)

lemma prodHas (x q : ℂ) (hq : ‖q‖ < 1) (b : ℕ) :
    HasProd (fun i : ℕ => 1+x*q^(1+2*b+2*i)) (prodP q x b) := by
  convert (coreMult hq (x*q*(q^2)^b)).hasProd using 1
  funext i
  simp only [pow_add, pow_mul, pow_one, mul_assoc]
  rfl

lemma prodShift (q x : ℂ) (b : ℕ) : prodP q x (b+1) = prodP q (x*q^2) b := by
  unfold prodP
  rw [pow_succ]
  congr 1
  ring

lemma prodStep {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (b : ℕ) :
    prodP q x b = (1+x*q*(q^2)^b)*prodP q (x*q^2) b := by
  unfold prodP
  rw [coreStep hq]
  congr 2
  ring

lemma gaussSum {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => r^(n^2)*R^n) := by
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  have ht : Tendsto (fun n : ℕ => r^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hl).mul_const R
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ = (r^(2*n+1)*R)*(r^(n^2)*R^n) := by
      rw [show (n+1)^2 = (2*n+1)+n^2 by ring, pow_add, pow_succ R]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr hl.le (show n ≤ 2*n+1 by omega)) hR) hn.le

noncomputable def termP (q x : ℂ) (a b : ℕ) :=
  (q^2)^((a+b)^2+b^2) * prodP q x b * x^(a+2*b) /
    (Audit.A8199.evenFac q a * Audit.A8199.evenFac q b)

noncomputable def rowP (q : ℂ) (k : ℕ) (x : ℂ) (w : ℕ × ℕ) :=
  ((q^2)^(w.1+w.2))^k * termP q x w.1 w.2

noncomputable def rightP (k : ℕ) (q x : ℂ) := ∑' w, rowP q k x w

lemma rowMajor {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ g : ℕ × ℕ → ℝ, Summable g ∧ ∀ k x, ‖x‖ ≤ R → ∀ w, ‖rowP q k x w‖ ≤ g w := by
  obtain ⟨C,hC,hf⟩ := facBound hq
  have hb := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    (coreCont hq).norm.continuousOn
  obtain ⟨B,hB⟩ := hb
  let r := ‖q^2‖
  have hr : 0 ≤ r := norm_nonneg _
  have hl : r < 1 := qSmall hq
  have hp (x : ℂ) (hx : ‖x‖ ≤ R) (b : ℕ) : ‖prodP q x b‖ ≤ B := by
    apply hB
    refine ⟨x*q*(q^2)^b, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hl.le)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hq.le).trans hx)
  have hB0 := (norm_nonneg _).trans (hp 0 (by simpa) 0)
  have hs := (gaussSum hr hl R hR).mul_of_nonneg (gaussSum hr hl (R^2) (sq_nonneg _))
    (fun i => by positivity) (fun i => by positivity)
  refine ⟨_, hs.mul_right (B*(C*C)), ?_⟩
  rintro k x hx ⟨a,b⟩
  simp only [rowP, termP, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
  have h1 : (r^(a+b))^k ≤ 1 :=
    pow_le_one₀ (by positivity) (pow_le_one₀ hr hl.le)
  have h2 : r^((a+b)^2+b^2) ≤ r^(a^2+b^2) :=
    pow_le_pow_of_le_one hr hl.le (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_add_right a b) _) _)
  calc
    _ ≤ 1 * (r^(a^2+b^2)*B*R^(a+2*b)*(C*C)) := by
      simp only [r, norm_pow] at h1 h2 ⊢
      gcongr <;> first | exact hp x hx b | apply hf
    _ = _ := by rw [pow_add, pow_add, pow_mul R]; ring


lemma rowSummable {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (x : ℂ) :
    Summable (rowP q k x) := by
  obtain ⟨g,hg,h⟩ := rowMajor hq ‖x‖ (norm_nonneg _)
  exact hg.of_norm_bounded (h k x le_rfl)

lemma rightCont {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (rightP k q) (𝓝 0) (𝓝 1) := by
  have h0 : rightP k q 0 = 1 := by
    unfold rightP
    rw [tsum_eq_single (0,0)]
    · simp [rowP, termP, prodP, coreP, Audit.A8199.evenFac]
    rintro ⟨a,b⟩ h
    have hn : a+2*b ≠ 0 := by simp at h; omega
    simp [rowP, termP, zero_pow hn]
  rw [← h0]
  obtain ⟨g,hg,h⟩ := rowMajor hq 1 zero_le_one
  refine tendsto_tsum_of_dominated_convergence (f := fun x => rowP q k x) hg ?_ ?_
  · intro w
    have hc : Continuous (fun x => coreP q (x*q*(q^2)^w.2)) :=
      (coreCont hq).comp (by fun_prop : Continuous (fun x => x*q*(q^2)^w.2))
    change ContinuousAt (fun x => rowP q k x w) 0
    unfold rowP termP prodP
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with x hx
    exact h k x (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le)


noncomputable def baseP (q x : ℂ) (a b : ℕ) :=
  (q^2)^((a+b)^2+b^2) * prodP q (x*q^2) b * x^(a+2*b) /
    (Audit.A8199.evenFac q a * Audit.A8199.evenFac q b)

lemma baseNow {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (a b : ℕ) :
    termP q x a b = (1+x*q*(q^2)^b)*baseP q x a b := by
  unfold termP baseP
  rw [prodStep hq x b]
  ring

lemma baseNext (q x : ℂ) (a b : ℕ) :
    termP q (x*q^2) a b = (q^2)^a*((q^2)^b)^2*baseP q x a b := by
  unfold termP baseP
  rw [mul_pow, pow_add (q^2) a, mul_comm 2 b, pow_mul (q^2) b 2]
  ring

lemma baseA {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (a b : ℕ) :
    (q^2)^b*(1-(q^2)^(a+1))*baseP q x (a+1) b =
    x*q^2 * rowP q 1 (x*q^2) (a,b) := by
  simp only [rowP, pow_one, baseNext, baseP]
  rw [facStep, mul_assoc (Audit.A8199.evenFac q a), mul_comm (1-_) (Audit.A8199.evenFac q b),
    ← mul_assoc (Audit.A8199.evenFac q a), div_mul_eq_div_div, mul_assoc ((q^2)^b),
    mul_div_cancel₀ _ (facUnit hq a)]
  rw [show (a+1+b)^2+b^2 = ((a+b)^2+b^2)+(a+b)+(a+b)+1 by ring,
    show a+1+2*b = a+2*b+1 by omega]
  simp only [pow_add, pow_one]
  ring

lemma baseB {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (a b : ℕ) :
    (1-(q^2)^(b+1))*baseP q x a (b+1) =
    (x*q^2)^2 * termP q (x*q^2*q^2) a b := by
  unfold baseP termP
  rw [facStep, ← mul_assoc (Audit.A8199.evenFac q a), div_mul_eq_div_div,
    mul_div_cancel₀ _ (facUnit hq b), prodShift]
  rw [show (a+(b+1))^2+(b+1)^2 = ((a+b)^2+b^2)+(a+2*b)+(a+2*b)+2 by ring,
    show a+2*(b+1) = a+2*b+2 by omega]
  simp only [pow_add, mul_pow]
  ring

noncomputable def diffA (q x : ℂ) (w : ℕ × ℕ) :=
  (q^2)^w.2*(1-(q^2)^w.1)*baseP q x w.1 w.2

noncomputable def diffB (q x : ℂ) (k : ℕ) (w : ℕ × ℕ) :=
  ((q^2)^(w.1+w.2))^k * ((1-(q^2)^w.2)*baseP q x w.1 w.2)

lemma sumA {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    HasSum (diffA q x) (x*q^2 * rightP 1 q (x*q^2)) := by
  let s (w : ℕ × ℕ) := (w.1+1,w.2)
  have hinj : Function.Injective s := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [s] using h
  rw [← hinj.hasSum_iff]
  · exact ((rowSummable hq 1 (x*q^2)).hasSum.mul_left _).congr_fun fun w => baseA hq x w.1 w.2
  · rintro ⟨a|a,b⟩ h
    · simp [diffA]
    · exact (h ⟨(a,b),rfl⟩).elim

lemma sumB {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (k : ℕ) :
    HasSum (diffB q x k) ((q^2)^k * ((x*q^2)^2 * rightP k q (x*q^2*q^2))) := by
  let s (w : ℕ × ℕ) := (w.1,w.2+1)
  have hinj : Function.Injective s := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [s] using h
  rw [← hinj.hasSum_iff]
  · refine (((rowSummable hq k (x*q^2*q^2)).hasSum.mul_left ((x*q^2)^2)).mul_left
      ((q^2)^k)).congr_fun ?_
    rintro ⟨a,b⟩
    simp only [Function.comp_apply, s, diffB, rowP, baseB hq, ← add_assoc a b 1, pow_succ (q^2) (a+b),
      mul_pow ((q^2)^(a+b))]
    ring
  · rintro ⟨a,_|b⟩ h
    · simp [diffB]
    · exact (h ⟨(a,b),rfl⟩).elim

lemma eqJ {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    rightP 1 q x = (1+x*q) * rightP 0 q (x*q^2) +
      q^2 * ((x*q^2)^2 * rightP 1 q (x*q^2*q^2)) := by
  have h := ((rowSummable hq 0 (x*q^2)).hasSum.mul_left (1+x*q)).add (sumB hq x 1)
  rw [pow_one (q^2)] at h
  apply HasSum.tsum_eq
  refine h.congr_fun ?_
  rintro ⟨a,b⟩
  simp only [rowP, diffB, pow_zero, pow_one, baseNow hq x, baseNext, pow_add (q^2) a]
  ring

noncomputable def auxP (q x : ℂ) :=
  rightP 1 q x + x*q^2 * rightP 1 q (x*q^2)

lemma eqF {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    rightP 0 q x = (1+x*q) * rightP 0 q (x*q^2) + (1+x*q)*(x*q^2)*auxP q (x*q^2)
      + (x*q^2)^2 * rightP 0 q (x*q^2*q^2) := by
  have h0 : HasSum (rowP q 0 (x*q^2)) (rightP 0 q (x*q^2)) :=
    (rowSummable hq 0 (x*q^2)).hasSum
  have h := ((h0.add ((sumA hq x).add (sumB hq x 1))).mul_left (1+x*q)).add (sumB hq x 0)
  have e : rightP 0 q x = (1+x*q) * (rightP 0 q (x*q^2) +
      (x*q^2 * rightP 1 q (x*q^2) + (q^2)^1 * ((x*q^2)^2 * rightP 1 q (x*q^2*q^2)))) +
      (q^2)^0 * ((x*q^2)^2 * rightP 0 q (x*q^2*q^2)) := by
    apply HasSum.tsum_eq
    refine h.congr_fun ?_
    rintro ⟨a,b⟩
    simp only [rowP, diffA, diffB, pow_zero, pow_one, baseNow hq x, baseNext, pow_add (q^2) a]
    ring
  rw [e, auxP]
  ring

lemma eqH {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    auxP q x = (1+x*q)*rightP 0 q (x*q^2) + x*q^2*auxP q (x*q^2) := by
  unfold auxP
  rw [eqJ hq x]
  ring


noncomputable def maxP (a b c : ℂ) : ℝ := max ‖a‖ (max ‖b‖ ‖c‖)

lemma maxStep {q : ℂ} (hq : ‖q‖ < 1) (x a b c : ℂ) :
    maxP a ((1+x*q)*a + x*q^2*b)
        ((1+x*q)*a + (1+x*q)*(x*q^2)*b + (x*q^2)^2*c)
      ≤ (1+2*‖x‖)^2 * maxP a b c := by
  let M := maxP a b c
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hb : ‖b‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : ‖c‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have h1 : ‖1+x*q‖ ≤ 1+‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hq.le)
  have h2 : ‖x*q^2‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (qSmall hq).le
  have hA : ‖(1+x*q)*a‖ ≤ (1+‖x‖)*M := by rw [norm_mul]; gcongr
  have hB : ‖x*q^2*b‖ ≤ ‖x‖*M := by rw [norm_mul]; gcongr
  have hC : ‖(1+x*q)*(x*q^2)*b‖ ≤ (1+‖x‖)*‖x‖*M := by
    rw [norm_mul, norm_mul]; gcongr
  have hD : ‖(x*q^2)^2*c‖ ≤ ‖x‖^2*M := by rw [norm_mul, norm_pow]; gcongr
  have hm : 0 ≤ ‖x‖ * M := by positivity
  have hm' : 0 ≤ ‖x‖^2*M := by positivity
  change max _ (max _ _) ≤ _ * M
  refine max_le (ha.trans ?_) (max_le ?_ ?_)
  · linarith
  · exact (norm_add_le _ _).trans ((add_le_add hA hB).trans (by linarith))
  · exact (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add hA hC)) hD).trans (by linarith))

lemma uniqueP {q : ℂ} (hq : ‖q‖ < 1) (m : ℂ → ℝ) (h0 : Tendsto m (𝓝 0) (𝓝 0))
    (h : ∀ x, m x ≤ (1+2*‖x‖)^2 * m (x*q^2)) (x : ℂ) : m x ≤ 0 := by
  let v (n : ℕ) := x*(q^2)^n
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (qSmall hq)).const_mul x
  let u (n : ℕ) := 2*‖v n‖
  have hu : Summable (fun n => ‖u n‖) :=
    (((summable_geometric_of_norm_lt_one (qSmall hq)).mul_left x).norm.mul_left (2:ℝ)).norm
  have ht := (multipliable_one_add_of_summable hu).tendsto_prod_tprod_nat
  have he (n : ℕ) : m x ≤ (∏ j ∈ Finset.range n, (1+u j))^2 * m (v n) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_pow, mul_assoc]
      apply ih.trans
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hn : v (n+1) = v n * q^2 := by simp [v,pow_succ,mul_assoc]
      rw [hn]
      exact h (v n)
  have hz := (ht.pow 2).mul (h0.comp hv)
  rw [mul_zero] at hz
  exact ge_of_tendsto hz (Eventually.of_forall he)

noncomputable def errorP (q x : ℂ) :=
  maxP (leftP 2 q x - rightP 0 q x) (leftP 1 q x - auxP q x)
    (leftP 0 q x - rightP 0 q (x*q^2))

lemma errorLimit {q : ℂ} (hq : ‖q‖ < 1) : Tendsto (errorP q) (𝓝 0) (𝓝 0) := by
  have hy : Tendsto (fun x : ℂ => x*q^2) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using ht.mul_const (q^2)
  have hA : Tendsto (auxP q) (𝓝 0) (𝓝 1) := by
    have h := (rightCont hq 1).add (hy.mul ((rightCont hq 1).comp hy))
    rw [zero_mul, add_zero] at h
    exact h
  have h2 := ((leftCont (i := 2) le_rfl q hq).sub (rightCont hq 0)).norm
  have h1 := ((leftCont (by decide : 1 ≤ 2) q hq).sub hA).norm
  have h0 := ((leftCont (by decide : 0 ≤ 2) q hq).sub ((rightCont hq 0).comp hy)).norm
  have ht := h2.max (h1.max h0)
  simp only [sub_self, norm_zero, max_self] at ht
  exact ht

lemma errorStep {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    errorP q x ≤ (1+2*‖x‖)^2 * errorP q (x*q^2) := by
  let y := x*q^2
  let a := leftP 2 q y - rightP 0 q y
  let b := leftP 1 q y - auxP q y
  let c := leftP 0 q y - rightP 0 q (y*q^2)
  have e0 : leftP 0 q x - rightP 0 q (x*q^2) = a := by rw [left0 x q hq]
  have e1 : leftP 1 q x - auxP q x = (1+x*q)*a + x*q^2*b := by
    rw [left1 x q hq, eqH hq x]
    unfold a b y
    ring
  have e2 : leftP 2 q x - rightP 0 q x =
      (1+x*q)*a + (1+x*q)*(x*q^2)*b + (x*q^2)^2*c := by
    rw [left2 x q hq, eqF hq x]
    unfold a b c y
    ring
  unfold errorP
  rw [e0,e1,e2]
  unfold maxP
  simpa only [maxP, max_assoc, max_left_comm, max_comm] using maxStep hq x a b c


theorem prove_claim_2 : Audit.A8199.claim_2 := by
  intro x q hq
  refine ⟨leftP 2 q x, prodP q x, prodHas x q hq, leftCounts x q hq, ?_⟩
  have he := uniqueP hq (errorP q) (errorLimit hq) (errorStep hq) x
  have hm : ‖leftP 2 q x - rightP 0 q x‖ ≤ 0 := (le_max_left _ _).trans he
  have h : leftP 2 q x = rightP 0 q x := sub_eq_zero.mp (norm_le_zero_iff.mp hm)
  rw [h]
  refine (rowSummable hq 0 x).hasSum.congr_fun ?_
  intro w
  simp only [rowP, termP, pow_zero, one_mul, pow_mul]

end Sub.S10679
