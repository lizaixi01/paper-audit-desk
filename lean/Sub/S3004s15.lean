import Mathlib
import Audit.A3004
import Audit.A3004s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s15

open MvPolynomial Finset Audit.A3004s15
variable {k n l : ℕ}

private abbrev PolyK (k : ℕ) := MvPolynomial (Fin k) ℚ

private def mesh (i : Fin n) : ℚ := i.val

private noncomputable def basisAt (v : PolyK k) (i : Fin n) : PolyK k :=
  Polynomial.eval₂RingHom C v (Lagrange.basis univ mesh i)

private theorem meshPower (v : PolyK k) (d : ℕ) (h : d < n) :
    ∑ i : Fin n, C (mesh i ^ d) * basisAt v i = v ^ d := by
  have hj : Set.InjOn (@mesh n) (↑(univ : Finset (Fin n))) := by
    intro i _ j _ e
    exact Fin.ext (by simpa [mesh] using e)
  have hg : (Polynomial.X ^ d : Polynomial ℚ).degree < ↑(univ : Finset (Fin n)).card := by
    rw [Polynomial.degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast h
  have eqn := congrArg (Polynomial.eval₂RingHom C v) (Lagrange.eq_interpolate hj hg)
  simpa [Lagrange.interpolate_apply,basisAt,Polynomial.eval₂_pow] using eqn.symm

private noncomputable def wgt (x : Fin k → PolyK k) (g : Fin k → Fin n) : PolyK k :=
  ∏ i, basisAt (x i) (g i)

private noncomputable def collectGrid (n : ℕ) (x : Fin k → PolyK k)
    (F : (Fin k → ℚ) → ℚ) : PolyK k :=
  ∑ g : Fin k → Fin n, C (F (mesh ∘ g)) * wgt x g

private theorem gridOne (hn : 0 < n) (x : Fin k → PolyK k) :
    collectGrid n x (fun _ => 1) = 1 := by
  have h (i : Fin k) : ∑ j : Fin n, basisAt (x i) j = 1 := by
    simpa using meshPower (x i) 0 hn
  unfold collectGrid wgt
  simp only [map_one,one_mul]
  rw [← Fintype.prod_sum (fun i j => basisAt (x i) (j : Fin n))]
  simp [h]

private theorem gridMono (a : ℚ) (m : Fin k →₀ ℕ) (hm : ∀ i, m i < n) :
    collectGrid n X (fun y => eval y (monomial m a)) = monomial m a := by
  have e : (∏ i, ∑ j : Fin n, C (mesh j ^ m i) * basisAt (X i) j) =
      ∏ i, (X i : PolyK k) ^ m i := by
    exact prod_congr rfl fun i _ => meshPower _ _ (hm i)
  rw [Fintype.prod_sum] at e
  unfold collectGrid wgt
  simp only [eval_monomial, Function.comp_apply]
  rw [monomial_eq,Finsupp.prod_fintype m (fun i j => (X i : PolyK k)^j) (by simp)]
  have t (g : Fin k → Fin n) := Finsupp.prod_fintype m (fun i j => mesh (g i)^j) (by simp)
  simp only [t,map_mul,map_prod]
  rw [← e, Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc,← Finset.prod_mul_distrib]

private theorem gridPoly (q : PolyK k) (hn : q.totalDegree < n) :
    collectGrid n X (fun y => eval y q) = q := by
  have h (m) (hm : m ∈ q.support) (i : Fin k) : m i < n :=
    lt_of_le_of_lt ((le_degreeOf_of_mem_support i hm).trans (degreeOf_le_totalDegree _ _)) hn
  rw [q.as_sum]
  unfold collectGrid
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun m hm => gridMono _ _ (h m hm)

private def trade (s : Finset (Fin k)) :
    Equiv.Perm ((Fin k → Fin n) × (Fin k → Fin n)) :=
  let a : ((Fin k → Fin n) × (Fin k → Fin n)) → ((Fin k → Fin n) × (Fin k → Fin n)) :=
    fun t => (fun i => if i ∈ s then t.2 i else t.1 i,
              fun i => if i ∈ s then t.1 i else t.2 i)
  have ha : Function.Involutive a := by
    intro t
    apply Prod.ext <;> funext i <;> by_cases he : i ∈ s <;> simp [a,he]
  ⟨a,a,ha,ha⟩

private noncomputable def skip (s : Finset (Fin k)) (i : Fin k) : PolyK k :=
  if i ∈ s then 0 else X i

private theorem tradeGrid (hn : 0 < n) (s : Finset (Fin k)) (F G : (Fin k → ℚ) → ℚ)
    (hf : ∀ x y, (∀ i, i ∉ s → x i = y i) → F x = F y)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → G x = G y) :
    collectGrid n X (fun y => F y * G y) = collectGrid n (skip s) F * collectGrid n X G := by
  conv_lhs =>
    rw [← mul_one (collectGrid _ _ _), ← gridOne hn (skip s)]
  unfold collectGrid
  rw [sum_mul_sum,sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (trade s) _ _ ?_
  intro t
  have f := hf (mesh ∘ t.1) (mesh ∘ (trade s t).1)
    (by intro i hi; simp [trade,hi])
  have g := hg (mesh ∘ t.1) (mesh ∘ (trade s t).2)
    (by intro i hi; simp [trade,hi])
  have hw : wgt X t.1 * wgt (skip s) t.2 =
      wgt (skip s) (trade s t).1 * wgt X (trade s t).2 := by
    unfold wgt
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [trade,skip,hi,mul_comm]
  simp only [map_mul,map_one,one_mul,f,g]
  rw [mul_assoc,hw]
  ring

private theorem omitted (s : Finset (Fin k)) (i : Fin k) (hi : i ∈ s)
    (F : (Fin k → ℚ) → ℚ) : i ∉ (collectGrid n (skip s) F).vars := by
  have hb (x : Fin k) (j : Fin n) : bind₁ (skip s) (basisAt (X x) j) =
      basisAt (skip s x) j := by
    have ec : (bind₁ (skip s)).toRingHom.comp C = (C : ℚ →+* PolyK k) := by
      ext r
      simp
    have e := Polynomial.hom_eval₂ (Lagrange.basis univ mesh j) C
      (bind₁ (skip s)).toRingHom (X x)
    rw [ec] at e
    simpa [basisAt] using e
  have eqn : collectGrid n (skip s) F = bind₁ (skip s) (collectGrid n X F) := by
    simp [collectGrid,wgt,hb]
  rw [eqn]
  intro he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (vars_bind₁ _ _ he)
  by_cases h : j ∈ s
  · simp [skip,h] at hj
  · have hne : i ≠ j := by rintro rfl; contradiction
    simp [skip,h,hne] at hj

private theorem rebuild (S : Finset ℕ) (J : PolyK k) (B : ℕ → PolyK k)
    (D : ℕ → Finset (Fin k)) (F : ℕ → (Fin k → ℚ) → ℚ)
    (hF : ∀ p ∈ S, ∀ x y, (∀ i, i ∉ D p → x i = y i) → F p x = F p y)
    (hB : ∀ p ∈ S, ∀ x y : Fin k → ℚ, (∀ i ∈ D p, x i = y i) →
      eval x (B p) = eval y (B p))
    (e : ∀ y : Fin k → ℚ, eval y J = ∑ p ∈ S, F p y * eval y (B p)) :
    ∃ P : ℕ → PolyK k, (∀ p ∈ S, ∀ i ∈ D p, i ∉ (P p).vars) ∧
      J = ∑ p ∈ S, P p * B p := by
  let n := J.totalDegree + S.sup (fun p => (B p).totalDegree) + 1
  have hn : 0 < n := by unfold n; omega
  refine ⟨fun p => collectGrid n (skip (D p)) (F p),
    fun p _ i hi => omitted _ _ hi _, ?_⟩
  calc
    J = collectGrid n X (fun y => eval y J) := (gridPoly J (by unfold n; omega)).symm
    _ = ∑ p ∈ S, collectGrid n X (fun y => F p y * eval y (B p)) := by
      unfold collectGrid
      simp only [e,map_sum,Finset.sum_mul]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      have hl : (B p).totalDegree ≤ S.sup (fun i => (B i).totalDegree) :=
        le_sup (f:=fun i => (B i).totalDegree) hp
      rw [tradeGrid hn (D p) _ _ (hF p hp) (hB p hp),gridPoly (B p) (by unfold n; omega)]

private noncomputable def barP (k m : ℕ) : PolyK k :=
  if h : 1 ≤ m ∧ m ≤ k then 1 - X ⟨m - 1,by omega⟩ else 1
private noncomputable def indP (k m : ℕ) : PolyK k :=
  if h : 1 ≤ m ∧ m ≤ k then X ⟨m - 1,by omega⟩ else 1
private noncomputable def leftP (k : ℕ) (r : Fin (l+1) → ℕ) : PolyK k :=
  (∏ j : Fin l, barP k (r j.succ)) - (∏ i : Fin k, (1 - X i)) *
    ∏ j : Fin l, ∏ i ∈ Icc (r j.castSucc+2) (r j.succ), indP k i
private noncomputable def rightP (k p : ℕ) : PolyK k :=
  barP k p * (1 - barP k (p-1) * indP k p)
private def scopeP (k : ℕ) (r : Fin (l+1) → ℕ) : Finset ℕ :=
  (Icc 2 k).filter fun p => ∀ j : Fin l, p ≠ r j.castSucc + 1
private def pairP (k p : ℕ) : Finset (Fin k) :=
  univ.filter fun i => i.val + 1 = p-1 ∨ i.val+1 = p
private def readP (k : ℕ) (x : ℕ → ℚ) (i : Fin k) := x (i.val + 1)
private def writeP (y : Fin k → ℚ) (i : ℕ) : ℚ :=
  if h : 1 ≤ i ∧ i ≤ k then y ⟨i-1,by omega⟩ else 0

private theorem indexP (u : ℕ → ℕ) (r : Fin (l+1) → ℕ) (h : ∀ j, u j.val = r j)
    (z : r 0 = 0) :
    scopeP k r = (Icc 2 k).filter fun p =>
      p ∉ (Icc 1 (l-1)).image (fun j => u j + 1) := by
  ext p
  simp only [scopeP,mem_filter,mem_Icc,mem_image]
  refine and_congr_right fun hp => ⟨?_,?_⟩
  · rintro hnr ⟨j,⟨hj,hjl⟩,he⟩
    apply hnr ⟨j,by omega⟩
    rw [← h]
    exact he.symm
  · intro hv j he
    by_cases hz : j.val = 0
    · rw [show j.castSucc = 0 by exact Fin.ext hz,z] at he
      omega
    apply hv
    exact ⟨j.val,⟨by omega,by omega⟩,by rw [he,← h];rfl⟩

private theorem shiftProd (a : Fin l → ℚ) (b : ℕ → ℚ)
    (h : ∀ j, a j = b (j.val+1)) :
    ∏ j, a j = ∏ i ∈ Icc 1 l, b i := by
  refine prod_bij (fun j _ => j.val+1)
    (by intro j _; rw [mem_Icc];omega) (by intro i _ j _ e;exact Fin.ext (by omega)) ?_
    (fun j _ => h j)
  intro i hi
  rw [mem_Icc] at hi
  exact ⟨⟨i-1,by omega⟩,mem_univ _,by simp;omega⟩

private theorem readBar (x : ℕ → ℚ) (m : ℕ) (h : 1 ≤ m ∧ m ≤ k) :
    eval (readP k x) (barP k m) = 1 - x m := by
  simp [barP,h,readP,Nat.sub_add_cancel h.1]

private theorem readInd (x : ℕ → ℚ) (m : ℕ) (h : 1 ≤ m ∧ m ≤ k) :
    eval (readP k x) (indP k m) = x m := by
  simp [indP,h,readP,Nat.sub_add_cancel h.1]

private theorem readLeft (u : ℕ → ℕ) (r : Fin (l+1) → ℕ) (h : ∀ j, u j.val = r j)
    (z : r 0 = 0) (b : r ⟨l,by omega⟩ = k) (hr : StrictMono r) (x : ℕ → ℚ) :
    eval (readP k x) (leftP k r) = jamieDef k l u x := by
  have hjs (j : Fin l) : 1 ≤ r j.succ ∧ r j.succ ≤ k := by
    have lt := hr (show (0 : Fin (l+1)) < j.succ by simp)
    have le := hr.monotone (show j.succ ≤ ⟨l,by omega⟩ from Fin.le_def.mpr (by simp))
    omega
  simp only [leftP,jamieDef,map_sub,map_one,map_mul,map_prod,eval_X]
  refine congrArg₂ (· - ·) (shiftProd _ _ ?_) (congrArg₂ (· * ·)
    (shiftProd _ _ (fun _ => rfl)) (shiftProd _ _ ?_))
  · intro j
    rw [readBar _ _ (hjs j),← h,Fin.val_succ]
  · intro j
    rw [Nat.add_sub_cancel,← h,← h,Fin.val_castSucc,Fin.val_succ]
    apply prod_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    have hh := (hjs j).2
    rw [← h,Fin.val_succ] at hh
    exact readInd _ _ (by omega)

private theorem readRight (p : ℕ) (hp : 2 ≤ p ∧ p ≤ k) (x : ℕ → ℚ) :
    eval (readP k x) (rightP k p) = (1 - x p) * (1 - (1 - x (p-1)) * x p) := by
  rw [rightP,map_mul,map_sub,map_one,map_mul,readBar _ _ (by omega),
    readBar _ _ (by omega),readInd _ _ (by omega)]

private theorem roundP (y : Fin k → ℚ) : readP k (writeP y) = y := by
  funext i
  simp [readP,writeP,show i.val+1 ≤ k by omega]

private theorem readMasked (p : ℕ) (hp : 2 ≤ p ∧ p ≤ k)
    (x y : Fin k → ℚ) (e : ∀ i ∈ pairP k p, x i = y i) :
    eval x (rightP k p) = eval y (rightP k p) := by
  have h1 : writeP x (p-1) = writeP y (p-1) := by
    unfold writeP
    rw [dif_pos (by omega),dif_pos (by omega)]
    apply e
    simp only [pairP,mem_filter,mem_univ,true_and]
    omega
  have h2 : writeP x p = writeP y p := by
    unfold writeP
    rw [dif_pos (by omega),dif_pos (by omega)]
    apply e
    simp only [pairP,mem_filter,mem_univ,true_and]
    omega
  have hx := readRight p hp (writeP x)
  have hy := readRight p hp (writeP y)
  rw [roundP,h1,h2] at hx
  rw [roundP] at hy
  exact hx.trans hy.symm

theorem solution : Audit.A3004.claim_15 ↔ Audit.A3004s15.claim_1 := by
  classical
  constructor
  · intro h k l u hk hl h0 hend hm
    let r : Fin (l+1) → ℕ := fun j => u j.val
    have conn : ∀ j, u j.val = r j := fun _ => rfl
    have z : r 0 = 0 := h0
    have b : r ⟨l, by omega⟩ = k := hend
    have inc : StrictMono r := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have e := hm (i.val+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e
      exact e
    obtain ⟨P,hP,H⟩ := h k l hk hl r z b inc
    change ∀ p ∈ scopeP k r, _ at hP
    change leftP k r = ∑ p ∈ scopeP k r,
      P p * barP k p * (1 - barP k (p-1)*indP k p) at H
    refine ⟨fun p x => if p ∈ scopeP k r then eval (readP k x) (P p) else 0, ?_,?_⟩
    · intro p x y same
      by_cases hp : p ∈ scopeP k r
      · simp only [if_pos hp]
        refine eval₂Hom_congr' rfl (fun i hi _ => same (i.val+1) ?_ ?_) rfl
        · intro he
          have eqv : (⟨p-2,by omega⟩ : Fin k) = i := Fin.ext (by simp;omega)
          exact (hP p hp).1 _ (eqv.symm ▸ hi)
        · intro he
          have eqv : (⟨p-1,by omega⟩ : Fin k) = i := Fin.ext (by simp;omega)
          exact (hP p hp).2 _ (eqv.symm ▸ hi)
      · simp [hp]
    · intro x
      rw [← indexP u r conn z,← readLeft u r conn z b inc,H,map_sum]
      refine sum_congr rfl fun p hp => ?_
      have bounds := mem_Icc.mp (mem_filter.mp hp).1
      simp only [if_pos hp]
      rw [mul_assoc,← rightP,map_mul,readRight _ bounds,mul_assoc]
  · intro h k l hk hl r z b inc
    let u : ℕ → ℕ := fun i => if h : i < l+1 then r ⟨i,h⟩ else 0
    have conn : ∀ j, u j.val = r j := by intro j; unfold u; rw [dif_pos j.isLt]
    have seqn : ∀ j, 1 ≤ j → j ≤ l → u (j - 1) < u j := by
      intro j hj he
      unfold u
      rw [dif_pos (by omega),dif_pos (by omega)]
      exact inc (Fin.lt_def.mpr (by simp;omega))
    obtain ⟨A,hA,T⟩ := h k l u hk hl ((conn 0).trans z)
      ((conn ⟨l,by omega⟩).trans b) seqn
    let F (p : ℕ) (x : Fin k → ℚ) := A p (writeP x)
    have hF : ∀ p ∈ scopeP k r, ∀ x y, (∀ i, i ∉ pairP k p → x i = y i) →
        F p x = F p y := by
      intro p _ x y hxy
      apply hA
      intro m hm hm'
      unfold writeP
      split
      · apply hxy
        simp only [pairP,mem_filter,mem_univ,true_and]
        omega
      · rfl
    have bounds (p) (hp : p ∈ scopeP k r) : 2 ≤ p ∧ p ≤ k :=
      mem_Icc.mp (mem_filter.mp hp).1
    have ht (x : Fin k → ℚ) :
        eval x (leftP k r) = ∑ p ∈ scopeP k r, F p x * eval x (rightP k p) := by
      have v := T (writeP x)
      rw [← indexP u r conn z, ← readLeft u r conn z b inc, roundP] at v
      rw [v]
      refine sum_congr rfl fun p hp => ?_
      have e := readRight p (bounds p hp) (writeP x)
      rw [roundP] at e
      rw [e,mul_assoc]
    obtain ⟨P,hP,eqn⟩ := rebuild (scopeP k r) (leftP k r) (rightP k) (pairP k)
      F hF (fun p hp => readMasked p (bounds p hp)) ht
    refine ⟨P, ?_,?_⟩
    · intro p hp
      have hb := bounds p hp
      constructor <;> intro a <;> apply hP p hp <;>
        simp only [pairP,mem_filter,mem_univ,true_and] <;> omega
    · change leftP k r = ∑ p ∈ scopeP k r, P p * barP k p * (1 - barP k (p-1)*indP k p)
      rw [eqn]
      exact sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

end Sub.S3004s15
