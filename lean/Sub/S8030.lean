import Mathlib
import Audit.A4416

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8030

open Audit.A4416 Finset TSMColor
open scoped Classical
variable {A I : Type*} [Fintype A] [Fintype I] {E : A → I → Prop} {col : A → I → TSMColor}

noncomputable def flow (col : A → I → TSMColor) (a : A) (i : I) : ℕ :=
  if col a i ≠ uncolored then 1 else 0

noncomputable def delta (E : A → I → Prop) (col : A → I → TSMColor)
    (a : A) (i : I) : ℕ := if TSMDel E col a i then 1 else 0

noncomputable def da (E : A → I → Prop) (col : A → I → TSMColor) (a : A) :=
  ∑ i, delta E col a i

noncomputable def di (E : A → I → Prop) (col : A → I → TSMColor) (i : I) :=
  ∑ a, delta E col a i

omit [Fintype A] [Fintype I] in
theorem flowSplit (col : A → I → TSMColor) (a : A) (i : I) :
    flow col a i = (if col a i=blue then 1 else 0)+(if col a i=red then 1 else 0) := by
  unfold flow;cases col a i <;> decide

omit [Fintype A] in
theorem adSum (col : A → I → TSMColor) (a : A) :
    ∑ i, flow col a i = tsmDegAd col a := by
  simp_rw [flowSplit]
  rw [sum_add_distrib]
  unfold tsmDegAd tsmBlueAd tsmRedAd
  rw [card_filter,card_filter]

omit [Fintype I] in
theorem impSum (col : A → I → TSMColor) (i : I) :
    ∑ a, flow col a i = tsmDegImp col i := by
  simp_rw [flowSplit]
  rw [sum_add_distrib]
  unfold tsmDegImp tsmBlueImp tsmRedImp
  rw [card_filter,card_filter]

theorem allBlue (col : A → I → TSMColor) :
    ∑ a, tsmBlueAd col a = ∑ i, tsmBlueImp col i := by
  unfold tsmBlueAd tsmBlueImp
  simp_rw [card_filter]
  exact sum_comm

theorem crossed {a : A} {i : I} (h : TSMDel E col a i) : col a i ≠ uncolored :=
  fun e => h.2.2 (Or.inl (.toImp a i h.2.1 h.1 e))

theorem sub (E : A → I → Prop) (col : A → I → TSMColor) (a : A) (i : I) :
    delta E col a i ≤ flow col a i := by
  unfold delta flow
  split
  next h => simp [crossed h]
  next => exact Nat.zero_le _

theorem adBound (good : IsTSMColoring col) (a : A) : tsmDegAd col a ≤ 2 := by
  have pattern := good.2.1 a
  unfold TSMAdPattern at pattern
  unfold tsmDegAd
  omega

-- The crossing edges form a matching. In particular, a saturated
-- reachable advertiser has a used edge to a reachable impression.
theorem adZero {a : A} (off : ¬TSMReach E col (some (.inl a))) : da E col a=0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (show ¬TSMDel E col a i from fun h => off h.2.1)

theorem impZero {i : I} (on : TSMImpS E col i) : di E col i=0 := by
  apply sum_eq_zero
  intro a _
  exact ite_eq_right (show ¬TSMDel E col a i from fun h => h.2.2 on)

theorem adOne (E : A → I → Prop) (good : IsTSMColoring col) (a : A) : da E col a ≤ 1 := by
  by_cases r : TSMReach E col (some (.inl a))
  · cases r with
    | toAd a deg =>
      have g : da E col a ≤ tsmDegAd col a := by
        rw [←adSum]
        exact sum_le_sum fun i _ => sub E col a i
      omega
    | fromImp a i ri c =>
      have off : ¬TSMDel E col a i := fun h => h.2.2 (Or.inl ri)
      have strict : delta E col a i < flow col a i := by simp [delta,flow,off,c]
      have g : da E col a < tsmDegAd col a := by
        rw [←adSum]
        exact sum_lt_sum (fun j _ => sub E col a j) ⟨i,mem_univ _,strict⟩
      have := adBound good a
      omega
  · rw [adZero r];decide

theorem impOne (E : A → I → Prop) (col : A → I → TSMColor) (i : I) : di E col i ≤ 1 := by
  by_cases r : TSMImpS E col i
  · rw [impZero r];decide
  have notReach : ¬TSMReach E col (some (.inr i)) := fun e => r (Or.inl e)
  have lim : (univ.filter (fun a : A => TSMReach E col (some (.inl a)) ∧ E a i)).card < 2 :=
    lt_of_not_ge fun h => r (Or.inr ⟨notReach,h⟩)
  unfold di delta
  rw [←card_filter]
  apply le_trans _ (show (univ.filter (fun a : A => TSMReach E col (some (.inl a)) ∧ E a i)).card ≤ 1 by omega)
  exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.2.1,
    (mem_filter.mp ha).2.1⟩

noncomputable def charge (col : A → I → TSMColor) (a : A) : ℕ :=
  2*(if TSMABR col a then 1 else 0) + 4*(if TSMABB col a then 1 else 0) +
  3*(if TSMAB col a then 1 else 0) + (if TSMAR col a then 1 else 0)

-- Across each used edge we count its two incident crossing indicators.
-- They can both be one only when that edge itself crosses.
theorem pairCost (maxc : TSMIsMaximumColoring E col) (a : A) (i : I) :
    flow col a i * da E col a + flow col a i * di E col i ≤
      flow col a i + delta E col a i := by
  have ha := adOne E maxc.1 a
  have hi := impOne E col i
  by_cases used : col a i ≠ uncolored
  · rw [flow,ite_eq_left used,one_mul,one_mul]
    by_cases ra : TSMReach E col (some (.inl a))
    · by_cases ri : TSMImpS E col i
      · rw [impZero ri];omega
      · have cross : TSMDel E col a i := ⟨maxc.2.1.1 a i used,ra,ri⟩
        rw [delta,ite_eq_left cross];omega
    · rw [adZero ra];omega
  · simp [flow,used]

theorem adCost (E : A → I → Prop) (good : IsTSMColoring col) (a : A) :
    2*da E col a + 2*tsmBlueAd col a ≤
      tsmDegAd col a * da E col a + charge col a := by
  have g : da E col a ≤ tsmDegAd col a := by
    rw [←adSum]
    exact sum_le_sum fun i _ => sub E col a i
  have le := adOne E good a
  have h := good.2.1 a
  unfold TSMAdPattern at h
  unfold tsmDegAd at g ⊢
  unfold charge TSMABR TSMABB TSMAB TSMAR
  rcases h with ⟨b,r⟩|⟨b,r⟩|⟨b,r⟩|⟨b,r⟩|⟨b,r⟩ <;>
    simp [b,r] at g ⊢ <;> omega

theorem impCost (E : A → I → Prop) (good : IsTSMColoring col) (i : I) :
    2*di E col i + tsmDegImp col i ≤
      tsmDegImp col i * di E col i + 2*tsmBlueImp col i := by
  have g : di E col i ≤ tsmDegImp col i := by
    rw [←impSum]
    exact sum_le_sum fun a _ => sub E col a i
  have le := impOne E col i
  have h := good.1 i
  unfold TSMImpPattern at h
  unfold tsmDegImp at g ⊢
  rcases h with ⟨b,r⟩|⟨b,r⟩|⟨b,r⟩ <;> simp [b,r] at g ⊢ <;> omega

theorem pairSum (maxc : TSMIsMaximumColoring E col) :
    (∑ a, tsmDegAd col a * da E col a) + (∑ i, tsmDegImp col i * di E col i) ≤
      (∑ i, tsmDegImp col i) + (∑ a, da E col a) := by
  have pairs := sum_le_sum (s:=univ) (fun a _ =>
    sum_le_sum (s:=univ) fun i _ => pairCost maxc a i)
  simp_rw [sum_add_distrib] at pairs
  rw [sum_comm (f:=fun a i => flow col a i * di E col i),
    sum_comm (f:=fun a i => flow col a i)] at pairs
  simp_rw [←sum_mul,adSum,impSum] at pairs
  exact pairs

theorem total (maxc : TSMIsMaximumColoring E col) :
    3*tsmDeltaCard E col ≤ ∑ a, charge col a := by
  have a := sum_le_sum (s:=univ) fun a _ => adCost E maxc.1 a
  have i := sum_le_sum (s:=univ) fun i _ => impCost E maxc.1 i
  have e : (∑ i, di E col i) = ∑ a, da E col a := sum_comm
  have d : tsmDeltaCard E col = ∑ a, da E col a := by
    unfold tsmDeltaCard da delta
    rw [card_filter,Fintype.sum_prod_type]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,allBlue] at a
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,e] at i
  have joint := pairSum maxc
  omega

theorem prove_claim_4 : Audit.A4416.claim_4 := by
  intro A I af it E col maxc
  dsimp only
  have amount : 3*tsmDeltaCard E col ≤
      2*tsmAdClassCard col TSMABR + 4*tsmAdClassCard col TSMABB +
      3*tsmAdClassCard col TSMAB + tsmAdClassCard col TSMAR := by
    apply (total maxc).trans_eq
    unfold tsmAdClassCard charge
    simp_rw [card_filter,sum_add_distrib,←mul_sum]
  have rat : 3*(tsmDeltaCard E col:ℚ) ≤
      2*tsmAdClassCard col TSMABR + 4*tsmAdClassCard col TSMABB +
      3*tsmAdClassCard col TSMAB + tsmAdClassCard col TSMAR := by exact_mod_cast amount
  linarith

open Real
variable {n : ℕ} {f : A → I → Prop} {e : I → ℕ}

noncomputable def selected (f : A → I → Prop) := univ.filter (fun a => ∃ i, f a i)

omit [Fintype A] in
theorem rowUnit (f : A → I → Prop) (a : A)
    (h : (univ.filter (fun i => f a i)).card ≤ 1) :
    (∑ i, if f a i then 1 else 0 : ℕ) = if ∃ i, f a i then 1 else 0 := by
  rw [←card_filter]
  split
  next y =>
    obtain ⟨i,hi⟩ := y
    have p := card_pos.mpr (show (univ.filter fun i => f a i).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    omega
  next no => simp [not_exists.mp no]

theorem fromRows (feas : SuggestedFeasible E f e) :
    suggestedFlowValue f = (selected f).card := by
  unfold suggestedFlowValue selected
  rw [card_filter,Fintype.sum_prod_type,card_filter]
  exact sum_congr rfl fun a _ => rowUnit f a (feas.2.1 a)

theorem fromColumns (feas : SuggestedFeasible E f e) (sum : ∑ i, e i=n) :
    (selected f).card ≤ n := by
  rw [←fromRows feas,←sum]
  unfold suggestedFlowValue
  rw [card_filter,Fintype.sum_prod_type,sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  rw [←card_filter]
  exact feas.2.2 i

-- Expand each capacity into unit slots. By Hall's theorem a maximum
-- flow yields a deterministic cut certifying the offline upper bound.
abbrev Slots (e : I → ℕ) (d : ℕ) := (Σ i, Fin (e i)) ⊕ Fin d

noncomputable def choices (E : A → I → Prop) (e : I → ℕ) (d : ℕ) (a : A) :
    Finset (Slots e d) :=
  ((univ.filter (fun i => E a i)).sigma (fun _ => univ : ∀ i, Finset (Fin (e i)))).disjSum univ

noncomputable def toFlow {d : ℕ} (φ : A → Slots e d) (a : A) (i : I) : Prop :=
  ∃ j, φ a = Sum.inl ⟨i,j⟩

theorem injectFlow {d : ℕ} (φ : A → Slots e d) (inj : Function.Injective φ)
    (allowed : ∀ a, φ a∈choices E e d a) :
    SuggestedFeasible E (toFlow φ) e ∧ Fintype.card A ≤ (selected (toFlow φ)).card+d := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a i h
    obtain ⟨j,eq⟩ := h
    have mem := allowed a
    rw [eq,choices,inl_mem_disjSum,mem_sigma] at mem
    exact (mem_filter.mp mem.1).2
  · intro a
    apply card_le_one.mpr
    intro i hi l hl
    obtain ⟨u,hu⟩ := (mem_filter.mp hi).2
    obtain ⟨v,hv⟩ := (mem_filter.mp hl).2
    exact congrArg Sigma.fst (Sum.inl.inj (hu.symm.trans hv))
  · intro i
    let T := (univ : Finset (Fin (e i))).image fun j => (Sum.inl ⟨i,j⟩ : Slots e d)
    have le : T.card ≤ e i := card_image_le.trans (by simp)
    refine le_trans (card_le_card_of_injOn φ ?_ inj.injOn) le
    intro a ha
    obtain ⟨j,hj⟩ := (mem_filter.mp ha).2
    exact mem_image.mpr ⟨j,mem_univ j,hj.symm⟩
  · let D := (univ : Finset (Fin d)).image (Sum.inr : Fin d → Slots e d)
    have sub : Set.MapsTo φ (↑(selected (toFlow φ))ᶜ : Set A) (↑D) := by
      intro a ha
      simp only [mem_coe,mem_compl] at ha
      change φ a∈D
      cases eq : φ a with
      | inl u =>
        obtain ⟨i,j⟩ := u
        exact (ha (mem_filter.mpr ⟨mem_univ _,i,j,eq⟩)).elim
      | inr j => exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have le : ((selected (toFlow φ))ᶜ).card ≤ d := by
      apply le_trans (card_le_card_of_injOn φ ?_ inj.injOn)
      · exact (show D.card ≤ d from card_image_le.trans (by simp))
      · simpa using sub
    rw [card_compl] at le
    omega

theorem cover (maxf : SuggestedIsMaxFlow E f e) :
    ∃ (U : Finset A) (T : Finset I), (∀ a∈U, ∀ i, E a i → i∈T) ∧
      (Uᶜ).card+(∑ i∈T, e i) ≤ (selected f).card := by
  by_contra! no
  have strict : (selected f).card < Fintype.card A := by
    simpa using no ∅ ∅ (by simp)
  let d := Fintype.card A-(selected f).card-1
  have hall (U : Finset A) : U.card ≤ (U.biUnion (choices E e d)).card := by
    by_cases empty : U=∅
    · simp [empty]
    let T := univ.filter fun i => ∃ a∈U, E a i
    have lt := no U T (fun a ha i h => mem_filter.mpr ⟨mem_univ _,a,ha,h⟩)
    rw [card_compl] at lt
    let C := T.sigma (fun _ => univ : ∀ i, Finset (Fin (e i)))
    have sub : C.disjSum (univ : Finset (Fin d)) ⊆ U.biUnion (choices E e d) := by
      rintro (⟨i,j⟩|v) hx
      · rw [inl_mem_disjSum,mem_sigma] at hx
        obtain ⟨a,ha,h⟩ := (mem_filter.mp hx.1).2
        refine mem_biUnion.mpr ⟨a,ha,?_⟩
        rw [choices,inl_mem_disjSum,mem_sigma]
        exact ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩
      · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
        exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card sub)
    simp only [C,card_disjSum,card_sigma,card_univ,Fintype.card_fin]
    have := card_le_univ U
    unfold d
    omega
  obtain ⟨φ,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  obtain ⟨feas,large⟩ := injectFlow φ inj ok
  have le := maxf.2 _ feas
  rw [fromRows feas,fromRows maxf.1] at le
  unfold d at *
  omega

noncomputable def load (T : Finset I) (s : Fin n → I) : ℝ :=
  ∑ t, if s t∈T then 1 else 0

omit [Fintype I] in
theorem offline {U : Finset A} {T : Finset I}
    (cut : ∀ a∈U, ∀ i, E a i → i∈T) (s : Fin n → I) :
    (optSize E (List.ofFn s):ℝ) ≤ (Uᶜ).card + load T s := by
  let L := List.ofFn s
  let O := univ.filter fun t : Fin L.length => L.get t∈T
  have sumO : (O.card:ℝ) = load T s := by
    unfold load O
    rw [card_filter,Nat.cast_sum]
    apply sum_equiv (finCongr (show L.length=n by simp [L])) (by simp)
    intro t _
    simp [L]
    rfl
  rw [←sumO,←Nat.cast_add,Nat.cast_le]
  refine Finset.sup_le_iff.mpr ?_
  intro u _
  unfold realizationScore
  split
  next matchable =>
    let M := univ.filter fun t => (u t).isSome
    have out (t) (ht : t∈M \ O) : ∃ a∈Uᶜ, u t=some a := by
      obtain ⟨mem,no⟩ := mem_sdiff.mp ht
      have someT := (mem_filter.mp mem).2
      cases h : u t with
      | none => simp [h] at someT
      | some a =>
        refine ⟨a,mem_compl.mpr (fun ha => no ?_),rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,cut a ha _ (matchable.1 t a h)⟩
    have le : (M \ O).card ≤ (Uᶜ).card := by
      apply le_trans _ (card_image_le (f:=(some : A → Option A)) (s:=Uᶜ))
      apply card_le_card_of_injOn u
      · intro t ht
        obtain ⟨a,ha,h⟩ := out t ht
        exact mem_image.mpr ⟨a,ha,h.symm⟩
      · intro x hx y _ eq
        obtain ⟨a,_,h⟩ := out x hx
        exact matchable.2 _ _ a h (eq.symm.trans h)
    change M.card ≤ _
    rw [card_sdiff] at le
    have h := card_le_card (show O∩M ⊆ O from inter_subset_left)
    omega
  next => exact Nat.zero_le _

-- Joint law of types and suggestions from the given finite experiment.
noncomputable def pt (f : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (i : I) (a : Option A) : ℝ := ((e i:ℝ)/n)*suggestedChoiceWeight f e i a

noncomputable def avg (f : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (X : (Fin n → I) → (Fin n → Option A) → ℝ) :=
  ∑ s, ∑ r, suggestedSampleWeight f e n s r * X s r

omit [Fintype I] in
theorem typeMass (f : A → I → Prop) (e : I → ℕ) (n : ℕ) (i : I) :
    ∑ x, pt f e n i x = (e i:ℝ)/n := by
  unfold pt
  rw [←mul_sum,Fintype.sum_option]
  have h : (∑ a, suggestedChoiceWeight f e i (some a)) =
      (suggestedPosCount f i:ℝ)/(e i:ℝ) := by
    change (∑ a, if f a i then 1/(e i:ℝ) else 0) = _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    unfold suggestedPosCount
    ring
  rw [h]
  change _ * (1-(_/_:ℝ)+_) = _
  ring

theorem totalMass (f : A → I → Prop) (hn : 0<n) (sum : ∑ i, e i=n) :
    ∑ i, ∑ x, pt f e n i x = 1 := by
  simp_rw [typeMass]
  rw [←sum_div,←Nat.cast_sum,sum,div_self]
  positivity

theorem adMass (feas : SuggestedFeasible E f e) (pe : ∀ i, 0<e i)
    (n : ℕ) {a} (ha : a∈selected f) :
    ∑ i, pt f e n i (some a) = 1/(n:ℝ) := by
  obtain ⟨j,hj⟩ := (mem_filter.mp ha).2
  rw [Fintype.sum_eq_single j]
  · have val : suggestedChoiceWeight f e j (some a) = 1/(e j:ℝ) :=
      ite_eq_left hj
    have h := pe j
    rw [pt,val]
    field_simp
  · intro i ne
    have off : ¬f a i := fun hi => ne (card_le_one.mp (feas.2.1 a)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    have val : suggestedChoiceWeight f e i (some a) = 0 := ite_eq_right off
    rw [pt,val,mul_zero]

theorem weightPos (feas : SuggestedFeasible E f e) (pe : ∀ i, 0<e i)
    (s : Fin n → I) (r : Fin n → Option A) :
    0 ≤ suggestedSampleWeight f e n s r := by
  apply prod_nonneg
  intro t _
  refine mul_nonneg (by positivity) ?_
  cases r t with
  | none =>
    change 0 ≤ 1-(suggestedPosCount f (s t):ℝ)/(e (s t):ℝ)
    rw [sub_nonneg,div_le_one (by exact_mod_cast pe (s t))]
    exact_mod_cast feas.2.2 (s t)
  | some a =>
    change 0 ≤ if f a (s t) then 1/(e (s t):ℝ) else 0
    split <;> positivity

theorem iid (f : A → I → Prop) (e : I → ℕ) (n : ℕ) (g : I → Option A → ℝ) :
    avg f e n (fun s r => ∏ t, g (s t) (r t)) =
      (∑ i, ∑ x, pt f e n i x*g i x)^n := by
  let b := fun i x => pt f e n i x*g i x
  have inner (s : Fin n → I) :
      (∑ r, suggestedSampleWeight f e n s r * ∏ t, g (s t) (r t)) =
        ∏ t, (∑ x, b (s t) x) := by
    rw [Fintype.prod_sum (κ:=fun _ : Fin n => Option A)]
    exact sum_congr rfl fun r _ => by unfold suggestedSampleWeight;rw [←prod_mul_distrib];rfl
  unfold avg
  simp_rw [inner]
  rw [←Fintype.prod_sum (κ:=fun _ : Fin n => I) (fun _ i => ∑ x, b i x),
    prod_const,card_univ,Fintype.card_fin]

theorem norm (f : A → I → Prop) (hn : 0<n) (sum : ∑ i, e i=n) :
    (∑ s, ∑ r, suggestedSampleWeight f e n s r)=1 := by
  simpa only [avg,prod_const_one,mul_one,totalMass f hn sum,one_pow] using iid f e n (fun _ _ => 1)

theorem loadExp (f : A → I → Prop) (hn : 0<n) (sum : ∑ i, e i=n) (T : Finset I)
    (t : ℝ) : avg f e n (fun s _ => exp (t*load T s)) ≤
    exp ((exp t-1)*∑ i∈T, (e i:ℝ)) := by
  let g := fun (i : I) (_ : Option A) => if i∈T then exp t else 1
  have eq (s : Fin n → I) (r : Fin n → Option A) :
      exp (t*load T s) = ∏ j, g (s j) (r j) := by
    rw [load,mul_sum,Real.exp_sum]
    exact prod_congr rfl (fun j _ => by by_cases h : s j∈T <;> simp [g,h])
  have inner (i : I) : (∑ x, pt f e n i x*g i x) =
      (e i:ℝ)/n + (exp t-1)*(if i∈T then (e i:ℝ)/n else 0) := by
    unfold g
    rw [←sum_mul,typeMass]
    split <;> ring
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have id : (fun (s : Fin n → I) (_ : Fin n → Option A) => exp (t*load T s)) =
      (fun s r => ∏ j, g (s j) (r j)) := funext fun s => funext (eq s)
  rw [id,iid]
  have lt : 0 ≤ ∑ i, ∑ x, pt f e n i x*g i x := by
    apply sum_nonneg
    intro i _
    unfold g
    rw [←sum_mul,typeMass]
    split <;> positivity
  let u := (exp t-1)*(∑ i∈T, (e i:ℝ))/n
  have row : (∑ i, ∑ x, pt f e n i x*g i x)=u+1 := by
    simp_rw [inner]
    rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter,
      ←sum_div,←sum_div,←Nat.cast_sum,sum,div_self pn.ne']
    unfold u
    ring
  refine (pow_le_pow_left₀ lt (row.trans_le (add_one_le_exp u)) n).trans_eq ?_
  rw [←exp_nat_mul]
  unfold u
  congr 1
  field_simp

-- A set of b selected advertisers is missed by all suggestions with
-- probability exactly (1 - b/n)^n.
noncomputable def miss (r : Fin n → Option A) (a : A) : ℝ :=
  if ∃ j, r j=some a then 0 else 1
noncomputable def missed (T : Finset A) (r : Fin n → Option A) : ℝ :=
  ∑ a∈T, miss r a

variable {T : Finset A}

theorem avoid (feas : SuggestedFeasible E f e) (pe : ∀ i, 0<e i)
    (hn : 0<n) (sum : ∑ i, e i=n) (sub : T ⊆ selected f) :
    avg f e n (fun _ r => ∏ a∈T, miss r a) = (1-(T.card:ℝ)/n)^n := by
  let Q := T.image some
  let g := fun (_ : I) (x : Option A) => if x∈Q then (0:ℝ) else 1
  have eq : (fun (_ : Fin n → I) (r : Fin n → Option A) => ∏ a∈T, miss r a) =
      (fun s r => ∏ j, g (s j) (r j)) := by
    ext s r
    by_cases hit : ∃ j, r j∈Q
    · obtain ⟨j,hj⟩ := hit
      obtain ⟨a,ha,h⟩ := mem_image.mp hj
      rw [prod_eq_zero ha (show miss r a=0 from ite_eq_left ⟨j,h.symm⟩),
        prod_eq_zero (mem_univ j) (show g (s j) (r j)=0 from ite_eq_left hj)]
    · have off (a) (ha : a∈T) : miss r a=1 := ite_eq_right
        (fun ⟨j,h⟩ => hit ⟨j,mem_image.mpr ⟨a,ha,h.symm⟩⟩)
      rw [prod_eq_one off]
      exact (prod_eq_one (fun j _ => ite_eq_right (not_exists.mp hit j))).symm
  have point (i : I) (x : Option A) : pt f e n i x*g i x =
      pt f e n i x-(if x∈Q then pt f e n i x else 0) := by
    by_cases h : x∈Q <;> simp [g,h]
  rw [eq,iid]
  congr 1
  simp_rw [point,sum_sub_distrib]
  rw [totalMass f hn sum]
  congr 1
  simp_rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_comm]
  unfold Q
  rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rw [sum_congr rfl (fun a ha => adMass feas pe n (sub ha)),sum_const,nsmul_eq_mul]
  ring

omit [Fintype I] in
theorem missingBound (T : Finset A) (r : Fin n → Option A) :
    (T.card:ℝ) ≤ suggestedMatchedCount r+missed T r := by
  let used := fun a => if ∃ j, r j=some a then (1:ℝ) else 0
  have exactCount : (∑ a∈T, used a)+missed T r = (T.card:ℝ) := by
    rw [missed,←sum_add_distrib]
    have eq (a) : used a+miss r a=1 := by unfold used miss;split <;> norm_num
    simp_rw [eq]
    simp
  have all : (∑ a, used a)=(suggestedMatchedCount r:ℝ) := by
    unfold used suggestedMatchedCount
    simp
  rw [←exactCount,←all]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => by unfold used;split <;> norm_num)) le_rfl

theorem missExp (feas : SuggestedFeasible E f e) (pe : ∀ i, 0<e i)
    (hn : 0<n) (sum : ∑ i, e i=n) {t : ℝ} (pt : 0<t) :
    avg f e n (fun _ r => exp (t*missed (selected f) r)) ≤
      exp ((exp t-1)*(exp (-1)*(selected f).card)) := by
  let X := selected f
  let b := exp t-1
  have pb : 0≤b := sub_nonneg.mpr (one_le_exp pt.le)
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have decomp (r : Fin n → Option A) :
      exp (t*missed X r) = ∑ U∈X.powerset, b^U.card * ∏ a∈U, miss r a := by
    have one (a) : exp (t*miss r a) = b*miss r a+1 := by
      unfold miss b
      split <;> simp
    rw [missed,mul_sum,Real.exp_sum]
    simp_rw [one]
    rw [prod_add]
    simp [prod_mul_distrib]
  have expansion : avg f e n (fun _ r => exp (t*missed X r)) =
      ∑ U∈X.powerset, b^U.card * avg f e n (fun _ r => ∏ a∈U, miss r a) := by
    unfold avg
    simp_rw [decomp,mul_sum]
    rw [sum_comm (s:=X.powerset)]
    refine sum_congr rfl ?_
    intro s _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have estimate (U) (hU : U∈X.powerset) :
      b^U.card * avg f e n (fun _ r => ∏ a∈U, miss r a) ≤ (b*exp (-1))^U.card := by
    have sub := mem_powerset.mp hU
    have le := (card_le_card sub).trans (fromColumns feas sum)
    have nn : 0 ≤ 1-(U.card:ℝ)/n := sub_nonneg.mpr
      ((div_le_one pn).mpr (Nat.cast_le.mpr le))
    rw [avoid feas pe hn sum sub,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans (pow_le_pow_left₀ nn
      (show 1-(U.card:ℝ)/n ≤ exp (-((U.card:ℝ)/n)) by
        linarith [add_one_le_exp (-((U.card:ℝ)/n))]) n)
    rw [←exp_nat_mul,←exp_nat_mul]
    exact le_of_eq (by congr 1;field_simp)
  apply le_trans expansion.le
  apply le_trans (sum_le_sum estimate)
  have bin : (b*exp (-1)+1)^X.card = ∑ U∈X.powerset, (b*exp (-1))^U.card := by
    rw [←prod_const,prod_add]
    simp
  rw [←bin]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans_eq ?_
  rw [←exp_nat_mul]
  unfold b X
  congr 1
  ring

noncomputable def tail (t μ ε : ℝ) (n : ℕ) (x : ℝ) :=
  exp (-t*(μ+ε*n)) * exp (t*x)

theorem markov (f : A → I → Prop) (e : I → ℕ) (n : ℕ)
    (X : (Fin n → I) → (Fin n → Option A) → ℝ) {ε t μ : ℝ}
    (ep : 0<ε) (pt : 0<t) (te : exp t-1 ≤ (1+ε/2)*t)
    (lo : 0 ≤ μ) (hi : μ ≤ n)
    (mgf : avg f e n (fun s r => exp (t*X s r)) ≤ exp ((exp t-1)*μ)) :
    avg f e n (fun s r => tail t μ ε n (X s r)) ≤ exp (-(ε*t/2)*n) := by
  have eq : avg f e n (fun s r => tail t μ ε n (X s r)) =
      exp (-t*(μ+ε*n))*avg f e n (fun s r => exp (t*X s r)) := by
    unfold avg tail
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left mgf (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right te lo,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ ε*t by positivity)]

omit [Fintype I] [Fintype A] in
theorem eitherTail (P : Prop) [Decidable P] {x y μ v t ε : ℝ}
    (pt : 0<t) (h : x ≤ μ+ε*n → y ≤ v+ε*n → P) :
    (1:ℝ) ≤ (if P then 1 else 0) + tail t μ ε n x + tail t v ε n y := by
  have px : 0 ≤ tail t μ ε n x := by unfold tail;positivity
  have py : 0 ≤ tail t v ε n y := by unfold tail;positivity
  by_cases p : P
  · rw [ite_eq_left p];linarith
  rw [ite_eq_right p,zero_add]
  by_cases u : x ≤ μ+ε*n
  · have outside : v+ε*n < y := lt_of_not_ge (fun b => p (h u b))
    apply le_add_of_nonneg_of_le px
    rw [tail,←exp_add]
    exact one_le_exp (by linarith [mul_lt_mul_of_pos_left outside pt])
  · apply le_add_of_le_of_nonneg _ py
    rw [tail,←exp_add]
    exact one_le_exp (by linarith [mul_lt_mul_of_pos_left (lt_of_not_ge u) pt])

theorem both (feas : SuggestedFeasible E f e) (pe : ∀ i, 0<e i)
    (hn : 0<n) (sum : ∑ i, e i=n) {ε t μ v : ℝ} (pt : 0<t)
    (P : (Fin n → I) → (Fin n → Option A) → Prop)
    (X Y : (Fin n → I) → (Fin n → Option A) → ℝ)
    (h : ∀ s r, X s r ≤ μ+ε*n → Y s r ≤ v+ε*n → P s r)
    (tx : avg f e n (fun s r => tail t μ ε n (X s r)) ≤ exp (-(ε*t/2)*n))
    (ty : avg f e n (fun s r => tail t v ε n (Y s r)) ≤ exp (-(ε*t/2)*n)) :
    1 - 2*exp (-(ε*t/2)*n) ≤ suggestedEventProb f e n P := by
  have le := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (eitherTail (P s r) pt (h s r)) (weightPos feas pe s r)
  simp only [mul_one,mul_add,sum_add_distrib,norm f hn sum] at le
  unfold avg at tx ty
  unfold suggestedEventProb
  linarith

theorem guarantee : suggestedGuarantee := by
  intro ε he
  let t := ε/(2+ε)
  let c := ε*t/4
  have pt : 0<t := by unfold t;positivity
  have pc : 0<c := by unfold c;positivity
  have te : exp t-1 ≤ (1+ε/2)*t := by
    have id : (1+ε/2)*t=ε/2 := by unfold t;field_simp
    apply sub_le_iff_le_add.mpr
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    rw [←exp_add,neg_add_cancel,exp_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (by positivity))
    linarith [congrArg (fun z => z*t) id]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have pN : 0<N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  refine ⟨c,pc,N,pN,?_⟩
  intro n Nn A I af it E f e pe sum maxf
  have hn : 0<n := pN.trans_le Nn
  have enough : 2*exp (-(ε*t/2)*n) ≤ exp (-c*n) := by
    have le : 1/c ≤ n := hN.le.trans (Nat.cast_le.mpr Nn)
    have two : 2 ≤ exp (c*n) := by linarith [add_one_le_exp (c*n),(div_le_iff₀ pc).mp le]
    apply le_trans (mul_le_mul_of_nonneg_right two (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    unfold c
    linarith
  refine le_trans (sub_le_sub_left enough 1) ?_
  obtain ⟨U,T,cut,cap⟩ := cover maxf
  let v := ∑ i∈T, (e i:ℝ)
  let μ := exp (-1)*(selected f).card
  have pμ : 0≤μ := by unfold μ;positivity
  have pv : 0≤v := by unfold v;positivity
  have un : ((selected f).card:ℝ) ≤ n := Nat.cast_le.mpr (fromColumns maxf.1 sum)
  have mv : μ ≤ n := le_trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by norm_num))) un
  have budget : ((Uᶜ).card:ℝ)+v ≤ (selected f).card := by
    unfold v
    rw [←Nat.cast_sum]
    exact_mod_cast cap
  have vn : v ≤ n := by linarith [show 0 ≤ ((Uᶜ).card:ℝ) by positivity]
  have tx := markov f e n (fun _ r => missed (selected f) r) he pt te pμ mv
    (missExp maxf.1 pe hn sum pt)
  have ty := markov f e n (fun s _ => load T s) he pt te pv vn (loadExp f hn sum T t)
  refine both maxf.1 pe hn sum pt _ _ _ ?_ tx ty
  intro s r x y
  have counts : suggestedSelectedCount f=(selected f).card := by
    unfold suggestedSelectedCount selected
    congr 1
    ext a
    simp
  rw [counts]
  constructor
  · unfold μ at x
    linarith [missingBound (selected f) r]
  · linarith [offline cut s]

theorem completeOpt [DecidableRel (fun (_ _ : Fin n) => True)] (s : Fin n → Fin n) :
    optSize (fun (_ _ : Fin n) => True) (List.ofFn s)=n := by
  let L := List.ofFn s
  have len : L.length=n := List.length_ofFn
  let u := fun t : Fin L.length => some (Fin.cast len t)
  have realized : RealizationMatching (fun (_ _ : Fin n) => True) L u := by
    refine ⟨fun _ _ _ => trivial,?_⟩
    intro x y a hx hy
    have eq : Fin.cast len x = Fin.cast len y := Option.some.inj (hx.trans hy.symm)
    exact (finCongr len).injective eq
  apply le_antisymm
  · apply Finset.sup_le
    intro g _
    unfold realizationScore
    split
    next => exact (card_filter_le _ _).trans (by simp)
    next => exact Nat.zero_le _
  · unfold optSize
    apply le_trans _ (Finset.le_sup (mem_univ u))
    unfold realizationScore
    rw [ite_eq_left realized]
    simp [u,L]

theorem completeFeas (n : ℕ) : SuggestedFeasible (fun (_ _ : Fin n) => True)
    (fun a i => a=i) (fun _ => 1) := by
  refine ⟨fun _ _ _ => trivial,?_,?_⟩
  · intro a;apply card_le_one.mpr
    intro x h y h';simp only [mem_filter] at h h';exact h.2.symm.trans h'.2
  · intro i;apply card_le_one.mpr
    intro x h y h';simp only [mem_filter] at h h';exact h.2.trans h'.2.symm

theorem missedAll (r : Fin n → Option (Fin n)) :
    (suggestedMatchedCount r:ℝ) = n-∑ a, miss r a := by
  have repr : (suggestedMatchedCount r:ℝ) =
      ∑ a : Fin n, if ∃ j, r j=some a then (1:ℝ) else 0 := by
    unfold suggestedMatchedCount
    simp
    congr 1
    ext a;simp
  rw [repr,eq_sub_iff_add_eq,←sum_add_distrib]
  have one (a : Fin n) : (if ∃ j, r j=some a then (1:ℝ) else 0) + miss r a=1 := by
    unfold miss;split <;> norm_num
  simp_rw [one]
  simp

theorem completeValue (hn : 0<n) :
    suggestedCompleteFactor n = 1-(1-1/(n:ℝ))^n := by
  let f := fun a i : Fin n => a=i
  let e := fun _ : Fin n => 1
  have sum : ∑ i, e i=n := by simp [e]
  have single (a : Fin n) :
      avg f e n (fun _ r => miss r a) = (1-1/(n:ℝ))^n := by
    have sub : {a} ⊆ selected f := by
      simp only [singleton_subset_iff,selected,mem_filter]
      exact ⟨mem_univ _,a,rfl⟩
    simpa using avoid (completeFeas n) (fun _ => Nat.zero_lt_one) hn sum sub
  have rep : suggestedCompleteFactor n =
      avg f e n (fun _ r => (suggestedMatchedCount r:ℝ)/n) := by
    unfold suggestedCompleteFactor suggestedExpectedFactor
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun r _ => ?_))
    erw [@completeOpt n (fun _ _ => Classical.propDecidable _) s,ite_eq_right hn.ne']
  have count : avg f e n (fun _ r => ∑ a, miss r a) =
      n*(1-1/(n:ℝ))^n := by
    have eq : avg f e n (fun _ r => ∑ a, miss r a) =
        ∑ a, avg f e n (fun _ r => miss r a) := by
      unfold avg
      simp_rw [mul_sum]
      rw [sum_comm (s:=(univ : Finset (Fin n)))]
      apply sum_congr rfl
      intro s _
      exact sum_comm
    rw [eq]
    simp_rw [single]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [rep]
  unfold avg at count ⊢
  simp_rw [missedAll,←mul_div_assoc,←sum_div,mul_sub,sum_sub_distrib,←sum_mul]
  rw [norm f hn sum,count]
  have pn : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  field_simp

theorem tight : suggestedAsymptoticTight := by
  intro ε he
  have ev := (Metric.tendsto_nhds.mp (tendsto_one_add_div_pow_exp (-1))) ε he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ev
  refine ⟨N+1,by omega,?_⟩
  intro n hn
  have close := hN n (by omega)
  rw [completeValue (by omega : 0<n)]
  simpa only [Real.dist_eq,neg_div,←sub_eq_add_neg,sub_sub_sub_cancel_left,abs_sub_comm]
    using close

theorem prove_claim_2 : Audit.A4416.claim_2 := by
  exact ⟨guarantee,tight⟩

end Sub.S8030
