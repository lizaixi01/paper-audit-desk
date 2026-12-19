import Mathlib
import Audit.A2888

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7955

open Audit.A2888 Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I : Finset ι} {D E : ι → Finset ι} {F G : ι → ℝ} {i j m : ι}

abbrev cut (D : ι → Finset ι) (i : ι) := Function.update D i ∅
abbrev outside (I : Finset ι) (D : ι → Finset ι) (i : ι) := reachSet I D \ dSet I D i
noncomputable def price (I : Finset ι) (D : ι → Finset ι) (F : ι → ℝ) (i : ι) :=
  topVal (outside I D i) F

def expands (D E : ι → Finset ι) (i : ι) :=
  (∀ j, D j ⊆ E j) ∧ ∀ j, j ≠ i → D j = E j
def sameOthers (F G : ι → ℝ) (i : ι) := ∀ j, j ≠ i → F j = G j

theorem updateExpands {r s : Finset ι} (D : ι → Finset ι) (i : ι) (h : r ⊆ s) :
    expands (Function.update D i r) (Function.update D i s) i := by
  constructor
  · intro j
    by_cases e : j=i
    · simpa [e] using h
    · simp [e]
  · intro j e;simp [e]

theorem updateSame (F : ι → ℝ) (i : ι) (x y : ℝ) :
    sameOthers (Function.update F i x) (Function.update F i y) i :=
  fun j h => by simp [h]

theorem updateNN (h : ∀ j, 0 ≤ F j) {v : ℝ} (hv : 0 ≤ v) (i j : ι) :
    0 ≤ Function.update F i v j := by
  by_cases e : j=i
  · simpa [e] using hv
  · simpa [e] using h j

-- If the spreading vertex i is not reached, its outgoing messages
-- do not matter. This also proves that its own participation is fixed.
theorem avoids (absent : i ∉ reachSet I E) (sub : ∀ j, j ≠ i → D j ⊆ E j) :
    reachSet I D ⊆ reachSet I E := by
  have inc (k : ℕ) (hk : k < Fintype.card ι + 1) :
      iterDiff I D k ⊆ iterDiff I E k := by
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      have bound : k < Fintype.card ι + 1 := by omega
      intro x hx
      simp only [iterDiff,stepSet,mem_union,mem_biUnion] at hx ⊢
      rcases hx with hx|⟨y,hy,mem⟩
      · exact Or.inl (ih bound hx)
      have near := ih bound hy
      have ne : y ≠ i := by
        intro e
        subst y
        exact absent (mem_biUnion.mpr ⟨k,mem_range.mpr bound,near⟩)
      exact Or.inr ⟨y,near,sub y ne mem⟩
  intro x hx
  obtain ⟨k,hk,mem⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨k,hk,inc k (mem_range.mp hk) mem⟩

theorem cutOther (D : ι → Finset ι) (i : ι) (j : ι) (h : j ≠ i) : cut D i j = D j :=
  Function.update_of_ne h _ _

theorem criticalReached (hm : m ∈ reachSet I D) (h : m ∈ dSet I D i) :
    i ∈ reachSet I D := by
  rcases mem_dSet.mp h with e|⟨_,no⟩
  · exact e ▸ hm
  by_contra hi
  have abs : i ∉ reachSet I (cut D i) := fun h => hi (reachSet_update_subset I D i h)
  exact no (avoids abs (fun j hj => (cutOther D i j hj).symm.le) hm)

theorem cutMono (sub : ∀ j, D j ⊆ E j) (i j : ι) : cut D i j ⊆ cut E i j := by
  by_cases h : j=i
  · simp [h,cut]
  · rw [cutOther _ _ _ h,cutOther _ _ _ h];exact sub _

theorem cutKeeps (abs : j ∉ reachSet I D) : reachSet I D ⊆ reachSet I (cut D j) :=
  avoids (fun h => abs (reachSet_update_subset I D j h))
    (fun i hi => (cutOther _ _ _ hi).symm.le)

theorem shadow (ne : j ≠ i) (h : j ∈ dSet I D i) :
    reachSet I (cut D i) ⊆ reachSet I (cut D j) := by
  have no := ((mem_dSet.mp h).resolve_left ne).2
  have sub : ∀ x, cut D i x ⊆ D x := by
    intro x
    by_cases e : x=i
    · simp [cut,e]
    · rw [cutOther _ _ _ e]
  exact (cutKeeps no).trans (reachSet_mono (cutMono sub j) I)

theorem criticalAnti (hi : j ∈ dSet I D i) (hj : i ∈ dSet I D j) : i=j := by
  by_contra ne
  obtain ⟨ri,nj⟩ := (mem_dSet.mp hj).resolve_left ne
  have abs : i ∉ reachSet I (cut D i) := fun r => nj (shadow (Ne.symm ne) hi r)
  exact abs (avoids abs (fun a ha => (cutOther D i a ha).symm.le) ri)

theorem criticalTrans (hi : j ∈ dSet I D i) (hj : m ∈ dSet I D j) : m ∈ dSet I D i := by
  by_cases e : j=i
  · rwa [←e]
  rcases mem_dSet.mp hj with rfl|⟨r,nr⟩
  · exact hi
  · exact mem_dSet.mpr (Or.inr ⟨r,fun h => nr (shadow e hi h)⟩)

theorem oldCritical (sub : ∀ a, D a ⊆ E a) (r : m ∈ reachSet I D)
    (h : m ∈ dSet I E i) : m ∈ dSet I D i := by
  rcases mem_dSet.mp h with e|⟨_,abs⟩
  · exact mem_dSet.mpr (Or.inl e)
  · exact mem_dSet.mpr (Or.inr ⟨r,fun e => abs (reachSet_mono (cutMono sub i) I e)⟩)

theorem afterCut (eg : expands D E i) (j a : ι) (ne : a ≠ i) : cut D j a = cut E j a := by
  by_cases e : a=j
  · simp [cut,e]
  · rw [cutOther _ _ _ e,cutOther _ _ _ e,eg.2 _ ne]

theorem keepAncestors (eg : expands D E i) (h : i ∈ dSet I D j) : i ∈ dSet I E j := by
  rcases mem_dSet.mp h with e|⟨r,abs⟩
  · exact mem_dSet.mpr (Or.inl e)
  exact mem_dSet.mpr (Or.inr ⟨reachSet_mono eg.1 I r,fun h =>
    abs (avoids abs (fun a ne => (afterCut eg j a ne).symm.le) h)⟩)

theorem fixedOutside (eg : expands D E i) (h : i ∈ dSet I E j) :
    outside I D j = outside I E j := by
  have reach : reachSet I (cut D j) = reachSet I (cut E j) := by
    apply Subset.antisymm (reachSet_mono (cutMono eg.1 j) I)
    rcases mem_dSet.mp h with e|⟨_,abs⟩
    · subst j
      apply reachSet_mono
      intro x
      by_cases ne : x=i
      · simp [ne,cut]
      · exact (afterCut eg i x ne).symm.le
    · have no : i ∉ reachSet I (cut D j) := fun hx =>
        abs (reachSet_mono (cutMono eg.1 j) I hx)
      exact avoids no (fun a ne => (afterCut eg j a ne).symm.le)
  unfold outside
  rw [reach_sdiff_dSet,reach_sdiff_dSet,show reachSet I (Function.update D j ∅) = _ from reach]

theorem fixedPrice (eg : expands D E i) (bids : sameOthers F G i)
    (h : i ∈ dSet I E j) : price I D F j = price I E G j := by
  have eq := fixedOutside eg h
  have absent : i ∉ outside I E j := fun a => (mem_sdiff.mp a).2 h
  have updated : Function.update G i (F i) = F := by
    ext a
    by_cases ne : a=i
    · simp [ne]
    · rw [Function.update_of_ne ne,bids _ ne]
  unfold price
  rw [eq,←updated,topVal_update_of_not_mem absent]

theorem priceMono (nn : ∀ i, 0≤ F i) (h : j ∈ dSet I D i) :
    price I D F i ≤ price I D F j :=
  topVal_mono (fun _ ha => mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,
    fun hb => (mem_sdiff.mp ha).2 (criticalTrans h hb)⟩) nn

theorem vcgComparison (nn : ∀ j, 0 ≤ G j) (eg : expands D E i) (other : sameOthers F G i) :
    vcgAlloc I D F i * G i - vcgPay I D F i ≤
      vcgAlloc I E G i * G i - vcgPay I E G i := by
  by_cases reach : i ∈ reachSet I D
  · have bigger := reachSet_mono eg.1 I
    have present := bigger reach
    have eq := fixedPrice eg other (self_mem_dSet I E i)
    unfold price outside at eq
    unfold vcgPay
    rw [ite_eq_left reach,ite_eq_left present,eq]
    obtain ⟨w,hw⟩ := vcgWinner_eq_some_of_nonempty (bid:=F) ⟨i,reach⟩
    obtain ⟨mem,top⟩ := vcgWinner_spec hw
    have maxEq := le_antisymm (topVal_le ⟨i,reach⟩ top) (le_topVal mem)
    have bd := le_topVal (bid:=G) (bigger mem)
    unfold vcgAlloc
    rw [hw,maxEq]
    by_cases eq : w=i
    · subst w
      simp only [ite_true,one_mul]
      linarith
    · rw [ite_eq_right (show some w ≠ some i from fun e => eq (Option.some.inj e)),
        other w eq]
      linarith
  · have no : i ∉ reachSet I E := fun h =>
      reach (avoids reach (fun j ne => (eg.2 j ne).symm.le) h)
    have old : vcgWinner (reachSet I D) F ≠ some i := fun h => reach (vcgWinner_spec h).1
    have new : vcgWinner (reachSet I E) G ≠ some i := fun h => no (vcgWinner_spec h).1
    simp [vcgAlloc,vcgPay,reach,no,old,new]

theorem prove_claim_2 : Audit.A2888.claim_2 := by
  intro ι _ _ I nb D v b hv hb _ i s x sub _
  have cmp := vcgComparison (I:=I) (updateNN hb (hv i) i)
    (updateExpands D i sub) (updateSame b i x (v i))
  rw [Function.update_self] at cmp
  exact ⟨prove_claim_9 I D nb v b hv hb i s sub,cmp⟩

variable {n N w W : ℕ} {s t : ℕ → ι} {m' : ι} {pay : ι → ℝ}

theorem member (h : IdmSeqGood I D F m n s) {k : ℕ} (hk : k<n) :
    s k ∈ reachSet I D := criticalReached h.2.2.1 (h.2.2.2.2.1 _ hk)

theorem position (h : IdmSeqGood I D F m n s) {x : ι} (hx : m ∈ dSet I D x) :
    ∃ k, k<n ∧ s k=x := h.2.2.2.2.2.1 x hx

theorem distinct (h : IdmSeqGood I D F m n s) {a b : ℕ} (ha : a<n) (hb : b<n)
    (e : s a = s b) : a=b := h.2.2.2.2.2.2.1 _ _ ha hb e

theorem downstream (h : IdmSeqGood I D F m n s) {a b : ℕ}
    (le : a≤b) (hb : b<n) : dSet I D (s b) ⊆ dSet I D (s a) := by
  induction b,le using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih => exact (h.2.2.2.2.2.2.2 k hb).trans (ih (by omega))

theorem follows (h : IdmSeqGood I D F m n s) {a b : ℕ}
    (le : a≤b) (hb : b<n) : s b ∈ dSet I D (s a) :=
  downstream h le hb (self_mem_dSet _ _ _)

theorem before (h : IdmSeqGood I D F m n s) {a b : ℕ} (lt : a<b) (hb : b<n) :
    s a ∈ outside I D (s b) := by
  refine mem_sdiff.mpr ⟨member h (lt.trans hb),fun impossible => ?_⟩
  exact lt.ne (distinct h (lt.trans hb) hb (criticalAnti (follows h lt.le hb) impossible))

theorem sequenceOrder (h : IdmSeqGood I D F m n s) {a b : ℕ} (ha : a<n) (hb : b<n)
    (critical : s b ∈ dSet I D (s a)) : a ≤ b := by
  by_contra! lt
  exact (mem_sdiff.mp (before h lt ha)).2 critical

theorem winnerPrice (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    {x : ι} (e : s w=x) (nn : ∀ i, 0 ≤ F i) : price I D F x ≤ F x := by
  subst x
  by_cases last : w+1=n
  · have ew : s w=m := by rw [show w=n-1 by omega,h.2.1]
    rw [ew]
    by_cases ne : (outside I D m).Nonempty
    · exact topVal_le ne (fun j hj => h.2.2.2.1 j (mem_sdiff.mp hj).1)
    · exact (topVal_of_not_nonempty ne).trans_le (nn _)
  · have lt : w+1<n := lt_of_le_of_ne win.1 last
    exact (priceMono nn (follows h w.le_succ lt)).trans_eq (win.2.1.resolve_left last).symm

noncomputable def reward (i : ι) (v : ℝ) (s : ℕ → ι) (w : ℕ) (pay : ι → ℝ) :=
  (if i=s w then v else 0)-pay i

theorem paidWinner (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    (payrule : IdmPayRel I D F s w pay) (v : ℝ) :
    reward (s w) v s w pay = v - price I D F (s w) := by
  unfold reward
  rw [ite_eq_left rfl]
  rcases payrule (s w) with ⟨_,e⟩|⟨j,lt,e,_⟩|⟨no,_⟩
  · rw [e];rfl
  · exact (lt.ne (distinct h (lt.trans win.1) win.1 e)).elim
  · exact (no w le_rfl rfl).elim

theorem paidPath (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    (payrule : IdmPayRel I D F s w pay) (v : ℝ) {k : ℕ} (lt : k<w) :
    reward (s k) v s w pay = price I D F (s (k+1)) - price I D F (s k) := by
  have ne : s k ≠ s w := fun e => lt.ne (distinct h (lt.trans win.1) win.1 e)
  unfold reward
  rw [ite_eq_right ne]
  rcases payrule (s k) with ⟨e,_⟩|⟨j,hj,e,paid⟩|⟨no,_⟩
  · exact (ne e).elim
  · have jk := distinct h (hj.trans win.1) (lt.trans win.1) e
    subst j
    rw [paid]
    unfold price outside
    ring
  · exact (no k lt.le rfl).elim

theorem rational (nn : ∀ i, 0 ≤ F i) (h : IdmSeqGood I D F m n s)
    (win : IdmWinnerIdx I D F n s w) (payrule : IdmPayRel I D F s w pay) (i : ι) :
    0 ≤ reward i (F i) s w pay := by
  rcases payrule i with ⟨rfl,_⟩|⟨k,lt,rfl,_⟩|⟨no,eq⟩
  · rw [paidWinner h win payrule]
    exact sub_nonneg.mpr (winnerPrice h win rfl nn)
  · rw [paidPath h win payrule _ lt]
    exact sub_nonneg.mpr (priceMono nn (follows h k.le_succ (lt_of_le_of_lt lt win.1)))
  · simp [reward,Ne.symm (no w le_rfl),eq]

-- A previous on-path buyer which still dominates the highest bidder
-- cannot be displaced by a winner further upstream: all the prices for
-- cutting such an ancestor, including the next one, are unchanged.
theorem staysOnPath (eg : expands D E i) (other : sameOthers F G i) (nn : ∀ j, 0 ≤ F j)
    (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    {k : ℕ} (le : k ≤ w) (ik : s k=i)
    (h' : IdmSeqGood I E G m' N t) (win' : IdmWinnerIdx I E G N t W)
    (anc : m' ∈ dSet I E i) :
    ∃ l, l ≤ W ∧ t l=i := by
  obtain ⟨l,hl,il⟩ := position h' anc
  refine ⟨l,?_,il⟩
  by_contra! early
  have kn := le.trans_lt win.1
  have ri : i ∈ reachSet I D := ik ▸ member h kn
  have below : m ∈ dSet I D i := ik ▸ h.2.2.2.2.1 k kn
  have one : i ∈ dSet I E (t W) := il ▸ follows h' early.le hl
  have two : i ∈ dSet I E (t (W+1)) := il ▸ follows h' early hl
  have step := lt_of_le_of_lt early hl
  have e : G (t W) = price I E G (t (W+1)) := win'.2.1.resolve_left step.ne
  have prior {x} (hx : i ∈ dSet I E x) : ∃ u, u<n ∧ s u=x :=
    position h (criticalTrans (oldCritical eg.1 ri hx) below)
  obtain ⟨a,ha,ea⟩ := prior one
  obtain ⟨b,hb,eb⟩ := prior two
  have lt : a<b := by
    by_contra! inv
    have desc := follows h inv ha
    rw [ea,eb] at desc
    have avoid := before h' (Nat.lt_succ_self W) step
    rw [←fixedOutside eg two] at avoid
    exact (mem_sdiff.mp avoid).2 desc
  have bk : b ≤ k := by
    apply sequenceOrder h hb kn
    rw [ik,eb]
    exact oldCritical eg.1 ri two
  have ne : t W ≠ i := fun e => early.ne (distinct h' win'.1 hl (e.trans il.symm))
  have aw := lt.trans_le (bk.trans le)
  have v : F (s a) = price I D F (s b) := by
    rw [ea,eb,other _ ne,e,fixedPrice eg other two]
  have before' : a+1 < n := lt_of_le_of_lt lt hb
  have low : F (s a) ≤ price I D F (s (a+1)) := le_topVal (before h (Nat.lt_succ_self a) before')
  have high := priceMono (I:=I) (D:=D) nn (follows h lt hb)
  exact win.2.2 _ aw (le_antisymm low (high.trans_eq v.symm))

-- When i was a paid intermediary, a highest bidder outside the next cut
-- and the original global maximizer cannot BOTH fall below a new strict
-- descendant of i. Otherwise the old path would already have contained
-- that descendant before branching.
theorem splitWitness (eg : expands D E i) (h : IdmSeqGood I D F m n s)
    {k : ℕ} (hk : k+1<n) (ik : s k=i) (out : j ∈ outside I D (s (k+1)))
    {d : ι} (desc : d ∈ dSet I E i) (ne : d ≠ i) :
    j ∈ outside I E d ∨ m ∈ outside I E d := by
  have r := reachSet_mono eg.1 I
  have rj := (mem_sdiff.mp out).1
  by_cases hm : m ∈ dSet I E d
  swap
  · exact Or.inr (mem_sdiff.mpr ⟨r h.2.2.1,hm⟩)
  have prior := oldCritical eg.1 h.2.2.1 hm
  have rd := criticalReached h.2.2.1 prior
  obtain ⟨a,ha,ea⟩ := position h prior
  have old := oldCritical eg.1 rd desc
  rw [←ik,←ea] at old
  have le := sequenceOrder h (by omega) ha old
  have strict : k+1 ≤ a := lt_of_le_of_ne le (fun e => ne (by rw [←ea,←ik,e]))
  left
  exact mem_sdiff.mpr ⟨r rj,fun hj => (mem_sdiff.mp out).2
    (downstream h strict ha (by rw [ea];exact oldCritical eg.1 rj hj))⟩

theorem maxWitness {S : Finset ι} (pos : 0 < topVal S F) :
    ∃ j ∈ S, F j = topVal S F := by
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,best⟩ := exists_max_image S F h
    exact ⟨j,hj,le_antisymm (le_topVal hj) (topVal_le h best)⟩
  · rw [topVal_of_not_nonempty h] at pos
    exact (lt_irrefl _ pos).elim

theorem witness (eg : expands D E i) (other : sameOthers F G i) (nn : ∀ j, 0 ≤ F j)
    (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    (pays : IdmPayRel I D F s w pay) (h' : IdmSeqGood I E G m' N t)
    (pos : 0 < reward i (G i) s w pay) :
    ∃ k, k≤w ∧ s k=i ∧ ∃ B : ℝ,
      reward i (G i) s w pay = B - price I D F i ∧
      B ≤ G m' ∧ ∀ d ∈ dSet I E i, d ≠ i → B ≤ price I E G d := by
  rcases pays i with ⟨eq,_⟩ | ⟨k,hk,ik,eq⟩ | ⟨no,none⟩
  · have ri : i ∈ reachSet I E := reachSet_mono eg.1 I (eq.symm ▸ member h win.1)
    refine ⟨w,le_rfl,eq.symm,G i,?_,h'.2.2.2.1 i ri,?_⟩
    · rw [eq,paidWinner h win pays]
    · intro d desc ne
      exact le_topVal (mem_sdiff.mpr ⟨ri,fun q => ne (criticalAnti q desc)⟩)
  · let B := price I D F (s (k+1))
    have gain : reward i (G i) s w pay = B - price I D F i := by
      rw [←ik,paidPath h win pays _ hk]
    have positive : 0 < B := by
      have base : 0 ≤ price I D F i := by
        by_cases h : (outside I D i).Nonempty
        · exact topVal_nonneg_of_nonempty nn h
        · exact (topVal_of_not_nonempty h).symm.le
      linarith
    obtain ⟨j,out,ej⟩ := maxWitness positive
    have jn : j ≠ i := by
      intro e
      exact win.2.2 k hk (by rw [ik,←e];exact ej)
    have mn : m ≠ i := by
      intro e
      have a := h.1
      have b := win.1
      have e' : s k=s (n-1) := ik.trans (e.symm.trans h.2.1.symm)
      have z := distinct h (by omega) (by omega) e'
      omega
    have jg : B ≤ G j := ej.symm.trans_le (other _ jn).le
    have mg : B ≤ G m := ej.symm.trans_le
      ((h.2.2.2.1 j (mem_sdiff.mp out).1).trans_eq (other _ mn))
    have m'hi := h'.2.2.2.1 m (reachSet_mono eg.1 I h.2.2.1)
    refine ⟨k,hk.le,ik,B,gain,mg.trans m'hi,?_⟩
    intro d desc ne
    rcases splitWitness eg h (lt_of_le_of_lt hk win.1) ik out desc ne with hj|hm
    · exact jg.trans (le_topVal hj)
    · exact mg.trans (le_topVal hm)
  · simp [reward,Ne.symm (no w le_rfl),none] at pos

theorem incentive (eg : expands D E i) (other : sameOthers F G i)
    (nn : ∀ j, 0 ≤ F j) (nn' : ∀ j, 0 ≤ G j)
    (h : IdmSeqGood I D F m n s) (win : IdmWinnerIdx I D F n s w)
    (pays : IdmPayRel I D F s w pay)
    {pay' : ι → ℝ} (h' : IdmSeqGood I E G m' N t) (win' : IdmWinnerIdx I E G N t W)
    (pays' : IdmPayRel I E G t W pay') :
    reward i (G i) s w pay ≤ reward i (G i) t W pay' := by
  rcases le_or_gt (reward i (G i) s w pay) 0 with le|pos
  · exact le.trans (rational nn' h' win' pays' i)
  obtain ⟨k,le,ik,B,gain,top,branch⟩ := witness eg other nn h win pays h' pos
  have priceEq := fixedPrice eg other (self_mem_dSet I E i)
  rw [gain,priceEq] at pos ⊢
  have anc : m' ∈ dSet I E i := by
    by_contra no
    have upper : G m' ≤ price I E G i := le_topVal (mem_sdiff.mpr ⟨h'.2.2.1,no⟩)
    linarith
  obtain ⟨l,wl,il⟩ := staysOnPath eg other nn h win le ik h' win' anc
  have ln := wl.trans_lt win'.1
  have step (lt : l+1<N) : B ≤ price I E G (t (l+1)) := by
    apply branch
    · rw [←il]
      exact follows h' l.le_succ lt
    · exact fun e => (Nat.ne_of_lt (Nat.lt_succ_self l))
        (distinct h' ln lt (il.trans e.symm))
  rcases lt_or_eq_of_le wl with lt|eq
  · rw [←il,paidPath h' win' pays' _ lt]
    exact sub_le_sub (step (lt_of_le_of_lt lt win'.1)) le_rfl
  · subst W
    rw [←il,paidWinner h' win' pays']
    apply sub_le_sub _ le_rfl
    by_cases endAt : l+1=N
    · rw [show t l=m' by rw [show l=N-1 by omega,h'.2.1]]
      exact top
    · exact (step (lt_of_le_of_ne win'.1 endAt)).trans_eq (win'.2.1.resolve_left endAt).symm

theorem prove_claim_6 : Audit.A2888.claim_6 := by
  intro ι _ _ I nb D v b hv hb _ i r x sub nx n₁ s₁ w₁ p₁ data₁ pay₁
    n₂ s₂ w₂ p₂ data₂ pay₂ n₃ s₃ w₃ p₃ data₃ pay₃
  obtain ⟨_,h₁,first⟩ := data₁
  obtain ⟨_,h₂,second⟩ := data₂
  obtain ⟨_,h₃,third⟩ := data₃
  have ir := rational (updateNN hb (hv i) i) h₁ first pay₁ i
  have ic := incentive (updateExpands D i sub) (updateSame b i x (v i))
    (updateNN hb nx i) (updateNN hb (hv i) i) h₃ third pay₃ h₂ second pay₂
  rw [Function.update_self] at ir ic
  exact ⟨ir,ic⟩

-- The paper specifies random tie-breaking for a highest bid. Consider
-- three equal bids and ordered uniform sampling from the participating
-- maximizers. Use the SAME uniform draw u=2/5 in both profiles. In fact
-- the switch occurs on the whole interval 1/3 ≤ u < 1/2. With three
-- participants the chosen index is 1, with two it is 0. Both possible
-- winners are informed directly. This is a change of status, not of profit.
theorem initialReaches (D : ι → Finset ι) (h : i ∈ I) : i ∈ reachSet I D :=
  mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),h⟩

theorem directData (D : ι → Finset ι) (h : i ∈ I) :
    IdmData I D (fun _ => 1) 1 (fun _ => i) 0 := by
  refine ⟨i,⟨one_pos,rfl,initialReaches D h,fun _ _ => le_rfl,fun _ _ => self_mem_dSet I D i,
    ?_,?_,?_⟩,Nat.zero_lt_one,Or.inl rfl,by simp⟩
  · intro j hj
    exact ⟨0,Nat.zero_lt_one,(mem_dSet.mp hj).resolve_right
      (fun he => he.2 (initialReaches _ h))⟩
  · intros;omega
  · intros;omega

universe u
abbrev Buyer := ULift.{u} (Fin 3)
def name (j : Fin 3) : Buyer := ULift.up j
def initial : Finset Buyer := {name 0,name 1}
def links : Buyer → Finset Buyer :=
  fun i => if i=name 0 then {name 2} else if i=name 2 then {name 0} else ∅
def quiet := Function.update links (name 0) ∅

theorem reachableFull : reachSet initial links = univ := by
  apply eq_univ_of_forall
  rintro ⟨j⟩
  fin_cases j
  · exact initialReaches _ (by simp [initial,name])
  · exact initialReaches _ (by simp [initial,name])
  · exact mem_biUnion.mpr ⟨1,mem_range.mpr (by simp [Buyer]),
      mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨name 0,by simp [iterDiff,initial],by simp [links,name]⟩))⟩

theorem reachableQuiet : reachSet initial quiet = initial := by
  apply Subset.antisymm _ (fun _ h => initialReaches _ h)
  have same (k) : iterDiff initial quiet k = initial := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterDiff,ih];simp [stepSet,initial,quiet,links,name]
  intro j hj
  obtain ⟨k,_,mem⟩ := mem_biUnion.mp hj
  rwa [same] at mem

theorem refute_claim_5 : ¬ Audit.A2888.claim_5.{u} := by
  intro claim
  let rank := fun D => (reachSet initial.{u} D).card * 2 / 5
  let a : Buyer.{u} := name ⟨rank links,by simp [rank,reachableFull,Buyer]⟩
  let b : Buyer.{u} := name ⟨rank quiet,by unfold rank;rw [reachableQuiet];simp [initial,name]⟩
  have ha : a=name 1 := by unfold a;congr 1
  have hb : b=name 0 := by unfold b;congr 1
  have first := directData (I:=initial) (i:=a) links (by simp [ha,initial])
  have last := directData (I:=initial) (i:=b) quiet (by simp [hb,initial])
  have absent : ∀ k : ℕ, k≤0 → (fun _ : ℕ => a) k ≠ name 0 := by simp [ha,name]
  have impossible := claim initial links links (fun _ => 1) (by norm_num) (fun _ => Subset.rfl)
    (name 0) ∅ (empty_subset _) rfl 1 (fun _ => a) 0 first absent 1 (fun _ => b) 0 last 0 le_rfl
  exact impossible hb

end Sub.S7955
