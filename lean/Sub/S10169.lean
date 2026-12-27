import Audit.A9843
import Audit.A9843s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10169

open Audit.A9843 Audit.A9843s1 Finset Polynomial
open scoped Classical BigOperators
variable {n : ℕ} {S : Finset ℕ}

def asWord (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then (π ⟨i-1, by omega⟩).val+1 else 0

theorem asWordOK (π : Equiv.Perm (Fin n)) : wordP n (asWord π) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j h hi => ?_⟩
  · unfold asWord
    split <;> omega
  · unfold asWord
    split <;> omega
  · unfold asWord at h hi
    split_ifs at h hi <;> try omega
    have e := π.injective (Fin.ext (Nat.succ.inj h))
    have : i-1 = j-1 := congrArg Fin.val e
    omega

theorem asWordAt (π : Equiv.Perm (Fin n)) (j : Fin n) :
    asWord π (j.val+1) = (π j).val+1 := by
  unfold asWord
  rw [dite_eq_left (by omega)]
  rfl

theorem asWordOnto {w : ℕ → ℕ} (hw : wordP n w) :
    ∃ π : Equiv.Perm (Fin n), asWord π = w := by
  have hp (i : Fin n) : w (i.val+1) ≠ 0 := (hw.2.1 _).mpr (by omega)
  let f : Fin n → Fin n := fun i => ⟨w (i.val+1)-1,by
    have := hp i
    have := hw.1 (i.val+1)
    omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have e : w (i.val+1)-1 = w (j.val+1)-1 := congrArg Fin.val he
    have hi := hp i
    have hj := hp j
    have a := hw.2.2 (i.val+1) (j.val+1) (by omega) hi
    exact Fin.ext (Nat.succ.inj a)
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨π,?_⟩
  funext i
  unfold asWord
  split
  · rename_i h
    change w (i-1+1)-1+1 = w i
    rw [Nat.sub_add_cancel h.1,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ((hw.2.1 i).mpr h))]
  · rename_i h
    have := hw.2.1 i
    omega

theorem shiftAt (π : Equiv.Perm (Fin n)) {k : ℕ} (h : k < n) :
    asWord π (k+1) = valueAt π k+1 := by
  rw [show asWord π (k+1) = _ from asWordAt π ⟨k,h⟩]
  simp [valueAt,h]

theorem peaksMatch (π : Equiv.Perm (Fin n)) : peaksP n (asWord π) = peakSet π := by
  ext i
  rw [mem_peaksP,peakSet,mem_image]
  constructor
  · rintro ⟨ha,hb,hl,hr⟩
    refine ⟨i-2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    let k := i-2
    have hi : i = k+2 := by unfold k; omega
    rw [hi,show k+2-1=k+1 by omega,shiftAt π (by omega),shiftAt π (k:=k+1) (by omega)] at hl
    rw [hi,shiftAt π (k:=k+2) (by omega),shiftAt π (k:=k+1) (by omega)] at hr
    exact ⟨Nat.lt_of_succ_lt_succ hl,Nat.lt_of_succ_lt_succ hr⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hk,hl,hr⟩ := mem_filter.mp hk
    rw [mem_range] at hk
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [show k+2-1=k+1 by omega,shiftAt π (by omega),shiftAt π (k:=k+1) (by omega)]
      exact Nat.succ_lt_succ hl
    · rw [shiftAt π (k:=k+2) (by omega),shiftAt π (k:=k+1) (by omega)]
      exact Nat.succ_lt_succ hr

theorem countsMatch (n : ℕ) (S : Finset ℕ) : countPeaks S n = numP n S := by
  unfold countPeaks numP
  apply Finset.card_bij (fun π _ => asWord π)
  · exact fun π h => mem_familyP.mpr ⟨asWordOK π,(peaksMatch π).trans (mem_filter.mp h).2⟩
  · intro π _ σ _ e
    ext j
    have h := congrFun e (j.val+1)
    rw [asWordAt,asWordAt] at h
    exact Nat.succ.inj h
  · intro w hw
    obtain ⟨hw,h⟩ := mem_familyP.mp hw
    obtain ⟨π,rfl⟩ := asWordOnto hw
    exact ⟨π,mem_filter.mpr ⟨mem_univ _,(peaksMatch π).symm.trans h⟩,rfl⟩

theorem fitted (S : Finset ℕ) : peakFormula S (polyP S) := by
  intro t ht
  rw [countsMatch,mul_comm]
  exact (exists_fitP S).choose_spec _ (by omega) (le_of_lt ht)

theorem uniqueFit {p : ℚ[X]} (h : peakFormula S p) : p = polyP S := by
  apply ext_tailP 0 (topP S+1)
  intro t ht
  rw [zero_add]
  have hne : (2:ℚ)^(t-S.card-1) ≠ 0 := by positivity
  exact mul_right_cancel₀ hne ((h t ht).symm.trans (fitted S t ht))

theorem canonFit {p : ℚ[X]} (h : fitsP S p) : polyP S = p := by
  symm
  apply uniqueFit
  intro t ht
  rw [countsMatch,mul_comm]
  exact h _ (by omega) ht.le

theorem hasWord : (∃ m, 0 < countPeaks S m) ↔ goodP S := by
  constructor
  · rintro ⟨m,hm⟩
    rw [countsMatch] at hm
    exact (adm_goodP (n:=m) (S:=S) (card_pos.mp hm)).1
  · intro g
    refine ⟨topP S+1,?_⟩
    rw [countsMatch]
    exact card_pos.mpr (admissibilityP.mpr ⟨g,fun i hi => Nat.lt_succ_of_le (le_topP hi)⟩)

theorem eraseGap (g : goodP S) (h : S.Nonempty) :
    topP (S.erase (topP S)) < topP S-1 := by
  have hm := g.1 _ (top_memP h)
  rcases (S.erase (topP S)).eq_empty_or_nonempty with he | he
  · rw [he,show topP ∅ = 0 by simp [topP]]
    omega
  · obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP he)
    have ht := le_topP hin
    have hgap : topP (S.erase (topP S))+1 ≠ topP S := by
      intro eq
      exact g.2 _ hin (eq.symm ▸ top_memP h)
    omega

noncomputable def alts (T : Finset ℕ) (v d : ℕ) : ℚ[X] :=
  ∑ j ∈ range d, (-1 : ℚ[X])^j * termP T (v-j)

theorem peelAlt (T : Finset ℕ) (v d : ℕ) :
    alts T v (d+1) = termP T v - alts T (v-1) d := by
  unfold alts
  rw [sum_range_succ',pow_zero,one_mul,Nat.sub_zero,add_comm,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  rw [pow_succ,show v-(j+1)=v-1-j by omega]
  ring

theorem insertPrev (T : Finset ℕ) (v : ℕ) (hv : topP T < v) :
    topP (insert v T) = v ∧ (insert v T).erase v = T := by
  have hn : v ∉ T := fun h => (not_lt_of_ge (le_topP h)) hv
  refine ⟨?_,erase_insert hn⟩
  unfold topP at *
  rw [sup_insert, id_eq]
  exact sup_eq_left.mpr hv.le

theorem earlierGood (g : goodP S) (h : S.Nonempty) :
    let T := S.erase (topP S)
    let v := topP S-1
    goodP (insert v T) ↔ 0 < v-1-topP T := by
  let T := S.erase (topP S)
  let v := topP S-1
  have hv : topP T < v := eraseGap g h
  have e := insertPrev T v hv
  constructor
  · intro hg
    have a := eraseGap hg (insert_nonempty v T)
    rw [e.1,e.2] at a
    exact Nat.sub_pos_of_lt a
  · intro hh
    change 0 < v-1-topP T at hh
    constructor
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · omega
      · exact g.1 _ (mem_erase.mp hi).2
    · intro i hi hik
      change i ∈ insert v T at hi
      change i+1 ∈ insert v T at hik
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hik with hk|hk
      · omega
      · have := le_topP hk
        omega
      · have := le_topP hi
        omega
      · exact g.2 _ (mem_erase.mp hi).2 (mem_erase.mp hk).2

def OneStep : Prop :=
  ∀ T : Finset ℕ, T.Nonempty → goodP T →
    let v := topP T-1
    let U := T.erase (topP T)
    polyP T = termP U v - polyP (insert v U)

def Expanded (T : Finset ℕ) : Prop :=
  let v := topP T-1
  let U := T.erase (topP T)
  polyP T = alts U v (v-topP U)

theorem equivStep : Audit.A9843s1.claim_1 ↔ OneStep := by
  constructor
  · intro h T hn hg
    let v := topP T-1
    let U := T.erase (topP T)
    let B := insert v U
    have e := h T hn (hasWord.mpr hg) (polyP T) (polyP U) (polyP B)
      (fitted T) (fitted U) (fitted B)
    apply ext_tailP 0 0
    intro t _
    rw [zero_add]
    have hb : (binP 0 v).eval (t:ℚ) = ↑(t.choose v) := by
      simpa only [zero_add] using bin_evalP 0 v t
    change (polyP T).eval (t:ℚ) = (termP U v - polyP B).eval (t:ℚ)
    rw [termP,eval_sub,eval_sub,eval_mul,eval_mul,eval_C,hb]
    simpa [v,topP] using e t
  · intro h T hn ha
    let v := topP T-1
    let U := T.erase (topP T)
    let B := insert v U
    dsimp only
    intro p p₁ p₂ hp h₁ h₂ n
    rw [uniqueFit hp,uniqueFit h₁,uniqueFit h₂]
    have e : polyP T = termP U v - polyP B := h T hn (hasWord.mp ha)
    have hb : (binP 0 v).eval (n:ℚ) = ↑(n.choose v) := by
      simpa only [zero_add] using bin_evalP 0 v n
    rw [e,termP,eval_sub,eval_sub,eval_mul,eval_mul,eval_C,hb]
    simp [B,U,v,topP]

theorem equivExpansion :
    Audit.A9843.claim_1 ↔ ∀ T, T.Nonempty → goodP T → Expanded T := by
  constructor
  · intro h T hn hg
    have ha := (adm_topP hn).mpr (And.intro hg (Nat.lt_succ_self _))
    exact (h.2.2 _ T ha hn).2.2
  · intro h
    refine ⟨canonFit fits_emptyP,fun T ht => canonFit (fits_badP ht),?_⟩
    intro n T ha hn
    have hg := (adm_goodP ha).1
    exact ⟨card_erase_add_one (top_memP hn),Nat.sub_pos_of_lt (eraseGap hg hn),h T hn hg⟩

theorem stepAt (h : S.Nonempty) (g : goodP S)
    (prev : goodP (insert (topP S-1) (S.erase (topP S))) →
      Expanded (insert (topP S-1) (S.erase (topP S)))) :
    Expanded S ↔
      polyP S = termP (S.erase (topP S)) (topP S-1) -
        polyP (insert (topP S-1) (S.erase (topP S))) := by
  let v := topP S-1
  let T := S.erase (topP S)
  have hv : topP T < v := eraseGap g h
  have hi := insertPrev T v hv
  have he : polyP (insert v T) = alts T (v-1) (v-1-topP T) := by
    by_cases hg : goodP (insert v T)
    · have a := prev hg
      change polyP (insert v T) = alts ((insert v T).erase (topP (insert v T)))
        (topP (insert v T)-1) (topP (insert v T)-1-topP ((insert v T).erase (topP (insert v T)))) at a
      rw [hi.1,hi.2] at a
      exact a
    · have hd : ¬ 0 < v-1-topP T := fun p => hg ((earlierGood g h).mpr p)
      have hz : v-1-topP T = 0 := by omega
      rw [canonFit (fits_badP hg),hz]
      simp [alts]
  change (polyP S = alts T v (v-topP T)) ↔ polyP S = termP T v - polyP (insert v T)
  rw [show v-topP T = v-1-topP T+1 by omega,peelAlt,he]

theorem solution : Audit.A9843.claim_1 ↔ Audit.A9843s1.claim_1 := by
  rw [equivExpansion,equivStep]
  constructor
  · intro H T h g
    exact (stepAt h g (H _ (insert_nonempty _ _))).mp (H T h g)
  · intro H T
    induction T using (measure topP).wf.induction with
    | h T ih =>
      intro h g
      refine (stepAt h g ?_).mpr (H T h g)
      apply ih _ _ (insert_nonempty _ _)
      change topP (insert (topP T-1) (T.erase (topP T))) < topP T
      rw [(insertPrev _ _ (eraseGap g h)).1]
      have := g.1 _ (top_memP h)
      omega

end Sub.S10169
