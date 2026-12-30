import Audit.A11121
import Audit.A11121s1
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Compact
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11183

open Finset Audit.A11121s1
open scoped Classical
variable {X : Type} [DecidableEq X] [Fintype X]

def wt162 (U S : Finset X) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (U \ S).card


omit [Fintype X] in
theorem norm162 (U : Finset X) (p : ℝ) :
    ∑ S ∈ U.powerset, wt162 U S p = 1 := by
  have e := Finset.prod_add (fun _ : X => p) (fun _ : X => 1 - p) U
  simpa only [show p + (1 - p) = 1 by ring,prod_const_one,prod_const,wt162] using e.symm

omit [Fintype X] in
theorem wtPos162 (U S : Finset X) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ wt162 U S p :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

omit [Fintype X] in
theorem down162 (F : Finset (Finset X)) (he : ∅ ∉ F)
    {r : ℝ} (hr : r ∈ Set.Ico 0 1) (A : Finset X) :
    (∑ S ∈ F.filter (fun S => S ⊆ A), wt162 A S r) < 1 := by
  let G := F.filter (fun S => S ⊆ A)
  have n : ∅ ∉ G := fun h => he (mem_filter.mp h).1
  have l : insert ∅ G ⊆ A.powerset := by
    intro T ht
    rcases mem_insert.mp ht with ht|ht
    · rw [ht]; simp
    · exact mem_powerset.mpr (mem_filter.mp ht).2
  have h := sum_le_sum_of_subset_of_nonneg (f := fun S => wt162 A S r)
    l (fun S _ _ => wtPos162 A S ⟨hr.1,hr.2.le⟩)
  rw [sum_insert n,norm162] at h
  have z : 0 < wt162 A ∅ r := by
    simpa [wt162] using pow_pos (sub_pos.mpr hr.2) A.card
  exact lt_of_lt_of_le (lt_add_of_pos_left _ z) h


theorem joint162 (S : Finset X) (q r : ℝ) :
    (∑ A ∈ univ.filter (fun A : Finset X => S ⊆ A),
      wt162 univ A q * wt162 A S r) = wt162 univ S (q*r) := by
  have e (T : Finset X) (ht : T ∈ (univ \ S).powerset) :
      (S ∪ T) \ S = T := by
    have h := mem_powerset.mp ht
    ext i
    have hi : i ∈ T → i ∉ S := fun m => (mem_sdiff.mp (h m)).2
    simp
    tauto
  have h1 := Finset.prod_add (fun _ : X => q*(1-r)) (fun _ : X => 1-q) (univ \ S)
  simp only [show q*(1-r) + (1-q) = 1-q*r by ring,prod_const] at h1
  unfold wt162
  rw [h1,mul_sum]
  symm
  apply sum_bij (fun T _ => S ∪ T)
  · intro T _
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · intro a ha b hb h
    rw [← e a ha, ← e b hb, h]
  · intro B hb
    have hs := (mem_filter.mp hb).2
    exact ⟨B \ S,mem_powerset.mpr (by intro i hi; simp [(mem_sdiff.mp hi).2]),
      union_sdiff_of_subset hs⟩
  · intro T ht
    have hd := disjoint_of_subset_left (mem_powerset.mp ht) sdiff_disjoint
    have he : (univ \ S) \ T = univ \ (S ∪ T) := by ext; simp
    rw [e T ht,he,card_union_of_disjoint hd.symm,pow_add,mul_pow,mul_pow]
    ring


theorem split162 (F : Finset (Finset X)) (uf : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) (q r : ℝ) :
    mass F (q*r) = ∑ A ∈ F, wt162 univ A q *
        ∑ S ∈ F.filter (fun S => S ⊆ A), wt162 A S r := by
  unfold mass
  calc
    _ = ∑ S ∈ F, ∑ A ∈ F.filter (fun A => S ⊆ A),
        wt162 univ A q * wt162 A S r := by
      refine sum_congr rfl (fun S hs => ?_)
      have u : F.filter (fun A => S ⊆ A) = univ.filter (fun A => S ⊆ A) := by
        ext A
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨And.right, fun t => ⟨uf S hs A t,t⟩⟩
      rw [u,joint162]
      rfl
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp only [mul_sum,mul_ite,mul_zero]

omit [DecidableEq X] in
theorem tu162 (F : Finset (Finset X)) (hf : F.Nonempty)
    (uf : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) : univ ∈ F := by
  obtain ⟨A,ha⟩ := hf
  exact uf A ha _ (subset_univ _)

omit [DecidableEq X] in
theorem te162 (F : Finset (Finset X)) (hn : F ≠ univ)
    (uf : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) : ∅ ∉ F := by
  intro h
  apply hn
  exact eq_univ_of_forall (fun A => uf ∅ h A (empty_subset _))

theorem mono162 (F : Finset (Finset X)) (hf : F.Nonempty) (hn : F ≠ univ)
    (uf : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) :
    StrictMonoOn (mass F) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have h0 := hp.1.trans_lt hpq
  let r := p / q
  have hr : r ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg hp.1 h0.le,(div_lt_one h0).mpr hpq⟩
  have ep : q*r=p := mul_div_cancel₀ _ h0.ne'
  rw [← ep,split162 F uf]
  let w := fun A : Finset X => wt162 univ A q
  have z : 0 < w univ := by simpa [w,wt162] using pow_pos h0 (univ : Finset X).card
  have a := down162 F (te162 F hn uf) hr
  apply Finset.sum_lt_sum
  · intro A ha
    exact mul_le_of_le_one_right (wtPos162 univ A hq) (a A).le
  · exact ⟨univ,tu162 F hf uf,mul_lt_of_lt_one_right z (a _)⟩


theorem massRoot162 (F : Finset (Finset X)) (hf : F.Nonempty) (hn : F ≠ univ)
    (uf : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) :
    ∃ p : ℝ, p ∈ Set.Icc 0 1 ∧ mass F p = 1/2 := by
  have l : mass F 0 = 0 := by
    apply sum_eq_zero
    intro S hs
    have e : S.card ≠ 0 := fun h => te162 F hn uf (card_eq_zero.mp h ▸ hs)
    simp [zero_pow e]
  have r : mass F 1 = 1 := by
    unfold mass
    rw [sum_eq_single_of_mem univ (tu162 F hf uf)]
    · simp
    · intro A _ h
      have u : (univ \ A).card ≠ 0 := by
        intro q
        exact h (Finset.Subset.antisymm (subset_univ _)
          (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp q)))
      simp [zero_pow u]
  have c : Continuous (mass F) := by
    unfold mass
    exact continuous_finsetSum F (fun S _ => (continuous_id.pow _).mul
      ((continuous_const.sub continuous_id).pow _))
  exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) c.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (mass F 0) (mass F 1) by rw [l,r]; norm_num)


omit [DecidableEq X] in
theorem compact162 (F : Finset (Finset X)) :
    IsCompact {p : ℝ | p ∈ Set.Icc 0 1 ∧ cheap F p} := by
  let covers := {G : Finset (Finset X) | ∀ A ∈ F, ∃ S ∈ G, S ⊆ A}
  have cl : IsClosed (⋃ G ∈ covers, {p : ℝ | (∑ S ∈ G, p ^ S.card) ≤ 1/2}) := by
    apply (Set.toFinite covers).isClosed_biUnion
    intro G _
    exact isClosed_le (continuous_finsetSum _ (fun S _ => continuous_id.pow _)) continuous_const
  convert (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right cl using 1
  ext p
  simp [cheap, covers]

omit [DecidableEq X] [Fintype X] in
theorem cheap0_162 (F : Finset (Finset X))
    (h : ∅ ∉ F) : cheap F 0 := by
  refine ⟨F,fun A ha => ⟨A,ha,Subset.rfl⟩,?_⟩
  rw [Finset.sum_eq_zero]
  · norm_num
  · intro S hs
    apply zero_pow
    intro h'
    apply h
    exact Finset.card_eq_zero.mp h' ▸ hs

omit [DecidableEq X] in
theorem attained162 (F : Finset (Finset X))
    (h : ∅ ∉ F) :
    IsGreatest {p : ℝ | p ∈ Set.Icc 0 1 ∧ cheap F p}
      (sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ cheap F p}) := by
  exact (compact162 F).isGreatest_sSup ⟨0, ⟨le_rfl,zero_le_one⟩,cheap0_162 F h⟩


theorem crit162 (F : Finset (Finset X)) (p : ℝ) :
    Audit.A11121.critical F p ↔ p ∈ Set.Icc 0 1 ∧ mass F p = 1/2 := by
  unfold Audit.A11121.critical mass
  simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]

theorem width162 (F : Finset (Finset X)) : Audit.A11121.widthBound F = width F := by
  unfold Audit.A11121.widthBound width
  congr 2
  ext A
  simp

theorem solution : Audit.A11121.claim_1 ↔ Audit.A11121s1.claim_1 := by
  constructor
  · rintro ⟨K,hK,H⟩
    refine ⟨K,hK,?_⟩
    intro X _ _ F hne hn uf p q hp eq hq
    obtain ⟨p',q',hc,hg,hu⟩ := H X F ⟨hne,hn,uf⟩
    obtain ⟨hpc,he⟩ := (crit162 F p').mp hc
    have ep : p' = p := (mono162 F hne hn uf).injOn hpc hp (he.trans eq.symm)
    have eq' : q' = q := hg.unique hq
    subst p'
    subst q'
    rw [width162] at hu
    exact hu
  · rintro ⟨K,hK,H⟩
    refine ⟨K,hK,?_⟩
    rintro X _ _ F ⟨hne,hn,uf⟩
    obtain ⟨p,hp,e⟩ := massRoot162 F hne hn uf
    have g := attained162 F (te162 F hn uf)
    refine ⟨p,_,(crit162 F p).mpr ⟨hp,e⟩,g,?_⟩
    rw [width162]
    exact H X F hne hn uf p _ hp e g

end Sub.S11183
