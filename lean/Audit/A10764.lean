import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10764

open Finset
open scoped Classical

abbrev Profile := ℕ →₀ ℚ

def Allowed (r : Profile) := ∀ i, 0 ≤ r i
def Distribution (r : Profile) := Allowed r ∧ ∑ i ∈ r.support, r i = 1
def posIdx (r : Profile) := r.support.erase 0

def Ends (r : Profile) (a b : ℕ) :=
  a ∈ posIdx r ∧ b ∈ posIdx r ∧ ∀ i ∈ posIdx r, a ≤ i ∧ i ≤ b

-- These are the two printed updates over the rationals. There is no
-- saturation at zero and no special update when both indices coincide.
noncomputable def lowerStep (r : Profile) (a b : ℕ) : Profile :=
  r - Finsupp.single a (r a) - Finsupp.single b ((a:ℚ)/b * r a)

noncomputable def upperStep (r : Profile) (a b : ℕ) : Profile :=
  r - Finsupp.single a ((b:ℚ)/a * r b) - Finsupp.single b (r b)

def Printed (r s : Profile) : Prop :=
  ∃ a b, Ends r a b ∧
    (((a:ℚ) * r a ≤ (b:ℚ) * r b ∧ s = lowerStep r a b) ∨
     ((b:ℚ) * r b ≤ (a:ℚ) * r a ∧ s = upperStep r a b))

theorem ends_unique {r : Profile} {a b i j : ℕ} (h : Ends r a b) (g : Ends r i j) :
    a = i ∧ b = j :=
  ⟨(h.2.2 _ g.1).1.antisymm (g.2.2 _ h.1).1,
   (g.2.2 _ h.2.1).2.antisymm (h.2.2 _ g.2.1).2⟩

theorem tie {r : Profile} {a b : ℕ} (e : Ends r a b)
    (ht : (a:ℚ) * r a = (b:ℚ) * r b) : lowerStep r a b = upperStep r a b := by
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast (mem_erase.mp e.1).1
  have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (mem_erase.mp e.2.1).1
  have u : (a:ℚ)/b * r a = r b := by
    rw [div_mul_eq_mul_div,div_eq_iff hb,mul_comm (r b)]
    exact ht
  have v : (b:ℚ)/a * r b = r a := by
    rw [div_mul_eq_mul_div,div_eq_iff ha,mul_comm (r a)]
    exact ht.symm
  rw [lowerStep,upperStep,u,v]

theorem deterministic {r s t : Profile} (hs : Printed r s) (ht : Printed r t) : s = t := by
  obtain ⟨a,b,h,sb⟩ := hs
  obtain ⟨i,j,g,tb⟩ := ht
  obtain ⟨rfl,rfl⟩ := ends_unique h g
  rcases sb with ⟨sm,rfl⟩|⟨sm,rfl⟩ <;> rcases tb with ⟨tm,rfl⟩|⟨tm,rfl⟩
  · rfl
  · exact tie h (sm.antisymm tm)
  · exact (tie h (tm.antisymm sm)).symm
  · rfl

theorem same_index {r : Profile} {a : ℕ} (he : Ends r a a) :
    Printed r (lowerStep r a a) ∧ lowerStep r a a = upperStep r a a ∧
    lowerStep r a a a = -r a ∧ (lowerStep r a a).support = r.support ∧
    lowerStep (lowerStep r a a) a a = r := by
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast (mem_erase.mp he.1).1
  have heq : lowerStep r a a a = -r a := by simp [lowerStep,div_self ha]
  refine ⟨⟨a,a,he,Or.inl ⟨le_rfl,rfl⟩⟩,tie he rfl,heq,?_,?_⟩
  · ext i
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    by_cases h : a = i
    · subst i
      rw [heq,neg_ne_zero]
    simp [lowerStep,h]
  · ext i
    by_cases h : a = i
    · subst i
      simp [lowerStep,div_self ha]
    simp [lowerStep,h]

theorem obstruction {r : Profile} {a : ℕ} (hr : Allowed r) (he : Ends r a a) :
    (∀ s, Printed r s → ¬ Allowed s) ∧
    (∃ s, Printed r s ∧ s.support = r.support ∧ Printed s r) := by
  obtain ⟨step,_,neg,supp,back⟩ := same_index he
  constructor
  · intro s hs ok
    have nz := Finsupp.mem_support_iff.mp (mem_erase.mp he.1).2
    have hh := ok a
    rw [deterministic hs step,neg] at hh
    exact nz ((hr a).antisymm (neg_nonneg.mp hh)).symm
  · refine ⟨_,step,supp,a,a,?_,Or.inl ⟨le_rfl,back.symm⟩⟩
    simpa only [Ends,posIdx,supp] using he

-- The distribution of a four-vertex path. Its first transition has
-- different indices, a strict comparison and a nonnegative result.
noncomputable def pathLaw : Profile :=
  Finsupp.single 1 (1/2) + Finsupp.single 2 (1/2)
noncomputable def remainderLaw : Profile := Finsupp.single 2 (1/4)

theorem path_init : Distribution pathLaw ∧ Printed pathLaw remainderLaw ∧
    Allowed remainderLaw ∧ Ends remainderLaw 2 2 := by
  have hs : pathLaw.support = ({1,2} : Finset ℕ) := by
    ext i
    by_cases h : 1 = i
    · subst i; norm_num [pathLaw]
    by_cases k : 2 = i
    · subst i; norm_num [pathLaw]
    simp [pathLaw,Finsupp.mem_support_iff,Ne.symm h,Ne.symm k]
  have hu : remainderLaw.support = ({2} : Finset ℕ) := by
    rw [remainderLaw,Finsupp.support_single _ (by norm_num : (1/4:ℚ) ≠ 0)]
  refine ⟨⟨?_,?_⟩,⟨1,2,?_,Or.inl ⟨?_,?_⟩⟩,?_,?_⟩
  · intro i
    simp only [pathLaw,Finsupp.add_apply,Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hs]
    norm_num [pathLaw]
  · norm_num [Ends,posIdx,hs]
  · norm_num [pathLaw]
  · ext i
    simp only [lowerStep,pathLaw,remainderLaw,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_apply]
    split_ifs <;> norm_num <;> omega
  · intro i
    simp only [remainderLaw,Finsupp.single_apply]
    split <;> norm_num
  · norm_num [Ends,posIdx,hu]

def realizes {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : Profile) : Prop :=
  0 < Fintype.card V ∧ ∀ d : ℕ,
    ((univ.filter (fun i => (univ.filter (G.Adj i)).card = d)).card:ℚ) =
      Fintype.card V * r d

theorem path_realizes : realizes (SimpleGraph.pathGraph 4) pathLaw := by
  have hu : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have hdeg (i : Fin 4) : (univ.filter ((SimpleGraph.pathGraph 4).Adj i)).card =
      if i = 0 ∨ i = 3 then 1 else 2 := by
    rw [hu]
    fin_cases i <;> decide
  refine ⟨by simp,?_⟩
  intro d
  simp_rw [hdeg]
  rw [hu,Fintype.card_fin]
  by_cases h : 1 = d
  · subst d
    norm_num [pathLaw,Finset.filter_insert,Finset.filter_singleton]
  by_cases k : 2 = d
  · subst d
    norm_num [pathLaw,Finset.filter_insert,Finset.filter_singleton]
  norm_num [pathLaw,Finset.filter_insert,Finsupp.single_apply,h,k]

noncomputable def normalized {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  (∑ T ∈ (univ : Finset V).powerset,
    if ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j then p ^ T.card else 0) ^ (1/(Fintype.card V : ℝ))

def possible (r : Profile) (p : ℝ) : Set ℝ :=
  {y | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), realizes G r ∧ normalized G p = y}

-- The independent sets in K_{a,b} lie on one side or the other;
-- its common empty set is counted only once.
noncomputable def biclique (a b : ℕ) (p : ℝ) : ℝ := (1+p)^a + (1+p)^b - 1

-- Option records definedness, not a substitute value for a negative profile.
-- Only the sum-to-one condition was removed in the extension at L558.
def recurrence (p : ℝ) (F : Profile → Option ℝ) : Prop :=
  (∀ r, (∃ y, F r = some y) ↔ Allowed r) ∧
  ∀ r, Allowed r →
    (posIdx r = ∅ → F r = some ((2:ℝ) ^ (r 0:ℝ))) ∧
    ∀ a b, Ends r a b →
      ((a:ℚ)*r a ≤ (b:ℚ)*r b →
        F r = (F (lowerStep r a b)).map (fun x => biclique a b p ^ ((r a:ℝ)/b) * x)) ∧
      ((b:ℚ)*r b ≤ (a:ℚ)*r a →
        F r = (F (upperStep r a b)).map (fun x => biclique a b p ^ ((r b:ℝ)/a) * x))

def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → ∃ F : Profile → Option ℝ,
    recurrence p F ∧ ∀ r, Distribution r → ∃ y, F r = some y ∧ IsGreatest (possible r p) y

theorem recurrence_impossible (p : ℝ) (F : Profile → Option ℝ) (h : recurrence p F) : False := by
  obtain ⟨_,_,hr,e⟩ := path_init
  have illegal := (obstruction hr e).1 _ (same_index e).1
  obtain ⟨y,hy⟩ := (h.1 _).mpr hr
  have out : F (lowerStep remainderLaw 2 2) = none := by
    cases hs : F (lowerStep remainderLaw 2 2) with
    | none => rfl
    | some v => exact (illegal ((h.1 _).mp ⟨v,hs⟩)).elim
  have he := ((h.2 _ hr).2 _ _ e).1 le_rfl
  rw [hy,out] at he
  contradiction

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  obtain ⟨F,hr,_⟩ := h 1 one_pos
  exact recurrence_impossible 1 F hr

-- The strict support assertion concerns the printed expressions themselves.
-- For termination require every recursive call to stay in the stated domain
-- and to reach the displayed base case. No special deletion is inserted.
def legal (r s : Profile) : Prop := Allowed r ∧ Printed r s ∧ Allowed s

def claim_2 : Prop :=
  ∀ r, Allowed r →
    (∀ s, Printed r s → s.support ⊂ r.support) ∧
    ∃ t, Relation.ReflTransGen legal r t ∧ posIdx t = ∅

theorem path_stuck : ¬∃ t, Relation.ReflTransGen legal pathLaw t ∧ posIdx t = ∅ := by
  obtain ⟨_,hstep,hr,e⟩ := path_init
  rintro ⟨t,steps,done⟩
  rcases Relation.ReflTransGen.cases_head steps with h|⟨s,hs,ht⟩
  · subst t
    obtain ⟨a,_,he,_⟩ := hstep
    exact (Finset.nonempty_iff_ne_empty.mp ⟨a,he.1⟩) done
  have eq := deterministic hs.2.1 hstep
  subst s
  rcases Relation.ReflTransGen.cases_head ht with h|⟨u,hu,_⟩
  · subst t
    exact (Finset.nonempty_iff_ne_empty.mp ⟨2,e.1⟩) done
  exact (obstruction hr e).1 u hu.2.1 hu.2.2

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  exact path_stuck (h _ path_init.1.1).2

end Audit.A10764
