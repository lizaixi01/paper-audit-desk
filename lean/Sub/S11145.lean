import Audit.A10729
import Audit.A10729s1
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11145

open Audit.A10729 Audit.A10729s1 Set
variable {n m : ℕ}
theorem matchD {R : Rates n m} {D : Stations m → ℝ} (d : dualModel R D) :
    D = dual59 R := by
  funext u
  obtain ⟨F,G,f,g,v⟩ := d u
  have H : IsGreatest (userSet59 R u) F := by
    constructor
    · obtain ⟨x,⟨r,b⟩,y⟩ := f.1
      exact ⟨x,r,b,y.symm⟩
    · rintro w ⟨x,r,b,y⟩
      exact f.2 ⟨x,⟨r,b⟩,y.symm⟩
  have J : IsGreatest (bsSet59 n u) G := by
    constructor
    · obtain ⟨x,r,y⟩ := g.1
      exact ⟨x,r,y.symm⟩
    · rintro w ⟨x,r,y⟩
      exact g.2 ⟨x,r,y.symm⟩
  rw [v,dual59,H.csSup_eq,J.csSup_eq]

theorem sameDemand (s : Fin n → Fin m) (j : Fin m) : demand59 s j = demand s j := by
  simp [demand59,demand]

theorem fromFirst : Audit.A10729.claim_1 → Audit.A10729s1.claim_1 := by
  intro h n m N M R pos D d μ K s δ γ u e lo hi ε β ρ p opt g
  have E := matchD d
  subst D
  let best := fun t => u t + e t
  obtain ⟨l,r,ep,b,b',rp,t⟩ := p
  have adj : adjustments59 R μ K s ε β ρ e best := by
    refine ⟨ep,b,b',rp,fun i => (t i).1,fun i => (t i).2.2.1,?_,fun i => (t i).2.2.2.2.2.2.2.2.2⟩
    intro i
    obtain ⟨v,⟨⟨j,hj,q⟩,minv⟩,hu⟩ := (t i).2.2.2.2.2.2.2.1
    have eq : best i = v := by simp [best,hu]
    rw [eq]
    refine ⟨⟨j,hj,q.symm⟩,?_⟩
    rintro a ⟨k,hk,hq⟩
    exact minv ⟨k,hk,hq.symm⟩
  have mot : motion59 R μ (fun t => K (id t)) (fun t => K t.succ) s e best lo hi γ δ := by
    have sz (i : ℕ) : normSq59 (s i) (K i.succ) =
        ∑ j, (offered n (μ i) j - demand (s i) j)^2 := by
      simp only [normSq59, (t i).2.2.1, sameDemand, Nat.succ_eq_add_one]
    refine ⟨l,r,fun i => ⟨(t i).2.2.2.2.1,(t i).2.2.2.2.2.1⟩,?_,
      fun i => (t i).2.2.2.2.2.2.1,?_,?_⟩
    · intro i
      rw [sz i]
      exact (t i).2.2.2.2.2.2.2.2.1.1
    · intro i
      rw [sz i, (t i).2.2.2.2.2.2.2.2.1.2, show best i - e i = u i from add_sub_cancel_right _ _,mul_div_assoc]
    · intro i j
      rw [sameDemand]
      exact (t i).2.2.2.1 j
  have B : BddBelow (range (dual59 R)) := ⟨opt,g.1⟩
  have C : BddBelow (range (fun i => dual59 R (μ i))) :=
    ⟨opt,by rintro _ ⟨i,rfl⟩; exact g.1 ⟨μ i,rfl⟩⟩
  refine ⟨_,isGLB_ciInf C,?_⟩
  have U := h n m R μ K s ε β ρ e best lo hi γ δ N M pos adj mot B
  rwa [(isGLB_ciInf B).unique g] at U


theorem attained (R : Rates n m) (M : 0 < m) : dualModel R (dual59 R) := by
  let U := {x : Rates n m | (∀ i, ∑ j, x i j = 1) ∧ ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1}
  let B := {k : Stations m | ∀ j, 0 ≤ k j ∧ k j ≤ (n : ℝ)}
  have uc : IsCompact U := by
    have sub : U ⊆ Icc (fun _ _ => (0:ℝ)) (fun _ _ => (1:ℝ)) :=
      fun _ hx => ⟨fun i j => (hx.2 i j).1,fun i j => (hx.2 i j).2⟩
    apply isCompact_Icc.of_isClosed_subset _ sub
    simp only [U,Set.ofPred_and,Set.ofPred_forall]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro i
      exact isClosed_eq (by fun_prop) continuous_const
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
  have un : U.Nonempty := by
    let j₀ : Fin m := ⟨0,M⟩
    refine ⟨fun _ j => if j₀ = j then 1 else 0,fun i => by simp,?_⟩
    intro i j
    by_cases e : j₀ = j <;> simp [e]
  have bc : IsCompact B := by
    convert (isCompact_Icc (a := fun _ : Fin m => (0:ℝ)) (b := fun _ => (n:ℝ))) using 1
    ext x
    exact ⟨fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩,fun h j => ⟨h.1 j,h.2 j⟩⟩
  have bn : B.Nonempty := ⟨fun _ => 0,fun _ => ⟨le_rfl,Nat.cast_nonneg _⟩⟩
  let F (u : Stations m) (x : Rates n m) := ∑ i, ∑ j, x i j * (Real.log (R i j) - u j)
  let G (u : Stations m) (k : Stations m) := ∑ j, k j * (u j - Real.log (k j))
  have ex (u : Stations m) : ∃ f g, IsGreatest (F u '' U) f ∧ IsGreatest (G u '' B) g := by
    have fc : Continuous (F u) := by unfold F; fun_prop
    have gc : Continuous (G u) := by
      unfold G
      simp only [mul_sub]
      apply continuous_finsetSum
      intro j _
      exact ((continuous_apply j).mul continuous_const).sub (Real.continuous_mul_log.comp (continuous_apply j))
    obtain ⟨f,hf⟩ := (uc.image fc).exists_isGreatest (un.image _)
    obtain ⟨g,hg⟩ := (bc.image gc).exists_isGreatest (bn.image _)
    exact ⟨f,g,hf,hg⟩
  choose f g H using ex
  have hh : dualModel R (fun u => f u + g u) := fun u => ⟨f u,g u,(H u).1,(H u).2,rfl⟩
  exact (matchD hh) ▸ hh


theorem if_initial_load_bounded (h : Audit.A10729s1.claim_1)
    (R : Rates n m) (μ K : ℕ → Stations m) (s : ℕ → Fin n → Fin m)
    (ε β ρ : ℝ) (e best : ℕ → ℝ) (lo hi : ℝ) (γ δ : ℕ → ℝ)
    (N : 0 < n) (M : 0 < m) (pos : ∀ i j, 0 < R i j)
    (adj : adjustments59 R μ K s ε β ρ e best)
    (mot : motion59 R μ (fun t => K (id t)) (fun t => K t.succ) s e best lo hi γ δ)
    (B : BddBelow (range (dual59 R))) (ini : ∀ j, 0 ≤ K 0 j ∧ K 0 j ≤ (n:ℝ)) :
    (⨅ t, dual59 R (μ t)) ≤ (⨅ p, dual59 R p) + ε := by
  obtain ⟨ep,b,b',rp,maxim,k,run,update⟩ := adj
  obtain ⟨l,r,g,sq,p,div,step⟩ := mot
  let target := fun t => best t - e t
  have ht : trajectory R (dual59 R) μ K s δ γ target e lo hi ε β ρ := by
    refine ⟨l,r,ep,b,b',rp,fun i => ⟨maxim i,?_,k i,?_,(g i).1,(g i).2,p i,?_,?_,update i⟩⟩
    · intro j
      cases i with
      | zero => exact ini j
      | succ i =>
        rw [k i j,cap59]
        exact ⟨le_min (Nat.cast_nonneg _) (Real.exp_pos _).le,min_le_left _ _⟩
    · intro j
      rw [← sameDemand]
      exact step i j
    · obtain ⟨⟨a,ha,q⟩,minv⟩ := run i
      refine ⟨best i,⟨⟨a,ha,q.symm⟩,?_⟩,rfl⟩
      rintro x ⟨v,hv,w⟩
      exact minv ⟨v,hv,w.symm⟩
    · have sz : normSq59 (s i) (K i.succ) =
          ∑ j, (offered n (μ i) j - demand (s i) j)^2 := by
        simp only [normSq59,k,sameDemand,cap59,offered,Nat.succ_eq_add_one]
      dsimp only
      rw [← sz,div i,mul_div_assoc]
      exact ⟨sq i,rfl⟩
  obtain ⟨v,q,le⟩ :=
    h n m N M R pos _ (attained R M) μ K s δ γ target e lo hi ε β ρ ht _ (isGLB_ciInf B)
  have C : BddBelow (range (fun i => dual59 R (μ i))) := ⟨v,q.1⟩
  exact ((isGLB_ciInf C).unique q).le.trans le


def prefixBest (D f : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, IsLeast {v | ∃ r : ℕ, r ≤ t ∧ D r = v} (f t)

theorem prefix_exists (D : ℕ → ℝ) : ∃ f, prefixBest D f := by
  have h (t : ℕ) : ∃ val, IsLeast {v | ∃ r : ℕ, r ≤ t ∧ D r = v} val := by
    obtain ⟨j,hj,h⟩ := Finset.exists_min_image (Finset.range (t+1)) D ⟨0, by simp⟩
    refine ⟨D j, ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), rfl⟩, ?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact Classical.axiomOfChoice h

theorem ratio_ok {u v A lo hi γ : ℝ}
    (hl : 0 < lo) (hg : lo ≤ γ ∧ γ ≤ hi) (hA : 1 ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hvu : v ≤ A*u) :
    lo/A ≤ γ*u/v ∧ γ*u/v ≤ hi ∧ γ*u/v*v = γ*u := by
  have hv : 0 < v := hu.trans_le huv
  have ap : 0 < A := lt_of_lt_of_le one_pos hA
  have gp := hl.trans_le hg.1
  refine ⟨(div_le_div_iff₀ ap hv).mpr ?_, (div_le_iff₀ hv).mpr ?_, div_mul_cancel₀ _ hv.ne'⟩
  · calc lo * v ≤ γ * (A*u) := mul_le_mul hg.1 hvu hv.le gp.le
         _ = γ * u * A := by ring
  · exact mul_le_mul hg.2 huv hu.le (gp.le.trans hg.2)


theorem restart127 (h : Audit.A10729s1.claim_1)
    (R : Rates n m) (μ K : ℕ → Stations m) (s : ℕ → Fin n → Fin m)
    (ε β ρ : ℝ) (e best : ℕ → ℝ) (lo hi : ℝ) (γ δ : ℕ → ℝ)
    (N : 0 < n) (M : 0 < m) (pos : ∀ i j, 0 < R i j)
    (adj : adjustments59 R μ K s ε β ρ e best)
    (mot : motion59 R μ (fun t => K (id t)) (fun t => K t.succ) s e best lo hi γ δ)
    (B : BddBelow (range (dual59 R))) (a : ℕ) (ha : 0 < a) (A : ℝ) (hA : 1 ≤ A)
    (f : ℕ → ℝ) (hf : prefixBest (fun t => dual59 R (μ (t+a))) f)
    (gap : ∀ t, f t - best (t+a) ≤ (A-1)*e (t+a)) :
    (⨅ t, dual59 R (μ (t+a))) ≤ (⨅ p, dual59 R p) + A*ε := by
  obtain ⟨ep,b,b',rp,maxim,k,run,update⟩ := adj
  obtain ⟨l,r,g,sq,p,div,step⟩ := mot
  have ap : 0 < A := lt_of_lt_of_le one_pos hA
  let U := fun t => dual59 R (μ (t+a)) - (best (t+a) - e (t+a))
  let V := fun t => dual59 R (μ (t+a)) - (f t - A*e (t+a))
  let γ' := fun t => γ (t+a) * U t / V t
  have hh (t : ℕ) : lo/A ≤ γ' t ∧ γ' t ≤ hi ∧ γ' t * V t = γ (t+a) * U t := by
    have hu : 0 < U t := by
      have hp := p (t+a)
      rw [div] at hp
      exact (mul_pos_iff_of_pos_left (l.trans_le (g (t+a)).1)).mp
        ((div_pos_iff_of_pos_right (sq (t+a))).mp hp)
    have hle : best (t+a) ≤ f t := by
      obtain ⟨u,hu,he⟩ := (hf t).1
      exact (run (t+a)).2 ⟨u+a,Nat.add_le_add_right hu a,he⟩
    have hd : f t ≤ dual59 R (μ (t+a)) := (hf t).2 ⟨t,le_rfl,rfl⟩
    apply ratio_ok l (g (t+a)) hA hu
    · unfold U V
      linarith only [gap t]
    · unfold U V
      nlinarith only [mul_nonneg (sub_nonneg.mpr hA)
        (sub_nonneg.mpr (hle.trans hd)),hle]
  have ad : adjustments59 R (fun t => μ (t+a)) (fun t => K (t+a))
      (fun t => s (t+a)) (A*ε) β ρ (fun t => A*e (t+a)) f := by
    refine ⟨mul_pos ap ep,b,b',rp,fun t => maxim (t+a),?_,hf,?_⟩
    · intro t j
      dsimp only
      rw [show t+1+a = t+a+1 by omega]
      exact k _ _
    · intro t
      dsimp only
      simp only [show t+1+a = t+a+1 by omega, update]
      split
      · ring
      · rw [mul_max_of_nonneg _ _ ap.le, mul_left_comm A β]
  have mo : motion59 R (fun t => μ (t+a)) (fun t => K (id t+a))
      (fun t => K (t.succ+a)) (fun t => s (t+a)) (fun t => A*e (t+a)) f
      (lo/A) hi γ' (fun t => δ (t+a)) := by
    refine ⟨div_pos l ap,r,fun t => ⟨(hh t).1,(hh t).2.1⟩,?_,fun t => p _,?_,?_⟩
    · intro t
      dsimp only
      rw [show t.succ+a = (t+a).succ by omega]
      exact sq _
    · intro t
      dsimp only
      rw [show t.succ+a = (t+a).succ by omega,div]
      exact congrArg (fun z => z / normSq59 (s (t+a)) (K (t+a).succ)) (hh t).2.2.symm
    · intro t j
      dsimp only
      rw [show t+1+a = t+a+1 by omega]
      exact step (t+a) j
  apply if_initial_load_bounded h R _ _ _ _ _ _ _ _ _ _ _ _ N M pos ad mo B
  intro j
  rw [show 0+a = a-1+1 by omega, k, cap59]
  exact ⟨le_min (Nat.cast_nonneg _) (Real.exp_pos _).le,min_le_left _ _⟩


theorem toFirst127 (h : Audit.A10729s1.claim_1) : Audit.A10729.claim_1 := by
  intro n m R μ K s ε β ρ e best lo hi γ δ N M pos adj mot B
  have ep := adj.1
  have rp := adj.2.2.2.1
  have run := adj.2.2.2.2.2.2.1
  have update := adj.2.2.2.2.2.2.2
  let D := fun i => dual59 R (μ i)
  have bn : BddBelow (range D) := B.mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨μ i,rfl⟩)
  let v := ⨅ i, D i
  let o := ⨅ p, dual59 R p
  have low (t) : v ≤ D t := ciInf_le bn _
  have suffix (a) : v ≤ ⨅ t, D (t+a) := le_ciInf fun _ => low _
  have ht := restart127 h R μ K s ε β ρ e best lo hi γ δ N M pos adj mot B
  by_cases first : D 1 ≤ D 0
  · obtain ⟨f,hf⟩ := prefix_exists fun t => D (t+1)
    have hg (t : ℕ) : f t - best (t+1) ≤ (1-1)*e (t+1) := by
      rw [sub_self, zero_mul, sub_nonpos]
      obtain ⟨i,hi,w⟩ := (run (t+1)).1
      rw [← w]
      cases i with
      | zero => exact ((hf t).2 ⟨0,Nat.zero_le _,rfl⟩).trans first
      | succ i => exact (hf t).2 ⟨i,by omega,rfl⟩
    have res := ht 1 one_pos 1 le_rfl f hf hg
    rw [one_mul] at res
    exact (suffix 1).trans res
  have he (t : ℕ) : ε ≤ e (t+1) := by
    induction t with
    | zero =>
      rw [update, ite_eq_right first]
      exact le_max_right _ _
    | succ t ih =>
      rw [update]
      split
      · exact ih.trans (le_mul_of_one_le_left (ep.le.trans ih) rp.le)
      · exact le_max_right _ _
  change v ≤ o + ε
  by_contra! bad
  let z := ⨅ i, D (i+1)
  obtain ⟨i,hi'⟩ := exists_lt_of_ciInf_lt
    (show (⨅ i, D (i+1)) < z + (v - (o + ε)) from lt_add_of_pos_right _ (sub_pos.mpr bad))
  let a := i+1
  let A := 1 + (D a - v) / ε
  have hA : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (low a)) ep.le)
  have scale : (A-1) * ε = D a - v := by
    unfold A
    rw [add_sub_cancel_left, div_mul_cancel₀ _ ep.ne']
  obtain ⟨f,hf⟩ := prefix_exists fun t => D (t+a)
  have gap (t : ℕ) : f t - best (t+a) ≤ (A-1)*e (t+a) := by
    have h1 : f t ≤ D a := (hf t).2 ⟨0,Nat.zero_le _,by simp⟩
    have h2 : v ≤ best (t+a) := by
      obtain ⟨j,_,hj⟩ := (run (t+a)).1
      exact (low j).trans hj.le
    calc
      _ ≤ D a - v := sub_le_sub h1 h2
      _ = _ := scale.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (he (t+i)) (sub_nonneg.mpr hA)
  have hy : z ≤ o + A*ε :=
    (show z ≤ ⨅ t, D (t+a) from le_ciInf fun t =>
      ciInf_le (f := fun r => D (r+1)) (bn.mono (by
        rintro _ ⟨j,rfl⟩
        exact ⟨j+1,rfl⟩)) (t+i)).trans (ht a (Nat.succ_pos _) A hA f hf gap)
  change D a < z + (v - (o + ε)) at hi'
  linarith only [hi',hy,scale]

theorem solution : Audit.A10729.claim_1 ↔ Audit.A10729s1.claim_1 :=
  ⟨fromFirst, toFirst127⟩

end Sub.S11145
