import Mathlib
import Audit.A10232
import Audit.A10232s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s14

open Audit.A10232 Audit.A10232s14 Matrix Finset

private theorem col_norms {n p : ℕ} (X : Mat n p) :
    (∀ j, l2Norm n (fun i => X i j) = 1) ↔ unitCols X := by
  simp only [unitCols,l2Norm,e2sum,Real.sqrt_eq_one]
  rfl

private theorem feasible_eq {n p : ℕ} [Nonempty (Fin p)] (X : Mat n p)
    (y : V n) (l σ : ℝ) (v : V p) :
    v ∈ dsFeasible X y l σ ↔ feasible X y (l*σ) v := by
  simp only [dsFeasible,Set.mem_setOf_eq,Audit.A10232s14.residual,lInfNorm,feasible,cap]
  exact ciSup_le_iff (Finite.bddAbove_range _)

private theorem selects_eq {n p : ℕ} [Nonempty (Fin p)] (X : Mat n p)
    (y : V n) (l σ : ℝ) (v : V p) :
    isMinimizer (l1Norm p) (dsFeasible X y l σ) v ↔ ds X y (l*σ) v := by
  simp only [isMinimizer,ds,feasible_eq,mass,l1Norm]

private theorem lp_eq {n p : ℕ} (X : Mat n p) (y : V n) (l σ : ℝ) (v u : V p) :
    (u,v) ∈ lpFeasible X y l σ ↔ epigraph X y (l*σ) v u := by
  simp only [lpFeasible,Set.mem_setOf_eq,Pi.le_def,epigraph,Pi.neg_apply,
    Pi.smul_apply,onesVec,smul_eq_mul,mul_one,forall_and]
  tauto

private theorem min_eq {n p : ℕ} (X : Mat n p) (y : V n) (l σ : ℝ) (v u : V p) :
    isMinimizer (lpObjective p) (lpFeasible X y l σ) (u,v) ↔ lpMin X y (l*σ) v u := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨(lp_eq ..).mp h, fun w z hw => g (z,w) ((lp_eq ..).mpr hw)⟩
  · rintro ⟨h,g⟩
    refine ⟨(lp_eq ..).mpr h,?_⟩
    rintro ⟨z,w⟩ hw
    exact g w z ((lp_eq ..).mp hw)

private theorem tight {n p : ℕ} (X : Mat n p) (y : V n) (a : ℝ) (v u : V p)
    (h : lpMin X y a v u) : u = fun i => |v i| := by
  obtain ⟨h1,h2⟩ := (epi_iff ..).mp h.1
  have h3 := h.2 v (fun i => |v i|) ((epi_iff ..).mpr ⟨fun _ => le_rfl,h2⟩)
  have hl : ∀ i ∈ Finset.univ, |v i| ≤ u i := fun i _ => h1 i
  exact funext fun i => ((sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (sum_le_sum hl) h3) i (mem_univ _)).symm

private theorem values {n p : ℕ} [Nonempty (Fin p)] (X : Mat n p) (y : V n) (l σ : ℝ) :
    sInf (l1Norm p '' dsFeasible X y l σ) =
      sInf (lpObjective p '' lpFeasible X y l σ) := by
  let A := l1Norm p '' dsFeasible X y l σ
  let B := lpObjective p '' lpFeasible X y l σ
  have sub : A ⊆ B := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨(fun i => |v i|,v),(lp_eq ..).mpr
      ((epi_iff ..).mpr ⟨fun _ => le_rfl,(feasible_eq ..).mp hv⟩),rfl⟩
  have lo : ∀ b ∈ B, ∃ a ∈ A, a ≤ b := by
    rintro _ ⟨⟨u,v⟩,h,rfl⟩
    obtain ⟨h1,h2⟩ := (epi_iff ..).mp ((lp_eq ..).mp h)
    exact ⟨_,⟨v,(feasible_eq ..).mpr h2,rfl⟩,sum_le_sum fun i _ => h1 i⟩
  have pos : ∀ a ∈ A, 0 ≤ a := by
    rintro _ ⟨v,_,rfl⟩
    exact sum_nonneg fun i _ => abs_nonneg _
  change sInf A = sInf B
  rcases B.eq_empty_or_nonempty with h|h
  · have ha : A = ∅ := Set.eq_empty_of_subset_empty (sub.trans (le_of_eq h))
    rw [ha,h]
  have ha : A.Nonempty := by
    obtain ⟨b,hb⟩ := h
    obtain ⟨a,h1,_⟩ := lo b hb
    exact ⟨a,h1⟩
  have hb : BddBelow B := by
    refine ⟨0,fun b h' => ?_⟩
    obtain ⟨a,h1,h2⟩ := lo b h'
    exact (pos a h1).trans h2
  refine le_antisymm (le_csInf h ?_) (le_csInf ha fun _ h' => csInf_le hb (sub h'))
  intro b h'
  obtain ⟨a,h1,h2⟩ := lo b h'
  exact (csInf_le ⟨0,fun _ hx => pos _ hx⟩ h1).trans h2

private theorem representation {n p : ℕ} (X : Mat n p) (y : V n) (l σ : ℝ) :
    ∃ (m : ℕ) (F : V p × V p → V m) (b : V m), IsLinearMap ℝ F ∧
      lpFeasible X y l σ = {v | F v ≤ b} := by
  let J := (Fin p ⊕ Fin p) ⊕ (Fin p ⊕ Fin p)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let F : V p × V p → J → ℝ := fun v =>
    Sum.elim (Sum.elim (fun i => -v.1 i - v.2 i) (fun i => v.2 i - v.1 i))
      (Sum.elim (fun i => (Xᵀ *ᵥ (X *ᵥ v.2)) i) (fun i => -(Xᵀ *ᵥ (X *ᵥ v.2)) i))
  let b : J → ℝ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0))
      (Sum.elim (fun i => l*σ + (Xᵀ *ᵥ y) i) (fun i => l*σ - (Xᵀ *ᵥ y) i))
  refine ⟨_,fun v j => F v (e j),fun j => b (e j),⟨?_,?_⟩,?_⟩
  · intro v w
    funext j
    rw [Pi.add_apply]
    rcases e j with (i|i)|(i|i) <;> simp [F,mulVec_add] <;> ring
  · intro c v
    funext j
    rw [Pi.smul_apply]
    rcases e j with (i|i)|(i|i) <;> simp [F,mulVec_smul] <;> ring
  · ext ⟨u,v⟩
    rw [lp_eq]
    change epigraph X y (l*σ) v u ↔ ∀ j, F (u,v) (e j) ≤ b (e j)
    have all : (∀ j, F (u,v) (e j) ≤ b (e j)) ↔ ∀ i, F (u,v) i ≤ b i := by
      constructor
      · intro h i
        obtain ⟨j,rfl⟩ := e.surjective i
        exact h j
      · exact fun h j => h (e j)
    rw [all]
    unfold epigraph
    rw [mulVec_sub]
    constructor
    · rintro ⟨h,g⟩ j
      rcases j with (i|i)|(i|i) <;> simp only [F,b,Sum.elim_inl,Sum.elim_inr] <;>
        have vi := h i <;> have xi := g i <;> simp only [Pi.sub_apply] at xi <;> linarith
    · intro h
      constructor
      · intro i
        have a : -u i - v i ≤ 0 := h (.inl (.inl i))
        have z : v i - u i ≤ 0 := h (.inl (.inr i))
        constructor <;> linarith
      · intro i
        have a : (Xᵀ *ᵥ X *ᵥ v) i ≤ l*σ + (Xᵀ *ᵥ y) i := h (.inr (.inl i))
        have z : -(Xᵀ *ᵥ X *ᵥ v) i ≤ l*σ - (Xᵀ *ᵥ y) i := h (.inr (.inr i))
        rw [Pi.sub_apply]
        constructor <;> linarith

theorem solution : Audit.A10232.claim_14 ↔ Audit.A10232s14.claim_1 := by
  constructor
  · intro h n p hn hp X hx y l σ hl hs
    let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
    obtain ⟨cv,g⟩ := h X y l σ ((col_norms X).mp hx) hl hs
    have opt (v u : V p) : lpMin X y (l*σ) v u ↔ ds X y (l*σ) v ∧ u = fun i => |v i| := by
      constructor
      · intro a
        have ht := tight X y (l*σ) v u a
        exact ⟨(g v).mpr ⟨u,a,by rw [ht]; rfl⟩,ht⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨z,hz,_⟩ := (g v).mp a
        rw [←tight _ _ _ _ _ hz]
        exact hz
    refine ⟨?_,⟨convex_univ,?_⟩,⟨?_,?_⟩,representation X y l σ,?_,values X y l σ,?_,?_⟩
    · intro v hv w hw a b ha hb e
      exact (feasible_eq ..).mpr ((cv v w a b ha hb e).2
        ((feasible_eq ..).mp hv) ((feasible_eq ..).mp hw))
    · intro v _ w _ a b ha hb e
      exact (cv v w a b ha hb e).1
    · intro x z
      simp [lpObjective,sum_add_distrib]
    · intro a x
      simp [lpObjective,mul_sum]
    · intro v
      simp only [feasible_eq,lp_eq,epi_iff]
      exact ⟨fun hv => ⟨fun i => |v i|,fun _ => le_rfl,hv⟩,fun ⟨_,_,hv⟩ => hv⟩
    · intro v
      simp only [selects_eq,min_eq,opt]
      exact ⟨fun a => ⟨_,a,rfl⟩,fun ⟨_,a,_⟩ => a⟩
    · intro u v
      rw [selects_eq,min_eq,opt]
  · intro h n p X y l σ hx hl hs
    by_cases hp : 0 < p
    · have hn : 0 < n := by
        by_contra! hn
        obtain rfl : n = 0 := by omega
        have hm := hx ⟨0,hp⟩
        simp [e2sum] at hm
      let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
      obtain ⟨cv,cw,_,_,_,_,_,g⟩ := h n p hn hp X ((col_norms X).mpr hx) y l σ hl hs
      constructor
      · intro v w a b ha hb e
        refine ⟨cw.2 (Set.mem_univ _) (Set.mem_univ _) ha hb e,fun hv hw => ?_⟩
        exact (feasible_eq ..).mp (cv ((feasible_eq ..).mpr hv) ((feasible_eq ..).mpr hw) ha hb e)
      · intro v
        simp only [min_eq,selects_eq] at g
        constructor
        · intro t
          exact ⟨_,(g _ v).mpr ⟨t,rfl⟩,rfl⟩
        · rintro ⟨z,hz,_⟩
          exact ((g z v).mp hz).1
    · obtain rfl : p = 0 := by omega
      constructor
      · intro v w a b ha hb e
        exact ⟨by simp [mass],fun _ _ i => Fin.elim0 i⟩
      · intro v
        have eq (w : V 0) : mass w = 0 := by simp [mass]
        have lp : lpMin X y (l*σ) v 0 :=
          ⟨(epi_iff ..).mpr ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩, by intros; simp⟩
        exact ⟨fun _ => ⟨0,lp,by simp [eq]⟩,fun _ => ⟨fun i => Fin.elim0 i,by intros; simp only [eq,le_refl]⟩⟩

end Sub.S10232s14
