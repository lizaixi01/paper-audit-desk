import Audit.A4292
import Audit.A4292s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5573

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292.Friedman0405020LateReadback
open Finset Polynomial
open scoped Classical

def arm42 (s : ℕ) := ∀ (p : MvPolynomial (ExpansionVariable s) ℝ) (a b : Letter s),
    ∃ Q₁ Q₂ Q₃ : Polynomial ℝ, Q₁.natDegree ≤ p.totalDegree ∧ Q₂.natDegree ≤ p.totalDegree ∧
      Q₃.natDegree ≤ p.totalDegree ∧ ∀ k : ℕ, 0 < k →
        letterWeightSum p a b k = ((2*s : ℝ)-1)^k*Q₁.eval (k : ℝ)+
          (-1 : ℝ)^k*Q₂.eval (k : ℝ)+Q₃.eval (k : ℝ)

def armNew (d : ℕ) :=
  ∀ (p : Audit.A4292s42.MP d) (a b : Audit.A4292s42.Letter d),
    ∃ P R S : Polynomial ℝ, P.natDegree ≤ p.totalDegree ∧ R.natDegree ≤ p.totalDegree ∧
    S.natDegree ≤ p.totalDegree ∧ ∀ k : ℕ, ∀ hk : 0 < k,
      (∑ w : Audit.A4292s42.WordD d k with Audit.A4292s42.accepted hk a b w,
        Audit.A4292s42.weight p w) =
        ((d:ℝ)-1)^k * P.eval (k:ℝ) + (-1:ℝ)^k * R.eval (k:ℝ) + S.eval (k:ℝ)

theorem translate42 (s d : ℕ) (hd : d = 2*s) : arm42 s ↔ armNew d := by
  have e : s = d/2 := by omega
  subst s
  have ed : (d:ℝ) = 2 * ((d/2:ℕ):ℝ) := by exact_mod_cast hd
  have eq (p : Audit.A4292s42.MP d) (a b : Letter (d/2)) (k : ℕ) (hk : 0 < k) :
      letterWeightSum p a b k =
      ∑ w : Audit.A4292s42.WordD d k with Audit.A4292s42.accepted hk a b w,
        Audit.A4292s42.weight p w := by
    unfold letterWeightSum
    refine sum_congr ?_ ?_
    case refine_2 =>
      intro w _
      unfold Audit.A4292s42.weight
      congr 2
      funext x
      cases x <;> rfl
    apply Finset.filter_congr
    intro w _
    simp only [irreducible,Audit.A4292s42.accepted,Letter.reverse]
    constructor
    · rintro ⟨h,t,u⟩
      exact ⟨t _ rfl,u _ (by simp;omega),fun i j a => h i j a.symm⟩
    · rintro ⟨t,u,h⟩
      refine ⟨fun i j a => h i j a.symm,fun i hi => ?_,fun j hj => ?_⟩
      · exact (congrArg w (show i = ⟨0,hk⟩ from Fin.ext hi)).trans t
      · exact (congrArg w (show j = ⟨k-1,by omega⟩ from Fin.ext (by simp;omega))).trans u
  unfold arm42 armNew
  constructor
  · intro h p a b
    obtain ⟨x,y,z,l,m,n,r⟩ := h p a b
    exact ⟨x,y,z,l,m,n,fun k hk => by rw [← eq _ _ _ k hk,ed];exact r k hk⟩
  · intro h p a b
    obtain ⟨x,y,z,l,m,n,r⟩ := h p a b
    exact ⟨x,y,z,l,m,n,fun k hk => by rw [eq _ _ _ k hk,← ed];exact r k hk⟩


noncomputable def diagPoly (p : MvPolynomial (ExpansionVariable 1) ℝ) : Polynomial ℝ :=
  ∑ e ∈ p.support, C (p.coeff e) * X ^ (e.sum fun _ n => n)

theorem diagPoly_spec (p : MvPolynomial (ExpansionVariable 1) ℝ) :
    (diagPoly p).natDegree ≤ p.totalDegree ∧
    ∀ r : ℝ, (diagPoly p).eval r = MvPolynomial.eval (fun _ => r) p := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C,zero_add,natDegree_X_pow]
    exact MvPolynomial.le_totalDegree hi
  · intro r
    unfold diagPoly
    rw [eval_finsetSum]
    conv_rhs => rw [p.as_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [eval_mul,eval_C,eval_pow,eval_X,MvPolynomial.eval_monomial,
      Finsupp.prod,Finsupp.sum,prod_pow_eq_pow_sum]

theorem constant_one {k : ℕ} (w : Word 1 k) (h : irreducible w) (i j : Fin k) :
    w i = w j := by
  have step (a b : Fin k) (hab : b.val = a.val + 1) : w b = w a := by
    have l := h a b hab
    have e := Subsingleton.elim (w b).1 (w a).1
    apply Prod.ext e
    by_contra bad
    apply l
    refine Prod.ext e ?_
    change (w b).2 = !(w a).2
    cases ha : (w a).2 <;> cases hb : (w b).2 <;> simp_all
  have first (n : ℕ) (hn : n < k) : w ⟨n,hn⟩ = w ⟨0,by omega⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step ⟨n,by omega⟩ _ rfl).trans (ih (by omega))
  exact (first i i.isLt).trans (first j j.isLt).symm


theorem one_gen : arm42 1 := by
  intro p a b
  refine ⟨0,0,if a = b then diagPoly p else 0,by simp,by simp,?_,?_⟩
  · split
    · exact (diagPoly_spec _).1
    · simp
  · intro k hk
    let w₀ : Word 1 k := fun _ => a
    let s : Finset (Word 1 k) := univ.filter fun w =>
      irreducible w ∧ (∀ i, i.val=0 → w i=a) ∧ (∀ i, i.val+1=k → w i=b)
    have form : ∀ w, w ∈ s → w = w₀ ∧ a = b := by
      intro w hw
      obtain ⟨_,r,x,y⟩ := mem_filter.mp hw
      have t : w = w₀ := funext fun i => (constant_one w r i ⟨0,hk⟩).trans (x _ rfl)
      exact ⟨t, by rw [t] at y; exact y ⟨k-1,by omega⟩ (by simp;omega)⟩
    unfold letterWeightSum
    by_cases e : a = b
    · have g : s = {w₀} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,?_,fun _ _ => rfl,fun _ _ => e⟩,
          fun w hw => (form w hw).1⟩
        intro i j _ h
        have m : a.2 = !a.2 := congrArg Prod.snd h
        cases hx : a.2 <;> simp [hx] at m
      unfold s at g
      rw [g,sum_singleton]
      simp only [ite_eq_left e,eval_zero,mul_zero,add_zero,zero_add,(diagPoly_spec _).2]
      congr 2
      funext x
      cases x with
      | none => rfl
      | some j =>
        change ((stepPositions w₀ j).card : ℝ) = k
        have v : stepPositions w₀ j = univ :=
          filter_true_of_mem fun _ _ => Subsingleton.elim _ _
        rw [v,card_univ,Fintype.card_fin]
    · have g : s = ∅ := eq_empty_of_forall_notMem fun w h => e (form w h).2
      unfold s at g
      rw [g,sum_empty]
      simp [e]

theorem solution : Audit.A4292.claim_42 ↔ Audit.A4292s42.claim_1 := by
  change (∀ s : ℕ, 0 < s → arm42 s) ↔ (∀ d : ℕ, 4 ≤ d → Even d → armNew d)
  constructor
  · rintro h d hd ⟨s,hs⟩
    exact (translate42 s d (by omega)).mp (h s (by omega))
  · intro h s hs
    by_cases e : s = 1
    · exact e.symm ▸ one_gen
    exact (translate42 s (2*s) rfl).mpr (h (2*s) (by omega) (even_two_mul _))

end Sub.S5573
