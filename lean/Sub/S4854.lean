import Audit.A4427
import Audit.A4427s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4854

open Finset
open scoped Classical
open Audit.A4427 Audit.A4427s4

variable {m n s : ℕ} {a : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
  {v x : Fin n → ℝ} {ε : ℝ}

theorem price_optimum (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ) (nb : ∀ i, 0 ≤ b i) :
    ∃ x, IsPrimalOpt m n v a b x := by
  let K := {x : Fin n → ℝ | PrimalFeasible m n a b x}
  have eq : K = Set.Icc 0 1 ∩ ⋂ i, {x | (∑ t, a i t * x t) ≤ b i} := by
    ext x
    change PrimalFeasible _ _ _ _ _ ↔ _
    simp only [PrimalFeasible,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter,Set.mem_ofPred_eq,
      Pi.le_def,Pi.zero_apply,Pi.one_apply,forall_and]
    exact and_comm
  have hc : IsCompact K := by
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_iInter (fun i =>
      isClosed_le (by fun_prop) continuous_const))
  have hn : K.Nonempty := ⟨0,fun i => by simpa using nb i,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have cf : Continuous (PrimalObjective n v) := by
    unfold PrimalObjective
    fun_prop
  obtain ⟨w,hw,r⟩ := hc.exists_isMaxOn hn cf.continuousOn
  exact ⟨w,hw,fun z hz => r hz⟩

theorem opt_eq {u : Fin n → ℝ} (p : IsPrimalOpt m n v a b u) :
    OptValue m n v a b = PrimalObjective n v u := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨u,p.1,rfl⟩,by rintro _ ⟨t,j,rfl⟩;exact p.2 t j⟩

theorem full_ok : fits a b univ x ↔ PrimalFeasible m n a b x := by
  simp only [fits,PrimalFeasible,gain,mem_univ,true_implies]
  exact and_comm

theorem full_opt : primal a b v univ x ↔ IsPrimalOpt m n v a b x := by
  simp only [primal,full_ok,IsPrimalOpt]
  rfl

def pick (σ : OrderOfArrival n) (l : s ≤ n) (j : Fin s) : Fin n := σ (j.castLE l)

theorem pick_injective (σ : OrderOfArrival n) (l : s ≤ n) :
    Function.Injective (pick σ l) := σ.injective.comp (Fin.castLE_injective l)

theorem sample_eq (σ : OrderOfArrival n) (l : s ≤ n) :
    sample σ s = univ.image (pick σ l) := by
  ext x
  constructor
  · intro h
    obtain ⟨j,k,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨j.val,(mem_filter.mp k).2⟩,mem_univ _,rfl⟩
  intro h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨j.castLE l,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩

theorem gain_prefix (σ : OrderOfArrival n) (l : s ≤ n) (v x : Fin n → ℝ) :
    gain v x (sample σ s) = PrimalObjective s (prefixPi n s v σ) (x ∘ pick σ l) := by
  rw [gain,sample_eq σ l,sum_image (pick_injective σ l).injOn]
  apply sum_congr rfl
  intro i _
  simp only [prefixPi,dite_eq_left (show i.val < n from i.isLt.trans_le l)]
  rfl

theorem fit_prefix (σ : OrderOfArrival n) (l : s ≤ n) :
    fits a b (sample σ s) x ↔
      PrimalFeasible m s (prefixA m n s a σ) b (x ∘ pick σ l) := by
  have cap (i : Fin m) :
      gain (a i) x (sample σ s) =
        ∑ t, prefixA m n s a σ i t * (x ∘ pick σ l) t :=
    gain_prefix σ l (a i) x
  simp only [fits,PrimalFeasible,cap]
  simp only [sample_eq σ l,forall_mem_image,mem_univ,true_implies,
    Function.comp_apply]
  exact and_comm

theorem opt_prefix (σ : OrderOfArrival n) (l : s ≤ n) :
    primal a b v (sample σ s) x ↔
      IsPrimalOpt m s (prefixPi n s v σ) (prefixA m n s a σ) b (x ∘ pick σ l) := by
  unfold primal IsPrimalOpt
  rw [fit_prefix σ l,gain_prefix σ l]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := (pick_injective σ l).surjective_comp_right (γ:=ℝ) y
    intro j
    rw [← gain_prefix]
    exact h z ((fit_prefix σ l).mpr j)
  intro h z j
  rw [gain_prefix σ l]
  exact h _ ((fit_prefix σ l).mp j)

theorem mean_full (y : OrderOfArrival n → ℝ) : meanOver y = avgPerm n y := by
  simp [avgPerm,meanOver,OrderOfArrival,Fintype.card_perm]

theorem budget_nonneg (i : ∀ i, 0 ≤ b i) (u : ε ≤ 1) (n s : ℕ) :
    ∀ j, 0 ≤ budget b s n ε j :=
  fun j => mul_nonneg (mul_nonneg (sub_nonneg.mpr u) (by positivity)) (i j)

theorem sample_optimum (l : s ≤ n) (nb : ∀ i, 0 ≤ b i)
    (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ) (σ : OrderOfArrival n) :
    ∃ z, primal a b v (sample σ s) z := by
  obtain ⟨u,p⟩ := price_optimum (prefixA m n s a σ) (prefixPi n s v σ) nb
  obtain ⟨z,e⟩ := (pick_injective σ l).surjective_comp_right (γ:=ℝ) u
  change z ∘ pick σ l = u at e
  exact ⟨z,(opt_prefix σ l).mpr (by rw [e];exact p)⟩

theorem budget_from_primal (h : Input a v) (p : primal a b v univ x) : ∀ i, 0 ≤ b i := by
  intro i
  apply le_trans _ (p.1.2 i)
  exact sum_nonneg (fun t j => mul_nonneg (h.2 i t).1 (p.1.1 t j).1)

theorem transfer (l : s ≤ n)
    {z : OrderOfArrival n → Fin n → ℝ} (p : primal a b v univ x)
    (q : ∀ σ, primal a (budget b s n ε) v (sample σ s) (z σ)) :
    (avgPerm n (fun σ =>
      OptValue m s (prefixPi n s v σ) (prefixA m n s a σ) (SampleCapacity m n s ε b))
        ≤ ε * OptValue m n v a b) ↔
      meanOver (fun σ => gain v (z σ) (sample σ s)) ≤ ε * gain v x univ := by
  have g : (fun σ => OptValue m s (prefixPi n s v σ) (prefixA m n s a σ)
      (SampleCapacity m n s ε b)) = (fun σ => gain v (z σ) (sample σ s)) := by
    funext σ
    exact (opt_eq ((opt_prefix σ l).mp (q σ))).trans (gain_prefix σ l _ _).symm
  rw [g,mean_full,opt_eq (full_opt.mp p)]
  rfl

theorem whole_period (d : Input a v) {z : OrderOfArrival n → Fin n → ℝ}
    (p : primal a b v univ x) (q : ∀ σ, primal a (budget b n n 1) v (sample σ n) (z σ)) :
    meanOver (fun σ => gain v (z σ) (sample σ n)) ≤ (1:ℝ) * gain v x univ := by
  rw [one_mul,meanOver,div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α:=OrderOfArrival n)))]
  have h (σ : OrderOfArrival n) : sample σ n = univ := by
    ext t
    simp only [sample,mem_image,mem_filter,mem_univ,true_and,iff_true]
    exact ⟨σ.symm t,(σ.symm t).isLt,σ.apply_symm_apply _⟩
  have l (σ : OrderOfArrival n) : gain v (z σ) (sample σ n) ≤ gain v x univ := by
    have r := (q σ).1
    rw [h σ] at r ⊢
    refine p.2 _ ⟨r.1,fun i => (r.2 i).trans ?_⟩
    simpa [budget] using budget_from_primal d p i
  simpa [nsmul_eq_mul,mul_comm] using sum_le_card_nsmul univ _ (gain v x univ) (fun σ _ => l σ)

theorem solution : Audit.A4427.claim_4 ↔ Audit.A4427s4.claim_1 := by
  constructor
  · intro h m n i j a b v d ε s size x z p q
    obtain ⟨u,w,r⟩ := size
    rcases w.eq_or_lt with w|w
    · subst ε
      rw [one_mul] at r
      have eq : s = n := by exact_mod_cast r
      subst s
      exact whole_period d p q
    have l : s ≤ n := by
      have k := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) w.le
      rw [← r] at k
      exact_mod_cast k
    exact (transfer l p q).mp (h m n s ε v a b i j u w l r d (budget_from_primal d p))
  intro h m n s ε v a b i j u w l r d nb
  obtain ⟨x,p⟩ := price_optimum a v nb
  choose z q using sample_optimum l (budget_nonneg nb w.le n s) a v
  exact (transfer l (full_opt.mpr p) q).mpr (h m n i j a b v d ε s ⟨u,w.le,r⟩ x z (full_opt.mpr p) q)

end Sub.S4854
