import Mathlib
import Audit.A4346
import Audit.A4346s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4549

open Finset Audit.A4346 Audit.A4346s15

def toBool (n : ℕ) (A : Cube n) : paVertex n := fun i => decide (i ∈ A)
def toCube (n : ℕ) (x : paVertex n) : Cube n := Finset.univ.filter (fun i => x i = true)

lemma toCube_toBool (n : ℕ) (A : Cube n) : toCube n (toBool n A) = A := by
  ext i; simp [toCube, toBool]

lemma toBool_toCube (n : ℕ) (x : paVertex n) : toBool n (toCube n x) = x := by
  funext i; cases h : x i <;> simp [toBool, toCube, h]

def cubeEquiv (n : ℕ) : Cube n ≃ paVertex n :=
  ⟨toBool n, toCube n, toCube_toBool n, toBool_toCube n⟩

lemma toggle_toBool (n : ℕ) (i : Fin n) (A : Cube n) :
    toBool n (Audit.A4346.toggle i A) = paFlip n i (toBool n A) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [toBool, paFlip, Audit.A4346.toggle, Finset.mem_symmDiff]
  · simp [toBool, paFlip, Audit.A4346.toggle, Finset.mem_symmDiff, h]

lemma toCube_paFlip (n : ℕ) (i : Fin n) (x : paVertex n) :
    toCube n (paFlip n i x) = Audit.A4346.toggle i (toCube n x) := by
  have h : paFlip n i x = toBool n (Audit.A4346.toggle i (toCube n x)) := by
    rw [toggle_toBool n i (toCube n x), toBool_toCube]
  rw [h, toCube_toBool]

lemma sum_cube (n : ℕ) {α : Type*} [AddCommMonoid α] (g : Cube n → α) :
    ∑ A : Cube n, g A = ∑ x : paVertex n, g (toCube n x) := by
  exact Fintype.sum_equiv (cubeEquiv n) g (fun x => g (toCube n x)) (fun A => by simpa [cubeEquiv] using (congrArg g (toCube_toBool n A)).symm)

lemma walsh_paChar (n : ℕ) (S : Cube n) (x : paVertex n) :
    Audit.A4346.walsh S (toCube n x) = paChar n S x := by
  unfold Audit.A4346.walsh paChar
  have h1 : (∏ i ∈ S, Audit.A4346.signAt i (toCube n x)) =
      ∏ i ∈ S, (if x i = true then (-1 : ℝ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    unfold Audit.A4346.signAt
    simp [toCube]
  rw [h1]
  rw [← Finset.prod_filter]
  simp


lemma coeff_bridge (n : ℕ) (f : paVertex n → ℝ) (S : Cube n) :
    Audit.A4346.coeff (fun A => f (toBool n A)) S = paFourier n f S := by
  unfold Audit.A4346.coeff Audit.A4346.volume paFourier
  rw [sum_cube n (fun A => f (toBool n A) * Audit.A4346.walsh S A)]
  simp [toBool_toCube, walsh_paChar]

lemma weight_bridge (n : ℕ) (f : paVertex n → ℝ) (k : ℕ) :
    Audit.A4346.weight (fun A => f (toBool n A)) k = paLevelWeight n f k := by
  unfold Audit.A4346.weight paLevelWeight
  simp_rw [coeff_bridge]
  -- try normalize both sums over card condition
  have hp : Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun S : Cube n => S.card = k) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hp]


lemma paFlip_flip (n : ℕ) (i : Fin n) (x : paVertex n) :
    paFlip n i (paFlip n i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [paFlip]
  · simp [paFlip, h]

def flipEquiv (n : ℕ) (i : Fin n) : paVertex n ≃ paVertex n :=
  ⟨paFlip n i, paFlip n i, paFlip_flip n i, paFlip_flip n i⟩

lemma upward_lift_point (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) (x : paVertex n) :
    Audit.A4346.upward (fun A => f (toBool n A)) i (toCube n x) =
      if x i = true ∧ f x = -1 ∧ f (paFlip n i x) = 1 then (1 : ℝ) else 0 := by
  have hmem : i ∈ toCube n x ↔ x i = true := by simp [toCube]
  have h1 : toBool n (toCube n x) = x := toBool_toCube n x
  have h2 : toBool n (Audit.A4346.toggle i (toCube n x)) = paFlip n i x := by
    rw [toggle_toBool n i (toCube n x), toBool_toCube]
  unfold Audit.A4346.upward
  simp only [hmem, h1, h2]

lemma upward_neg_lift_point (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) (x : paVertex n) :
    Audit.A4346.upward (fun A => - f (toBool n A)) i (toCube n x) =
      if x i = true ∧ f x = 1 ∧ f (paFlip n i x) = -1 then (1 : ℝ) else 0 := by
  have hmem : i ∈ toCube n x ↔ x i = true := by simp [toCube]
  have h1 : toBool n (toCube n x) = x := toBool_toCube n x
  have h2 : toBool n (Audit.A4346.toggle i (toCube n x)) = paFlip n i x := by
    rw [toggle_toBool n i (toCube n x), toBool_toCube]
  unfold Audit.A4346.upward
  simp only [hmem, h1, h2, neg_eq_iff_eq_neg, neg_neg]

lemma sum_indicator (n : ℕ) (P : paVertex n → Prop) [DecidablePred P] :
    (∑ x : paVertex n, if P x then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

lemma card_filter_flip_up (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) :
    ((Finset.univ.filter (fun x : paVertex n =>
      x i = true ∧ f x = -1 ∧ f (paFlip n i x) = 1)).card) =
    ((Finset.univ.filter (fun x : paVertex n =>
      x i = false ∧ f x = 1 ∧ f (paFlip n i x) = -1)).card) := by
  classical
  refine Finset.card_bij (fun x _ => paFlip n i x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hxi, hfx, hffx⟩ := hx
    refine ⟨by simp [paFlip, hxi], hffx, ?_⟩
    simp [paFlip_flip, hfx]
  · intro x _ y _ hxy
    have h := congrArg (paFlip n i) hxy
    simpa [paFlip_flip] using h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyi, hfy, hffy⟩ := hy
    refine ⟨paFlip n i y, ?_, paFlip_flip n i y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp [paFlip, hyi], hffy, by simp [paFlip_flip, hfy]⟩

lemma card_filter_flip_down (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) :
    ((Finset.univ.filter (fun x : paVertex n =>
      x i = true ∧ f x = 1 ∧ f (paFlip n i x) = -1)).card) =
    ((Finset.univ.filter (fun x : paVertex n =>
      x i = false ∧ f x = -1 ∧ f (paFlip n i x) = 1)).card) := by
  classical
  refine Finset.card_bij (fun x _ => paFlip n i x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hxi, hfx, hffx⟩ := hx
    refine ⟨by simp [paFlip, hxi], hffx, ?_⟩
    simp [paFlip_flip, hfx]
  · intro x _ y _ hxy
    have h := congrArg (paFlip n i) hxy
    simpa [paFlip_flip] using h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyi, hfy, hffy⟩ := hy
    refine ⟨paFlip n i y, ?_, paFlip_flip n i y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp [paFlip, hyi], hffy, by simp [paFlip_flip, hfy]⟩

lemma posInf_lift_eq (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) :
    Audit.A4346.posInf (fun A => f (toBool n A)) i = paInflPlus n f i := by
  unfold Audit.A4346.posInf Audit.A4346.volume paInflPlus
  have hs : (∑ A : Cube n, Audit.A4346.upward (fun A => f (toBool n A)) i A) =
      ∑ x : paVertex n, if x i = true ∧ f x = -1 ∧ f (paFlip n i x) = 1 then (1 : ℝ) else 0 := by
    rw [sum_cube n (fun A => Audit.A4346.upward (fun A => f (toBool n A)) i A)]
    apply Finset.sum_congr rfl
    intro x _
    exact upward_lift_point n f i x
  rw [hs, sum_indicator]
  have hc := card_filter_flip_up n f i
  have hcR : (((Finset.univ.filter (fun x : paVertex n =>
      x i = true ∧ f x = -1 ∧ f (paFlip n i x) = 1)).card : ℕ) : ℝ) =
      (((Finset.univ.filter (fun x : paVertex n =>
      x i = false ∧ f x = 1 ∧ f (paFlip n i x) = -1)).card : ℕ) : ℝ) := by
    rw [hc]
  rw [hcR]
  rw [mul_div_assoc]

lemma posInf_neg_lift_eq (n : ℕ) (f : paVertex n → ℝ) (i : Fin n) :
    Audit.A4346.posInf (fun A => - f (toBool n A)) i = paInflMinus n f i := by
  unfold Audit.A4346.posInf Audit.A4346.volume paInflMinus
  have hs : (∑ A : Cube n, Audit.A4346.upward (fun A => - f (toBool n A)) i A) =
      ∑ x : paVertex n, if x i = true ∧ f x = 1 ∧ f (paFlip n i x) = -1 then (1 : ℝ) else 0 := by
    rw [sum_cube n (fun A => Audit.A4346.upward (fun A => - f (toBool n A)) i A)]
    apply Finset.sum_congr rfl
    intro x _
    exact upward_neg_lift_point n f i x
  rw [hs, sum_indicator]
  have hc := card_filter_flip_down n f i
  have hcR : (((Finset.univ.filter (fun x : paVertex n =>
      x i = true ∧ f x = 1 ∧ f (paFlip n i x) = -1)).card : ℕ) : ℝ) =
      (((Finset.univ.filter (fun x : paVertex n =>
      x i = false ∧ f x = -1 ∧ f (paFlip n i x) = 1)).card : ℕ) : ℝ) := by
    rw [hc]
  rw [hcR]
  rw [mul_div_assoc]


lemma inflAt_bridge (n : ℕ) (f : paVertex n → ℝ) (hf : paBoolean n f) (i : Fin n) :
    Audit.A4346.influenceAt i (fun A => f (toBool n A)) = paInflAt n f i := by
  have hfO : Audit.A4346.BooleanFn (fun A => f (toBool n A)) := by
    intro A
    rcases hf (toBool n A) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hp := Audit.A4346.inf_plus (f := fun A => f (toBool n A)) hfO i
  have hm := Audit.A4346.inf_minus (f := fun A => f (toBool n A)) hfO i
  rw [posInf_lift_eq n f i] at hp
  have hneg : (- fun A => f (toBool n A)) = (fun A => - f (toBool n A)) := rfl
  rw [hneg, posInf_neg_lift_eq n f i] at hm
  unfold paInflAt
  linarith

lemma influence_lift_eq (n : ℕ) (f : paVertex n → ℝ) (hf : paBoolean n f) :
    Audit.A4346.influence (fun A => f (toBool n A)) = paInfluence n f := by
  unfold Audit.A4346.influence paInfluence paPosInfluence paNegInfluence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact inflAt_bridge n f hf i

lemma levelWeight_bridge (n : ℕ) (f : paVertex n → ℝ) :
    ∀ k, Audit.A4346.weight (fun A => f (toBool n A)) k = paLevelWeight n f k :=
  fun k => weight_bridge n f k



lemma sum_Ico_filter_eq (n k : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico k (n + 1), g i =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i), g i := by
  congr 1
  ext i
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => ⟨h.2, h.1⟩
  · exact fun h => ⟨h.2, h.1⟩

theorem solution : Audit.A4346.claim_15 ↔ Audit.A4346s15.claim_1 := by
  constructor
  · intro h n k hk1 hkn f hf
    have hfO : Audit.A4346.BooleanFn (fun A => f (toBool n A)) := by
      intro A
      rcases hf (toBool n A) with hh | hh
      · exact Or.inr hh
      · exact Or.inl hh
    have hinf : Audit.A4346.influence (fun A => f (toBool n A)) = paInfluence n f :=
      influence_lift_eq n f hf
    have hwt : ∀ i, Audit.A4346.weight (fun A => f (toBool n A)) i = paLevelWeight n f i :=
      fun i => weight_bridge n f i
    have horig := h n (fun A => f (toBool n A)) hfO k hk1 hkn
    dsimp only at horig
    rw [hinf] at horig
    simp_rw [hwt] at horig
    obtain ⟨h1, h2, h3, h4⟩ := horig
    dsimp only
    have hI : (∑ i ∈ Finset.Ico k (n + 1), (k : ℝ) * paLevelWeight n f i) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i), (k : ℝ) * paLevelWeight n f i :=
      sum_Ico_filter_eq n k (fun i => (k : ℝ) * paLevelWeight n f i)
    rw [hI] at h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    exact h3.symm.trans h4
  · intro h n f hf k hk1 hkn
    let g : paVertex n → ℝ := fun x => f (toCube n x)
    have hg : paBoolean n g := by
      intro x
      rcases hf (toCube n x) with hh | hh
      · exact Or.inr hh
      · exact Or.inl hh
    have hfun : (fun A : Cube n => g (toBool n A)) = f := by
      funext A
      simp [g, toCube_toBool]
    have hInf : paInfluence n g = Audit.A4346.influence f := by
      rw [← hfun]
      exact (influence_lift_eq n g hg).symm
    have hwt : ∀ i, paLevelWeight n g i = Audit.A4346.weight f i := by
      intro i
      rw [← hfun]
      exact (weight_bridge n g i).symm
    have hp := h n k hk1 hkn g hg
    dsimp only at hp
    rw [hInf] at hp
    simp_rw [hwt] at hp
    obtain ⟨p1, p2, p3, p4⟩ := hp
    dsimp only
    have hI : (∑ i ∈ Finset.Ico k (n + 1), (k : ℝ) * Audit.A4346.weight f i) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i), (k : ℝ) * Audit.A4346.weight f i :=
      sum_Ico_filter_eq n k (fun i => (k : ℝ) * Audit.A4346.weight f i)
    rw [hI]
    exact ⟨p1, p2, p3, p3.trans p4⟩

end Sub.S4549
