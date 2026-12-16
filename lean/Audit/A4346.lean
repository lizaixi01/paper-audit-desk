import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346

open Finset
open scoped symmDiff

abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Cube n)

variable {n : ℕ}

def UC (G : Fam n) := ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G

def freq (G : Fam n) (i : Fin n) := (G.filter (fun x => i ∈ x)).card

def RootedIn (F : Fam n) (A : Cube n) (i : Fin n) :=
  i ∈ A ∧ ∀ B ⊆ A, i ∈ B → B ∈ F

def SimplyRooted (F : Fam n) := ∀ A ∈ F, ∃ i, RootedIn F A i

def shadowUp (G : Fam n) :=
  G.biUnion fun A => (Aᶜ.image fun i => insert i A)

def shadowDown (A : Cube n) := A.image fun i => A.erase i

def toggle (i : Fin n) (x : Cube n) : Cube n := x ∆ {i}

theorem toggle_toggle (i : Fin n) (x : Cube n) : toggle i (toggle i x) = x := by
  simp [toggle]

theorem toggle_comm (i j : Fin n) (x : Cube n) :
    toggle i (toggle j x) = toggle j (toggle i x) := symmDiff_right_comm _ _ _

theorem toggle_at (i : Fin n) (x : Cube n) : i ∈ toggle i x ↔ i ∉ x := by
  simp [toggle,mem_symmDiff]

theorem toggle_away {i j : Fin n} (h : i ≠ j) (x : Cube n) :
    i ∈ toggle j x ↔ i ∈ x := by simp [toggle,mem_symmDiff,h]

theorem toggle_remove {i : Fin n} {x : Cube n} (h : i ∈ x) : toggle i x = x.erase i := by
  ext j
  by_cases e : j = i
  · subst j
    simp [toggle_at,h]
  · simp [toggle_away e,mem_erase,e]

theorem toggle_add {i : Fin n} {x : Cube n} (h : i ∉ x) : toggle i x = insert i x := by
  ext j
  by_cases e : j = i
  · subst j
    simp [toggle_at,h]
  · simp [toggle_away e,e]

theorem sum_toggle (i : Fin n) (f : Cube n → ℝ) :
    ∑ x, f (toggle i x) = ∑ x, f x :=
  Equiv.sum_comp ((show Function.Involutive (toggle i) from toggle_toggle i).toPerm _) f

def signAt (i : Fin n) (x : Cube n) : ℝ :=
  if i ∈ x then -1 else 1

def walsh (S x : Cube n) : ℝ := ∏ i ∈ S, signAt i x

theorem sign_sq (i : Fin n) (x : Cube n) : signAt i x ^ 2 = 1 := by
  unfold signAt
  split <;> norm_num

theorem sign_toggle (i : Fin n) (x : Cube n) : signAt i (toggle i x) = -signAt i x := by
  by_cases h : i ∈ x <;> simp [signAt,toggle_at,h]

theorem walsh_sq (S x : Cube n) : walsh S x ^ 2 = 1 := by
  simp [walsh,← prod_pow,sign_sq]

theorem walsh_toggle (S x : Cube n) (i : Fin n) :
    walsh S (toggle i x) = if i ∈ S then -walsh S x else walsh S x := by
  have hu {T : Cube n} (h : i ∉ T) : walsh T (toggle i x) = walsh T x := by
    exact prod_congr rfl (fun j hj => by
      have e : j ≠ i := fun e => h (e ▸ hj)
      simp only [signAt,toggle_away e])
  split
  · rename_i h
    have h₁ := hu (notMem_erase i S)
    unfold walsh at h₁ ⊢
    rw [← mul_prod_erase _ _ h, ← mul_prod_erase S (fun j => signAt j x) h,
        sign_toggle,h₁,neg_mul]
  · exact hu (by assumption)

def sgn (i : Fin n) (x : Cube n) := walsh (Iio i) x

def signed (f : Cube n → ℝ) (x : Cube n) : ℝ := ∑ i, sgn i x * f (toggle i x)

theorem signed_pair (f g : Cube n → ℝ) :
    ∑ x, signed f x * g x = ∑ x, f x * signed g x := by
  simp only [signed, sum_mul, mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Fam n)) (t := (univ : Finset (Fin n))) (f := fun x i =>
    f x * (sgn i x * g (toggle i x)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_toggle i]
  simp only [sgn,walsh_toggle,mem_Iio,lt_self_iff_false,ite_false,toggle_toggle]
  apply sum_congr rfl
  intro x _
  ring

theorem signed_square (f : Cube n → ℝ) (x : Cube n) :
    signed (signed f) x = n * f x := by
  let t := fun i j => sgn i x * (sgn j (toggle i x) * f (toggle j (toggle i x)))
  have sym (i j : Fin n) :
      t i j + t j i = if i = j then 2*f x else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp only [t,sgn,walsh_toggle,mem_Iio,ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right h.ne]
      rw [toggle_comm i j]
      ring
    · subst j
      simp only [t,sgn,walsh_toggle,mem_Iio,lt_self_iff_false,ite_false,toggle_toggle,ite_true,
        ← mul_assoc,← sq,walsh_sq]
      ring
    · simp only [t,sgn,walsh_toggle,mem_Iio,ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right h.ne']
      rw [toggle_comm i j]
      ring
  have e : signed (signed f) x + signed (signed f) x = ∑ i, ∑ j, (t i j + t j i) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => t j i)]
    simp only [t,signed,mul_sum]
  simp only [sym,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  linarith

def spread (V : Fam n) (u : V → ℝ) (x : Cube n) : ℝ :=
  if h : x ∈ V then u ⟨x,h⟩ else 0

def outFlow (V : Fam n) : (V → ℝ) →ₗ[ℝ] (↥(Vᶜ) → ℝ) where
  toFun u x := signed (spread V u) x.val
  map_add' u v := by
    ext x
    simp only [Pi.add_apply,signed,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold spread
    split <;> simp [mul_add]
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,signed,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold spread
    split <;> simp [mul_left_comm]

theorem supported (V : Fam n) (big : 2 ^ n < 2 * V.card) :
    ∃ f : Cube n → ℝ, (∃ x ∈ V, f x ≠ 0) ∧ ∀ x ∉ V, f x = 0 ∧ signed f x = 0 := by
  have less : Module.finrank ℝ (↥(Vᶜ) → ℝ) < Module.finrank ℝ (V → ℝ) := by
    simp only [Module.finrank_pi,Fintype.card_coe,card_compl,Cube,Fintype.card_finset,
      Fintype.card_fin]
    have : (0:ℕ) < 2^n := by positivity
    omega
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := outFlow V) less)
  have z : outFlow V u = 0 := LinearMap.mem_ker.mp hu
  refine ⟨spread V u,?_,?_⟩
  · by_contra! ht
    apply ne
    ext x
    simpa [spread,x.property] using ht x.val x.property
  · intro x hx
    exact ⟨by simp [spread,hx],congrFun z ⟨x,mem_compl.mpr hx⟩⟩

inductive Reach (V : Fam n) (x : Cube n) : Cube n → Prop where
  | start : x ∈ V → Reach V x x
  | step {y : Cube n} (i : Fin n) : Reach V x y → toggle i y ∈ V → Reach V x (toggle i y)

theorem Reach.mem {V : Fam n} {x y : Cube n} (h : Reach V x y) : y ∈ V := by
  cases h with
  | start ht => exact ht
  | step _ _ ht => exact ht

theorem no_leak (V : Fam n) (x : Cube n) (f : Cube n → ℝ)
    (h0 : ∀ y ∉ V, f y = 0 ∧ signed f y = 0)
    (g : Cube n → ℝ) (h1 : ∀ y, Reach V x y → g y = f y)
    (h2 : ∀ y, ¬Reach V x y → g y = 0) :
    ∀ y, ¬Reach V x y → signed g y = 0 := by
  have inner (y) (hy : Reach V x y) : signed g y = signed f y := by
    apply sum_congr rfl
    intro i _
    by_cases e : toggle i y ∈ V
    · rw [h1 _ (hy.step i e)]
    · rw [h2 _ (fun p => e p.mem), (h0 _ e).1]
  have outer (y) (hy : ¬Reach V x y) : signed g y = 0 ∨ signed f y = 0 := by
    by_cases yv : y ∈ V
    · left
      apply sum_eq_zero
      intro i _
      have ht : ¬ Reach V x (toggle i y) := by
        intro h
        have q := h.step i (by rwa [toggle_toggle])
        rw [toggle_toggle] at q
        exact hy q
      rw [h2 _ ht,mul_zero]
    · exact .inr (h0 _ yv).2
  have eq : ∑ y, (signed g y * signed g y - signed g y * signed f y) = 0 := by
    rw [sum_sub_distrib,signed_pair,signed_pair g (signed f),sub_eq_zero]
    refine sum_congr rfl fun y _ => ?_
    rw [signed_square,signed_square]
    by_cases hy : Reach V x y
    · rw [h1 y hy]
    · simp [h2 y hy]
  have hpos : ∀ y ∈ (univ : Fam n), 0 ≤ signed g y * signed g y - signed g y * signed f y := by
    intro y _
    by_cases h : Reach V x y
    · rw [inner y h,sub_self]
    rcases outer y h with ht|ht
    · simp [ht]
    · simp [ht,mul_self_nonneg]
  intro y hy
  rcases outer y hy with h|h
  · exact h
  have ht := (sum_eq_zero_iff_of_nonneg hpos).mp eq y (mem_univ _)
  simpa [h] using ht

def Spans (V : Fam n) (x : Cube n) := ∀ i : Fin n, ∃ y,
    Reach V x y ∧ toggle i y ∈ V

def claim_10 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ V : Fam n, 2^(n-1) < V.card →
    ∃ x ∈ V, Spans V x

theorem spanning_cube (V : Fam n) (big : 2^n < 2*V.card) : ∃ x ∈ V, Spans V x := by
  classical
  obtain ⟨f,⟨x,hx,ne⟩,h0⟩ := supported V big
  refine ⟨x,hx,?_⟩
  intro i
  by_contra! bad
  have fixed {y} (hy : Reach V x y) : i ∈ y ↔ i ∈ x := by
    induction hy with
    | start => rfl
    | @step z j p q ih =>
      have hne : i ≠ j := by
        intro e
        subst j
        exact bad z p q
      exact (toggle_away hne z).trans ih
  have away : ¬Reach V x (toggle i x) := fun hy => bad x (.start hx) hy.mem
  let g := fun y => if Reach V x y then f y else 0
  have leak := no_leak V x f h0 g (fun y h => ite_eq_left h) (fun y h => ite_eq_right h)
    (toggle i x) away
  rw [signed,sum_eq_single i] at leak
  · rw [toggle_toggle, show g x = f x from ite_eq_left (Reach.start hx)] at leak
    have hn : sgn i (toggle i x) ≠ 0 := by
      intro h
      have h' := walsh_sq (Iio i) (toggle i x)
      unfold sgn at h
      rw [h] at h'
      norm_num at h'
    exact mul_ne_zero hn ne leak
  · intro j _ e
    have h : ¬Reach V x (toggle j (toggle i x)) := by
      intro h
      have hh := fixed h
      rw [toggle_away (Ne.symm e),toggle_at] at hh
      tauto
    simp [g,h]
  · simp

theorem prove_claim_10 : claim_10 := by
  intro m hm V big
  apply spanning_cube
  have he : (2:ℕ)^m = 2^(m-1)*2 := by conv_lhs => rw [show m = m-1+1 by omega,pow_succ]
  rw [he]
  omega

def gapAt (G : Fam n) (x : Cube n) (i : Fin n) : Prop :=
  x ∉ G ∧ i ∈ x ∧ x.erase i ∈ G

theorem gap_mem (G : Fam n) (x : Cube n) :
    x ∈ shadowUp G \ G ↔ ∃ i, gapAt G x i := by
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨i,hn,mem_insert_self _ _,by rw [erase_insert (mem_compl.mp hi)]; exact hA⟩
  · rintro ⟨i,hx,hi,he⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x.erase i,he,mem_image.mpr
      ⟨i,mem_compl.mpr (notMem_erase i x),insert_erase hi⟩⟩,hx⟩

theorem gap_root {G : Fam n} (h : UC G) {x : Cube n} {i : Fin n} (e : gapAt G x i) :
    RootedIn Gᶜ x i := by
  refine ⟨e.2.1,?_⟩
  intro B hb hi
  apply mem_compl.mpr
  intro hB
  have h' := h (x.erase i) e.2.2 B hB
  have eq : x.erase i ∪ B = x := by
    apply Subset.antisymm (union_subset (erase_subset _ _) hb)
    intro j hj
    by_cases eq : j = i
    · exact mem_union_right _ (eq.symm ▸ hi)
    · exact mem_union_left _ (mem_erase.mpr ⟨eq,hj⟩)
  exact e.1 (eq ▸ h')

theorem gap_unique {G : Fam n} (h : UC G) {x y : Cube n} {i j : Fin n}
    (e : gapAt G x i) (f : gapAt G y j) (sub : y ⊆ x) (hi : i ∈ y) : i = j := by
  by_contra ne
  exact (mem_compl.mp ((gap_root h e).2 (y.erase j)
    ((erase_subset j y).trans sub) (mem_erase.mpr ⟨ne,hi⟩))) f.2.2

theorem gap_edge {G : Fam n} (h : UC G) {x : Cube n} {i j k : Fin n}
    (e : gapAt G x i) (f : gapAt G (toggle k x) j) : i = j := by
  by_cases t : k ∈ x
  · rw [toggle_remove t] at f
    exact gap_unique h e f (erase_subset _ _) (mem_erase.mpr
      ⟨fun eq => f.1 (eq ▸ e.2.2),e.2.1⟩)
  rw [toggle_add t] at f
  have ne : j ≠ k := by
    rintro rfl
    exact e.1 (by simpa only [erase_insert t] using f.2.2)
  exact (gap_unique h f e (subset_insert _ _) ((mem_insert.mp f.2.1).resolve_left ne)).symm

theorem gap_reach {G : Fam n} (h : UC G) {x y : Cube n} {i : Fin n}
    (e : gapAt G x i) (p : Reach (shadowUp G \ G) x y) : gapAt G y i := by
  induction p with
  | start => exact e
  | step _ _ hm ih =>
    obtain ⟨j,hj⟩ := (gap_mem _ _).mp hm
    exact (gap_edge h ih hj).symm ▸ hj

def claim_2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : Fam n, UC G →
    (shadowUp G \ G).card ≤ 2^(n-1)

theorem prove_claim_2 : claim_2 := by
  intro m hm G h
  by_contra! big
  obtain ⟨x,hx,sp⟩ := prove_claim_10 m hm _ big
  obtain ⟨i,hi⟩ := (gap_mem G x).mp hx
  obtain ⟨y,hy,ht⟩ := sp i
  have g := gap_reach h hi hy
  apply (mem_sdiff.mp ht).2
  rw [toggle_remove g.2.1]
  exact g.2.2

def claim_8 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : Fam n, UC G ↔ SimplyRooted Gᶜ

theorem refute_claim_8 : ¬claim_8 := by
  intro h
  have c : UC ({univ} : Fam 1) := by simp [UC]
  have he : (∅ : Cube 1) ∈ ({univ} : Fam 1)ᶜ := by simp
  obtain ⟨i,hi,_⟩ := (h 1 le_rfl _).mp c ∅ he
  exact notMem_empty i hi

theorem dual_back {F : Fam n} (h : SimplyRooted F) : UC Fᶜ := by
  intro A hA B hB
  apply mem_compl.mpr
  intro u
  obtain ⟨i,hi,hr⟩ := h (A ∪ B) u
  rcases mem_union.mp hi with ha|hb
  · exact (mem_compl.mp hA) (hr A subset_union_left ha)
  · exact (mem_compl.mp hB) (hr B subset_union_right hb)

theorem dual_forward {G : Fam n} (h : UC G) (e : ∅ ∈ G) : SimplyRooted Gᶜ := by
  intro A hA
  let T := G.filter (· ⊆ A)
  obtain ⟨B,hB,maxB⟩ := T.exists_max_image card ⟨∅,mem_filter.mpr ⟨e,empty_subset _⟩⟩
  obtain ⟨hb,sub⟩ := mem_filter.mp hB
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset sub).mp (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun h' => mem_compl.mp hA (h' ▸ hb)⟩)
  refine ⟨i,hi,?_⟩
  intro C hC hc
  apply mem_compl.mpr
  intro c
  have ht := maxB (B ∪ C) (mem_filter.mpr ⟨h B hb C c, union_subset sub hC⟩)
  have ht' : B ∪ C = B := (eq_of_subset_of_card_le subset_union_left ht).symm
  exact hn (ht' ▸ mem_union_right B hc)

theorem erase_root {F : Fam n} (h : SimplyRooted F) {A : Cube n} (t : A ∈ F)
    {i : Fin n} (_hi : i ∈ A) :
    A.erase i ∉ F ↔ RootedIn F A i ∧ ∀ j, RootedIn F A j → j = i := by
  constructor
  · intro e
    have uniq (j) (hj : RootedIn F A j) : j = i := by
      by_contra hn
      exact e (hj.2 _ (erase_subset i A) (mem_erase.mpr ⟨hn,hj.1⟩))
    obtain ⟨j,hj⟩ := h _ t
    exact ⟨uniq j hj ▸ hj,uniq⟩
  · rintro ⟨hr,hu⟩ he
    obtain ⟨j,hj⟩ := h _ he
    apply (mem_erase.mp hj.1).1
    apply hu
    refine ⟨(mem_erase.mp hj.1).2,?_⟩
    intro B sub jb
    by_cases ib : i ∈ B
    · exact hr.2 B sub ib
    exact hj.2 B (fun k hk => mem_erase.mpr ⟨fun z => ib (z ▸ hk),sub hk⟩) jb

def claim_9 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ F : Fam n, SimplyRooted F → ∀ A ∈ F,
    (∀ i, RootedIn F A i → (∀ j, RootedIn F A j → j = i) →
      shadowDown A \ F = {A.erase i}) ∧
    ((¬∃! i, RootedIn F A i) → shadowDown A \ F = ∅)

theorem prove_claim_9 : claim_9 := by
  intro m _ F h A t
  constructor
  · intro i hi hu
    ext B
    rw [mem_sdiff,shadowDown,mem_image,mem_singleton]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,he⟩
      rw [hu _ ((erase_root h t hj).mp he).1]
    · rintro rfl
      exact ⟨⟨i,hi.1,rfl⟩,(erase_root h t hi.1).mpr ⟨hi,hu⟩⟩
  · intro hn
    apply eq_empty_of_forall_notMem
    intro B hb
    obtain ⟨hm,he⟩ := mem_sdiff.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact hn ⟨i,(erase_root h t hi).mp he⟩

open scoped Classical

theorem uniquely_rooted (hn : 1 ≤ n) {F : Fam n} (h : SimplyRooted F) :
    (F.filter (fun A => ∃! i, RootedIn F A i)).card ≤ 2^(n-1) := by
  refine le_trans (card_le_card ?_) (prove_claim_2 n hn _ (dual_back h))
  intro A ha
  obtain ⟨t,i,hr,hu⟩ := mem_filter.mp ha
  exact (gap_mem _ _).mpr ⟨i,by simpa using t,hr.1,
    mem_compl.mpr ((erase_root h t hr.1).mpr ⟨hr,hu⟩)⟩

noncomputable def volume (n : ℕ) : ℝ := 2^n

theorem vol_pos (n : ℕ) : 0 < volume n := by unfold volume; positivity

theorem cube_size (n : ℕ) : (Fintype.card (Cube n) : ℝ) = volume n := by
  simp [Cube,Fintype.card_finset,volume]

def BooleanFn (f : Cube n → ℝ) := ∀ x, f x = 1 ∨ f x = -1

noncomputable def coeff (f : Cube n → ℝ) (s : Cube n) : ℝ := (∑ x, f x * walsh s x) / volume n

noncomputable def weight (f : Cube n → ℝ) (k : ℕ) :=
  ∑ s : Cube n with s.card = k, (coeff f s)^2

theorem walsh_symm (s x : Cube n) : walsh s x = walsh x s := by
  have e (a b : Cube n) : walsh a b = (-1:ℝ) ^ (a ∩ b).card := by
    rw [walsh, show a ∩ b = a.filter (· ∈ b) by ext; simp, ← prod_const,prod_filter]
    rfl
  rw [e,e x,inter_comm]

theorem ortho (s t : Cube n) :
    ∑ x, walsh s x * walsh t x = if s = t then volume n else 0 := by
  split
  · rename_i h
    subst t
    simp only [← sq,walsh_sq,sum_const,card_univ,nsmul_eq_mul,cube_size,mul_one]
  · rename_i h
    have ne : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
      by_contra! bad
      exact h (Finset.ext bad)
    obtain ⟨i,hi⟩ := ne
    have e : ∑ x, walsh s x * walsh t x = ∑ x, -(walsh s x * walsh t x) := by
      rw [← sum_toggle i (fun x => walsh s x * walsh t x)]
      apply sum_congr rfl
      intro x _
      rw [walsh_toggle,walsh_toggle]
      split <;> split <;> simp_all
    rw [sum_neg_distrib] at e
    linarith

theorem fourier_pair (f g : Cube n → ℝ) :
    ∑ s, coeff f s * coeff g s = (∑ x, f x * g x) / volume n := by
  have inner (x : Cube n) : ∑ s, walsh s x * coeff g s = g x := by
    simp only [coeff, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
    have h (y : Cube n) :
        ∑ s, walsh s x * (g y * walsh s y) =
        g y * (if x = y then volume n else 0) := by
      rw [← ortho,mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [walsh_symm s x,walsh_symm s y]
      ring
    simp_rw [h,mul_ite,mul_zero]
    rw [Fintype.sum_ite_eq,mul_div_cancel_right₀ _ (vol_pos n).ne']
  simp only [show ∀ s, coeff f s = (∑ x, f x * walsh s x) / volume n from fun _ => rfl,
    div_mul_eq_mul_div, ← sum_div,sum_mul]
  rw [sum_comm]
  apply congrArg (· / volume n)
  apply sum_congr rfl
  intro x _
  simp_rw [mul_assoc]
  rw [← mul_sum,inner]

def claim_4 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    ∑ k ∈ range (n+1), weight f k = 1

theorem parsevalB {f : Cube n → ℝ} (h : BooleanFn f) :
    ∑ s, coeff f s ^ 2 = 1 := by
  have hsq (x) : f x * f x = 1 := by rcases h x with t|t <;> rw [t] <;> norm_num
  simp only [sq,fourier_pair,hsq,sum_const,card_univ,nsmul_eq_mul,cube_size,mul_one]
  exact div_self (vol_pos n).ne'

theorem prove_claim_4 : claim_4 := by
  intro m f h
  have hm : ∀ s ∈ (univ : Fam m), s.card ∈ range (m+1) := by
    intro s _
    rw [mem_range, Nat.lt_succ_iff]
    simpa using card_le_univ s
  exact (sum_fiberwise_of_maps_to hm _).trans (parsevalB h)

noncomputable def deriv (i : Fin n) (f : Cube n → ℝ) (x : Cube n) := (f x - f (toggle i x))/2

noncomputable def influenceAt (i : Fin n) (f : Cube n → ℝ) :=
  (∑ x, (deriv i f x)^2) / volume n

noncomputable def influence (f : Cube n → ℝ) := ∑ i, influenceAt i f

theorem deriv_coeff (i : Fin n) (f : Cube n → ℝ) (s : Cube n) :
    coeff (deriv i f) s = if i ∈ s then coeff f s else 0 := by
  have e : ∑ x, f (toggle i x) * walsh s x =
      ∑ x, f x * (if i ∈ s then -walsh s x else walsh s x) := by
    rw [← sum_toggle i (fun x => f (toggle i x) * walsh s x)]
    simp only [toggle_toggle,walsh_toggle]
  unfold coeff deriv
  simp only [div_mul_eq_mul_div,sub_mul,← sum_div,sum_sub_distrib,e]
  by_cases h : i ∈ s
  · simp only [ite_eq_left h,mul_neg,sum_neg_distrib]
    ring
  · simp [h]

theorem inf_spec (i : Fin n) (f : Cube n → ℝ) :
    influenceAt i f = ∑ s : Cube n, if i ∈ s then coeff f s ^ 2 else 0 := by
  unfold influenceAt
  simp only [sq]
  rw [← fourier_pair]
  apply sum_congr rfl
  intro s _
  rw [deriv_coeff]
  split <;> simp

theorem influence_fourier (f : Cube n → ℝ) :
    influence f = ∑ s, (s.card : ℝ) * coeff f s ^ 2 := by
  simp only [influence,inf_spec]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  simp

theorem by_level (f : Cube n → ℝ) :
    influence f = ∑ k ∈ range (n+1), (k:ℝ) * weight f k := by
  have hm : ∀ s ∈ (univ : Fam n), s.card ∈ range (n+1) := by
    intro s _
    rw [mem_range, Nat.lt_succ_iff]
    simpa using card_le_univ s
  rw [influence_fourier, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun k _ => ?_
  rw [weight,mul_sum]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

def claim_5 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:ℝ) -
      ∑ i ∈ range k, ((k:ℝ) - i) * weight f i ≤ influence f

theorem level_bound {f : Cube n → ℝ} (h : BooleanFn f) (k : ℕ) :
    (k:ℝ) - ∑ i ∈ range k, ((k:ℝ)-i) * weight f i ≤ influence f := by
  have wk (i) : 0 ≤ weight f i := sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hk : k ≤ n+1
  · rw [by_level, sub_le_iff_le_add]
    conv_lhs => rw [← mul_one (k:ℝ), ← prove_claim_4 n f h,mul_sum]
    have e := sum_range_add_sum_Ico (fun i => (i:ℝ) * weight f i) hk
    have v := sum_range_add_sum_Ico (fun i => (k:ℝ) * weight f i) hk
    rw [← e,← v,add_right_comm,← sum_add_distrib]
    apply add_le_add
    · exact le_of_eq (sum_congr rfl fun i _ => by ring)
    · apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hi).1) (wk i)
  · have h' : n+1 ≤ k := by omega
    have hzero (i) (hi : i ∈ Ico (n+1) k) : ((k:ℝ)-i) * weight f i = 0 := by
      have a : n < i := (mem_Ico.mp hi).1
      have he : (univ : Fam n).filter (fun s => s.card = i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s hs
        have hh : s.card ≤ n := by simpa using card_le_univ s
        exact a.not_ge ((mem_filter.mp hs).2 ▸ hh)
      simp [weight,he]
    rw [← sum_range_add_sum_Ico _ h',sum_eq_zero hzero,add_zero,
      by_level,sub_le_iff_le_add,← sum_add_distrib]
    conv_lhs => rw [← mul_one (k:ℝ), ← prove_claim_4 n f h, mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)

theorem prove_claim_5 : claim_5 := fun _ _ hf k _ _ => level_bound hf k

noncomputable def encode (G : Fam n) (x : Cube n) : ℝ := if x ∈ G then 1 else -1

theorem encode_bool (G : Fam n) : BooleanFn (encode G) := by
  intro x
  unfold encode
  split <;> simp

theorem mean_encode (G : Fam n) :
    coeff (encode G) ∅ = (2 * G.card - volume n) / volume n := by
  have e (x : Cube n) : encode G x * walsh ∅ x = 2 * (if x ∈ G then (1:ℝ) else 0) - 1 := by
    by_cases h : x ∈ G <;> norm_num [encode,h,walsh]
  simp only [coeff,e,sum_sub_distrib,← mul_sum,← sum_filter]
  simp [volume]

theorem single_encode (G : Fam n) (i : Fin n) :
    coeff (encode G) {i} = 2 * ((G.card:ℝ) - 2 * freq G i) / volume n := by
  have hz : ∑ x : Cube n, walsh {i} x = 0 := by
    simpa [show ({i} : Cube n) ≠ ∅ by simp,show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh]]
      using ortho {i} ∅
  have e (x : Cube n) : encode G x * walsh {i} x =
      2 * (if x ∈ G then (1:ℝ) - 2 * (if i ∈ x then 1 else 0) else 0) - walsh {i} x := by
    by_cases h : x ∈ G <;> by_cases hi : i ∈ x <;> norm_num [encode,h,walsh,hi,signAt]
  simp only [coeff,e,sum_sub_distrib,← mul_sum,← sum_filter,hz,sub_zero]
  simp [freq]

theorem weight_zero (f : Cube n → ℝ) : weight f 0 = (coeff f ∅)^2 := by
  simp [weight,sum_filter]

theorem weight_one (f : Cube n → ℝ) : weight f 1 = ∑ i : Fin n, (coeff f {i})^2 := by
  have e : (univ : Fam n).filter (fun s => s.card = 1) =
      univ.image (fun i : Fin n => ({i} : Cube n)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,card_eq_one,mem_image,eq_comm]
  rw [weight,e,sum_image]
  exact fun i _ j _ h => singleton_injective h

noncomputable def upward (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if i ∈ x ∧ f x = -1 ∧ f (toggle i x) = 1 then 1 else 0

noncomputable def posInf (f : Cube n → ℝ) (i : Fin n) := 2 * (∑ x, upward f i x) / volume n

theorem inf_plus {f : Cube n → ℝ} (hf : BooleanFn f) (i : Fin n) :
    influenceAt i f + coeff f {i} = 2 * posInf f i := by
  have e (x) : deriv i f x ^ 2 + deriv i f x * walsh {i} x =
      2 * (upward f i x + upward f i (toggle i x)) := by
    by_cases hi : i ∈ x <;> rcases hf x with h|h <;> rcases hf (toggle i x) with u|u <;>
      norm_num [upward,deriv,walsh,signAt,toggle_at,toggle_toggle,h,u,hi]
  rw [← show coeff (deriv i f) {i} = coeff f {i} by simp [deriv_coeff]]
  rw [influenceAt,coeff,← add_div,← sum_add_distrib]
  simp only [e,← mul_sum,sum_add_distrib,sum_toggle,posInf]
  ring

theorem inf_minus {f : Cube n → ℝ} (hf : BooleanFn f) (i : Fin n) :
    influenceAt i f - coeff f {i} = 2 * posInf (-f) i := by
  have hn : BooleanFn (-f) := by
    intro x
    rcases hf x with h|h <;> simp [h]
  have dc (x) : deriv i (-f) x = -deriv i f x := by
    simp only [deriv,Pi.neg_apply]
    ring
  simpa [influenceAt,dc,coeff,neg_div,sub_eq_add_neg] using inf_plus hn i

def OneGap (G : Fam n) := ∀ x i j, gapAt G x i → gapAt G x j → i = j

theorem one_gap {G : Fam n} (h : UC G) : OneGap G :=
  fun _ _ _ a b => gap_unique h a b (Subset.refl _) a.2.1

theorem sum_upward {G : Fam n} (h : OneGap G) (x : Cube n) :
    ∑ i, upward (encode G) i x = if x ∈ shadowUp G \ G then 1 else 0 := by
  have e (i) : upward (encode G) i x = if gapAt G x i then 1 else 0 := by
    by_cases hi : i ∈ x
    · by_cases a : x ∈ G <;> by_cases b : x.erase i ∈ G <;>
        norm_num [upward,encode,hi,toggle_remove hi,a,b,gapAt]
    · simp [upward,hi,gapAt]
  by_cases t : x ∈ shadowUp G \ G
  · rw [ite_eq_left t]
    obtain ⟨i,hi⟩ := (gap_mem G x).mp t
    rw [sum_eq_single i,e,ite_eq_left hi]
    · intro j _ hj
      rw [e,ite_eq_right (fun hj' => hj (h x j i hj' hi))]
    · simp
  · rw [ite_eq_right t]
    exact sum_eq_zero fun i _ => (e i).trans (ite_eq_right fun hi => t ((gap_mem G x).mpr ⟨i,hi⟩))

theorem gap_influence {G : Fam n} (h : OneGap G) :
    influence (encode G) + ∑ i, coeff (encode G) {i} =
      4 * ((shadowUp G \ G).card : ℝ) / volume n := by
  rw [influence,← sum_add_distrib]
  simp only [inf_plus (encode_bool G),posInf,← mul_sum,← sum_div]
  rw [sum_comm]
  simp only [sum_upward h,← sum_filter]
  rw [show univ.filter (fun x => x ∈ shadowUp G \ G) = shadowUp G \ G by ext; simp]
  simp
  ring

theorem influence_two {f : Cube n → ℝ} (hf : BooleanFn f) :
    2 - 2 * coeff f ∅ ^ 2 - weight f 1 ≤ influence f := by
  have e := level_bound hf 2
  norm_num [sum_range_succ,weight_zero] at e
  linarith

theorem influence_three {f : Cube n → ℝ} (hf : BooleanFn f) :
    3 - 3 * coeff f ∅ ^ 2 - 2 * weight f 1 - weight f 2 ≤ influence f := by
  have e := level_bound hf 3
  norm_num [sum_range_succ,weight_zero] at e
  linarith

theorem coeff_lt_one (hn : 2 ≤ n) {f : Cube n → ℝ} (hf : BooleanFn f)
    (ha : ∀ i, 0 < coeff f {i}) (i) : coeff f {i} < 1 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin n, j ≠ i := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne i
  have l : coeff f {j} ^ 2 + coeff f {i} ^ 2 ≤ 1 := by
    rw [← parsevalB hf,← sum_pair (f := fun x => coeff f x ^ 2) (show ({j} : Cube n) ≠ {i} by simp [hj])]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [ha j]

def Abundant (G : Fam n) := ∃ i : Fin n, G.card ≤ 2 * freq G i

theorem positive_singles {G : Fam n} (ha : ¬ Abundant G) (i : Fin n) :
    0 < coeff (encode G) {i} := by
  rw [single_encode]
  have h : 2 * (freq G i : ℝ) < G.card := by
    exact_mod_cast lt_of_not_ge (fun g => ha ⟨i,g⟩)
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (vol_pos n)

theorem more_than_one (hn : 2 ≤ n) {f : Cube n → ℝ} (hf : BooleanFn f)
    (ha : ∀ i, 0 < coeff f {i}) :
    weight f 1 < ∑ i, coeff f {i} := by
  rw [weight_one]
  apply sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0,by omega⟩⟩)
  intro i _
  nlinarith [ha i,coeff_lt_one hn hf ha i]

theorem card_split (G : Fam n) : (G.card:ℝ) + (Gᶜ.card:ℝ) = volume n := by
  rw [← Nat.cast_add,card_add_card_compl,cube_size]

theorem many_one_gap (hn : 2 ≤ n) {G : Fam n} (hg : OneGap G)
    (hc : volume n ≤ 2 * G.card) : Abundant G := by
  by_contra h
  have p := vol_pos n
  have l := more_than_one hn (encode_bool G) (positive_singles h)
  have m := gap_influence hg
  have t : 0 ≤ coeff (encode G) ∅ := by
    rw [mean_encode]
    exact div_nonneg (sub_nonneg.mpr hc) p.le
  have u : coeff (encode G) ∅ ≤ 1 := by
    rw [mean_encode,div_le_iff₀ p]
    linarith [card_split G,show (0:ℝ) ≤ Gᶜ.card from Nat.cast_nonneg _]
  have r : (shadowUp G \ G).card ≤ Gᶜ.card :=
    card_le_card (fun _ e => mem_compl.mpr (mem_sdiff.mp e).2)
  have q : 4 * ((shadowUp G \ G).card : ℝ) / volume n ≤ 2 - 2 * coeff (encode G) ∅ := by
    rw [mean_encode]
    field_simp
    linarith [card_split G,show ((shadowUp G \ G).card:ℝ) ≤ Gᶜ.card by exact_mod_cast r]
  nlinarith [influence_two (encode_bool G)]

theorem small_dimension (G : Fam 1) (he : G ≠ {∅}) : Abundant G := by
  have h : ∀ F : Fam 1, F ≠ {∅} → F.card ≤ 2 * (F.filter (fun x => 0 ∈ x)).card := by
    decide
  exact ⟨0,h G he⟩

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : Fam n, G ⊂ univ → UC G →
    2^(n-1) ≤ G.card → Abundant G

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have a := h 1 (by decide) {∅} (by decide) (by simp [UC]) (by decide)
  obtain ⟨i,hi⟩ := a
  simp [freq,filter_singleton] at hi

theorem abundance_half (hn : 1 ≤ n) {G : Fam n} (hg : UC G) (he : G ≠ {∅})
    (hc : 2^(n-1) ≤ G.card) : Abundant G := by
  by_cases h : n = 1
  · subst n
    exact small_dimension G he
  apply many_one_gap (by omega) (one_gap hg)
  unfold volume
  rw [show (2:ℝ)^n = 2*2^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn]]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

noncomputable def poly (a : Cube n → ℝ) (V : Fam n) (x : Cube n) : ℝ :=
  ∑ s ∈ V, a s * walsh s x

noncomputable def mass (a : Cube n → ℝ) (V : Fam n) := ∑ s ∈ V, a s ^ 2

noncomputable def cost (a : Cube n → ℝ) (V : Fam n) (u : Cube n) :=
  ∑ s ∈ V, 3^(s ∩ u).card * a s ^ 2

theorem mass_pos (a : Cube n → ℝ) (V : Fam n) : 0 ≤ mass a V :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cost_pos (a : Cube n → ℝ) (V : Fam n) (u : Cube n) : 0 ≤ cost a V u :=
  sum_nonneg fun _ _ => by positivity

theorem coeff_poly (a : Cube n → ℝ) (V : Fam n) (s : Cube n) :
    coeff (poly a V) s = if s ∈ V then a s else 0 := by
  simp only [coeff,poly,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,ortho,mul_ite,mul_zero,sum_ite_eq',ite_div,zero_div,
    mul_div_cancel_right₀ _ (vol_pos n).ne']

theorem inv_poly (f : Cube n → ℝ) : poly (coeff f) univ = f := by
  funext x
  simp only [poly,coeff,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  have h (y : Cube n) : ∑ s, f y * walsh s y * walsh s x =
      f y * (if y = x then volume n else 0) := by
    rw [← ortho,mul_sum]
    exact sum_congr rfl fun s _ => by rw [walsh_symm s y,walsh_symm s x,mul_assoc]
  simp_rw [h,mul_ite,mul_zero]
  rw [Fintype.sum_ite_eq',mul_div_cancel_right₀ _ (vol_pos n).ne']

theorem moment_mix (p q : Cube n → ℝ) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : ∑ x, p x ^ 4 ≤ volume n * r^2)
    (hq : ∑ x, q x ^ 4 ≤ volume n * s^2) :
    ∑ x, p x ^ 2 * q x ^ 2 ≤ volume n * r * s := by
  have hx := sum_mul_sq_le_sq_mul_sq univ (fun x => p x ^ 2) (fun x => q x ^ 2)
  simp only [← pow_mul,show 2 * 2 = 4 by decide] at hx
  have hv := vol_pos n
  have he := hx.trans (mul_le_mul hp hq (sum_nonneg fun _ _ => by positivity) (by positivity))
  exact le_of_sq_le_sq (he.trans_eq (by ring)) (by positivity)

theorem fourth_split (p q : Cube n → ℝ) (i : Fin n)
    (ep : ∀ x, p (toggle i x) = p x) (eq : ∀ x, q (toggle i x) = - q x)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : ∑ x, p x ^ 4 ≤ volume n * r^2)
    (hq : ∑ x, q x ^ 4 ≤ volume n * s^2) :
    ∑ x, (p x + q x)^4 ≤ volume n * (r+3*s)^2 := by
  have e : ∑ x, (p x - q x)^4 = ∑ x, (p x + q x)^4 := by
    simpa only [ep,eq,sub_eq_add_neg] using sum_toggle i (fun x => (p x + q x)^4)
  have t : (∑ x, (p x + q x)^4) + ∑ x, (p x - q x)^4 =
      ∑ x, (2 * p x ^ 4 + 12 * (p x ^ 2 * q x ^ 2) + 2 * q x ^ 4) :=
    (sum_add_distrib.symm.trans (sum_congr rfl fun _ _ => by ring))
  simp only [e,sum_add_distrib,← mul_sum] at t
  have b := moment_mix p q r s hr hs hp hq
  have u : 0 ≤ volume n * s^2 := mul_nonneg (vol_pos n).le (sq_nonneg _)
  linarith

def Separates (V : Fam n) (u : Cube n) := ∀ s ∈ V, ∀ t ∈ V,
  (∀ i ∈ u, (i ∈ s ↔ i ∈ t)) → s = t

theorem fourth_base (a : Cube n → ℝ) (V : Fam n) (hv : Separates V ∅) :
    ∑ x, poly a V x ^ 4 ≤ volume n * cost a V ∅ ^ 2 := by
  rcases V.eq_empty_or_nonempty with e | ⟨s,hs⟩
  · simp [poly,e,cost]
  · have he : V = {s} := eq_singleton_iff_unique_mem.mpr
      ⟨hs,fun t ht => hv t ht s hs (by simp)⟩
    have hw (x) : walsh s x ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by decide,pow_mul,walsh_sq,one_pow]
    simp [he,poly,cost,mul_pow,hw,volume,← pow_mul]

theorem fourth_bound (a : Cube n → ℝ) (u : Cube n) (V : Fam n) (hv : Separates V u) :
    ∑ x, poly a V x ^ 4 ≤ volume n * cost a V u ^ 2 := by
  induction u using Finset.induction_on generalizing V with
  | empty => exact fourth_base a V hv
  | @insert i u hi ih =>
    let A := V.filter fun s => i ∉ s
    let B := V.filter fun s => i ∈ s
    have hv' (W : Fam n) (hw : W ⊆ V) (e : ∀ s ∈ W, ∀ t ∈ W, i ∈ s ↔ i ∈ t) :
        Separates W u := by
      intro s hs t ht d
      apply hv s (hw hs) t (hw ht)
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact e s hs t ht
      · exact d j h
    have ha : Separates A u := hv' A (filter_subset _ _) fun _ hs _ ht =>
      by simp [(mem_filter.mp hs).2,(mem_filter.mp ht).2]
    have hb : Separates B u := hv' B (filter_subset _ _) fun _ hs _ ht =>
      by simp [(mem_filter.mp hs).2,(mem_filter.mp ht).2]
    have splitp (x) : poly a V x = poly a A x + poly a B x := by
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not V (fun s => i ∈ s) _).symm
    have splitc : cost a V (insert i u) = cost a A u + 3 * cost a B u := by
      unfold cost
      rw [← sum_filter_add_sum_filter_not V (fun s => i ∈ s),add_comm,mul_sum]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl
        intro s hs
        have h : i ∉ s := (mem_filter.mp hs).2
        rw [show s ∩ insert i u = s ∩ u by ext j; by_cases e : j = i <;> simp [e,h]]
      · apply sum_congr rfl
        intro s hs
        have h : i ∈ s := (mem_filter.mp hs).2
        rw [show s ∩ insert i u = insert i (s ∩ u) by
          ext j; by_cases e : j = i <;> simp [e,h],card_insert_of_notMem (by simp [hi]),
          pow_succ',mul_assoc]
    have ea (x) : poly a A (toggle i x) = poly a A x :=
      sum_congr rfl fun s hs => by rw [walsh_toggle,ite_eq_right (mem_filter.mp hs).2]
    have eb (x) : poly a B (toggle i x) = -poly a B x := by
      rw [poly,poly,← sum_neg_distrib]
      exact sum_congr rfl fun s hs => by rw [walsh_toggle,ite_eq_left (mem_filter.mp hs).2,mul_neg]
    simp only [splitp,splitc]
    exact fourth_split _ _ i ea eb _ _ (cost_pos _ _ _) (cost_pos _ _ _) (ih A ha) (ih B hb)

theorem fourth_low (a : Cube n → ℝ) {k : ℕ} (hk : k ≤ 2) (V : Fam n)
    (h : ∀ s ∈ V, s.card = k) :
    ∑ x, poly a V x ^ 4 ≤ volume n * (9 * mass a V) ^ 2 := by
  have b : Separates V univ := fun _ _ _ _ e => Finset.ext fun i => e i (mem_univ i)
  apply (fourth_bound a univ V b).trans
  apply mul_le_mul_of_nonneg_left _ (vol_pos n).le
  apply pow_le_pow_left₀ (cost_pos a V univ)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro s hs
  rw [inter_univ,h s hs]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans
    (by norm_num)) (sq_nonneg _)

noncomputable def energy (f : Cube n → ℝ) := ∑ s, (coeff f s)^2

theorem energy_eq (f : Cube n → ℝ) :
    energy f = (∑ x, (f x)^2) / volume n := by simp only [energy,sq,fourier_pair]

theorem energy_nonneg (f : Cube n → ℝ) : 0 ≤ energy f := mass_pos _ _

theorem coeff_sub (f g : Cube n → ℝ) (s : Cube n) :
    coeff (f-g) s = coeff f s - coeff g s := by
  simp only [coeff,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

theorem energy_sub (f g : Cube n → ℝ) :
    energy (f - g) = energy f + energy g - 2 * ((∑ x, f x * g x) / volume n) := by
  rw [← fourier_pair]
  simp only [energy,coeff_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def LV (n k : ℕ) := (univ : Fam n).filter (fun s => s.card = k)

noncomputable def tail (f : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Cube n with s.card ≠ k, coeff f s ^ 2

theorem weight_tail (f : Cube n → ℝ) (k : ℕ) :
    weight f k + tail f k = energy f :=
  sum_filter_add_sum_filter_not univ (fun s : Cube n => s.card = k) _

theorem weight_le (f : Cube n → ℝ) (k : ℕ) : weight f k ≤ energy f :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem energy_tail (f : Cube n → ℝ) (k : ℕ) :
    energy (f - poly (coeff f) (LV n k)) = tail f k := by
  simp only [energy,coeff_sub,coeff_poly,LV,mem_filter,mem_univ,true_and,tail,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : s.card = k <;> simp [h]

def Grid (d : ℕ) (f : Cube n → ℝ) := ∀ x, ∃ z : ℤ, f x * d = z

noncomputable def deltaF (u : Cube n) (f : Cube n → ℝ) (x : Cube n) :=
  (f x - f (x ∆ u)) / 2

theorem Grid.delta {d} {f : Cube n → ℝ} (h : Grid d f) (u : Cube n) :
    Grid (2*d) (deltaF u f) := by
  intro x
  obtain ⟨z,hz⟩ := h x
  obtain ⟨w,hw⟩ := h (x ∆ u)
  refine ⟨z-w,?_⟩
  unfold deltaF
  push_cast
  rw [← hz,← hw]
  ring

theorem Grid.twice {d} {f : Cube n → ℝ} (h : Grid d f) : Grid (2*d) f := by
  intro x
  obtain ⟨z,hz⟩ := h x
  refine ⟨2*z,?_⟩
  push_cast
  rw [← hz]
  ring

theorem Grid.sub {d} {f g : Cube n → ℝ} (h : Grid d f) (t : Grid d g) : Grid d (f-g) := by
  intro x
  obtain ⟨z,hz⟩ := h x
  obtain ⟨w,hw⟩ := t x
  exact ⟨z-w,by rw [Pi.sub_apply,sub_mul,hz,hw,Int.cast_sub]⟩

theorem grid8_bound {f : Cube n → ℝ} (h : Grid 8 f) (p : Cube n → ℝ) (x) :
    f x ^ 2 ≤ 4 * ((f-p) x) ^ 2 + 1024 * (p x)^4 := by
  obtain ⟨z,hz⟩ := h x
  rw [Pi.sub_apply]
  norm_num at hz
  by_cases e : (f x)^2 ≤ 4 * (f x - p x)^2
  · exact le_add_of_le_of_nonneg e (by positivity)
  have aux : 1 ≤ (z:ℝ)^2 := by
    have hne : z ≠ 0 := by
      intro he
      rw [he,Int.cast_zero] at hz
      have : f x = 0 := by linarith
      rw [this] at e
      exact e (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity)
    have : 1 ≤ z^2 := by have := sq_pos_of_ne_zero hne; omega
    exact_mod_cast this
  have t : (f x)^2 ≤ 4 * (p x)^2 := by nlinarith [sq_nonneg (f x - 2 * p x)]
  rw [← hz] at aux
  nlinarith [mul_nonneg (show 0 ≤ 256 * (p x)^2 - 1 by nlinarith) (sq_nonneg (p x))]

theorem small_energy {f : Cube n → ℝ} {k : ℕ} {ε : ℝ}
    (hk : k ≤ 2) (h : Grid 8 f) (he : tail f k ≤ ε)
    (hsmall : energy f ≤ 1 / 200000) : energy f ≤ 8 * ε := by
  let p := poly (coeff f) (LV n k)
  have v := vol_pos n
  have t : ∑ x, p x ^ 4 ≤ volume n * (9 * energy f) ^ 2 :=
    (fourth_low (coeff f) hk (LV n k) (fun s hs => (mem_filter.mp hs).2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (by norm_num) (mass_pos _ _))
        (mul_le_mul_of_nonneg_left (weight_le f k) (by norm_num)) _) v.le)
  have a := sum_le_sum (s := univ) (fun x _ => grid8_bound h p x)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a
  have b : ∑ x, (f - p) x ^ 2 ≤ ε * volume n := by
    apply (div_le_iff₀ v).mp
    rwa [← energy_eq,energy_tail]
  have c : energy f ≤ 4*ε + 1024*(9 * energy f)^2 := by
    conv_lhs => rw [energy_eq]
    rw [div_le_iff₀ v]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hsmall (energy_nonneg f)]

theorem sign_shift (i : Fin n) (x u : Cube n) :
    signAt i (x ∆ u) = signAt i x * signAt i u := by
  by_cases a : i ∈ x <;> by_cases b : i ∈ u <;> simp [signAt,mem_symmDiff,a,b]

theorem walsh_shift (s x u : Cube n) :
    walsh s (x ∆ u) = walsh s x * walsh s u := by
  simp only [walsh,sign_shift,prod_mul_distrib]

theorem walsh_pm (s x : Cube n) : walsh s x = 1 ∨ walsh s x = -1 :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [walsh_sq,one_pow])

theorem coeff_delta (u : Cube n) (f : Cube n → ℝ) (s : Cube n) :
    coeff (deltaF u f) s = if walsh s u = -1 then coeff f s else 0 := by
  have e : ∑ x, f (x ∆ u) * walsh s x = (∑ x, f x * walsh s x) * walsh s u := by
    have inv : Function.Involutive (fun x : Cube n => x ∆ u) := by intro x; simp
    rw [← Equiv.sum_comp (inv.toPerm _) (fun x => f (x ∆ u) * walsh s x),sum_mul]
    apply sum_congr rfl
    intro x _
    change f (x ∆ u ∆ u) * walsh s (x ∆ u) = _
    rw [show x ∆ u ∆ u = x by simp,walsh_shift,mul_assoc]
  simp only [coeff,deltaF,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib,e]
  rcases walsh_pm s u with hw | hw <;> norm_num [hw]

theorem tail_delta (u : Cube n) (f : Cube n → ℝ) (k : ℕ) :
    tail (deltaF u f) k ≤ tail f k := by
  apply sum_le_sum
  intro s _
  rw [coeff_delta]
  split <;> simp [sq_nonneg]

theorem energy_step (u : Cube n) (i : Fin n) (f : Cube n → ℝ) :
    energy (deltaF (toggle i u) f) ≤ energy (deltaF u f) + energy (deltaF {i} f) := by
  rw [energy,energy,energy,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  simp only [coeff_delta,toggle,walsh_shift]
  rcases walsh_pm s u with h|h <;> rcases walsh_pm s {i} with e|e <;>
    norm_num [h,e]
  nlinarith [sq_nonneg (coeff f s)]

theorem energy_propagate {f : Cube n → ℝ} {k : ℕ} {ε : ℝ} (hk : k ≤ 2)
    (h : Grid 4 f) (he : tail f k ≤ ε) (hε : ε ≤ 1/1000000000)
    (allowed : Cube n) (hs : ∀ i ∈ allowed, energy (deltaF {i} f) ≤ 8 * ε) :
    ∀ u ⊆ allowed, energy (deltaF u f) ≤ 8 * ε := by
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _
    apply small_energy hk (h.delta _) ((tail_delta _ _ _).trans he)
    have e (x : Cube n) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
    norm_num [energy_eq,deltaF,e]
  | @insert i u hi ih =>
    intro ho
    have ei := hs i (ho (mem_insert_self i u))
    have eu := ih ((subset_insert i u).trans ho)
    apply small_energy hk (h.delta _) ((tail_delta _ _ _).trans he)
    have c := energy_step u i f
    rw [toggle_add hi] at c
    linarith

theorem energy_delta_eq (f : Cube n → ℝ) (s u : Cube n) :
    2 * coeff (deltaF u f) s ^ 2 = (1 - walsh s u) * coeff f s ^ 2 := by
  rw [coeff_delta]
  rcases walsh_pm s u with h|h <;> norm_num [h]

theorem shifted_mean (s A : Cube n) (h : ∃ i ∈ A, i ∈ s) :
    ∑ u : Cube n, walsh s (u ∩ A) = 0 := by
  obtain ⟨i,hi,hs⟩ := h
  have eq (u : Cube n) : toggle i u ∩ A = toggle i (u ∩ A) := by
    ext j
    by_cases e : j = i
    · subst j
      simp [toggle_at,hi]
    · simp [toggle_away e]
  have t := sum_toggle i (fun u => walsh s (u ∩ A))
  simp only [eq,walsh_toggle,ite_eq_left hs,sum_neg_distrib] at t
  linarith

theorem energy_recover {f : Cube n → ℝ} {k : ℕ} {ε : ℝ} (hk : k ≤ 2)
    (h : Grid 4 f) (he : tail f k ≤ ε) (hε : ε ≤ 1/1000000000)
    (A : Cube n) (hv : ∀ s : Cube n, s.card = k → ∃ i ∈ A, i ∈ s)
    (hs : ∀ i ∈ A, energy (deltaF {i} f) ≤ 8 * ε) :
    energy f ≤ 17 * ε := by
  have v := vol_pos n
  have b (s : Cube n) (t : s.card = k) :
      ∑ u : Cube n, 2 * coeff (deltaF (u ∩ A) f) s ^ 2 = volume n * coeff f s ^ 2 := by
    simp only [energy_delta_eq,← sum_mul,sum_sub_distrib,shifted_mean s A (hv s t),
      sum_const,card_univ,nsmul_eq_mul,cube_size,mul_one,sub_zero]
  have c : volume n * weight f k ≤ volume n * (16 * ε) := by
    rw [weight,mul_sum]
    calc
      _ = ∑ s : Cube n with s.card = k, ∑ u : Cube n, 2 * coeff (deltaF (u ∩ A) f) s ^ 2 :=
        sum_congr rfl fun s hs' => (b s (mem_filter.mp hs').2).symm
      _ = ∑ u : Cube n, 2 * weight (deltaF (u ∩ A) f) k := by
        rw [sum_comm]
        simp only [weight,mul_sum]
      _ ≤ ∑ _ : Cube n, 16 * ε := by
        apply sum_le_sum
        intro u _
        have t := energy_propagate hk h he hε A hs (u ∩ A) inter_subset_right
        linarith [weight_le (deltaF (u ∩ A) f) k]
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,cube_size]
  linarith [(mul_le_mul_iff_right₀ v).mp c,weight_tail f k]

theorem walsh_singleton (s : Cube n) (i : Fin n) :
    walsh s {i} = if i ∈ s then -1 else 1 := by
  rw [walsh_symm s {i}]
  simp only [walsh,prod_singleton,signAt]

theorem coeff_der (i : Fin n) (f : Cube n → ℝ) (s : Cube n) :
    coeff (deltaF {i} f) s = if i ∈ s then coeff f s else 0 :=
  deriv_coeff i f s

theorem double_small {k : ℕ} {ε : ℝ} {f : Cube n → ℝ}
    (he : tail f k ≤ ε) {i j : Fin n} (hs : #({i,j} : Cube n) = k)
    (hc : coeff f {i,j} ^ 2 ≤ ε) :
    energy (deltaF {j} (deltaF {i} f)) ≤ 2 * ε := by
  have a := (tail_delta {j} (deltaF {i} f) k).trans ((tail_delta {i} f k).trans he)
  have t : weight (deltaF {j} (deltaF {i} f)) k = coeff f {i,j} ^ 2 := by
    rw [weight,sum_eq_single {i,j}]
    · simp [coeff_der]
    · intro s h ne
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · have g : ({i,j} : Cube n) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
        exact (ne (eq_of_subset_of_card_le g (le_of_eq ((mem_filter.mp h).2.trans hs.symm))).symm).elim
      all_goals simp [coeff_der,hi,hj]
    · simp [hs]
  linarith [weight_tail (deltaF {j} (deltaF {i} f)) k]

theorem concentrated_grid {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : Grid 2 f) (he : tail f k ≤ ε) (hε : ε ≤ 1/1000000000)
    (hc : ∀ s : Cube n, s.card = k → coeff f s ^ 2 ≤ ε) :
    energy f ≤ 17 * ε := by
  have ep : 0 ≤ ε := le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) he
  apply energy_recover (by omega) h.twice he hε univ
  · intro s hs
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨i,mem_univ i,hi⟩
  intro i _
  apply small_energy (by omega) (h.delta {i}).twice ((tail_delta _ _ _).trans he)
  rcases hk with rfl|rfl
  · have d := double_small he (i := i) (j := i) (by simp) (hc _ (by simp))
    have e : deltaF {i} (deltaF {i} f) = deltaF {i} f := by
      funext x
      simp only [deltaF,show x ∆ {i} ∆ {i} = x from toggle_toggle i x]
      ring
    rw [e] at d
    linarith
  · have t : energy (deltaF {i} f) ≤ 17 * ε := by
      apply energy_recover (by decide : 2 ≤ 2) (h.delta _) ((tail_delta _ _ _).trans he)
        hε (univ.erase i)
      · intro s hs
        obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
        by_cases hi : a = i
        · subst a
          exact ⟨b,by simp [hab.symm],by simp⟩
        · exact ⟨a,by simp [hi],by simp⟩
      intro j hj
      have ne := (mem_erase.mp hj).1.symm
      have a : #({i,j} : Cube n) = 2 := by simp [ne]
      linarith [double_small he a (hc _ a)]
    linarith

def Pal (a : ℝ) := a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 1/2 ∨ a = -(1/2)

def Tri (a : ℝ) := a = 0 ∨ a = 1 ∨ a = -1

theorem delta_tri {f : Cube n → ℝ} (h : BooleanFn f) (u x) :
    Tri (deltaF u f x) := by
  rcases h x with e|e <;> rcases h (x ∆ u) with b|b <;> norm_num [Tri,deltaF,e,b]

theorem delta_pal {f : Cube n → ℝ} (h : BooleanFn f) (u v x) :
    Pal (deltaF v (deltaF u f) x) := by
  change Pal ((deltaF u f x - deltaF u f (x ∆ v))/2)
  rcases delta_tri h u x with e|e|e <;> rcases delta_tri h u (x ∆ v) with b|b|b <;>
    norm_num [Pal,e,b]

theorem pal_char {a : ℝ} (h : Pal a) (s x : Cube n) : Pal (a * walsh s x) := by
  rcases walsh_pm s x with w|w <;> rcases h with e|e|e|e|e <;> norm_num [Pal,e,w]

theorem pair_shape {k : ℕ} (hk : k = 1 ∨ k = 2) (s : Cube n) (hs : s.card = k) :
    ∃ i j : Fin n, s = {i,j} := by
  rcases hk with rfl|rfl
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    exact ⟨i,i,by simp⟩
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hs
    exact ⟨i,j,rfl⟩

theorem rounded_coeff {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : BooleanFn f) (he : tail f k ≤ ε) (s : Cube n) (hs : s.card = k) :
    ∃ a : ℝ, Pal a ∧ (coeff f s - a)^2 ≤ ε := by
  obtain ⟨i,j,rfl⟩ := pair_shape hk s hs
  let g := deltaF {j} (deltaF {i} f)
  have hg (x) : poly (coeff g) (LV n k) x = coeff f {i,j} * walsh {i,j} x := by
    rw [poly,sum_eq_single {i,j}]
    · simp [g,coeff_der]
    · intro s h' ne
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · have l : ({i,j} : Cube n) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
        exact (ne (eq_of_subset_of_card_le l
          (le_of_eq ((mem_filter.mp h').2.trans hs.symm))).symm).elim
      all_goals simp [g,coeff_der,hi,hj]
    · simp [LV,hs]
  have m : energy (g - poly (coeff g) (LV n k)) ≤ ε := by
    rw [energy_tail]
    exact (tail_delta _ _ _).trans ((tail_delta _ _ _).trans he)
  rw [energy_eq,div_le_iff₀ (vol_pos n),mul_comm ε,← cube_size,← nsmul_eq_mul,
    ← card_univ,← sum_const] at m
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty m
  refine ⟨g x * walsh {i,j} x,pal_char (delta_pal h _ _ x) _ _,?_⟩
  rw [Pi.sub_apply,hg] at hx
  rcases walsh_pm ({i,j} : Cube n) x with e|e <;> rw [e] at hx ⊢ <;> linarith

theorem grid_poly (a : Cube n → ℝ) (U : Fam n) (ha : ∀ s ∈ U, Pal (a s)) :
    Grid 2 (poly a U) := by
  intro x
  have he (s : Cube n) (hs : s ∈ U) : ∃ z : ℤ, a s * walsh s x * 2 = z := by
    rcases pal_char (ha s hs) s x with h|h|h|h|h
    · exact ⟨0,by rw [h]; norm_num⟩
    · exact ⟨2,by rw [h]; norm_num⟩
    · exact ⟨-2,by rw [h]; norm_num⟩
    · exact ⟨1,by rw [h]; norm_num⟩
    · exact ⟨-1,by rw [h]; norm_num⟩
  choose! z hz using he
  exact ⟨∑ s ∈ U, z s,by rw [poly,sum_mul,Int.cast_sum]; exact sum_congr rfl hz⟩

theorem grid_bool {f : Cube n → ℝ} (h : BooleanFn f) : Grid 2 f := by
  intro x
  rcases h x with e|e
  · exact ⟨2,by norm_num [e]⟩
  · exact ⟨-2,by norm_num [e]⟩

theorem lattice_approx {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : BooleanFn f) (he : tail f k ≤ ε) (hε : ε ≤ 1/1000000000) :
    ∃ (a : Cube n → ℝ) (V : Fam n),
      (∀ s ∈ V, s.card = k ∧ Pal (a s) ∧ a s ≠ 0) ∧
      energy (f - poly a V) ≤ 17 * ε := by
  choose! a ha using rounded_coeff hk h he
  let V := (LV n k).filter (fun s => a s ≠ 0)
  have hV (s) (hs : s ∈ V) : s.card = k ∧ Pal (a s) ∧ a s ≠ 0 := by
    have e := (mem_filter.mp (mem_filter.mp hs).1).2
    exact ⟨e,(ha s e).1,(mem_filter.mp hs).2⟩
  refine ⟨a,V,hV,concentrated_grid hk ((grid_bool h).sub
    (grid_poly a V (fun s hs => (hV s hs).2.1))) ?_ hε ?_⟩
  · apply le_trans _ he
    apply sum_le_sum
    intro s hs
    have e : s ∉ V := fun e => (mem_filter.mp hs).2 (hV s e).1
    simp [coeff_sub,coeff_poly,e]
  · intro s hs
    have e : coeff (poly a V) s = a s := by
      by_cases b : a s = 0 <;> simp [coeff_poly,V,LV,hs,b]
    rw [coeff_sub,e]
    exact (ha s hs).2

theorem energy_close (f g : Cube n → ℝ) :
    energy f ≤ (9/8)*energy g + 9 * energy (f-g) := by
  simp only [energy,coeff_sub,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  nlinarith [sq_nonneg (8*coeff f s - 9*coeff g s)]

theorem mass_poly (a : Cube n → ℝ) (V : Fam n) :
    energy (poly a V) = mass a V := by
  simp only [energy,coeff_poly,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter]
  rw [show univ.filter (fun x => x ∈ V) = V by ext; simp]
  rfl

theorem near_one {f : Cube n → ℝ} (h : BooleanFn f) {g : Cube n → ℝ}
    (e : energy (f-g) ≤ 17 * (1/1000000000)) :
    3/4 < energy g ∧ energy g < 5/4 := by
  have t : energy (g-f) = energy (f-g) := by
    simp only [energy,coeff_sub]
    exact sum_congr rfl fun _ _ => by ring
  have a : energy f = 1 := parsevalB h
  constructor <;> linarith [energy_close f g,energy_close g f]

theorem palette_size {a : Cube n → ℝ} {V : Fam n}
    (hv : ∀ s ∈ V, Pal (a s) ∧ a s ≠ 0)
    (hm : 3/4 < mass a V ∧ mass a V < 5/4) :
    (∃ s, V = {s} ∧ (a s = 1 ∨ a s = -1)) ∨
    (V.card = 4 ∧ ∀ s ∈ V, 2 * a s = 1 ∨ 2 * a s = -1) := by
  by_cases b : ∃ s ∈ V, a s = 1 ∨ a s = -1
  · obtain ⟨s,hs,h⟩ := b
    refine Or.inl ⟨s,eq_singleton_iff_unique_mem.mpr ⟨hs,?_⟩,h⟩
    intro t ht
    by_contra ne
    have u : a t ^ 2 + a s ^ 2 ≤ mass a V := by
      rw [← sum_pair (f := fun x => a x ^ 2) ne]
      exact sum_le_sum_of_subset_of_nonneg (insert_subset ht (singleton_subset_iff.mpr hs))
        (fun _ _ _ => sq_nonneg _)
    have h₁ : a s ^ 2 = 1 := by rcases h with e|e <;> norm_num [e]
    have h₂ : 1/4 ≤ a t ^ 2 := by
      obtain ⟨ha,hne⟩ := hv t ht
      rcases ha with e|e|e|e|e
      · exact (hne e).elim
      all_goals norm_num [e]
    linarith [hm.2]
  · push Not at b
    have e : ∀ s ∈ V, 2 * a s = 1 ∨ 2 * a s = -1 := by
      intro s hs
      obtain ⟨ha,hne⟩ := hv s hs
      obtain ⟨p,q⟩ := b s hs
      rcases ha with h|h|h|h|h <;> first | contradiction | norm_num [h]
    have t : mass a V = V.card * (1/4:ℝ) := by
      rw [mass,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro s hs
      rcases e s hs with h|h <;> nlinarith
    have lo : 3 < V.card := by exact_mod_cast (show (3:ℝ) < V.card by linarith [hm.1])
    have hi : V.card < 5 := by exact_mod_cast (show (V.card:ℝ) < 5 by linarith [hm.2])
    exact Or.inr ⟨by omega,e⟩

theorem good_shift {f g : Cube n → ℝ} (e : energy (f-g) ≤ 17 * (1/1000000000))
    (u : Cube n) :
    ∃ x, (f x - g x)^2 < 1 ∧ (f (x ∆ u) - g (x ∆ u))^2 < 1 := by
  have inv : Function.Involutive (fun x : Cube n => x ∆ u) := by intro x; simp
  let r := fun x => (f x - g x)^2
  have t : ∑ x, r (x ∆ u) = ∑ x, r x := Equiv.sum_comp (inv.toPerm _) r
  rw [energy_eq,div_le_iff₀ (vol_pos n)] at e
  change ∑ x, r x ≤ _ at e
  by_contra! q
  have c : ∑ _ : Cube n, (1:ℝ) ≤ ∑ x, (r x + r (x ∆ u)) := by
    apply sum_le_sum
    intro x _
    by_cases b : r x < 1
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (q x b)
    · exact le_add_of_le_of_nonneg (not_lt.mp b) (sq_nonneg _)
  rw [sum_const,card_univ,nsmul_eq_mul,cube_size,mul_one,sum_add_distrib,t] at c
  linarith [vol_pos n]

def PM (a : ℝ) := a = 1 ∨ a = -1

theorem PM.mul {a b : ℝ} (ha : PM a) (hb : PM b) : PM (a*b) := by
  rcases ha with h|h <;> rcases hb with e|e <;> norm_num [PM,h,e]

theorem PM.nezero {a : ℝ} (h : PM a) : a ≠ 0 := by
  rcases h with h|h <;> norm_num [h]

theorem four_prod {a b c d z : ℝ} (ha : PM a) (hb : PM b) (hc : PM c) (hd : PM d)
    (hz : PM z) (h : (z - (a + b + c + d)/2)^2 < 1) : a*b*c*d = -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases hz with rfl|rfl <;> first | (norm_num; done) | norm_num at h

theorem cycle_product {f : Cube n → ℝ} (hf : BooleanFn f)
    {A B C D : Cube n} {a b c d : ℝ} (ha : PM a) (hb : PM b) (hc : PM c) (hd : PM d)
    (e : energy (f - fun x => (a * walsh A x + b * walsh B x +
      c * walsh C x + d * walsh D x)/2) ≤ 17 * (1/1000000000)) :
    a*b*c*d = -1 ∧ ∀ u, walsh A u * walsh B u * walsh C u * walsh D u = 1 := by
  let g := fun x => (a * walsh A x + b * walsh B x + c * walsh C x + d * walsh D x)/2
  let r := fun x => a * walsh A x * (b * walsh B x) * (c * walsh C x) * (d * walsh D x)
  have prod (x) (hx : (f x - g x)^2 < 1) : r x = -1 :=
    four_prod (ha.mul (walsh_pm A x)) (hb.mul (walsh_pm B x)) (hc.mul (walsh_pm C x))
      (hd.mul (walsh_pm D x)) (hf x) hx
  have w (u) : walsh A u * walsh B u * walsh C u * walsh D u = 1 := by
    obtain ⟨x,hx,hu⟩ := good_shift e u
    have eq : r (x ∆ u) = r x * (walsh A u * walsh B u * walsh C u * walsh D u) := by
      simp only [r,walsh_shift]
      ring
    rw [prod _ hu,prod _ hx] at eq
    linarith
  refine ⟨?_,w⟩
  obtain ⟨x,hx,_⟩ := good_shift e ∅
  have hx' := prod _ hx
  calc
    _ = a*b*c*d * (walsh A x * walsh B x * walsh C x * walsh D x) := by rw [w,mul_one]
    _ = r x := by unfold r; ring
    _ = _ := hx'

def Major (k : ℕ) (g : Cube n → ℝ) := ∃ s : Cube n, s.card = k ∧
    (g = walsh s ∨ g = -walsh s)

def FourCycle (g : Cube n → ℝ) := ∃ (i j k l : Fin n) (r : ℝ),
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ PM r ∧
    ∀ x, g x = r * (walsh {i,j} x + walsh {j,k} x + walsh {k,l} x - walsh {i,l} x)/2

def KSClass (g : Cube n → ℝ) := Major 2 g ∨ FourCycle g

theorem pair_of_mem {s : Cube n} (hs : s.card = 2) {i} (hi : i ∈ s) :
    ∃ j, i ≠ j ∧ s = {i,j} := by
  obtain ⟨j,k,h,rfl⟩ := card_eq_two.mp hs
  rcases mem_insert.mp hi with rfl|hk
  · exact ⟨k,h,rfl⟩
  · rw [mem_singleton.mp hk]
    exact ⟨j,h.symm,pair_comm _ _⟩

theorem cycle_last {i j k l : Fin n} {C : Cube n}
    (hij : i ≠ j) (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l) (hik : i ≠ k)
    (hc : C.card = 2)
    (w : ∀ u, walsh {i,j} u * walsh {j,k} u * walsh C u * walsh {i,l} u = 1) :
    k ≠ l ∧ C = {k,l} := by
  have eq : C = ({k} : Cube n) ∆ {l} := by
    ext m
    have hm := w {m}
    simp only [walsh_singleton] at hm
    by_cases a : m = i
    · subst m
      by_cases e : i ∈ C <;> norm_num [mem_symmDiff,hij,hik,hil,e] at *
    by_cases b : m = j
    · subst m
      by_cases e : j ∈ C <;> norm_num [mem_symmDiff,hij.symm,hjk,hjl,e] at *
    simp only [mem_insert,mem_singleton,a,b,false_or,ite_false] at hm
    simp only [mem_symmDiff,mem_singleton]
    split_ifs at hm <;> first | (norm_num at hm; done) | tauto
  have ne : k ≠ l := by
    intro t
    rw [eq,t] at hc
    simp at hc
  refine ⟨ne,eq.trans ?_⟩
  ext m
  by_cases t : m = k
  · simp [t,ne,mem_symmDiff]
  · simp [t,mem_symmDiff]

theorem path_case {A B C : Cube n} {g : Cube n → ℝ} {r : ℝ} {i l : Fin n}
    (hr : PM r) (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2)
    (hab : A ≠ B) (had : A ≠ {i,l}) (hil : i ≠ l) (hi : i ∈ A)
    (w : ∀ u, walsh A u * walsh B u * walsh C u * walsh {i,l} u = 1)
    (hg : ∀ x, g x = r * (walsh A x + walsh B x + walsh C x - walsh {i,l} x)/2)
    (e : ∀ j, A = {i,j} → j ∈ B) : FourCycle g := by
  obtain ⟨j,hij,rfl⟩ := pair_of_mem ha hi
  have hjl : j ≠ l := by intro h; exact had (by rw [h])
  obtain ⟨k,hjk,rfl⟩ := pair_of_mem hb (e j rfl)
  have hik : i ≠ k := by intro h; exact hab (by rw [h,pair_comm])
  obtain ⟨hkl,rfl⟩ := cycle_last hij hjk hil hjl hik hc w
  exact ⟨i,j,k,l,r,hij,hik,hil,hjk,hjl,hkl,hr,hg⟩

theorem cycle_start {A B C : Cube n} {g : Cube n → ℝ} {r : ℝ} {i l : Fin n}
    (hr : PM r) (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2)
    (hab : A ≠ B) (hac : A ≠ C) (had : A ≠ {i,l}) (hil : i ≠ l) (hi : i ∈ A)
    (w : ∀ u, walsh A u * walsh B u * walsh C u * walsh {i,l} u = 1)
    (hg : ∀ x, g x = r * (walsh A x + walsh B x + walsh C x - walsh {i,l} x)/2) :
    FourCycle g := by
  by_cases e : ∀ j, A = {i,j} → j ∈ B
  · exact path_case hr ha hb hc hab had hil hi w hg e
  push Not at e
  obtain ⟨j,rfl,hj⟩ := e
  have hji : j ≠ i := by intro e; subst j; simp at ha
  have hjl : j ≠ l := fun e => had (by rw [e])
  have jc : j ∈ C := by
    by_contra h
    have q := w {j}
    norm_num [walsh_singleton,hji,hjl,h,hj] at q
  apply path_case hr ha hc hb hac had hil hi
  · intro u
    rw [mul_right_comm (walsh _ _) (walsh C _),w]
  · intro x
    rw [add_right_comm (walsh _ _) (walsh C _),hg]
  intro t et
  have ne : j ∈ ({i,t} : Cube n) := et ▸ mem_insert_of_mem (mem_singleton_self j)
  rw [show t = j by simpa [hji,eq_comm] using ne]
  exact jc

theorem three_edges {A B C D : Cube n} {g : Cube n → ℝ} {r : ℝ}
    (hr : PM r) (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2) (hd : D.card = 2)
    (hab : A ≠ B) (hac : A ≠ C) (had : A ≠ D) (hbc : B ≠ C) (hbd : B ≠ D) (hcd : C ≠ D)
    (w : ∀ u, walsh A u * walsh B u * walsh C u * walsh D u = 1)
    (hg : ∀ x, g x = r * (walsh A x + walsh B x + walsh C x - walsh D x)/2) :
    FourCycle g := by
  obtain ⟨i,l,hil,rfl⟩ := card_eq_two.mp hd
  by_cases a : i ∈ A
  · exact cycle_start hr ha hb hc hab hac had hil a w hg
  by_cases b : i ∈ B
  · apply cycle_start hr hb ha hc hab.symm hbc hbd hil b
    · intro u
      rw [mul_comm (walsh B _) (walsh A _),w]
    · intro x
      rw [add_comm (walsh B _) (walsh A _),hg]
  have c : i ∈ C := by
    by_contra h
    have q := w {i}
    norm_num [walsh_singleton,a,b,h] at q
  apply cycle_start hr hc ha hb hac.symm hbc.symm hcd hil c
  · intro u
    rw [mul_assoc (walsh C _),mul_comm (walsh C _),w]
  · intro x
    rw [add_assoc (walsh C _),add_comm (walsh C _),hg]

theorem signs_four {a b c d : ℝ} (ha : PM a) (hb : PM b) (hc : PM c) (hd : PM d)
    (e : a*b*c*d = -1) :
    (b = a ∧ c = a ∧ d = -a) ∨ (b = a ∧ d = a ∧ c = -a) ∨
    (c = a ∧ d = a ∧ b = -a) ∨ (c = b ∧ d = b ∧ a = -b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> first | (norm_num; done) | norm_num at e

theorem four_case {k : ℕ} (hk : k = 1 ∨ k = 2) {A B C D : Cube n} {g : Cube n → ℝ}
    {a b c d : ℝ} (ha : PM a) (hb : PM b) (hc : PM c) (hd : PM d)
    (ha2 : A.card = k) (hb2 : B.card = k) (hc2 : C.card = k) (hd2 : D.card = k)
    (hab : A ≠ B) (hac : A ≠ C) (had : A ≠ D) (hbc : B ≠ C) (hbd : B ≠ D) (hcd : C ≠ D)
    (h : a*b*c*d = -1)
    (w : ∀ u, walsh A u * walsh B u * walsh C u * walsh D u = 1)
    (hg : ∀ x, g x = (a * walsh A x + b * walsh B x + c * walsh C x + d * walsh D x)/2) :
    k = 2 ∧ FourCycle g := by
  have kt : k = 2 := by
    rcases hk with rfl|rfl
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ha2
      have no (s : Cube n) (hs : s.card = 1) (hn : {i} ≠ s) : i ∉ s := by
        obtain ⟨j,rfl⟩ := card_eq_one.mp hs
        simpa using hn
      have q := w {i}
      norm_num [walsh_singleton,no B hb2 hab,no C hc2 hac,no D hd2 had] at q
    · rfl
  rw [kt] at ha2 hb2 hc2 hd2 ⊢
  refine ⟨rfl,?_⟩
  rcases signs_four ha hb hc hd h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · apply three_edges ha ha2 hb2 hc2 hd2 hab hac had hbc hbd hcd
    · intro u
      linear_combination w u
    · intro x
      rw [hg,h₁,h₂,h₃]
      ring
  · apply three_edges ha ha2 hb2 hd2 hc2 hab had hac hbd hbc hcd.symm
    · intro u
      linear_combination w u
    · intro x
      rw [hg,h₁,h₂,h₃]
      ring
  · apply three_edges ha ha2 hc2 hd2 hb2 hac had hab hcd hbc.symm hbd.symm
    · intro u
      linear_combination w u
    · intro x
      rw [hg,h₁,h₂,h₃]
      ring
  · apply three_edges hb hb2 hc2 hd2 ha2 hbc hbd hab.symm hcd hac.symm had.symm
    · intro u
      linear_combination w u
    · intro x
      rw [hg,h₁,h₂,h₃]
      ring

theorem stability {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : BooleanFn f) (he : tail f k ≤ ε) (hε : ε ≤ 1/1000000000) :
    ∃ g, (Major k g ∨ (k = 2 ∧ FourCycle g)) ∧ energy (f-g) ≤ 17 * ε := by
  obtain ⟨a,V,hv,b⟩ := lattice_approx hk h he hε
  have b' : energy (f-poly a V) ≤ 17 * (1/1000000000) := by linarith
  have q := near_one h b'
  rw [mass_poly] at q
  refine ⟨poly a V,?_,b⟩
  rcases palette_size (fun s hs => (hv s hs).2) q with ⟨s,hs,hm⟩|⟨hc,hc'⟩
  · subst V
    refine Or.inl ⟨s,(hv s (mem_singleton_self s)).1,?_⟩
    rcases hm with r|r
    · left; ext; simp [poly,r]
    · right; ext; simp [poly,r]
  · right
    obtain ⟨A,B,C,D,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hc
    have e : poly a {A,B,C,D} = fun x => (2*a A * walsh A x + 2*a B * walsh B x +
        2*a C * walsh C x + 2*a D * walsh D x)/2 := by
      funext x
      simp [poly,hab,hac,had,hbc,hbd,hcd]
      ring
    have ha := hc' A (by simp)
    have hb := hc' B (by simp)
    have hc := hc' C (by simp)
    have hd := hc' D (by simp)
    rw [e] at b'
    obtain ⟨t,w⟩ := cycle_product h ha hb hc hd b'
    exact four_case hk ha hb hc hd (hv A (by simp)).1 (hv B (by simp)).1
      (hv C (by simp)).1 (hv D (by simp)).1 hab hac had hbc hbd hcd t w (congrFun e)

noncomputable def Distance (f g : Cube n → ℝ) : ℝ := (1 - (∑ x, f x * g x) / volume n) / 2

theorem distance_energy {f g : Cube n → ℝ} (hf : BooleanFn f) (hg : BooleanFn g) :
    energy (f-g) = 4 * Distance f g := by
  rw [energy_sub,show energy f = 1 from parsevalB hf,show energy g = 1 from parsevalB hg,
    Distance]
  ring

theorem distance_le {f g : Cube n → ℝ} (hf : BooleanFn f) (hg : BooleanFn g) :
    Distance f g ≤ 1 := by
  have e : ∑ _ : Cube n, (-1:ℝ) ≤ ∑ x, f x * g x := by
    apply sum_le_sum
    intro x _
    rcases hf x with a|a <;> rcases hg x with b|b <;> norm_num [a,b]
  rw [sum_const,card_univ,nsmul_eq_mul,cube_size] at e
  have t : -1 ≤ (∑ x, f x * g x) / volume n := by
    rw [le_div_iff₀ (vol_pos n)]
    linarith
  unfold Distance
  linarith

theorem walsh_mean (s : Cube n) (h : s ≠ ∅) : ∑ x, walsh s x = 0 := by
  simpa only [show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh],mul_one,
    ite_eq_right h] using ortho s ∅

theorem Major.ok {k : ℕ} {g : Cube n → ℝ} (h : Major k g) (hk : 0 < k) :
    BooleanFn g ∧ ∑ x, g x = 0 := by
  obtain ⟨s,hs,hg⟩ := h
  have e := walsh_mean s (by intro p; simp [p] at hs; omega)
  rcases hg with rfl|rfl
  · exact ⟨walsh_pm s,e⟩
  · refine ⟨?_,by simp [e]⟩
    intro x
    rcases walsh_pm s x with t|t <;> simp [t]

theorem cycle_ok {u v w z r : ℝ} (hu : PM u) (hv : PM v) (hw : PM w)
    (hz : PM z) (hr : PM r) :
    PM (r * (u*v + v*w + w*z - u*z)/2) := by
  rw [mul_div_assoc]
  apply hr.mul
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
    rcases hz with rfl|rfl <;> norm_num [PM]

theorem FourCycle.ok {g : Cube n → ℝ} (h : FourCycle g) :
    BooleanFn g ∧ ∑ x, g x = 0 := by
  obtain ⟨i,j,k,l,r,hij,_,hil,hjk,_,hkl,hr,hg⟩ := h
  constructor
  · intro x
    have e (a b : Fin n) (hab : a ≠ b) :
        walsh {a,b} x = walsh {a} x * walsh {b} x := by simp [walsh,hab]
    rw [hg,e i j hij,e j k hjk,e k l hkl,e i l hil]
    exact cycle_ok (walsh_pm _ _) (walsh_pm _ _) (walsh_pm _ _) (walsh_pm _ _) hr
  · have z (a b : Fin n) := walsh_mean ({a,b} : Cube n) (by simp)
    simp only [hg,← sum_div,← mul_sum,sum_sub_distrib,sum_add_distrib,z]
    ring

theorem tail_of_weight {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (h : BooleanFn f)
    (hw : 1 - ε ≤ weight f k) : tail f k ≤ ε := by
  have e : energy f = 1 := parsevalB h
  linarith [weight_tail f k]

theorem stable_distance {k : ℕ} {ε : ℝ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : BooleanFn f) (hw : 1 - ε ≤ weight f k) (he : 0 < ε)
    (existence : ∃ g : Cube n → ℝ, Major k g) :
    ∃ g, (Major k g ∨ (k = 2 ∧ FourCycle g)) ∧ Distance f g < 1000000000 * ε := by
  by_cases hε : ε ≤ 1/1000000000
  · obtain ⟨g,t,hg⟩ := stability hk h (tail_of_weight h hw) hε
    have gb : BooleanFn g := t.elim (fun q => (q.ok (by omega)).1) (fun q => q.2.ok.1)
    rw [distance_energy h gb] at hg
    exact ⟨g,t,by linarith⟩
  · obtain ⟨g,m⟩ := existence
    exact ⟨g,Or.inl m,by linarith [distance_le h (m.ok (by omega)).1]⟩

def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : Cube n → ℝ), BooleanFn f →
    ∀ δ : ℝ, 0 < δ → 1-δ ≤ weight f 1 → ∃ i : Fin n,
      Distance f (walsh {i}) < C*δ ∨ Distance f (-walsh {i}) < C*δ

theorem prove_claim_6 : claim_6 := by
  refine ⟨1000000000,by norm_num,?_⟩
  intro n hn f h δ hp hw
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨g,t,hg⟩ := stable_distance (Or.inl rfl) h hw hp
    ⟨walsh {i},{i},card_singleton _,Or.inl rfl⟩
  obtain ⟨s,hs,hsg⟩ := t.resolve_right (by simp)
  obtain ⟨j,rfl⟩ := card_eq_one.mp hs
  refine ⟨j,?_⟩
  rcases hsg with rfl|rfl
  · exact Or.inl hg
  · exact Or.inr hg

def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    ∀ δ : ℝ, 0 < δ → 1-δ ≤ weight f 2 → ∃ g, KSClass g ∧ Distance f g < C*δ

theorem refute_claim_7 : ¬ claim_7 := by
  rintro ⟨C,_,h⟩
  obtain ⟨g,hg,_⟩ := h 1 (fun _ => 1) (fun _ => Or.inl rfl) 1 (by norm_num)
    (by rw [sub_self]; exact sum_nonneg fun _ _ => sq_nonneg _)
  rcases hg with ⟨s,hs,_⟩ | ⟨i,j,_,_,_,ne,_⟩
  · have : s.card ≤ 1 := by simpa using card_le_univ s
    omega
  · exact ne (Subsingleton.elim i j)

theorem kindler_safra (hn : 2 ≤ n) (f : Cube n → ℝ) (h : BooleanFn f)
    (δ : ℝ) (hp : 0 < δ) (hw : 1 - δ ≤ weight f 2) :
    ∃ g, KSClass g ∧ Distance f g < 1000000000 * δ := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have ne : i ≠ j := by simp [i,j]
  obtain ⟨g,t,hg⟩ := stable_distance (Or.inr rfl) h hw hp
    ⟨walsh {i,j},{i,j},card_pair ne,Or.inl rfl⟩
  exact ⟨g,t.imp_right And.right,hg⟩

theorem bias_bound {f g : Cube n → ℝ} (hf : BooleanFn f) (hg : BooleanFn g)
    (hb : ∑ x, g x = 0) : -2 * coeff f ∅ ≤ energy (f-g) := by
  have e : ∑ x, 2 * (g x - f x) ≤ ∑ x, (f x - g x)^2 := by
    apply sum_le_sum
    intro x _
    rcases hf x with a|a <;> rcases hg x with b|b <;> norm_num [a,b]
  rw [← mul_sum,sum_sub_distrib,hb] at e
  simp only [coeff,energy_eq,Pi.sub_apply,show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh],
    mul_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (vol_pos n).le

theorem low_weight_bias {k : ℕ} {f : Cube n → ℝ} (hk : k = 1 ∨ k = 2)
    (h : BooleanFn f) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000000)
    (hmean : coeff f ∅ = -t) (hw : 1 - 11*t^2 ≤ weight f k) : False := by
  have a : 11*t^2 ≤ 1/1000000000 := by nlinarith
  obtain ⟨g,hg,he⟩ := stability hk h (tail_of_weight h hw) a
  have e : BooleanFn g ∧ ∑ x, g x = 0 :=
    hg.elim (fun h => h.ok (by omega)) (fun h => h.2.ok)
  have l := bias_bound h e.1 e.2
  rw [hmean] at l
  nlinarith [mul_le_mul_of_nonneg_right ht' ht.le]

theorem first_sum_sq {f : Cube n → ℝ} (ha : ∀ i, 0 < coeff f {i}) :
    weight f 1 ≤ (∑ i, coeff f {i}) ^ 2 := by
  rw [weight_one,sq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => coeff f {j})
    (fun j _ => (ha j).le) hi) (ha i).le

theorem near_half {f : Cube n → ℝ} (h : BooleanFn f)
    (ha : ∀ i, 0 < coeff f {i}) (hu : influence f + ∑ i, coeff f {i} ≤ 2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000000) (hm : coeff f ∅ = -t) :
    False := by
  let s := ∑ i, coeff f {i}
  have b : weight f 1 ≤ s^2 := first_sum_sq ha
  have c : s ≤ weight f 1 + 2*t^2 := by
    have m := influence_two h
    rw [hm] at m
    unfold s
    linarith
  by_cases p : s ≤ 1/2
  · have hs : 0 ≤ s := sum_nonneg fun i _ => (ha i).le
    have l : s ≤ 4*t^2 := by nlinarith
    have m := influence_three h
    rw [hm] at m
    apply low_weight_bias (Or.inr rfl) h ht ht' hm
    change influence f + s ≤ 2 at hu
    nlinarith
  · apply low_weight_bias (Or.inl rfl) h ht ht' hm
    by_cases z : s ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr (not_le.mp p).le) (sub_nonneg.mpr z)]
    · linarith [sq_nonneg t]

def claim_3 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : Fam n,
    G ⊂ univ → UC G → (1/2 - c)*volume n ≤ G.card → Abundant G

theorem refute_claim_3 : ¬claim_3 := by
  rintro ⟨c,hc,h⟩
  obtain ⟨i,hi⟩ := h 1 (by decide) {∅} (by decide) (by simp [UC])
    (by norm_num [volume]; linarith)
  simp [freq,filter_singleton] at hi

theorem gap_upper (hn : 1 ≤ n) {G : Fam n} (hg : UC G) :
    influence (encode G) + ∑ i, coeff (encode G) {i} ≤ 2 := by
  rw [gap_influence (one_gap hg),div_le_iff₀ (vol_pos n)]
  have h : ((shadowUp G \ G).card : ℝ) ≤ 2^(n-1) := by exact_mod_cast prove_claim_2 n hn G hg
  rw [volume,show (2:ℝ)^n = 2*2^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn]]
  linarith

theorem abundance_beyond (hn : 1 ≤ n) {G : Fam n} (hg : UC G) (he : G ≠ {∅})
    (hc : (1/2 - 1/2000000)*volume n ≤ G.card) : Abundant G := by
  by_cases hd : n = 1
  · subst n
    exact small_dimension G he
  by_cases a : volume n ≤ 2 * G.card
  · exact many_one_gap (by omega) (one_gap hg) a
  by_contra h
  let t := (volume n - 2 * G.card) / volume n
  have ht : 0 < t := div_pos (sub_pos.mpr (not_le.mp a)) (vol_pos n)
  have ht' : t ≤ 1/1000000 := by
    unfold t
    rw [div_le_iff₀ (vol_pos n)]
    linarith
  apply near_half (encode_bool G) (positive_singles h) (gap_upper hn hg) ht ht'
  rw [mean_encode]
  unfold t
  ring

def Rare (F : Fam n) := ∃ i : Fin n, 2 * freq F i ≤ F.card

theorem compl_rare (F : Fam n) : Abundant Fᶜ ↔ Rare F := by
  have e : encode Fᶜ = -encode F := by
    ext x
    by_cases h : x ∈ F <;> simp [encode,h]
  apply exists_congr
  intro i
  have a : coeff (encode Fᶜ) {i} = -coeff (encode F) {i} := by
    rw [e]
    simp [coeff,neg_div]
  rw [single_encode,single_encode,← neg_div,div_left_inj₀ (vol_pos n).ne'] at a
  have u : ((Fᶜ.card : ℝ) ≤ 2 * freq Fᶜ i) ↔ 2 * (freq F i : ℝ) ≤ F.card := by
    constructor <;> intro h <;> linarith
  exact_mod_cast u

theorem rare_beyond (hn : 2 ≤ n) {F : Fam n} (h : SimplyRooted F)
    (hc : (F.card : ℝ) ≤ (1/2 + 1/2000000)*volume n) : Rare F := by
  apply (compl_rare F).mp
  have m : (1/2 - 1/2000000)*volume n ≤ Fᶜ.card := by linarith [card_split F]
  apply abundance_beyond (by omega) (dual_back h) _ m
  intro e
  rw [e,card_singleton,Nat.cast_one] at m
  have t : 4 ≤ volume n := by
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hn)
  linarith

def linkCount (V W : Fam n) (i : Fin n) :=
  (V.filter (fun x => toggle i x ∈ W)).card

def internal (V : Fam n) := ∑ i, linkCount V V i

theorem link_rev (V W : Fam n) (i : Fin n) :
    linkCount V W i = linkCount W V i := by
  have d (A B : Fam n) : linkCount A B i ≤ linkCount B A i := by
    apply card_le_card_of_injOn (toggle i)
    · intro x hx
      obtain ⟨p,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨q,by rw [toggle_toggle]; exact p⟩
    · exact (show Function.Involutive (toggle i) from toggle_toggle i).injective.injOn
  exact le_antisymm (d V W) (d W V)

theorem link_union {V W : Fam n} (h : Disjoint V W) (U : Fam n) (i : Fin n) :
    linkCount (V ∪ W) U i = linkCount V U i + linkCount W U i := by
  unfold linkCount
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem split_bound (V : Fam n) (i : Fin n)
    (A B : Fam n) (a : A = V.filter fun x => i ∈ x)
    (b : B = V.filter fun x => i ∉ x) :
    internal V ≤ internal A + internal B + 2 * min A.card B.card := by
  have hu : A ∪ B = V := by rw [a,b,filter_union_filter_not_eq]
  have hd : Disjoint A B := by rw [a,b]; exact disjoint_filter_filter_not _ _ _
  have hz (j : Fin n) (hne : j ≠ i) : linkCount A B j = 0 := by
    unfold linkCount
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    rw [a,b] at hx
    obtain ⟨p,q⟩ := mem_filter.mp hx
    exact (mem_filter.mp q).2 ((toggle_away hne.symm x).mpr (mem_filter.mp p).2)
  have he (j : Fin n) : linkCount V V j =
      linkCount A A j + linkCount B B j + 2 * linkCount A B j := by
    rw [← hu,link_union hd,link_rev A (A ∪ B),link_rev B (A ∪ B),
      link_union hd,link_union hd,link_rev B A]
    omega
  have hm : linkCount A B i ≤ min A.card B.card :=
    le_min (card_filter_le _ _) (by rw [link_rev]; exact card_filter_le _ _)
  have e : ∑ j, linkCount A B j = linkCount A B i :=
    sum_eq_single_of_mem _ (mem_univ _) (fun j _ hj => hz j hj)
  simp only [internal,he,sum_add_distrib,← mul_sum,e]
  omega

def Dyadic (x a r : ℕ) := 2^r ≤ x ∧ x < 2^(r+1) ∧ a + 2^(r+1) ≤ (r+2) * x

theorem Dyadic.le {x a r q : ℕ} (h : Dyadic x a r) (hx : x ≤ 2^q) :
    a ≤ q*x := by
  obtain ⟨lo,hi,b⟩ := h
  have hq := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lo.trans hx)
  rcases hq.eq_or_lt with e|e
  · subst q
    rw [pow_succ] at b
    nlinarith
  · have t : r+1 ≤ q := e
    nlinarith [Nat.mul_le_mul_right x t]

theorem combine_dyadic {x y a b r s z : ℕ} (ha : Dyadic x a r) (hb : Dyadic y b s)
    (hxy : y ≤ x) (hz : z ≤ a+b+2*y) : ∃ j, Dyadic (x+y) z j := by
  have lo := ha.1
  have hi := ha.2.1
  have bx := ha.2.2
  by_cases hy : y ≤ 2^r
  · have by' := hb.le hy
    by_cases h : x+y < 2^(r+1)
    · exact ⟨r,by unfold Dyadic; exact ⟨by omega,h,by nlinarith⟩⟩
    · refine ⟨r+1,not_lt.mp h,?_,?_⟩
      · rw [pow_succ]
        omega
      · rw [pow_succ]
        nlinarith
  · have sr : s = r := by
      have d := hb.1
      have t := hb.2.1
      by_contra ne
      rcases lt_or_gt_of_ne ne with e|e
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ r by omega)
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ s by omega)
        omega
    subst s
    refine ⟨r+1,?_,?_,?_⟩
    · rw [pow_succ]
      omega
    · rw [pow_succ]
      omega
    · rw [pow_succ]
      nlinarith [hb.2.2]

theorem internal_bound (V : Fam n) (hv : V.Nonempty) :
    ∃ r, Dyadic V.card (internal V) r := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : V.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      have t (i : Fin n) : toggle i x ≠ x := by
        intro e
        have g := toggle_at i x
        rw [e] at g
        tauto
      refine ⟨0,?_⟩
      norm_num [Dyadic,internal,linkCount,filter_singleton,t]
    have hc := card_pos.mpr hv
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < V.card by omega)
    have sep : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
      by_contra! hxy
      exact ne (Finset.ext hxy)
    obtain ⟨i,hi⟩ := sep
    have e : (∃ p ∈ V, i ∈ p) ∧ (∃ q ∈ V, i ∉ q) := by
      by_cases hix : i ∈ x
      · exact ⟨⟨x,hx,hix⟩,⟨y,hy,by tauto⟩⟩
      · exact ⟨⟨y,hy,by tauto⟩,⟨x,hx,hix⟩⟩
    obtain ⟨⟨p,hp,tp⟩,⟨q,hq,tq⟩⟩ := e
    let A := V.filter fun x => i ∈ x
    let B := V.filter fun x => i ∉ x
    have a : A ⊂ V := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨q,hq,fun h => tq (mem_filter.mp h).2⟩
    have b : B ⊂ V := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨p,hp,fun h => (mem_filter.mp h).2 tp⟩
    obtain ⟨r,hr⟩ := ih A a ⟨p,mem_filter.mpr ⟨hp,tp⟩⟩
    obtain ⟨s,hs⟩ := ih B b ⟨q,mem_filter.mpr ⟨hq,tq⟩⟩
    have he : A.card+B.card = V.card := card_filter_add_card_filter_not _
    have u := split_bound V i A B rfl rfl
    rw [← he]
    rcases le_total B.card A.card with z|z
    · exact combine_dyadic hr hs z (by rwa [min_eq_right z] at u)
    · rw [add_comm]
      exact combine_dyadic hs hr z (by rwa [min_eq_left z,add_comm (internal A)] at u)

theorem scale_inc {d r n : ℕ} (h : d ≤ r) (hr : r < n) :
    (n-d)*2^d ≤ (n-r)*2^r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    apply (ih (by omega)).trans
    rw [pow_succ,← mul_assoc, mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

theorem internal_lower {d : ℕ} {V : Fam n} (hl : 2^d ≤ V.card)
    (hu : 2*V.card ≤ 2^n) :
    internal V + (n-d)*2^d ≤ n*V.card := by
  have pos : 0 < 2^d := by positivity
  obtain ⟨r,lo,hi,b⟩ := internal_bound V (card_pos.mp (pos.trans_le hl))
  have hr : r+1 ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ']
    omega
  have hd : d ≤ r := by
    by_contra q
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ d by omega)
    omega
  have s := scale_inc hd (by omega : r < n)
  suffices h : internal V + (n-r) * 2^r ≤ n * V.card by omega
  rw [pow_succ] at b
  have eq : n-r+r=n := by omega
  rcases hr.eq_or_lt with he|he
  · subst n
    rw [pow_succ] at hu
    have ee : V.card = 2^r := by omega
    rw [ee] at b ⊢
    rw [show r+1-r=1 by omega]
    nlinarith
  · have d' : 2 ≤ n-r := by omega
    nlinarith [Nat.mul_le_mul_left (n-r-2) lo,show n-r-2+2=n-r by omega]

theorem energy_edges (V : Fam n) (i : Fin n) :
    influenceAt i (encode V) * volume n + 2 * (linkCount V V i : ℝ) = 2 * V.card := by
  let p : Cube n → ℝ := fun x => if x ∈ V then 1 else 0
  let q : Cube n → ℝ := fun x => if x ∈ V ∧ toggle i x ∈ V then 1 else 0
  have eqp : ∑ x, p x = V.card := by simp [p]
  have eqq : ∑ x, q x = linkCount V V i := by
    rw [show q = fun x => if x ∈ V ∧ toggle i x ∈ V then 1 else 0 from rfl,sum_boole,
      show univ.filter (fun x => x ∈ V ∧ toggle i x ∈ V) =
        V.filter (fun x => toggle i x ∈ V) by ext; simp,linkCount]
  have e (x) : deriv i (encode V) x ^ 2 + 2 * q x = p x + p (toggle i x) := by
    by_cases h : x ∈ V <;> by_cases t : toggle i x ∈ V <;>
      norm_num [p,q,deriv,encode,h,t]
  rw [influenceAt,div_mul_cancel₀ _ (vol_pos n).ne',← eqq,mul_sum,← sum_add_distrib]
  simp only [e]
  rw [sum_add_distrib,sum_toggle,eqp,two_mul]

theorem edge_identity (V : Fam n) :
    influence (encode V)*volume n + 2 * (internal V : ℝ) = 2 * (n:ℝ) * V.card := by
  rw [influence,sum_mul,internal,Nat.cast_sum,mul_sum,← sum_add_distrib]
  simp only [energy_edges,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem encoding {f : Cube n → ℝ} (h : BooleanFn f) : ∃ V, f = encode V := by
  refine ⟨univ.filter fun x => f x = 1,?_⟩
  ext x
  rcases h x with e|e <;> norm_num [encode,e]

def claim_11 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f → ∀ k : ℕ, k < n →
    -(1 - 1 / (2:ℝ)^k) ≤ coeff f ∅ → coeff f ∅ ≤ 0 →
    ((k:ℝ)+1) / (2:ℝ)^k ≤ influence f

theorem prove_claim_11 : claim_11 := by
  intro n f hf k hk hl hu
  obtain ⟨V,rfl⟩ := encoding hf
  have v := vol_pos n
  rw [mean_encode,le_div_iff₀ v] at hl
  rw [mean_encode,div_le_iff₀ v] at hu
  let d := n-(k+1)
  have hd : n = d+1+k := by unfold d; omega
  have eq : volume n = 2 * (2:ℝ)^d * 2^k := by
    unfold volume
    conv_lhs => rw [hd,pow_add,pow_succ']
  have p : 0 < (2:ℝ)^k := by positivity
  have hlo : 2^d ≤ V.card := by
    have e : volume n / 2^k = 2 * (2:ℝ)^d := by rw [eq,mul_div_cancel_right₀ _ p.ne']
    have a : (2:ℝ)^d ≤ V.card := by
      rw [neg_mul,sub_mul,one_mul,div_mul_eq_mul_div,one_mul,e] at hl
      linarith
    exact_mod_cast a
  have hhi : 2 * V.card ≤ 2^n := by
    unfold volume at hu
    exact_mod_cast (show 2 * (V.card:ℝ) ≤ 2^n by linarith)
  have l := internal_lower hlo hhi
  rw [show n-d = k+1 by omega] at l
  have u : (internal V:ℝ) + ((k:ℝ)+1)*2^d ≤ (n:ℝ) * V.card := by exact_mod_cast l
  apply (mul_le_mul_iff_left₀ v).mp
  have t : ((k:ℝ)+1) / 2^k * volume n = 2*(((k:ℝ)+1)*2^d) := by
    rw [eq]
    field_simp
  rw [t]
  linarith [edge_identity V]

noncomputable def displayedPlus (f : Cube n → ℝ) (i : Fin n) := posInf (-f) i

noncomputable def displayedMinus (f : Cube n → ℝ) (i : Fin n) := posInf f i

theorem observation_mean {f : Cube n → ℝ} (h : BooleanFn f) :
    coeff f ∅ = 1 - 2 * ((univ.filter fun x => f x = -1).card : ℝ) / volume n := by
  obtain ⟨V,rfl⟩ := encoding h
  have e : univ.filter (fun x => encode V x = -1) = Vᶜ := by
    ext x
    by_cases hx : x ∈ V <;> norm_num [encode,hx]
  rw [e,mean_encode]
  have v := vol_pos n
  field_simp
  linarith [card_split V]

theorem inf_split {f : Cube n → ℝ} (h : BooleanFn f) (i : Fin n) :
    influenceAt i f = displayedPlus f i + displayedMinus f i ∧
    coeff f {i} = displayedMinus f i - displayedPlus f i := by
  unfold displayedPlus displayedMinus
  constructor <;> linarith [inf_plus h i,inf_minus h i]

theorem dictator_coeff (i : Fin n) : coeff (walsh {i}) {i} = 1 := by
  rw [coeff,ortho,ite_eq_left rfl,div_self (vol_pos n).ne']

def claim_12 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    coeff f ∅ = 1 - 2 * ((univ.filter fun x => f x = -1).card : ℝ) / volume n ∧
    ∀ i : Fin n, coeff f {i} = displayedPlus f i - displayedMinus f i

theorem refute_claim_12 : ¬claim_12 := by
  intro h
  let i : Fin 1 := 0
  have a := (h 1 (walsh {i}) (walsh_pm _)).2 i
  have b := (inf_split (walsh_pm {i}) i).2
  linarith [dictator_coeff i]

def claim_13 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    ∀ i : Fin n, displayedPlus f i + displayedMinus f i =
      displayedMinus f i + displayedMinus f i

theorem refute_claim_13 : ¬claim_13 := by
  intro h
  let i : Fin 1 := 0
  have a := h 1 (walsh {i}) (walsh_pm _) i
  have b := (inf_split (walsh_pm {i}) i).2
  linarith [dictator_coeff i]

def claim_14 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    influence f = ∑ k ∈ range (n+1), weight f k

theorem constant_influence (n : ℕ) : influence (fun _ : Cube n => 1) = 0 := by
  simp [influence,influenceAt,deriv]

theorem refute_claim_14 : ¬claim_14 := by
  intro h
  have e : BooleanFn (fun _ : Cube 1 => 1) := fun _ => Or.inl rfl
  have a := h 1 _ e
  rw [constant_influence,prove_claim_4 _ _ e] at a
  norm_num at a

def claim_15 : Prop := ∀ (n : ℕ) (f : Cube n → ℝ), BooleanFn f →
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
    let mid := (∑ i ∈ range k, weight f i) + ∑ i ∈ Ico k (n+1), (k:ℝ)*weight f i
    influence f = (∑ i ∈ range (n+1), (i:ℝ) * weight f i) ∧
    mid ≤ (∑ i ∈ range (n+1), (i:ℝ) * weight f i) ∧
    mid = (k:ℝ) * (∑ i ∈ range (n+1), weight f i)
      - (∑ i ∈ range k, ((k:ℝ)-i) * weight f i) ∧
    mid = (k:ℝ) - (∑ i ∈ range k, ((k:ℝ)-i) * weight f i)

theorem refute_claim_15 : ¬claim_15 := by
  intro h
  have e : BooleanFn (fun _ : Cube 1 => 1) := fun _ => Or.inl rfl
  obtain ⟨he,hm,_,_⟩ := h 1 _ e 1 le_rfl le_rfl
  rw [← he,constant_influence] at hm
  have a := prove_claim_4 1 _ e
  rw [← sum_range_add_sum_Ico _ (by decide : 1 ≤ 1+1)] at a
  simp only [Nat.cast_one,one_mul] at hm
  linarith

def coordsZero (T : Cube n) : Fam n := Tᶜ.powerset

theorem coordsClosed (T : Cube n) : UC (coordsZero T) := by
  intro x hx y hy
  exact mem_powerset.mpr (union_subset (mem_powerset.mp hx) (mem_powerset.mp hy))

theorem coords_size (T : Cube n) : (coordsZero T).card = 2^(n-T.card) := by
  simp [coordsZero,card_powerset,card_compl]

theorem coords_link (T : Cube n) (i : Fin n) : linkCount (coordsZero T) (coordsZero T) i =
    if i ∈ T then 0 else (coordsZero T).card := by
  by_cases h : i ∈ T
  · rw [ite_eq_left h,linkCount,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have p : i ∉ x := fun hi => mem_compl.mp (mem_powerset.mp a hi) h
    exact mem_compl.mp (mem_powerset.mp b ((toggle_at i x).mpr p)) h
  · rw [ite_eq_right h,linkCount,filter_true_of_mem]
    intro x hx
    apply mem_powerset.mpr
    intro j hj
    by_cases e : j = i
    · exact mem_compl.mpr (e ▸ h)
    · exact mem_powerset.mp hx ((toggle_away e x).mp hj)

theorem coords_internal (T : Cube n) :
    internal (coordsZero T) = (n-T.card) * (coordsZero T).card := by
  have e : univ.filter (fun i => i ∉ T) = Tᶜ := by ext; simp
  have t (i : Fin n) : linkCount (coordsZero T) (coordsZero T) i =
      if i ∉ T then (coordsZero T).card else 0 := by simp [coords_link]
  simp only [internal,t,← sum_filter,e,sum_const,smul_eq_mul,card_compl,Fintype.card_fin]

noncomputable def positive (f : Cube n → ℝ) := ∑ i, posInf f i

theorem coords_pos (T : Cube n) : positive (encode (coordsZero T)) =
    influence (encode (coordsZero T)) := by
  apply sum_congr rfl
  intro i _
  have hz : posInf (-encode (coordsZero T)) i = 0 := by
    have hu (x : Cube n) : upward (-encode (coordsZero T)) i x = 0 := by
      unfold upward
      apply ite_eq_right
      rintro ⟨hi,a,b⟩
      have hx : x ∈ coordsZero T := by
        by_contra e
        norm_num [encode,e] at a
      have ht : toggle i x ∈ coordsZero T := by
        rw [toggle_remove hi]
        exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hx))
      norm_num [encode,ht] at b
    simp [posInf,hu]
  have t := (inf_split (encode_bool (coordsZero T)) i).1
  simpa only [displayedPlus,displayedMinus,hz,zero_add] using t.symm

theorem coords_values (T : Cube n) :
    SimplyRooted (coordsZero T)ᶜ ∧
    coeff (encode (coordsZero T)) ∅ = 2 / (2:ℝ)^T.card - 1 ∧
    positive (encode (coordsZero T)) = 2*T.card / (2:ℝ)^T.card ∧
    influence (encode (coordsZero T)) = 2*T.card / (2:ℝ)^T.card := by
  refine ⟨dual_forward (coordsClosed T) (mem_powerset.mpr (empty_subset _)),?_⟩
  have b : T.card ≤ n := by simpa using card_le_univ T
  have e : volume n = 2^(n-T.card) * (2:ℝ)^T.card := by
    rw [← pow_add,Nat.sub_add_cancel b,volume]
  have h : influence (encode (coordsZero T)) = 2*T.card / (2:ℝ)^T.card := by
    have t := edge_identity (coordsZero T)
    rw [coords_internal,e,coords_size,Nat.cast_mul,Nat.cast_sub b] at t
    push_cast at t
    have v := vol_pos n
    apply (mul_right_cancel₀ v.ne')
    rw [e]
    have k : 2 * (T.card:ℝ) / 2^T.card * (2^(n-T.card) * 2^T.card) =
        2 * (T.card:ℝ) * 2^(n-T.card) := by field_simp
    rw [k]
    linarith
  rw [coords_pos,h,mean_encode,coords_size,e]
  push_cast
  refine ⟨?_,rfl,rfl⟩
  field_simp

noncomputable def plusPrinted (f : Cube n → ℝ) := ∑ i, displayedPlus f i

noncomputable def printedC (n k : ℕ) := encode (coordsZero (univ.filter (fun i : Fin n => i.val < k)))

def claim_16 : Prop := ∀ (n k : ℕ), k < n →
    SimplyRooted (univ.filter (fun x => printedC n k x = -1)) ∧
    coeff (printedC n k) ∅ = -(1 - 1 / (2:ℝ)^k) ∧
    plusPrinted (printedC n k) = influence (printedC n k) ∧
    influence (printedC n k) = ((k:ℝ)+1) / (2:ℝ)^k

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  have a := (h 2 1 (by decide)).2.1
  have b := (coords_values (univ.filter (fun i : Fin 2 => i.val < 1))).2.1
  rw [show #(univ.filter (fun i : Fin 2 => i.val < 1)) = 1 by decide] at b
  rw [printedC,b] at a
  norm_num at a

theorem equality_family (k : ℕ) (T : Cube n) (ht : T.card = k+1) :
    SimplyRooted (coordsZero T)ᶜ ∧
    coeff (encode (coordsZero T)) ∅ = -(1 - 1/(2:ℝ)^k) ∧
    positive (encode (coordsZero T)) = ((k:ℝ)+1) / (2:ℝ)^k ∧
    influence (encode (coordsZero T)) = ((k:ℝ)+1) / (2:ℝ)^k := by
  obtain ⟨a,b,c,d⟩ := coords_values T
  rw [b,c,d,ht,pow_succ]
  push_cast
  refine ⟨a,?_,?_,?_⟩ <;> ring

def RootsFn (f : Cube n → ℝ) :=
  SimplyRooted (univ.filter (fun x => f x = -1))

theorem roots_encode (V : Fam n) : RootsFn (encode V) ↔ SimplyRooted Vᶜ := by
  have e : univ.filter (fun x => encode V x = -1) = Vᶜ := by
    ext x
    by_cases h : x ∈ V <;> norm_num [encode,h]
  rw [RootsFn,e]

theorem positive_bound (hn : 1 ≤ n) {f : Cube n → ℝ} (h : BooleanFn f)
    (hr : RootsFn f) : positive f ≤ 1 := by
  obtain ⟨V,rfl⟩ := encoding h
  have hg : UC V := by simpa using dual_back ((roots_encode V).mp hr)
  have e := gap_upper hn hg
  rw [influence,← sum_add_distrib] at e
  simp only [inf_plus h,← mul_sum] at e
  unfold positive
  linarith

theorem plus_count (V : Fam n) :
    plusPrinted (encode V) =
      2 * (∑ i : Fin n, ((V.filter (fun x => i ∈ x ∧ toggle i x ∉ V)).card : ℝ)) / volume n := by
  rw [plusPrinted,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  have e (x) : upward (-encode V) i x =
      if x ∈ V ∧ i ∈ x ∧ toggle i x ∉ V then 1 else 0 := by
    by_cases a : x ∈ V <;> by_cases b : i ∈ x <;> by_cases c : toggle i x ∈ V <;>
      norm_num [upward,encode,a,b,c]
  have t : univ.filter (fun x => x ∈ V ∧ i ∈ x ∧ toggle i x ∉ V) =
      V.filter (fun x => i ∈ x ∧ toggle i x ∉ V) := by ext; simp
  simp only [displayedPlus,posInf,e,sum_boole,t]

def smallTop : Fam 5 := univ.filter (fun x => x = ∅ ∨ 4 ≤ x.card)

theorem smallTop_values :
    BooleanFn (encode smallTop) ∧ RootsFn (encode smallTop) ∧
    coeff (encode smallTop) ∅ = -9/16 ∧ plusPrinted (encode smallTop) = 5/4 := by
  have h : UC smallTop := by
    intro x hx y hy
    rcases (mem_filter.mp hx).2 with e|e
    · simpa [e] using hy
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (e.trans (card_le_card subset_union_left))⟩
  refine ⟨encode_bool _,(roots_encode _).mpr (dual_forward h (by simp [smallTop])),?_⟩
  have a : smallTop.card = 7 := by decide
  have t : ∑ i : Fin 5, (smallTop.filter (fun x => i ∈ x ∧ toggle i x ∉ smallTop)).card = 20 := by
    decide
  rw [mean_encode,a,plus_count,← Nat.cast_sum,t]
  norm_num [volume]

def claim_17 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ f : Cube n → ℝ, BooleanFn f →
    RootsFn f → coeff f ∅ < -1/2 → plusPrinted f < 1

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  obtain ⟨hb,hr,hm,he⟩ := smallTop_values
  linarith [h 5 (by decide) _ hb hr (by linarith)]

def claim_18 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ f : Cube n → ℝ, BooleanFn f →
    RootsFn f → plusPrinted f ≤ 1

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  obtain ⟨hb,hr,_,he⟩ := smallTop_values
  linarith [h 5 (by decide) _ hb hr]

def claim_19 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ F : Fam n, SimplyRooted F →
    F.card ≤ 2^(n-1) → Rare F

theorem lone_root : SimplyRooted ({{0}} : Fam 1) := by
  intro x hx
  rw [mem_singleton.mp hx]
  refine ⟨0,by simp,?_⟩
  intro B hb hi
  exact mem_singleton.mpr (Subset.antisymm hb (singleton_subset_iff.mpr hi))

theorem no_rare : ¬ Rare ({{0}} : Fam 1) := by
  rintro ⟨i,hi⟩
  rw [Subsingleton.elim i 0] at hi
  norm_num [freq,filter_singleton] at hi

theorem refute_claim_19 : ¬claim_19 := fun h =>
  no_rare (h 1 le_rfl _ lone_root (by decide))

def claim_20 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ F : Fam n, SimplyRooted F →
    (F.filter (fun A => ∃! i, RootedIn F A i)).card ≤ 2^(n-1)

theorem prove_claim_20 : claim_20 := fun _ hn _ h => uniquely_rooted hn h

def claim_21 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ F : Fam n, SimplyRooted F →
    (F.card:ℝ) ≤ (1/2+c)*volume n → Rare F

theorem refute_claim_21 : ¬claim_21 := by
  rintro ⟨c,hc,h⟩
  exact no_rare (h 1 le_rfl _ lone_root (by norm_num [volume]; linarith))

def noFirst (n : ℕ) (hn : 1 ≤ n) := (univ : Fam n).filter (fun x => (⟨0,hn⟩ : Fin n) ∉ x)

def claim_22 : Prop := ∀ (n : ℕ) (hn : 1 ≤ n), UC (noFirst n hn) ∧
    (shadowUp (noFirst n hn) \ noFirst n hn).card = 2^(n-1)

theorem prove_claim_22 : claim_22 := by
  intro n hn
  let i : Fin n := ⟨0,hn⟩
  have e (x) : x ∈ noFirst n hn ↔ i ∉ x := by simp [noFirst,i]
  have u : UC (noFirst n hn) := by
    intro x hx y hy
    rw [e] at hx hy ⊢
    simp [hx,hy]
  have a : shadowUp (noFirst n hn) \ noFirst n hn = (noFirst n hn)ᶜ := by
    ext x
    rw [gap_mem,mem_compl]
    constructor
    · rintro ⟨_,h,_⟩; exact h
    intro h
    refine ⟨i,h,by simpa [e] using h,(e _).mpr (notMem_erase _ _)⟩
  have b : noFirst n hn = coordsZero {i} := by
    ext x
    rw [e,coordsZero,mem_powerset]
    constructor
    · intro hx j hj
      exact mem_compl.mpr fun h => hx ((mem_singleton.mp h) ▸ hj)
    · intro h hi
      exact mem_compl.mp (h hi) (mem_singleton_self _)
  refine ⟨u,?_⟩
  rw [a,b,card_compl,coords_size,card_singleton]
  have v : Fintype.card (Cube n) = 2*2^(n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
    simp [Cube,Fintype.card_finset]
  omega

def claim_23 : Prop := ∀ (n : ℕ) (g : Cube n → ℝ), Major 1 g ∨ KSClass g →
    BooleanFn g ∧ coeff g ∅ = 0 ∧
    2 * (univ.filter (fun x => g x = -1)).card = 2^n

theorem prove_claim_23 : claim_23 := by
  intro n g hg
  have e : BooleanFn g ∧ ∑ x, g x = 0 := by
    rcases hg with h|h|h
    · exact h.ok (by decide)
    · exact h.ok (by decide)
    · exact h.ok
  have p : coeff g ∅ = 0 := by
    simp only [coeff,show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh],mul_one,e.2,zero_div]
  refine ⟨e.1,p,?_⟩
  rw [observation_mean e.1,sub_eq_zero,eq_div_iff (vol_pos n).ne',one_mul,volume] at p
  exact_mod_cast p.symm

def claim_24 : Prop := ∀ (n : ℕ) (F : Fam n) (i : Fin n),
    F.card ≤ 2*freq F i ↔ 2*freq Fᶜ i ≤ Fᶜ.card

theorem prove_claim_24 : claim_24 := by
  intro n F i
  have e : encode Fᶜ = -encode F := by
    ext x
    by_cases h : x ∈ F <;> simp [encode,h]
  have a : coeff (encode Fᶜ) {i} = -coeff (encode F) {i} := by
    rw [e]
    simp [coeff,neg_div]
  rw [single_encode,single_encode,← neg_div,div_left_inj₀ (vol_pos n).ne'] at a
  have u : ((F.card : ℝ) ≤ 2 * freq F i) ↔ 2 * (freq Fᶜ i : ℝ) ≤ Fᶜ.card := by
    constructor <;> intro h <;> linarith
  exact_mod_cast u

def claim_25 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ F : Fam n,
    (∀ x ∈ F, (shadowDown x \ F).card ≤ 1) → F.card ≤ 2^(n-1) → Rare F

theorem refute_claim_25 : ¬claim_25 := by
  intro h
  apply no_rare
  apply h 1 le_rfl
  · intro x hx
    exact le_trans (card_le_card sdiff_subset) (le_trans card_image_le (by
      rw [mem_singleton.mp hx,card_singleton]))
  · decide

theorem rare_one_gap (hn : 2 ≤ n) (F : Fam n)
    (h : ∀ x ∈ F, (shadowDown x \ F).card ≤ 1)
    (hf : F.card ≤ 2^(n-1)) : Rare F := by
  apply (compl_rare F).mp
  apply many_one_gap hn
  · intro x i j a b
    have t : x ∈ F := by simpa using a.1
    have p {k} (r : gapAt Fᶜ x k) : x.erase k ∈ shadowDown x \ F :=
      mem_sdiff.mpr ⟨mem_image.mpr ⟨k,r.2.1,rfl⟩,mem_compl.mp r.2.2⟩
    have eq := card_le_one.mp (h x t) _ (p a) _ (p b)
    by_contra ne
    exact notMem_erase i x (eq.symm ▸ mem_erase.mpr ⟨ne,a.2.1⟩)
  · have m : (F.card : ℝ) ≤ 2^(n-1) := by exact_mod_cast hf
    have e : volume n = 2*2^(n-1) := by
      rw [volume,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
    linarith [card_split F]

noncomputable def thirdExample (i j : Fin n) (x : Cube n) : ℝ :=
  -1/2 + walsh {i} x / 2 + walsh {j} x / 2 + walsh {i,j} x / 2

def claim_26 : Prop := ∀ (n : ℕ) (i j : Fin n), i ≠ j →
    coeff (walsh {i}) ∅ = 0 ∧ coeff (walsh {i,j}) ∅ = 0 ∧
    coeff (thirdExample i j) ∅ = -1/2

theorem prove_claim_26 : claim_26 := by
  intro n i j _
  have e (s : Cube n) (h : s ≠ ∅) : coeff (walsh s) ∅ = 0 := by
    simp only [coeff,show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh],mul_one,
      walsh_mean s h,zero_div]
  refine ⟨e _ (by simp),e _ (by simp),?_⟩
  simp only [coeff,show ∀ x : Cube n, walsh ∅ x = 1 by simp [walsh],mul_one,
    thirdExample,sum_add_distrib,← sum_div,walsh_mean ({i} : Cube n) (by simp),
    walsh_mean ({j} : Cube n) (by simp),walsh_mean ({i,j} : Cube n) (by simp),
    sum_const,card_univ,nsmul_eq_mul,cube_size]
  have v := vol_pos n
  field_simp
  ring

end Audit.A4346
