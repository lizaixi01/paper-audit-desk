import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10780

open Finset Module Submodule
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {k : ℕ}

variable (C : ι → Fin k → K)

noncomputable def space (S : Finset ι) : Submodule K (Fin k → K) :=
  Submodule.span K (C '' (S : Set ι))

noncomputable def rk (S : Finset ι) := finrank K (space C S)

noncomputable def nz {α : Type} [Fintype α] (x : α → K) := univ.filter fun i => x i ≠ 0

def enc (x : Fin k → K) (i : ι) : K := C i ⬝ᵥ x

def distAtLeast (d : ℕ) : Prop := ∀ x : Fin k → K, x ≠ 0 → d ≤ (nz (enc C x)).card

def isCode (d : ℕ) : Prop := 0 < k ∧ 0 < d ∧ rk C univ = k ∧ distAtLeast C d

def fullBelow (d : ℕ) : Prop :=
  ∀ S : Finset ι, rk C S < k → S.card + d ≤ Fintype.card ι

omit [Fintype ι] [DecidableEq ι] in
theorem mem_space {S : Finset ι} {i : ι} (hi : i ∈ S) : C i ∈ space C S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem space_le {S : Finset ι} {W : Submodule K (Fin k → K)} :
    space C S ≤ W ↔ ∀ i ∈ S, C i ∈ W := by
  constructor
  · exact fun h i hi => h (mem_space C hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

omit [Fintype ι] [DecidableEq ι] in
theorem space_mono {S T : Finset ι} (h : S ⊆ T) : space C S ≤ space C T :=
  (space_le C).mpr fun _ hi => mem_space C (h hi)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_mono {S T : Finset ι} (h : S ⊆ T) : rk C S ≤ rk C T :=
  Submodule.finrank_mono (space_mono C h)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_le (S : Finset ι) : rk C S ≤ k := by
  simpa [rk,finrank_pi] using Submodule.finrank_le (space C S)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_card (S : Finset ι) : rk C S ≤ S.card := by
  rw [rk,space,Set.image_eq_range]
  have h := finrank_range_le_card (R := K) (fun i : S => C i)
  rw [Fintype.card_coe] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem rk_full (S : Finset ι) : rk C S = k ↔ space C S = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_fin]
    exact h
  · intro h
    rw [rk,h,finrank_top,finrank_pi,Fintype.card_fin]

omit [Fintype ι] in
theorem space_union (S T : Finset ι) : space C (S ∪ T) = space C S ⊔ space C T := by
  rw [space,coe_union,Set.image_union,Submodule.span_union]
  rfl

omit [Fintype ι] in
theorem rk_subadd (S T : Finset ι) : rk C (S ∪ T) ≤ rk C S + rk C T := by
  rw [rk,space_union, rk, rk, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

omit [Fintype ι] in
theorem rk_growth {S T : Finset ι} (h : S ⊆ T) :
    rk C T + S.card ≤ rk C S + T.card := by
  have hh := (rk_subadd C S (T \ S)).trans (Nat.add_le_add_left (rk_card C _) _)
  rw [union_sdiff_of_subset h,card_sdiff_of_subset h] at hh
  have := card_le_card h
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem rk_empty : rk C ∅ = 0 := by simpa using rk_card C ∅

omit [Fintype ι] [DecidableEq ι] in
theorem zero_iff {S : Finset ι} {x : Fin k → K} :
    (∀ i ∈ S, enc C x i = 0) ↔ space C S ≤ LinearMap.ker (dotProductEquiv K (Fin k) x) := by
  rw [space_le]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [enc,dotProduct_comm,LinearMap.mem_ker]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem rk_deficient (S : Finset ι) : rk C S < k ↔
    ∃ x : Fin k → K, x ≠ 0 ∧ ∀ i ∈ S, enc C x i = 0 := by
  rw [lt_iff_le_and_ne,and_iff_right (rk_le C S),ne_eq,rk_full]
  constructor
  · intro h
    obtain ⟨f,hf,hker⟩ := (space C S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    obtain ⟨x,rfl⟩ := (dotProductEquiv K (Fin k)).surjective f
    exact ⟨x, fun h0 => hf (by rw [h0,map_zero]), (zero_iff C).mpr hker⟩
  · rintro ⟨x,hx,h⟩ he
    have hz := (zero_iff C).mp h
    rw [he,top_le_iff,LinearMap.ker_eq_top] at hz
    exact hx ((dotProductEquiv K (Fin k)).map_eq_zero_iff.mp hz)

omit [DecidableEq ι] in
theorem mem_nz {x : ι → K} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

theorem distance_iff (d : ℕ) : distAtLeast C d ↔ fullBelow C d := by
  constructor
  · intro h S hS
    obtain ⟨x,hx,h0⟩ := (rk_deficient C S).mp hS
    have hsub : S ⊆ (nz (enc C x))ᶜ :=
      fun i hi => mem_compl.mpr (fun he => mem_nz.mp he (h0 i hi))
    have hh := card_le_card hsub
    have hm := card_add_card_compl (nz (enc C x))
    have hd := h x hx
    omega
  · intro h x hx
    let T := nz (enc C x)
    have hr : rk C Tᶜ < k := (rk_deficient C _).mpr ⟨x,hx,fun i hi => by
      by_contra hn
      exact (mem_compl.mp hi) (mem_nz.mpr hn)⟩
    have hT := h _ hr
    have := card_add_card_compl T
    change d ≤ T.card
    omega

omit [Fintype ι] in
theorem rk_insert {S : Finset ι} {i : ι} (hi : C i ∉ space C S) :
    rk C (insert i S) = rk C S + 1 := by
  rw [rk,show insert i S = S ∪ {i} by ext; simp,space_union]
  have h : space C {i} = K ∙ C i := by simp [space]
  rw [h,Submodule.finrank_sup_span_singleton hi]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem find_new {S T : Finset ι} (h : rk C S < rk C T) :
    ∃ i ∈ T, C i ∉ space C S := by
  by_contra! hn
  exact (not_le.mpr h) (Submodule.finrank_mono ((space_le C).mpr hn))

omit [Fintype ι] in
theorem extend_rk {S T : Finset ι} {m : ℕ} (h : S ⊆ T) (hs : rk C S ≤ m)
    (ht : m ≤ rk C T) :
    ∃ U, S ⊆ U ∧ U ⊆ T ∧ rk C U = m ∧ U.card + rk C S = S.card + m := by
  induction m, hs using Nat.le_induction with
  | base => exact ⟨S,Subset.rfl,h,rfl,rfl⟩
  | succ m _ ih =>
    obtain ⟨U,hSU,hUT,hu,hu'⟩ := ih (by omega)
    obtain ⟨i,hi,hnew⟩ := find_new C (show rk C U < rk C T by omega)
    have hn : i ∉ U := fun hm => hnew (mem_space C hm)
    refine ⟨insert i U,hSU.trans (subset_insert _ _),insert_subset hi hUT,?_,?_⟩
    · rw [rk_insert C hnew,hu]
    rw [card_insert_of_notMem hn]
    omega

omit [Fintype ι] [DecidableEq ι] in
theorem sum_mem_space (S : Finset ι) (a : ι → K) :
    ∑ i ∈ S, a i • C i ∈ space C S :=
  (space C S).sum_mem fun _ hi => (space C S).smul_mem _ (mem_space C hi)

omit [Fintype ι] in
theorem mem_comb {S : Finset ι} {x : Fin k → K} :
    x ∈ space C S ↔ ∃ a : ι → K, (∑ i ∈ S, a i • C i) = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp h
    let b : ι → K := fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0
    refine ⟨b,?_⟩
    rw [← S.sum_attach (fun i => b i • C i)]
    change (∑ i : S, b i • C i) = x
    simpa [b] using ha
  · rintro ⟨a,rfl⟩
    exact sum_mem_space C S a

def recover (i : ι) (r : ℕ) : Prop := ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧ C i ∈ space C R

def atCost (i : ι) (r : ℕ) : Prop := recover C i r ∧ ∀ s : ℕ, recover C i s → r ≤ s

noncomputable def shortSet (r : ℕ) := univ.filter fun i => recover C i r

def info (r : ℕ) : Prop := rk C (shortSet C r) = k

def dep (T : Finset ι) : Prop :=
  T.Nonempty ∧ ∃ a : ι → K, (∀ i ∈ T, a i ≠ 0) ∧ (∑ i ∈ T, a i • C i) = 0

def edge (r : ℕ) (T : Finset ι) : Prop := T.card ≤ r+1 ∧ dep C T

omit [Fintype ι] in
theorem dep_mem {T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) :
    C i ∈ space C (T.erase i) := by
  obtain ⟨_,a,ha,hz⟩ := h
  have hh := sum_erase_add T (fun j => a j • C j) hi
  rw [hz,add_comm,add_eq_zero_iff_eq_neg] at hh
  apply ((space C (T.erase i)).smul_mem_iff (ha i hi)).mp
  rw [hh]
  exact (space C _).neg_mem (sum_mem_space C _ a)

omit [Fintype ι] in
theorem recover_edge {i : ι} {r : ℕ} : recover C i r ↔ ∃ T, edge C r T ∧ i ∈ T := by
  constructor
  · rintro ⟨R,hi,hR,hc⟩
    obtain ⟨a,ha⟩ := (mem_comb C).mp hc
    let T := R.filter fun j => a j ≠ 0
    have hin : i ∉ T := fun h => hi (mem_filter.mp h).1
    let b := fun j => if j = i then (-1:K) else a j
    have he (j) (hj : j ∈ T) : b j = a j := by
      exact ite_eq_right (fun hh : j = i => hin (hh ▸ hj))
    refine ⟨insert i T, ⟨?_,insert_nonempty _ _,b,?_,?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_notMem hin]
      exact Nat.add_le_add_right ((card_filter_le _ _).trans hR) _
    · intro j hj
      rcases mem_insert.mp hj with rfl|ht
      · simp [b]
      rw [he _ ht]
      exact (mem_filter.mp ht).2
    · rw [sum_insert hin,show b i = -1 by simp [b],
        sum_congr rfl (fun j hj => congrArg (fun t : K => t • C j) (he j hj))]
      have ht : (∑ j ∈ T, a j • C j) = C i := by
        apply Eq.trans _ ha
        exact sum_filter_of_ne (fun j _ hj h0 => hj (by simp [h0]))
      rw [ht,neg_one_smul,neg_add_cancel]
  · rintro ⟨T,⟨ht,h⟩,hi⟩
    refine ⟨T.erase i,notMem_erase _ _,?_,dep_mem C h hi⟩
    have := card_erase_add_one hi
    omega

omit [Fintype ι] in
theorem dep_erase {T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) :
    space C (T.erase i) = space C T := by
  apply le_antisymm (space_mono C (erase_subset _ _))
  refine (space_le C).mpr fun j hj => ?_
  by_cases hij : j = i
  · exact hij.symm ▸ dep_mem C h hi
  exact mem_space C (mem_erase.mpr ⟨hij,hj⟩)

omit [Fintype ι] in
theorem dep_growth {S T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) (hi' : i ∉ S) :
    rk C (S ∪ T) + S.card + 1 ≤ rk C S + (S ∪ T).card := by
  have hle : S ⊆ (S ∪ T).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun hh => hi' (hh ▸ hj),mem_union_left _ hj⟩
  have he : (S ∪ T).erase i = S ∪ T.erase i := by
    rw [erase_union_distrib,erase_eq_of_notMem hi']
  have hs : rk C ((S ∪ T).erase i) = rk C (S ∪ T) := by
    rw [he,rk,space_union,dep_erase C h hi,← space_union]
    rfl
  have hh := rk_growth C hle
  have hc := card_erase_add_one (mem_union_right S hi)
  omega

omit [Fintype ι] in
theorem dep_rk {T : Finset ι} (h : dep C T) : rk C T < T.card := by
  obtain ⟨i,hi⟩ := h.1
  have hh := rk_card C (T.erase i)
  rw [rk,dep_erase C h hi] at hh
  have := card_erase_add_one hi
  unfold rk
  omega

omit [Fintype ι] in
theorem edge_rk {T : Finset ι} {r : ℕ} (h : edge C r T) : rk C T ≤ r :=
  Nat.le_of_lt_succ ((dep_rk C h.2).trans_le h.1)

omit [DecidableEq ι] in
theorem mem_short {i : ι} {r : ℕ} : i ∈ shortSet C r ↔ recover C i r := by simp [shortSet]

def inDual (a : ι → K) : Prop := ∀ x, a ⬝ᵥ enc C x = 0

omit [DecidableEq ι] in
theorem dot_check (a : ι → K) : inDual C a ↔ (∑ i, a i • C i) = 0 := by
  rw [inDual,← dotProduct_eq_zero_iff]
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

omit [DecidableEq ι] in
theorem sum_support (a : ι → K) :
    (∑ i ∈ nz a, a i • C i) = ∑ i, a i • C i :=
  sum_filter_of_ne fun i _ hi h => hi (by simp [h])

omit [DecidableEq ι] in
theorem nz_empty {a : ι → K} : nz a = ∅ ↔ a = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem,mem_nz,funext_iff]

omit [DecidableEq ι] in
theorem dep_dual {T : Finset ι} : dep C T ↔
    ∃ a : ι → K, a ≠ 0 ∧ inDual C a ∧ nz a = T := by
  constructor
  · rintro ⟨ht,a,ha,h⟩
    let b := fun i => if i ∈ T then a i else 0
    have he : nz b = T := by
      ext i
      rw [mem_nz]
      by_cases hi : i ∈ T
      · simp [b,hi,ha i hi]
      simp [b,hi]
    refine ⟨b,fun hz => ht.ne_empty (he.symm.trans (nz_empty.mpr hz)),?_,he⟩
    rw [dot_check,← sum_support,he]
    exact (sum_congr rfl fun i hi => by simp [b,hi]).trans h
  · rintro ⟨a,ha,hd,rfl⟩
    refine ⟨nonempty_iff_ne_empty.mpr (mt nz_empty.mp ha), a, fun _ hi => mem_nz.mp hi,?_⟩
    rw [sum_support]
    exact (dot_check C a).mp hd

theorem step_available {r : ℕ} (h : info C r) {S : Finset ι} (hS : rk C S < k) :
    ∃ T, edge C r T ∧ ∃ i ∈ T, C i ∉ space C S := by
  obtain ⟨i,hi,hi'⟩ := find_new C (hS.trans_eq (show k = rk C (shortSet C r) from Eq.symm h))
  obtain ⟨T,hT,ht⟩ := (recover_edge C).mp ((mem_short C).mp hi)
  exact ⟨T,hT,i,ht,hi'⟩

theorem grow_deps {r : ℕ} (hi : info C r) (S : Finset ι) (t : ℕ)
    (ht : rk C S + t*r < k) :
    ∃ U, S ⊆ U ∧ rk C U ≤ rk C S + t*r ∧ rk C U + S.card + t ≤ U.card + rk C S := by
  induction t with
  | zero => exact ⟨S,Subset.rfl,by simp,by omega⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨U,hSU,hu,hu'⟩ := ih (by omega)
    obtain ⟨T,hT,i,hj,hnew⟩ := step_available C hi (show rk C U < k by omega)
    have hne : i ∉ U := fun h => hnew (mem_space C h)
    have h1 := dep_growth C hT.2 hj hne
    have h2 := rk_subadd C U T
    have h3 := edge_rk C hT
    refine ⟨U ∪ T,hSU.trans subset_union_left,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    omega

theorem pack_below {r d : ℕ} (hc : isCode C d) (hi : info C r) (S : Finset ι) (t : ℕ)
    (ht : rk C S + t*r < k) :
    k + d + t + S.card ≤ Fintype.card ι + 1 + rk C S := by
  obtain ⟨U,_,hu,hu'⟩ := grow_deps C hi S t ht
  have hk := hc.2.2.1
  obtain ⟨W,_,_,hw,hw'⟩ := extend_rk C (subset_univ U) (m := k-1)
    (by omega) (by omega)
  have hn := (distance_iff C d).mp hc.2.2.2 W (by omega)
  omega

theorem ceil_le {a b r : ℕ} (hr : 0 < r) : a ⌈/⌉ r ≤ b ↔ a ≤ b*r := by
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.div_le_iff_le_mul hr]
  omega

theorem ceil_eq_of_dvd {r k : ℕ} (hr : 0 < r) (h : r ∣ k) : k ⌈/⌉ r = k/r := by
  have hh := Nat.div_mul_cancel h
  apply le_antisymm ((ceil_le hr).mpr hh.ge)
  have hl := (ceil_le (a := k) hr).mp le_rfl
  exact Nat.le_of_mul_le_mul_right (hh.trans_le hl) hr

theorem ceil_succ {a r : ℕ} (hr : 0 < r) : (a+1) ⌈/⌉ r = a/r + 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div,show a+1+r-1=a+r by omega,Nat.add_div_right a hr]

theorem lower_r {d r : ℕ} (hc : isCode C d) (hr : 0 < r) (hi : info C r) :
    k + k ⌈/⌉ r + d ≤ Fintype.card ι + 2 := by
  have hk := hc.1
  have ht : rk C ∅ + (k-1)/r*r < k := by
    rw [rk_empty,zero_add]
    have := Nat.div_mul_le_self (k-1) r
    omega
  have hh := pack_below C hc hi _ _ ht
  rw [rk_empty,card_empty] at hh
  have he : k ⌈/⌉ r = (k-1)/r + 1 := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hk]
    exact ceil_succ hr
  omega

def optimalLen (n k r d : ℕ) : Prop := n + 2 = k + k ⌈/⌉ r + d

def structural (k r d n : ℕ) : Prop :=
  0 < r ∧ r ∣ k ∧ r < k ∧ n + 2 = k + k/r + d

theorem dep_budget {d r : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {S : Finset ι} (hs : rk C S < k)
    {e : ℕ} (he : rk C S + e ≤ S.card) :
    e*r ≤ rk C S := by
  obtain ⟨hr,hdiv,_,hn⟩ := hp
  let t := (k-1-rk C S)/r
  have ht : rk C S + t*r < k := by
    have hl : t*r ≤ k-1-rk C S := Nat.div_mul_le_self _ _
    omega
  have hlow := pack_below C hc hi S t ht
  have h1 : e+t+1 ≤ k/r := by omega
  have h2 : (e+t+1)*r ≤ k := (Nat.mul_le_mul_right _ h1).trans_eq (Nat.div_mul_cancel hdiv)
  have h3 : k-1-rk C S < (t+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  rw [add_assoc,Nat.add_mul] at h2
  omega

theorem edge_full {d r : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {T : Finset ι} (ht : edge C r T) :
    T.card = r+1 ∧ rk C T = r := by
  have hl := dep_rk C ht.2
  have hg := edge_rk C ht
  have hh := dep_budget C hc hi hp (hg.trans_lt hp.2.2.1) (e := 1) hl
  have hm := ht.1
  rw [one_mul] at hh
  omega

theorem twice_le {r k : ℕ} (_hr : 0 < r) (hd : r ∣ k) (hl : r < k) : 2*r ≤ k := by
  have h : 2 ≤ k/r := by
    change 1 < k/r
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    rwa [one_mul,Nat.div_mul_cancel hd]
  exact (Nat.mul_le_mul_right _ h).trans_eq (Nat.div_mul_cancel hd)

def edgeLaw : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → info C r →
    structural k r d (Fintype.card ι) →
    (∀ T, edge C r T → T.card = r+1) ∧
    ∀ T U, edge C r T → edge C r U → T ≠ U → Disjoint T U

theorem edgeLaw_proof : edgeLaw := by
  intro K f fk ι fi di k C d r hc hi hp
  refine ⟨fun T h => (edge_full C hc hi hp h).1,?_⟩
  intro T U ht hu hne
  obtain ⟨hT,htr⟩ := edge_full C hc hi hp ht
  obtain ⟨hU,_⟩ := edge_full C hc hi hp hu
  have hsub : ¬U ⊆ T := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hsub
  have h := dep_growth C hu.2 hj hj'
  have he : rk C (T ∪ U) + 2 ≤ (T ∪ U).card := by omega
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hn
  have h₀ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  have h₁ := card_union_add_card_inter T U
  have h₂ := twice_le hp.1 hp.2.1 hp.2.2.1
  have hh := dep_budget C hc hi hp (show rk C (T ∪ U) < k by omega) he
  omega

noncomputable def edges (r : ℕ) : Finset (Finset ι) := univ.filter (edge C r)

omit [DecidableEq ι] in
theorem mem_edges {r : ℕ} {T : Finset ι} : T ∈ edges C r ↔ edge C r T := by simp [edges]

theorem covered (r : ℕ) : (edges C r).biUnion id = shortSet C r := by
  ext i
  simp only [mem_biUnion,mem_edges,id_eq,mem_short,recover_edge]

omit [Fintype ι] in
theorem rank_blocks (F : Finset (Finset ι)) :
    rk C (F.biUnion id) ≤ ∑ T ∈ F, rk C T := by
  induction F using Finset.induction_on with
  | empty => simp [rk_empty]
  | @insert T F ht ih =>
    rw [biUnion_insert,sum_insert ht]
    exact (rk_subadd C _ _).trans (Nat.add_le_add_left ih _)

theorem blocks_rank {r : ℕ} {F : Finset (Finset ι)} (hf : F ⊆ edges C r) :
    rk C (F.biUnion id) ≤ F.card*r := by
  apply (rank_blocks C F).trans
  apply le_trans (sum_le_sum fun T h => edge_rk C ((mem_edges C).mp (hf h)))
  simp

theorem cost_low {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {i : ι} (hit : i ∈ shortSet C r) :
    atCost C i r := by
  refine ⟨(mem_short C).mp hit,?_⟩
  intro s hs
  by_contra! hlt
  obtain ⟨T,⟨ht,hdep⟩,_⟩ := (recover_edge C).mp hs
  have h := (edge_full C hc hi hp (T := T) ⟨by omega,hdep⟩).1
  omega

def smallParams (k r d n : ℕ) : Prop := structural k r d n ∧ d < r+3

variable [Fintype K]

theorem edge_disjoint {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) :
    ((edges C r : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
  intro T ht U hu h
  exact (edgeLaw_proof K ι k C d r hc hi hp).2 T U ((mem_edges C).mp ht)
    ((mem_edges C).mp hu) h

theorem blocks_card {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {F : Finset (Finset ι)} (hf : F ⊆ edges C r) :
    (F.biUnion id).card = F.card*(r+1) := by
  have h : (F : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ ht _ hu hne => edge_disjoint C hc hi hp (hf ht) (hf hu) hne
  rw [card_biUnion h]
  exact (sum_congr rfl (fun T ht => (edge_full C hc hi hp ((mem_edges C).mp (hf ht))).1)).trans
    (by simp)

theorem count_edges {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) :
    (edges C r).card = k/r ∧ (shortSet C r).card = k+k/r ∧
    2 ≤ d ∧ (shortSet C r)ᶜ.card = d-2 := by
  have h1 := blocks_rank C (r := r) (Subset.rfl)
  rw [covered,show rk C (shortSet C r) = k from hi] at h1
  obtain ⟨hs,hd⟩ := hp
  have h2 := blocks_card C hc hi hs (Subset.rfl)
  rw [covered,Nat.mul_add,mul_one] at h2
  obtain ⟨hr,hdiv,hk,hn⟩ := hs
  have hu := card_le_univ (shortSet C r)
  have he := Nat.div_mul_cancel hdiv
  have h3 : k/r ≤ (edges C r).card := Nat.le_of_mul_le_mul_right (he.trans_le h1) hr
  have h4 : (edges C r).card ≤ k/r := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_right r hlt
    rw [Nat.succ_mul,he] at hh
    omega
  have heq := le_antisymm h4 h3
  rw [heq,he] at h2
  rw [card_compl]
  exact ⟨heq,h2,by omega,by omega⟩

theorem restricted_count (L : Finset ι) {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) :
    ∑ T ∈ edges C r, (L ∩ T).card = (L ∩ shortSet C r).card := by
  rw [← covered, inter_biUnion, card_biUnion]
  · rfl
  intro T ht U hu h
  exact (edge_disjoint C hc hi hp.1 ht hu h).mono inter_subset_right inter_subset_right

noncomputable def units (B : Fin k ↪ ι) : Finset ι := univ.image B

def systematic (B : Fin k ↪ ι) : Prop := ∀ j, C (B j) = Pi.single j 1

def systematicInfo (B : Fin k ↪ ι) (r : ℕ) : Prop :=
  systematic C B ∧ ∀ j, recover C (B j) r

def partition3 (I L H : Finset ι) : Prop :=
  Disjoint I L ∧ Disjoint I H ∧ Disjoint L H ∧ I ∪ L ∪ H = univ

def canonical (B : Fin k ↪ ι) (r d : ℕ) : Prop :=
  systematic C B ∧ ∃ L H : Finset ι, partition3 (units B) L H ∧
    L.card = k/r ∧ H.card = d-2 ∧
    (∀ i ∈ L, (nz (C i)).card = r) ∧
    ((L : Set ι).PairwiseDisjoint fun i => nz (C i)) ∧
    (L.biUnion fun i => nz (C i)) = univ ∧
    ∀ i ∈ H, (nz (C i)).card = k

omit [Fintype K] [Fintype ι] in
theorem unit_mem (B : Fin k ↪ ι) (j : Fin k) : B j ∈ units B :=
  mem_image.mpr ⟨j,mem_univ _,rfl⟩

omit [Fintype K] [Fintype ι] in
theorem units_card (B : Fin k ↪ ι) : (units B).card = k := by
  rw [units,card_image_of_injective _ B.injective,card_univ,Fintype.card_fin]

omit [Fintype K] [Fintype ι] in
theorem units_rank {B : Fin k ↪ ι} (hs : systematic C B) : rk C (units B) = k := by
  apply le_antisymm (rk_le C _) (le_of_not_gt fun h => ?_)
  obtain ⟨x,hx,h0⟩ := (rk_deficient C _).mp h
  apply hx
  ext j
  have ht := h0 (B j) (unit_mem B j)
  rwa [enc,hs,single_dotProduct,one_mul] at ht

omit [Fintype K] in
theorem units_subset {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    units B ⊆ shortSet C r := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (mem_short C).mpr (hs.2 j)

omit [Fintype K] in
theorem sys_info {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    info C r :=
  le_antisymm (rk_le C _) ((units_rank C hs.1).symm.trans_le (rk_mono C (units_subset C hs)))

noncomputable def light (B : Fin k ↪ ι) (r : ℕ) := shortSet C r \ units B

omit [Fintype K] in
theorem split3 {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    partition3 (units B) (light C B r) (shortSet C r)ᶜ := by
  have h := units_subset C hs
  rw [partition3,light,union_sdiff_of_subset h,sup_compl_eq_top]
  refine ⟨disjoint_sdiff_self_right,?_,?_,rfl⟩
  · exact Finset.disjoint_left.mpr fun i hi hu => mem_compl.mp hu (h hi)
  exact Finset.disjoint_left.mpr fun i hi hu => mem_compl.mp hu (mem_sdiff.mp hi).1

theorem light_card {B : Fin k ↪ ι} {r d : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) :
    (light C B r).card = k/r := by
  rw [light,card_sdiff_of_subset (units_subset C hs),
    (count_edges C hc (sys_info C hs) hp).2.1,units_card,Nat.add_sub_cancel_left]

omit [Fintype K] in
theorem edge_light {B : Fin k ↪ ι} {r : ℕ} (hs : systematic C B)
    {T : Finset ι} (ht : T ∈ edges C r) : 1 ≤ (light C B r ∩ T).card := by
  have he := (mem_edges C).mp ht
  have hnot : ¬T ⊆ units B := by
    intro h
    have hh := rk_growth C h
    rw [units_rank C hs,units_card] at hh
    have h1 := dep_rk C he.2
    omega
  obtain ⟨i,hi,hb⟩ := not_subset.mp hnot
  have hm : i ∈ shortSet C r :=
    (mem_short C).mpr ((recover_edge C).mpr ⟨T,he,hi⟩)
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,hb⟩,hi⟩⟩

theorem only_light {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r) :
    (light C B r ∩ T).card = 1 := by
  have hi := sys_info C hs
  have le (U) (hu : U ∈ edges C r) := edge_light C hs.1 hu
  have he : (∑ _ ∈ edges C r, 1) = ∑ U ∈ edges C r, (light C B r ∩ U).card := by
    rw [restricted_count C _ hc hi hp,sum_const,smul_eq_mul,mul_one,(count_edges C hc hi hp).1]
    have hsub : light C B r ⊆ shortSet C r := sdiff_subset
    rw [inter_eq_left.mpr hsub,light_card C hs hc hp]
  exact ((sum_eq_sum_iff_of_le le).mp he T ht).symm

theorem single_parity {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r)
    {i : ι} (hil : i ∈ light C B r) (hit : i ∈ T) : T.erase i ⊆ units B := by
  have hh := only_light C hs hc hp ht
  obtain ⟨a,ha⟩ := card_eq_one.mp hh
  have he (x) (hx : x ∈ light C B r) (htx : x ∈ T) : x = a := by
    have := mem_inter.mpr ⟨hx,htx⟩
    rwa [ha,mem_singleton] at this
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_contra hn
  have hjl : j ∈ light C B r := mem_sdiff.mpr
    ⟨(mem_short C).mpr ((recover_edge C).mpr ⟨T,(mem_edges C).mp ht,hj⟩),hn⟩
  exact hne ((he j hjl hj).trans (he i hil hit).symm)

omit [Fintype K] [Fintype ι] in
theorem basis_entry {B : Fin k ↪ ι} (hs : systematic C B) {i : ι}
    (hi : i ∈ units B) (j : Fin k) :
    C i j = if i = B j then 1 else 0 := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  rw [hs a]
  simp [Pi.single_apply,eq_comm]

omit [Fintype K] [Fintype ι] in
theorem basis_dep {B : Fin k ↪ ι} (hs : systematic C B) {T : Finset ι} (ht : dep C T)
    {i : ι} (hi : i ∈ T) (hn : i ∉ units B) (hB : T.erase i ⊆ units B) (j : Fin k) :
    C i j ≠ 0 ↔ B j ∈ T := by
  obtain ⟨_,a,ha,he⟩ := ht
  have hs' : (∑ x ∈ T.erase i, a x • C x) j =
      if B j ∈ T.erase i then a (B j) else 0 := by
    rw [Finset.sum_apply j (T.erase i) (fun x => a x • C x)]
    calc
      _ = ∑ x ∈ T.erase i, if x = B j then a x else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [Pi.smul_apply,basis_entry C hs (hB hx),smul_eq_mul]
        split <;> simp
      _ = _ := by simp
  have hT : B j ≠ i := fun hh => hn (hh ▸ unit_mem B j)
  have hsum := congrFun ((sum_erase_add T (fun x => a x • C x) hi).trans he) j
  simp only [Pi.add_apply,hs',Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mem_erase,and_iff_right hT] at hsum
  by_cases h : B j ∈ T
  · rw [ite_eq_left h] at hsum
    exact iff_of_true (fun hz => ha _ h (by simpa [hz] using hsum)) h
  rw [ite_eq_right h,zero_add] at hsum
  simp [h,(mul_eq_zero.mp hsum).resolve_left (ha i hi)]

theorem local_support {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r)
    {i : ι} (hil : i ∈ light C B r) (hit : i ∈ T) (j : Fin k) : C i j ≠ 0 ↔ B j ∈ T :=
  basis_dep C hs.1 ((mem_edges C).mp ht).2 hit (mem_sdiff.mp hil).2 (single_parity C hs hc hp ht hil hit) j

theorem local_weight {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {i : ι}
    (hil : i ∈ light C B r) : (nz (C i)).card = r := by
  obtain ⟨T,he,hit⟩ := (recover_edge C).mp
    ((mem_short C).mp (mem_sdiff.mp hil).1)
  have ht := (mem_edges C).mpr he
  have hsupp : (nz (C i)).image B = T.erase i := by
    ext v
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      refine mem_erase.mpr ⟨fun hh => (mem_sdiff.mp hil).2 (hh ▸ unit_mem B j),?_⟩
      exact (local_support C hs hc hp ht hil hit j).mp (mem_nz.mp hj)
    intro hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (single_parity C hs hc hp ht hil hit hv)
    exact mem_image.mpr ⟨j,mem_nz.mpr ((local_support C hs hc hp ht hil hit j).mpr
      (mem_erase.mp hv).2),rfl⟩
  rw [← card_image_of_injective _ B.injective,hsupp,card_erase_of_mem hit,
    (edge_full C hc (sys_info C hs) hp.1 he).1]
  omega

theorem local_cover {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) (j : Fin k) :
    ∃! i, i ∈ light C B r ∧ C i j ≠ 0 := by
  obtain ⟨T,ht,hj⟩ := (recover_edge C).mp (hs.2 j)
  have hT := (mem_edges C).mpr ht
  obtain ⟨i,he⟩ := card_eq_one.mp (only_light C hs hc hp hT)
  have hh : i ∈ light C B r ∩ T := by simp [he]
  obtain ⟨hil,hit⟩ := mem_inter.mp hh
  refine ⟨i,⟨hil,(local_support C hs hc hp hT hil hit j).mpr hj⟩,?_⟩
  rintro v ⟨hl,hv⟩
  obtain ⟨U,hu,hvu⟩ := (recover_edge C).mp ((mem_short C).mp (mem_sdiff.mp hl).1)
  have hU := (mem_edges C).mpr hu
  have hj' := (local_support C hs hc hp hU hl hvu j).mp hv
  have het : T = U := by
    by_contra hn
    exact Finset.disjoint_left.mp (edge_disjoint C hc (sys_info C hs) hp.1 hT hU hn) hj hj'
  have hw : v ∈ light C B r ∩ T := mem_inter.mpr ⟨hl,het.symm ▸ hvu⟩
  rwa [he,mem_singleton] at hw

theorem weight_witness {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) (j : Fin k) :
    ∃ i ∈ light C B r, C i j ≠ 0 ∧
      nz (enc C (Pi.single j 1)) = {B j,i} ∪ (shortSet C r)ᶜ ∧
      (nz (enc C (Pi.single j 1))).card = d := by
  obtain ⟨i,⟨hl,hj⟩,hu⟩ := local_cover C hs hc hp j
  let W := nz (enc C (Pi.single j 1))
  have hsub : W ⊆ {B j,i} ∪ (shortSet C r)ᶜ := by
    intro v hv
    have h : C v j ≠ 0 := by
      simpa [enc,dotProduct_single] using mem_nz.mp hv
    by_cases hv' : v ∈ shortSet C r
    · apply mem_union_left
      by_cases hB : v ∈ units B
      · rw [basis_entry C hs.1 hB] at h
        exact mem_insert.mpr (Or.inl (by split at h <;> simp_all only [ne_eq,not_true_eq_false]))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hu v ⟨mem_sdiff.mpr ⟨hv',hB⟩,h⟩)))
    exact mem_union_right _ (mem_compl.mpr hv')
  have hx : (Pi.single j 1 : Fin k → K) ≠ 0 := by
    intro hz
    have hh := congrFun hz j
    simp at hh
  have ha : d ≤ W.card := hc.2.2.2 _ hx
  have hb := card_union_le ({B j,i} : Finset ι) (shortSet C r)ᶜ
  have hne : B j ≠ i := fun he => (mem_sdiff.mp hl).2 (he ▸ unit_mem B j)
  obtain ⟨_,_,hd,hf⟩ := count_edges C hc (sys_info C hs) hp
  rw [card_pair hne,hf] at hb
  have hw := card_le_card hsub
  have heq : W = {B j,i} ∪ (shortSet C r)ᶜ := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨i,hl,hj,heq,?_⟩
  change W.card = d
  omega

theorem dense {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι))
    {v : ι} (hv : v ∉ shortSet C r) : ∀ j, C v j ≠ 0 := by
  intro j
  obtain ⟨i,_,_,he,_⟩ := weight_witness C hs hc hp j
  have hh : v ∈ nz (enc C (Pi.single j 1)) :=
    he.symm ▸ mem_union_right _ (mem_compl.mpr hv)
  simpa [enc,dotProduct_single] using mem_nz.mp hh

def smallCanonical : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r → canonical C B r d

theorem smallCanonical_proof : smallCanonical := by
  intro K f fk ι fi di k C d r hc hp B hs
  have hh := count_edges C hc (sys_info C hs) hp
  refine ⟨hs.1,light C B r,(shortSet C r)ᶜ,split3 C hs,light_card C hs hc hp,hh.2.2.2,
    fun _ hl => local_weight C hs hc hp hl,?_,?_,?_⟩
  · intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro j hja hjb
    obtain ⟨i,_,hu⟩ := local_cover C hs hc hp j
    exact hne ((hu a ⟨ha,mem_nz.mp hja⟩).trans (hu b ⟨hb,mem_nz.mp hjb⟩).symm)
  · apply eq_univ_of_forall
    intro j
    obtain ⟨i,⟨hi,hj⟩,_⟩ := local_cover C hs hc hp j
    exact mem_biUnion.mpr ⟨i,hi,mem_nz.mpr hj⟩
  intro i hi
  have he : nz (C i) = univ := eq_univ_of_forall fun j => mem_nz.mpr (dense C hs hc hp
    (mem_compl.mp hi) j)
  rw [he,card_univ,Fintype.card_fin]

variable {U τ : Type} [AddCommGroup U] [Module K U] [Fintype U]

theorem kernel_count (f : U →ₗ[K] K) (hf : f ≠ 0) :
    (univ.filter fun x => f x = 0).card * Fintype.card K ≤ Fintype.card U := by
  let A := univ.filter fun x => f x = 0
  change A.card * Fintype.card K ≤ Fintype.card U
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let e : A × K → U := fun p => p.1.val + p.2 • v
  have inj : Function.Injective e := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ h
    change x + a • v = y + b • v at h
    have he := congrArg f h
    simp only [map_add,map_smul,(mem_filter.mp hx).2,(mem_filter.mp hy).2,
      zero_add,smul_eq_mul] at he
    have ht := mul_right_cancel₀ hv he
    subst b
    have heq := add_right_cancel h
    subst y
    rfl
  simpa using Fintype.card_le_of_injective e inj

theorem avoid_zeros (D : Finset τ) (f : τ → U →ₗ[K] K) (hf : ∀ i ∈ D, f i ≠ 0)
    (hq : D.card < Fintype.card K) : ∃ u : U, ∀ i ∈ D, f i u ≠ 0 := by
  let bad := fun i => univ.filter fun x => f i x = 0
  by_contra! h
  have he : D.biUnion bad = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi,hx⟩ := h x
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hu := Nat.mul_le_mul_right (Fintype.card K)
    (card_biUnion_le (s := D) (t := bad))
  rw [he,card_univ,sum_mul] at hu
  have hv : ∑ i ∈ D, (bad i).card * Fintype.card K ≤ ∑ _ ∈ D, Fintype.card U :=
    sum_le_sum fun i hi => kernel_count (f i) (hf i hi)
  rw [sum_const,smul_eq_mul,mul_comm] at hv
  exact (Nat.mul_lt_mul_of_pos_left hq Fintype.card_pos).not_ge (hu.trans hv)

noncomputable def orth (L : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {y | ∀ x ∈ L, x ⬝ᵥ y = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun {x y} hx hy v hv => by rw [dotProduct_add,hx v hv,hy v hv,zero_add]
  smul_mem' := fun a y hy v hv => by rw [dotProduct_smul,hy v hv,smul_zero]

omit [Fintype K] in
theorem orth_orth (L : Submodule K (ι → K)) {v : ι → K} :
    v ∈ L ↔ ∀ y ∈ orth L, v ⬝ᵥ y = 0 := by
  constructor
  · exact fun hv _ hy => hy _ hv
  intro h
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨x,rfl⟩ := (dotProductEquiv K ι).surjective f
  have he : x ∈ orth L := fun u hu => (dotProduct_comm u x).trans (hk hu)
  exact hf ((dotProduct_comm x v).trans (h x he))

def core (L : Submodule K (ι → K)) (S : Finset ι) : Prop :=
  ∀ a ∈ L, nz a ⊆ S → a = 0

def general (L : Submodule K (ι → K)) : Prop :=
  (∀ a ∈ L, (∑ i, a i • C i) = 0) ∧ ∀ S : Finset ι, S.card = k → core L S → rk C S = k

omit [Fintype K] [DecidableEq ι] in
theorem smaller_core {L : Submodule K (ι → K)} {S T : Finset ι} (h : S ⊆ T)
    (hc : core L T) : core L S := fun a ha hn => hc a ha (hn.trans h)

omit [Fintype K] in
theorem columns_relation {S : Finset ι} (h : k < S.card) :
    ∃ a : ι → K, a ≠ 0 ∧ nz a ⊆ S ∧ (∑ i, a i • C i) = 0 := by
  have hn : ¬ LinearIndependent K (fun i : S => C i) := by
    intro hh
    have hl := hh.fintype_card_le_finrank
    rw [Fintype.card_coe,finrank_pi,Fintype.card_fin] at hl
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let a : ι → K := fun j => if hj : j ∈ S then g ⟨j,hj⟩ else 0
  have he : nz a ⊆ S := by
    intro j hj
    by_contra hjs
    exact mem_nz.mp hj (by simp [a,hjs])
  refine ⟨a,fun hz => hi (by simpa [a] using congrFun hz i.val),he,?_⟩
  rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [a,hj]),
    ← S.sum_attach (fun j => a j • C j)]
  change (∑ j : S, a j • C j) = 0
  simpa [a] using hg

omit [Fintype K] [DecidableEq ι] in
theorem prepend_rank {S : Finset ι} {y a : ι → K}
    (h : rk C S = k) (ha : nz a ⊆ S) (h0 : (∑ i, a i • C i) = 0)
    (hy : a ⬝ᵥ y ≠ 0) :
    rk (fun i => Fin.cons (y i) (C i) : ι → Fin (k+1) → K) S = k+1 := by
  let D : ι → Fin (k+1) → K := fun i => Fin.cons (y i) (C i)
  refine le_antisymm (rk_le D _) (le_of_not_gt fun hn => ?_)
  obtain ⟨x,hx,he⟩ := (rk_deficient D S).mp hn
  let z : Fin k → K := fun j => x j.succ
  have heq (i : ι) : enc D x i = y i * x 0 + enc C z i := by
    simp [enc,dotProduct,Fin.sum_univ_succ,D,z]
  have hsum : (a ⬝ᵥ y)*x 0 + (∑ i, a i • C i) ⬝ᵥ z = 0 := by
    rw [sum_dotProduct]
    conv_lhs => lhs; lhs; unfold dotProduct
    rw [sum_mul,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [smul_dotProduct,smul_eq_mul,mul_assoc,← mul_add]
    by_cases hi : i ∈ S
    · exact mul_eq_zero_of_right _ ((heq i).symm.trans (he i hi))
    have hi0 : a i = 0 := by_contra fun hne => hi (ha (mem_nz.mpr hne))
    rw [hi0,zero_mul]
  rw [h0,zero_dotProduct,add_zero] at hsum
  have hz := (mul_eq_zero.mp hsum).resolve_left hy
  have z0 : z = 0 := by
    by_contra hm
    have hl := (rk_deficient C S).mpr ⟨z,hm,fun i hi => by
      simpa [heq,hz] using he i hi⟩
    omega
  apply hx
  funext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ j => exact congrFun z0 j

omit [Fintype K] [DecidableEq ι] in
theorem prepend_orth {L : Submodule K (ι → K)} {y : ι → K}
    (h : ∀ a ∈ L, (∑ i, a i • C i) = 0) (hy : y ∈ orth L) :
    ∀ a ∈ L, (∑ i, a i • (Fin.cons (y i) (C i) : Fin (k+1) → K)) = 0 := by
  intro a ha
  funext j
  rw [Finset.sum_apply j univ (fun i => a i • (Fin.cons (y i) (C i) : Fin (k+1) → K))]
  cases j using Fin.cases with
  | zero =>
    simp only [Pi.smul_apply,Fin.cons_zero,smul_eq_mul]
    exact hy a ha
  | succ j =>
    simpa only [Pi.smul_apply,Fin.cons_succ,Finset.sum_apply,Pi.zero_apply] using congrFun (h a ha) j

theorem generic_aux (L : Submodule K (ι → K)) (D : Finset (Finset ι))
    (hh : ∀ S ∈ D, core L S) (hq : D.card < Fintype.card K)
    (m : ℕ) (hc : ∀ S ∈ D, m ≤ S.card) :
    ∃ F : ι → Fin m → K, (∀ a ∈ L, (∑ i, a i • F i) = 0) ∧ ∀ S ∈ D, rk F S = m := by
  induction m with
  | zero =>
    refine ⟨0,fun _ _ => by simp,fun S _ => Nat.eq_zero_of_le_zero (rk_le (K := K) (k := 0) (0 : ι → Fin 0 → K) S)⟩
  | succ m ih =>
    obtain ⟨F,hF,hS⟩ := ih fun S h => Nat.le_of_succ_le (hc S h)
    have ex (S : Finset ι) (hs : S ∈ D) := columns_relation F (hc S hs)
    choose! a ha hn hz using ex
    let f := fun S => (dotProductEquiv K ι (a S)).comp (orth L).subtype
    have hf (S) (hs : S ∈ D) : f S ≠ 0 := by
      intro h
      apply ha S hs
      apply hh S hs _ _ (hn S hs)
      apply (orth_orth L).mpr
      intro y hy
      exact LinearMap.congr_fun h ⟨y,hy⟩
    obtain ⟨y,hy⟩ := avoid_zeros D f hf hq
    exact ⟨fun i => Fin.cons (y.val i) (F i),prepend_orth F hF y.property,
      fun S hs => prepend_rank F (hS S hs) (hn S hs) (hz S hs) (hy S hs)⟩

theorem generic_exists (L : Submodule K (ι → K)) (k : ℕ)
    (hq : (Fintype.card ι)^k < Fintype.card K) :
    ∃ C : ι → Fin k → K, general C L := by
  let D := (univ.powersetCard k).filter (core L)
  have hc : D.card < Fintype.card K := by
    refine lt_of_le_of_lt (card_filter_le _ _) ?_
    rw [card_powersetCard,card_univ]
    exact (Nat.choose_le_pow _ _).trans_lt hq
  obtain ⟨F,hF,hS⟩ := generic_aux L D (fun _ h => (mem_filter.mp h).2) hc k
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2.ge)
  exact ⟨F,hF,fun S hs h => hS S (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,hs⟩,h⟩)⟩

omit [Fintype K] [DecidableEq ι] in
theorem full_if_core {L : Submodule K (ι → K)} (h : general C L) {S : Finset ι}
    (hc : core L S) (hl : k ≤ S.card) : rk C S = k := by
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq hl
  exact le_antisymm (rk_le C _) ((h.2 T hk (smaller_core ht hc)).symm.trans_le (rk_mono C ht))

omit [Fintype K] [DecidableEq ι] in
theorem gen_dep {L : Submodule K (ι → K)} (h : general C L) {a : ι → K}
    (ha : a ∈ L) (hn : a ≠ 0) :
    dep C (nz a) := (dep_dual C).mpr ⟨a,hn,(dot_check C a).mpr (h.1 a ha),rfl⟩

omit [Fintype K] in
theorem gen_recover {L : Submodule K (ι → K)} (h : general C L) {a : ι → K}
    (ha : a ∈ L) {i : ι} (hi : i ∈ nz a) {r : ℕ} (hr : (nz a).card ≤ r+1) :
    recover C i r := by
  have hn : a ≠ 0 := fun h0 => mem_nz.mp hi (congrFun h0 i)
  exact (recover_edge C).mpr ⟨nz a,⟨hr,gen_dep C h ha hn⟩,hi⟩

omit [Fintype K] in
theorem full_of_dist {d : ℕ} (hd : 0 < d) (h : distAtLeast C d) :
    rk C univ = k := by
  refine le_antisymm (rk_le C _) (le_of_not_gt fun he => ?_)
  have hh := (distance_iff C d).mp h _ he
  rw [card_univ] at hh
  omega

variable {t r g : ℕ}

noncomputable def whole (P : Fin t → Finset ι) (S : Finset ι) :=
  univ.filter fun i => P i ⊆ S

def packets (P : Fin t → Finset ι) (r : ℕ) : Prop :=
  (∀ i, (P i).card = r+1) ∧ Pairwise fun i j => Disjoint (P i) (P j)

omit [Fintype ι] in
theorem whole_mem {P : Fin t → Finset ι} {S : Finset ι} {i : Fin t} :
    i ∈ whole P S ↔ P i ⊆ S := by simp [whole]

omit [Fintype ι] in
theorem packet_count {P : Fin t → Finset ι} (hp : packets P r) (A : Finset (Fin t)) :
    (A.biUnion P).card = A.card*(r+1) := by
  rw [card_biUnion (show (A : Set (Fin t)).PairwiseDisjoint P from
    fun _ _ _ _ h => hp.2 h)]
  simp [hp.1]

omit [Fintype ι] in
theorem packet_le {P : Fin t → Finset ι} (hp : packets P r) (S : Finset ι) :
    (whole P S).card*(r+1) ≤ S.card := by
  rw [← packet_count hp]
  exact card_le_card (biUnion_subset.mpr fun _ hi => whole_mem.mp hi)

omit [Fintype ι] in
theorem prune (P : Fin t → Finset ι) (hp : packets P r) (S : Finset ι) :
    ∃ U ⊆ S, S.card ≤ U.card + (whole P S).card ∧ ∀ i, ¬ P i ⊆ U := by
  have hh (i) : (P i).Nonempty := card_pos.mp (by rw [hp.1];omega)
  choose f hf using hh
  let B := (whole P S).image f
  have hB : B ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact whole_mem.mp hi (hf _)
  refine ⟨S \ B,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hB
    have hb : B.card ≤ (whole P S).card := card_image_le
    omega
  · intro i h
    have hi := whole_mem.mpr (show P i ⊆ S from h.trans sdiff_subset)
    exact (mem_sdiff.mp (h (hf i))).2 (mem_image.mpr ⟨i,hi,rfl⟩)

omit [Fintype K] in
theorem cover_large_core {L : Submodule K (ι → K)} (h : general C L)
    {P : Fin t → Finset ι} (hp : packets P r)
    (h0 : ∀ S : Finset ι, (∀ i, ¬ P i ⊆ S) → core L S)
    (S : Finset ι) (hs : rk C S < k) :
    S.card < k + (whole P S).card ∧ (whole P S).card*r < k := by
  obtain ⟨U,hu,hc,hh⟩ := prune P hp S
  have hU : U.card < k := by
    by_contra! hv
    exact hs.not_ge ((full_if_core C h (h0 U hh) hv).symm.trans_le (rk_mono C hu))
  have hm := packet_le hp S
  rw [Nat.mul_add,mul_one] at hm
  constructor <;> omega

abbrev Grid (t r : ℕ) := Fin t × Fin (r+1)

def slab (r : ℕ) (i : Fin t) : Finset (Grid t r) := {i} ×ˢ univ

theorem in_slab {x : Grid t r} {i : Fin t} : x ∈ slab r i ↔ x.1 = i := by rw [slab,mem_product];simp

theorem slab_packets (t r : ℕ) : packets (slab (t := t) r) r := by
  refine ⟨fun i => by simp [slab],?_⟩
  intro i j h
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    h ((in_slab.mp hi).symm.trans (in_slab.mp hj))

def exactDist (d : ℕ) : Prop :=
  distAtLeast C d ∧ ∃ x, x ≠ 0 ∧ (nz (enc C x)).card = d

omit [Fintype K] in
theorem tight_dist {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hr : 0 < r) (he : optimalLen (Fintype.card ι) k r d) : exactDist C d := by
  refine ⟨hc.2.2.2,?_⟩
  by_contra! hh
  have hf : isCode C (d+1) := by
    refine ⟨hc.1,Nat.succ_pos _,hc.2.2.1,?_⟩
    intro x hx
    have hl := hc.2.2.2 x hx
    exact Nat.lt_of_le_of_ne hl (hh x hx).symm
  have := lower_r C hf hr hi
  unfold optimalLen at he
  omega

abbrev Slots (t r g : ℕ) := Grid t r ⊕ Fin g

def packet (r g : ℕ) (i : Fin t) : Finset (Slots t r g) :=
  (slab r i).map Function.Embedding.inl

def leftSlots (t r g : ℕ) : Finset (Slots t r g) :=
  univ.map Function.Embedding.inl

theorem slots_card (t r g : ℕ) : Fintype.card (Slots t r g) = t*r+t+g := by
  simp [Slots,Grid,Nat.mul_add]

theorem packet_left {i j : Fin t} {x : Fin (r+1)} :
    Sum.inl (i,x) ∈ packet r g j ↔ i = j := by simp [packet,in_slab]

theorem packet_right {j : Fin t} {x : Fin g} : Sum.inr x ∉ packet r g j := by
  simp [packet]

theorem packet_family (t r g : ℕ) : packets (packet (t := t) r g) r := by
  refine ⟨fun i => by rw [packet,card_map,(slab_packets t r).1],?_⟩
  intro i j hn
  apply Finset.disjoint_left.mpr
  rintro (⟨a,b⟩|x) ha hb
  · exact hn ((packet_left.mp ha).symm.trans (packet_left.mp hb))
  exact packet_right ha

theorem left_card (t r g : ℕ) : (leftSlots t r g).card = t*r+t := by
  simp [leftSlots,Grid,Nat.mul_add]

theorem packet_subset (r g : ℕ) (i : Fin t) : packet r g i ⊆ leftSlots t r g :=
  map_subset_map.mpr (subset_univ _)

def packetWord (w : Fin (r+1) → K) (g : ℕ) (i : Fin t) : Slots t r g → K
  | .inl (j,x) => if j = i then w x else 0
  | .inr _ => 0

omit [Fintype K] in
theorem packetWord_nz {w : Fin (r+1) → K} (hw : ∀ j, w j ≠ 0) (g : ℕ) (i : Fin t) :
    nz (packetWord w g i) = packet r g i := by
  ext z
  rcases z with ⟨j,x⟩|x
  · simp [packetWord,mem_nz,packet_left,hw]
  simp [packetWord,mem_nz,packet_right]

omit [Fintype K] [DecidableEq ι] in
theorem change_general {L : Submodule K (ι → K)} (h : general C L)
    (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) : general (φ ∘ C) L := by
  constructor
  · intro a ha
    have he := congrArg φ (h.1 a ha)
    simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using he
  intro S hs hc
  have hr := φ.finrank_map_eq (space C S)
  rw [space,Submodule.map_span,Set.image_image] at hr
  exact hr.trans (h.2 S hs hc)

omit [Fintype K] [Fintype ι] in
theorem standard_basis (I : Finset ι) (hi : I.card = k) (hr : rk C I = k) :
    ∃ (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) (B : Fin k ↪ ι),
    systematic (φ ∘ C) B ∧ units B = I := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin k) = Fintype.card I by
    rw [Fintype.card_fin,Fintype.card_coe,hi])
  let B : Fin k ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))
  have hu : units B = I := by
    ext i
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (e j).property
    intro hx
    exact mem_image.mpr ⟨e.symm ⟨i,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hs : ⊤ ≤ Submodule.span K (Set.range (C ∘ B)) := by
    have hh := hr
    have he : space C I = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_pi,Fintype.card_fin];exact hh)
    rw [← hu,space,units,coe_image,coe_univ,Set.image_univ,← Set.range_comp] at he
    exact he.ge
  have hl := linearIndependent_of_top_le_span_of_card_eq_finrank hs (finrank_pi _).symm
  let b := Module.Basis.mk hl hs
  refine ⟨b.equivFun,B,?_,hu⟩
  intro j
  have he : b j = C (B j) := Module.Basis.mk_apply hl hs j
  funext a
  rw [Function.comp_apply,← he,b.equivFun_self,Pi.single_apply]
  simp only [show a = j ↔ j = a from eq_comm]

omit [Fintype K] in
theorem standardize {L : Submodule K (ι → K)} (h : general C L)
    (I : Finset ι) (hi : I.card = k) (hc : core L I) :
    ∃ (D : ι → Fin k → K) (B : Fin k ↪ ι), general D L ∧ systematic D B ∧ units B = I := by
  obtain ⟨φ,B,hs,hu⟩ := standard_basis C I hi (h.2 I hi hc)
  exact ⟨φ ∘ C,B,change_general C h φ,hs,hu⟩

-- t+1 complete packets, followed by g ungrouped columns.
def packetSpace (K : Type) [Field K] (t r g : ℕ) : Submodule K (Slots t r g → K) where
  carrier := {x | (∀ i a b, x (.inl (i,a)) = x (.inl (i,b))) ∧ ∀ j, x (.inr j) = 0}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨fun i a b => ?_,fun j => ?_⟩
    · rw [Pi.add_apply,Pi.add_apply,hx i a b,hy i a b]
    rw [Pi.add_apply,hx',hy',add_zero]
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨fun i a b => ?_,fun j => ?_⟩
    · rw [Pi.smul_apply,Pi.smul_apply,hx i a b]
    rw [Pi.smul_apply,hx',smul_zero]

omit [Fintype K] in
theorem single_packet (g r : ℕ) (i : Fin t) :
    packetWord (fun _ : Fin (r+1) => (1:K)) g i ∈ packetSpace K t r g :=
  ⟨fun _ _ _ => rfl,fun _ => rfl⟩

omit [Fintype K] in
theorem no_packet_core (U : Finset (Slots t r g)) (hu : ∀ i, ¬ packet r g i ⊆ U) :
    core (packetSpace K t r g) U := by
  rintro x ⟨hx,hx'⟩ hn
  funext v
  rcases v with ⟨i,j⟩|j
  · by_contra hh
    apply hu i
    rintro (⟨l,u⟩|w) hw
    · have he : l = i := packet_left.mp hw
      subst l
      exact hn (mem_nz.mpr (by rwa [hx i u j]))
    exact (packet_right hw).elim
  exact hx' j

-- Only the marked position p in packet zero is chosen as a systematic slot.
theorem choose_core (K : Type) [Field K] (t r g k : ℕ) (hr : 2 ≤ r)
    (hk : 0 < k) (he : t*r = k) :
    ∃ I ⊆ leftSlots (t+1) r g, I.card = k ∧ core (packetSpace K (t+1) r g) I ∧
    ∃ p ∈ I, p ∈ packet r g (0 : Fin (t+1)) ∧ I ∩ packet r g (0 : Fin (t+1)) = {p} := by
  let P := packet r g (0 : Fin (t+1))
  let A := leftSlots (t+1) r g \ P
  let p : Slots (t+1) r g := .inl (0,0)
  have hp : p ∈ P := packet_left.mpr rfl
  have hP : P ⊆ leftSlots (t+1) r g := packet_subset _ _ _
  have hsize : P.card = r+1 := (packet_family _ _ _).1 _
  have hA : A.card = k + t := by
    rw [show A = _ from rfl,card_sdiff_of_subset hP,left_card,hsize,Nat.succ_mul,he]
    omega
  obtain ⟨W,hw,hwcard,hn⟩ := prune _ (packet_family (t+1) r g) A
  have hm := card_le_univ (whole (packet r g) A)
  rw [Fintype.card_fin] at hm
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show k-1 ≤ W.card by omega)
  have hout : ∀ x ∈ U, x ∉ P := fun _ hx => (mem_sdiff.mp (hw (hu hx))).2
  have hnot : p ∉ U := fun hx => hout p hx hp
  have hh : insert p U ∩ P = {p} := by
    ext x
    rw [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hx => hout x hx h.2),
      fun h => ⟨Or.inl h,h.symm ▸ hp⟩⟩
  refine ⟨insert p U,insert_subset (hP hp) (hu.trans (hw.trans sdiff_subset)),
    by rw [card_insert_of_notMem hnot,hc];omega,no_packet_core _ ?_,p,
    mem_insert_self _ _,hp,hh⟩
  intro i hs
  by_cases hi : i = 0
  · subst i
    change P ⊆ insert p U at hs
    rw [inter_eq_right.mpr hs] at hh
    rw [hh,card_singleton] at hsize
    omega
  apply hn i
  intro x hx
  have hne : x ≠ p := fun h => hi ((packet_left.mp (h ▸ hx : p ∈ packet r g i)).symm)
  exact hu ((mem_insert.mp (hs hx)).resolve_left hne)

-- For a column expressed in the systematic basis, the column together
-- with the basis elements in its support is an actual dependency.
omit [Fintype K] [Fintype ι] in
theorem column_dep {B : Fin k ↪ ι} (hs : systematic C B) {x : ι} (hx : x ∉ units B) :
    dep C (insert x ((nz (C x)).map B)) := by
  let a := fun j => if j = x then (-1:K) else C j ⬝ᵥ C x
  have hn (i) : B i ≠ x := fun he => hx (he ▸ unit_mem B i)
  have ha (i) : a (B i) = C x i := by simp [a,hn i,hs i,single_dotProduct]
  have hnot : x ∉ (nz (C x)).map B := by
    intro h
    obtain ⟨i,_,he⟩ := mem_map.mp h
    exact hn i he
  refine ⟨insert_nonempty _ _,a,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · simp [a]
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    rw [ha]
    exact mem_nz.mp hi
  have hv : ∑ j ∈ (nz (C x)).map B, a j • C j = C x := by
    rw [sum_map]
    funext i
    unfold systematic at hs
    simp only [Finset.sum_apply,ha,hs,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    by_cases h : C x i = 0 <;> simp [mem_nz,h]
  rw [sum_insert hnot,hv,show a x = -1 from by simp [a],neg_one_smul,neg_add_cancel]

-- A canonical local parity would give a second edge containing p, with r
-- systematic positions. The actual edge of p has just one such position.
theorem sparse_packet_obstruction {B : Fin k ↪ ι} {d r : ℕ}
    (hc : isCode C d) (hp : structural k r d (Fintype.card ι))
    (hr : 2 ≤ r) (hs : systematicInfo C B r) {P : Finset ι}
    (he : edge C r P) {p : ι} (hpi : p ∈ units B) (hpm : p ∈ P)
    (hone : units B ∩ P = {p}) :
    ∀ B' : Fin k ↪ ι, ¬ canonical C B' r d := by
  intro B' hcan
  have heq : B = B' := by
    ext i
    by_contra hne
    have hl := cost_low C hc (sys_info C hs) hp ((mem_short C).mpr (hs.2 i))
    have hrep : recover C (B i) 1 := by
      refine ⟨{B' i},by simp [hne],by simp,?_⟩
      rw [hs.1 i,← hcan.1 i]
      exact mem_space C (mem_singleton_self _)
    have := hl.2 1 hrep
    omega
  subst B'
  obtain ⟨_,L,H,hpart,_,_,hwt,_,hcover,_⟩ := hcan
  obtain ⟨i,_,rfl⟩ := mem_image.mp hpi
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp
    (show i ∈ L.biUnion (fun y => nz (C y)) by rw [hcover];exact mem_univ _)
  have hxu : x ∉ units B := fun h => Finset.disjoint_left.mp hpart.1 h hx
  let V := (nz (C x)).map B
  have hV : V ⊆ units B := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    exact unit_mem B j
  have hcV : V.card = r := by rw [show V = _ from rfl,card_map,hwt x hx]
  have hv : edge C r (insert x V) :=
    ⟨by rw [card_insert_of_notMem (fun h => hxu (hV h)),hcV],column_dep C hs.1 hxu⟩
  have heV : insert x V = P := by
    by_contra hn
    have hd := (edgeLaw_proof K ι k C d r hc (sys_info C hs) hp).2 _ _ hv he hn
    exact Finset.disjoint_left.mp hd (mem_insert_of_mem (mem_map.mpr ⟨i,hi,rfl⟩)) hpm
  have hsub : V ⊆ units B ∩ P := by
    intro z hz
    exact mem_inter.mpr ⟨hV hz,by rw [← heV];exact mem_insert_of_mem hz⟩
  have hle := card_le_card hsub
  rw [hone,card_singleton,hcV] at hle
  omega

omit [Fintype K] in
theorem packet_distance {n d : ℕ} (hp : structural k r d n)
    (hn : Fintype.card (Slots t r g) = n)
    (F : Slots t r g → Fin k → K) (h : general F (packetSpace K t r g)) :
    distAtLeast F d := by
  rw [distance_iff]
  intro S hs
  obtain ⟨ha,hb⟩ := cover_large_core F h (packet_family t r g) no_packet_core S hs
  have hu : (whole (packet r g) S).card < k/r := by
    exact Nat.lt_of_mul_lt_mul_right (a := r) (by rw [Nat.div_mul_cancel hp.2.1];exact hb)
  have he := hp.2.2.2
  omega

-- Ensure systematic coordinates all have a group repair. Extra columns
-- need not have one, as in the hypotheses of Theorem 9.
theorem noncanonical_large (t r g k n d : ℕ) (hr : 2 ≤ r)
    (hp : structural k r d n) (he : t*r = k) (hd : d = r+3+g)
    (hq : n^k < Fintype.card K) :
    let J := Slots (t+1) r g
    Fintype.card J = n ∧ ∃ (F : J → Fin k → K) (B : Fin k ↪ J),
      isCode F d ∧ exactDist F d ∧ systematicInfo F B r ∧ ∀ B', ¬ canonical F B' r d := by
  intro J
  have hk := hp.1.trans hp.2.2.1
  have hdiv : k/r = t := by rw [← he,Nat.mul_div_cancel _ hp.1]
  have hj : Fintype.card J = n := by
    change Fintype.card (Slots (t+1) r g) = n
    rw [slots_card,Nat.succ_mul,he]
    have := hp.2.2.2
    omega
  obtain ⟨I,hI,hkI,hcore,p,hpI,hpP,hone⟩ := choose_core K t r g k hr hk he
  obtain ⟨F,hF⟩ := generic_exists (packetSpace K (t+1) r g) k (by rw [hj];exact hq)
  obtain ⟨D,B,hD,hs,hu⟩ := standardize F hF I hkI hcore
  have heP (i : Fin (t+1)) : edge D r (packet r g i) := by
    have hew := packetWord_nz (w := fun _ : Fin (r+1) => (1:K)) (fun _ => one_ne_zero) g i
    refine ⟨((packet_family _ _ _).1 i).le,?_⟩
    rw [← hew]
    apply gen_dep D hD (single_packet g r i)
    intro h
    rw [h,nz_empty.mpr rfl] at hew
    have := (packet_family (t+1) r g).1 i
    rw [← hew,card_empty] at this
    omega
  have hsys : systematicInfo D B r := by
    refine ⟨hs,fun i => ?_⟩
    have hm := hI (show B i ∈ I by rw [← hu];exact unit_mem B i)
    obtain ⟨⟨l,x⟩,_,hl⟩ := mem_map.mp hm
    exact (recover_edge D).mpr ⟨_,heP l,hl ▸ (show Sum.inl (l,x) ∈ packet r g l from packet_left.mpr rfl)⟩
  have hdist := packet_distance hp hj D hD
  have hc : isCode D d := ⟨hk,by omega,full_of_dist D (by omega) hdist,hdist⟩
  have hop : optimalLen (Fintype.card J) k r d := by
    rw [optimalLen,hj,ceil_eq_of_dvd hp.1 hp.2.1]
    exact hp.2.2.2
  refine ⟨hj,D,B,hc,tight_dist D hc (sys_info D hsys) hp.1 hop,hsys,?_⟩
  exact sparse_packet_obstruction D hc (by rw [hj];exact hp) hr hsys (heP 0)
    (by rw [hu];exact hpI) hpP (by rw [hu];exact hone)

def badExample (n k r d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (J : Type) (_ : Fintype J) (_ : DecidableEq J),
    Fintype.card J = n ∧ ∃ (F : J → Fin k → K) (B : Fin k ↪ J),
      isCode F d ∧ exactDist F d ∧ systematicInfo F B r ∧ ∀ B', ¬ canonical F B' r d

theorem bad_exact {n d : ℕ} (hp : structural k r d n) (hr : 2 ≤ r)
    (hd : r+3 ≤ d) : badExample n k r d := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (n^k+1)
  let _ : Fact q.Prime := ⟨hprime⟩
  have h := noncanonical_large (K := ZMod q) (k/r) r (d-(r+3)) k n d hr hp
    (Nat.div_mul_cancel hp.2.1) (by omega) (by rw [ZMod.card];omega)
  exact ⟨ZMod q,inferInstance,inferInstance,Slots (k/r+1) r (d-(r+3)),inferInstance,inferInstance,h⟩

-- The replication case r = 1 cannot be silently discarded. Each information
-- symbol has a distinct partner, and distance forces all other columns to be dense.
omit [Fintype K] in
theorem one_partner {B : Fin k ↪ ι} (hs : systematicInfo C B 1) (i : Fin k) :
    ∃ x ∉ units B, nz (C x) = {i} := by
  obtain ⟨T,hT,hi⟩ := (recover_edge C).mp (hs.2 i)
  obtain ⟨x,hx⟩ := card_pos.mp (edge_light C hs.1 ((mem_edges C).mpr hT))
  obtain ⟨hu,ht⟩ := mem_inter.mp hx
  have hn : x ∉ units B := (mem_sdiff.mp hu).2
  have hne (j) : B j ≠ x := fun h => hn (h ▸ unit_mem B j)
  have hsub : ({x,B i} : Finset ι) ⊆ T := insert_subset ht (singleton_subset_iff.mpr hi)
  have he : T = {x,B i} :=
    (eq_of_subset_of_card_le hsub (by rw [card_pair (hne i).symm];exact hT.1)).symm
  have herr : T.erase x ⊆ units B := by
    intro y hy
    rw [he] at hy
    obtain ⟨hxy,h⟩ := mem_erase.mp hy
    exact (mem_singleton.mp ((mem_insert.mp h).resolve_left hxy)).symm ▸ unit_mem B i
  refine ⟨x,hn,?_⟩
  ext j
  rw [mem_nz,basis_dep C hs.1 hT.2 ht hn herr,he]
  simp [hne j,B.injective.eq_iff]

omit [Fintype K] in
theorem one_canonical {B : Fin k ↪ ι} {d : ℕ} (hc : isCode C d)
    (hp : structural k 1 d (Fintype.card ι)) (hs : systematicInfo C B 1) :
    canonical C B 1 d := by
  choose f hout hf using one_partner C hs
  have hfi : Function.Injective f := by
    intro i j h
    exact singleton_injective (((hf i).symm.trans (congrArg (fun u => nz (C u)) h)).trans (hf j))
  let L := univ.image f
  let H := (units B ∪ L)ᶜ
  have hL : L.card = k := by rw [show L = _ from rfl,card_image_of_injective _ hfi];simp
  have hd : Disjoint (units B) L := by
    refine Finset.disjoint_left.mpr fun x hx hl => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact hout i hx
  have hpart : partition3 (units B) L H := by
    refine ⟨hd,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,?_⟩
    · exact fun _ hu h => mem_compl.mp h (mem_union_left _ hu)
    · exact fun _ hl h => mem_compl.mp h (mem_union_right _ hl)
    exact sup_compl_eq_top
  have hn := hp.2.2.2
  rw [Nat.div_one] at hn
  have hH : H.card = d-2 := by
    rw [show H = _ from rfl,card_compl,card_union_of_disjoint hd,units_card,hL]
    omega
  have hbd := card_le_univ (units B ∪ L)
  rw [card_union_of_disjoint hd,units_card,hL] at hbd
  refine ⟨hs.1,L,H,hpart,by rw [Nat.div_one,hL],hH,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hf,card_singleton]
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change Disjoint (nz (C (f i))) (nz (C (f j)))
    rw [hf,hf]
    exact disjoint_singleton.mpr (fun h => hxy (congrArg f h))
  · refine eq_univ_of_forall fun i => mem_biUnion.mpr ⟨f i,mem_image_of_mem _ (mem_univ _),?_⟩
    rw [hf]
    exact mem_singleton_self _
  intro y hy
  suffices nz (C y) = univ by rw [this,card_univ,Fintype.card_fin]
  apply eq_univ_of_forall
  intro i
  let W := nz (enc C (Pi.single i 1))
  have hsub : W ⊆ {B i,f i} ∪ H := by
    intro x hx
    have hx' : C x i ≠ 0 := by simpa [enc,dotProduct_single] using mem_nz.mp hx
    by_cases h : x ∈ units B ∪ L
    · apply mem_union_left
      rcases mem_union.mp h with hu|hl
      · rw [basis_entry C hs.1 hu] at hx'
        exact mem_insert.mpr (.inl (by by_contra hn;exact hx' (ite_eq_right hn)))
      obtain ⟨j,_,rfl⟩ := mem_image.mp hl
      have hh := mem_nz.mpr hx'
      rw [hf,mem_singleton] at hh
      exact mem_insert_of_mem (mem_singleton.mpr (congrArg f hh.symm))
    exact mem_union_right _ (mem_compl.mpr h)
  have hne : (Pi.single i 1 : Fin k → K) ≠ 0 := by
    intro hz
    have := congrFun hz i
    simp at this
  have hlo : d ≤ W.card := hc.2.2.2 _ hne
  have hhi := card_union_le ({B i,f i} : Finset ι) H
  rw [card_pair (show B i ≠ f i from fun h => hout i (h ▸ unit_mem B i)),hH] at hhi
  have hw : W = {B i,f i} ∪ H := eq_of_subset_of_card_le hsub (by omega)
  have hxy : y ∈ W := hw.symm ▸ mem_union_right _ hy
  exact mem_nz.mpr (by simpa [enc,dotProduct_single] using mem_nz.mp hxy)

def forced (n k r d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (J : Type) [Fintype J] [DecidableEq J],
    Fintype.card J = n → ∀ (F : J → Fin k → K) (B : Fin k ↪ J),
    isCode F d → exactDist F d → systematicInfo F B r → canonical F B r d

-- [REPAIR] L221-224 transposes r and d in the last sentence. We test the
-- threshold d < r+3 of L221 and Theorem 9 (L434), not the reversed typo.
-- [REPAIR] The necessity is sharpness of a universal structure theorem:
-- for each admissible k,r with r ≥ 2, every d ≥ r+3 admits an optimal
-- noncanonical systematic example over a suitable finite field. We prove
-- the exact parameter classification as well. At r = 1 the conclusion
-- holds for all d, so the original necessity cannot be read pointwise there.
-- [REPAIR] L187 and L299: the repair set excludes the erased position.
-- L305 and L439: information locality is witnessed by the designated
-- systematic basis, and exactDist adds attainment of the minimum distance.
-- The example rules out every choice of unit positions in that generator.
-- [REPAIR] L520 in the auxiliary construction: the zero vector has empty
-- support. The helper core forbids supported NONZERO relations, as the
-- column-independence test L523 and packet criterion L679 require.
def claim_1 : Prop :=
  ∀ n k r d : ℕ, structural k r d n →
    (forced n k r d ↔ d < r+3 ∨ r = 1) ∧
    (2 ≤ r → r+3 ≤ d → badExample n k r d)

theorem prove_claim_1 : claim_1 := by
  intro n k r d hp
  refine ⟨⟨?_,?_⟩,bad_exact hp⟩
  · intro h
    by_contra! hn
    have hr := hp.1
    obtain ⟨K,f,fk,J,fi,di,hJ,F,B,hc,hx,hs,hnot⟩ := bad_exact hp (by omega) hn.1
    exact hnot B (h K J hJ F B hc hx hs)
  rintro (hd|rfl) K f fk J fi di hn F B hc _ hs
  · exact smallCanonical_proof K J k F d r hc (by rw [hn];exact ⟨hp,hd⟩) B hs
  exact one_canonical F hc (by rw [hn];exact hp) hs

end Audit.A10780
