import Mathlib
import Audit.A2947
import Audit.A2947s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s7

open Finset Audit.A2947 Audit.A2947s7
variable {k n : ℕ}

private def pad (a : Fin k → Fin n) : Fin (k+2) → Fin (n+2) :=
  Fin.cons (α := fun _ => Fin (n+2)) 0
    (Fin.snoc (α := fun _ => Fin (n+2)) (fun i => (a i).castSucc.succ) (Fin.last (n+1)))

private theorem p0 (a : Fin k → Fin n) : pad a 0 = 0 := by simp [pad]
private theorem pl (a : Fin k → Fin n) : pad a (Fin.last (k+1)) = Fin.last (n+1) := by
  change pad a (Fin.last k).succ = _
  simp [pad]
private theorem pm (a : Fin k → Fin n) (i : Fin k) :
    (pad a i.castSucc.succ).val = (a i).val+1 := by simp [pad]

private theorem pe {a : Fin k → Fin n} {f : Fin (k+2) → Fin (n+2)}
    (hz : f 0 = 0) (hl : f (Fin.last (k+1)) = Fin.last (n+1))
    (h : ∀ i : Fin k, (f i.castSucc.succ).val = (a i).val + 1) : f = pad a := by
  ext i
  induction i using Fin.cases with
  | zero => rw [hz,p0]
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last,hl,pl]
    | cast j => rw [h j,pm]

private theorem pmono {a : Fin k → Fin n} (hm : StrictMono a) : StrictMono (pad a) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, p0]
    induction (0 : Fin (k+1)) using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
    | cast j => rw [Fin.lt_def,pm]; simp
  | succ i =>
    rw [Fin.castSucc_succ, Fin.lt_def,pm]
    generalize e : i.succ = r
    induction r using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp
    | cast j => rw [pm]; have hh := hm (show i < j by have he := congrArg Fin.val e; simp at he; omega); omega

private theorem rank {s : Finset (Fin n)} (hc : s.card = k) (i : Fin k) :
    (s.filter (· < s.orderEmbOfFin hc i)).card = i.val := by
  let e := s.orderEmbOfFin hc
  have he : univ.image e = s := s.image_orderEmbOfFin_univ hc
  change (s.filter (· < e i)).card = i.val
  calc
    _ = ((univ.image e).filter (· < e i)).card := by rw [he]
    _ = (univ.filter fun j : Fin k => j.val < i.val).card := by
      rw [filter_image, card_image_of_injective _ e.injective]
      simp only [OrderEmbedding.lt_iff_lt, Fin.lt_def]
    _ = _ := by rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le]

private theorem rank_lt {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n) (i : Fin k) :
    s.orderEmbOfFin hc i < x ↔ i.val < (boxCoord s hc x).val := by
  change _ ↔ i.val < (s.filter (· < x)).card
  rw [← rank hc i]
  constructor
  · intro hx
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨s.orderEmbOfFin hc i,
      mem_filter.mpr ⟨s.orderEmbOfFin_mem hc i,hx⟩, by simp⟩
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_trans (mem_filter.mp hy).2 hx⟩
  · intro h
    by_contra! he
    apply (not_lt.mpr (card_le_card ?_)) h
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_of_lt_of_le (mem_filter.mp hy).2 he⟩

private def gap (a : Fin k → Fin n) (i : Fin (k+1)) (x : Fin n) :=
  (pad a i.castSucc).val < x.val+1 ∧ x.val+1 < (pad a i.succ).val

private theorem true_gap {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n) (hx : x ∉ s) :
    gap (s.orderEmbOfFin hc) (boxCoord s hc x) x := by
  let a := s.orderEmbOfFin hc
  generalize h : boxCoord s hc x = i
  constructor
  · induction i using Fin.cases with
    | zero => rw [Fin.castSucc_zero,p0];simp
    | succ j =>
      have hj := (rank_lt hc x j).mpr (by rw [h];simp)
      rw [Fin.castSucc_succ,pm]
      omega
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last,pl]; simp
    | cast j =>
      have hle : ¬ a j < x := by
        change ¬ s.orderEmbOfFin hc j < _
        rw [rank_lt hc x j,h]
        simp
      have hne : x ≠ a j := by
        intro he
        exact hx (he.symm ▸ s.orderEmbOfFin_mem hc j)
      rw [pm]
      change x.val+1 < (a j).val+1
      omega

private theorem gap_only {s : Finset (Fin n)} (hc : s.card = k) (x : Fin n)
    (i : Fin (k+1)) (hi : gap (s.orderEmbOfFin hc) i x) :
    x ∉ s ∧ i = boxCoord s hc x := by
  let a := s.orderEmbOfFin hc
  have hm := pmono a.strictMono
  have hx : x ∉ s := by
    intro h
    rw [← s.image_orderEmbOfFin_univ hc] at h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := hi
    rw [← pm] at h₁ h₂
    have hy := hm.lt_iff_lt.mp (show pad a i.castSucc < pad a j.castSucc.succ from h₁)
    have hz := hm.lt_iff_lt.mp (show pad a j.castSucc.succ < pad a i.succ from h₂)
    simp [Fin.lt_def] at hy hz
    omega
  refine ⟨hx,?_⟩
  have hj := true_gap hc x hx
  have cmp (i j : Fin (k+1)) (h : gap a i x) (h' : gap a j x) : i.val ≤ j.val := by
    have hl : pad a i.castSucc < pad a j.succ := Nat.lt_trans h.1 h'.2
    have hu := hm.lt_iff_lt.mp hl
    simpa [Fin.lt_def] using hu
  exact Fin.ext (Nat.le_antisymm (cmp _ _ hi hj) (cmp _ _ hj hi))

private theorem shade {s : Finset (Fin n)} (hc : s.card = k) (q : Equiv.Perm (Fin n))
    (ht : (s.image q).card = k) (R : Finset (Fin (k+1) × Fin (k+1))) :
    (∀ (i j : Fin (k+1)), (i,j) ∈ R → ∀ x : Fin n,
      ¬ ((pad (s.orderEmbOfFin hc) i.castSucc).val < x.val+1 ∧
         x.val+1 < (pad (s.orderEmbOfFin hc) i.succ).val ∧
         (pad ((s.image q).orderEmbOfFin ht) j.castSucc).val < (q x).val+1 ∧
         (q x).val+1 < (pad ((s.image q).orderEmbOfFin ht) j.succ).val)) ↔
    (∀ x : Fin n, x ∉ s → (boxCoord s hc x, boxCoord (s.image q) ht (q x)) ∉ R) := by
  constructor
  · intro h x hx hm
    have hy : q x ∉ s.image q := by simpa [mem_image, q.injective.eq_iff] using hx
    obtain ⟨h₁,h₂⟩ := true_gap hc x hx
    exact h _ _ hm x ⟨h₁,h₂,true_gap ht (q x) hy⟩
  · rintro h i j hm x ⟨h₁,h₂,h₃⟩
    obtain ⟨hx,rfl⟩ := gap_only hc x i ⟨h₁,h₂⟩
    obtain ⟨_,rfl⟩ := gap_only ht (q x) j h₃
    exact h x hx hm

private theorem order_image {s : Finset (Fin n)} (hc : s.card = k)
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (ht : (s.image q).card = k)
    (hr : ∀ i j, q (s.orderEmbOfFin hc i) < q (s.orderEmbOfFin hc j) ↔ p i < p j)
    (i : Fin k) :
    (s.image q).orderEmbOfFin ht (p i) = q (s.orderEmbOfFin hc i) := by
  have he := orderEmbOfFin_unique ht (f := fun j => q (s.orderEmbOfFin hc (p.symm j)))
    (fun j => mem_image_of_mem _ (s.orderEmbOfFin_mem _ _))
    (by intro i j hij; exact (hr _ _).mpr (by simpa))
  have hh := congrFun he (p i)
  simpa using hh.symm




private def idx (x : Fin n) := x.val+1
private theorem inj : Function.Injective (@idx n) := by
  intro i j he
  exact Fin.ext (Nat.succ.inj he)
private theorem irange (i : Fin n) : idx i ∈ Icc 1 n := mem_Icc.mpr ⟨by unfold idx;omega,i.isLt⟩
private theorem iright {x : ℕ} (hx : x ∈ Icc 1 n) : ∃ i : Fin n, idx i = x := by
  rw [mem_Icc] at hx
  exact ⟨⟨x-1,by omega⟩,Nat.sub_add_cancel hx.1⟩


private def matchesPerm (t : ℕ → ℕ) (p : Equiv.Perm (Fin n)) :=
  ∀ i : Fin n, t (idx i) = idx (p i)

private theorem extract {t : ℕ → ℕ} (h : IsPermutation n t) :
    ∃ p : Equiv.Perm (Fin n), matchesPerm t p := by
  have h₁ (i : Fin n) : ∃ j : Fin n, idx j = t (idx i) :=
    iright (mem_Icc.mpr (h.1 _ (mem_Icc.mp (irange i)).1 (mem_Icc.mp (irange i)).2))
  choose p hp using h₁
  have hi : Function.Injective p := by
    intro a b he
    have eq : t (idx a) = t (idx b) := by rw [← hp,← hp,he]
    have ha := mem_Icc.mp (irange a)
    have hb := mem_Icc.mp (irange b)
    have hh := h.1 _ ha.1 ha.2
    exact inj ((h.2.2 _ hh.1 hh.2).unique ⟨ha.1,ha.2,rfl⟩ ⟨hb.1,hb.2,eq.symm⟩)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),fun i => (hp i).symm⟩

private theorem extend (p : Equiv.Perm (Fin n)) :
    ∃ t, IsPermutation n t ∧ matchesPerm t p := by
  let t := fun x : ℕ => if hx : 1 ≤ x ∧ x ≤ n then idx (p ⟨x-1,by omega⟩) else 0
  have he : matchesPerm t p := by
    intro i
    simp [t,idx]
  refine ⟨t,⟨?_,?_,?_⟩,he⟩
  · intro x hl hr
    obtain ⟨i,rfl⟩ := iright (mem_Icc.mpr ⟨hl,hr⟩)
    rw [he i]
    exact mem_Icc.mp (irange _)
  · intro x hx
    simp [t,hx]
  · intro y hl hr
    obtain ⟨i,rfl⟩ := iright (mem_Icc.mpr ⟨hl,hr⟩)
    have hm := mem_Icc.mp (irange (p.symm i))
    refine ⟨idx (p.symm i),⟨hm.1,hm.2,by rw [he _,p.apply_symm_apply]⟩,?_⟩
    rintro z ⟨hz,hz',he'⟩
    obtain ⟨j,rfl⟩ := iright (mem_Icc.mpr ⟨hz,hz'⟩)
    rw [he j] at he'
    rw [← inj he', p.symm_apply_apply]

private theorem finmap {u : ℕ → ℕ} (h : IsOrderPreservingInjection k n u) :
    ∃ a : Fin k → Fin n, StrictMono a ∧
      ∀ i : Fin (k+2), u i.val = (pad a i).val := by
  have h₁ (i : Fin k) : ∃ j : Fin n, idx j = u (idx i) :=
    iright (mem_Icc.mpr (h.2.2.1 _ (mem_Icc.mp (irange i)).1 (mem_Icc.mp (irange i)).2))
  choose a ha using h₁
  refine ⟨a,?_,?_⟩
  · intro i j hij
    have hi := mem_Icc.mp (irange i)
    have hj := mem_Icc.mp (irange j)
    have he := h.2.2.2 _ _ hi.1 hi.2 hj.1 hj.2 (by unfold idx;omega)
    rw [← ha,← ha] at he
    unfold idx at he
    omega
  · intro i
    induction i using Fin.cases with
    | zero => rw [p0];exact h.1
    | succ i =>
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last,pl];exact h.2.1
      | cast j => rw [pm];exact (ha j).symm

private theorem natmap {a : Fin k → Fin n} (hm : StrictMono a) :
    ∃ u, IsOrderPreservingInjection k n u ∧
      ∀ i : Fin (k+2), u i.val = (pad a i).val := by
  let u := fun i : ℕ => if hi : i < k+2 then (pad a ⟨i,hi⟩).val else 0
  have he (i : Fin (k+2)) : u i.val = (pad a i).val := by simp [u]
  have hx (i : Fin k) : u (idx i) = idx (a i) := by
    exact (he i.castSucc.succ).trans (pm _ _)
  refine ⟨u,⟨?_,?_,?_,?_⟩,he⟩
  · simpa [p0] using he 0
  · simpa [pl] using he (Fin.last (k+1))
  · intro i hl hr
    obtain ⟨j,rfl⟩ := iright (mem_Icc.mpr ⟨hl,hr⟩)
    rw [hx]
    exact mem_Icc.mp (irange _)
  · intro i j hi hi' hj hj' hij
    obtain ⟨l,rfl⟩ := iright (mem_Icc.mpr ⟨hi,hi'⟩)
    obtain ⟨r,rfl⟩ := iright (mem_Icc.mpr ⟨hj,hj'⟩)
    rw [hx,hx]
    unfold idx at *
    exact Nat.succ_lt_succ (hm (by omega))

private theorem avoided (q : Equiv.Perm (Fin n)) (t : ℕ → ℕ) (hq : matchesPerm t q)
    (p : Equiv.Perm (Fin k)) (u : ℕ → ℕ) (hp : matchesPerm u p)
    (R : Finset (Fin (k+1) × Fin (k+1))) (G : ℕ → ℕ → Prop)
    (hg : ∀ i j, G i j ↔ ∃ r s : Fin (k+1), i = r.val ∧ j = s.val ∧ (r,s) ∈ R) :
    meshCount k p R n q = 0 ↔ Avoids ⟨k,u,G⟩ n t := by
  rw [meshCount,card_eq_zero,← not_nonempty_iff_eq_empty,Avoids]
  apply not_congr
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨hc,rel,hr⟩ := (mem_filter.mp hs).2
    have ht : (s.image q).card = k := by rw [card_image_of_injective _ q.injective,hc]
    obtain ⟨a,ha,ea⟩ := natmap (s.orderEmbOfFin hc).strictMono
    obtain ⟨b,hb,eb⟩ := natmap ((s.image q).orderEmbOfFin ht).strictMono
    refine ⟨a,b,ha,hb,?_,?_⟩
    · intro i hil hir
      change i ≤ k at hir
      obtain ⟨j,rfl⟩ := iright (mem_Icc.mpr ⟨hil,hir⟩)
      have ea' : a (idx j) = idx (s.orderEmbOfFin hc j) :=
        (ea j.castSucc.succ).trans (pm _ _)
      have eb' : b (idx (p j)) = idx ((s.image q).orderEmbOfFin ht (p j)) :=
        (eb (p j).castSucc.succ).trans (pm _ _)
      change t (a (idx j)) = b (u (idx j))
      rw [ea',hp _,eb',hq _,order_image hc p q ht rel]
    · intro i j hij x hxl hxr
      obtain ⟨r,l,rfl,rfl,hm⟩ := (hg i j).mp hij
      obtain ⟨y,rfl⟩ := iright (mem_Icc.mpr ⟨hxl,hxr⟩)
      have he := (shade hc q ht R).mpr hr r l hm y
      rw [← ea,← ea,← eb,← eb] at he
      rw [hq _]
      exact he
  · rintro ⟨a,b,ha,hb,he,hr⟩
    change IsOrderPreservingInjection k n a at ha
    change IsOrderPreservingInjection k n b at hb
    obtain ⟨A,ma,ea⟩ := finmap ha
    obtain ⟨B,mb,eb⟩ := finmap hb
    have eq (i : Fin k) : q (A i) = B (p i) := by
      have hi := mem_Icc.mp (irange i)
      have hh : t (a (idx i)) = b (u (idx i)) := he _ hi.1 hi.2
      have ea' : a (idx i) = idx (A i) := (ea i.castSucc.succ).trans (pm _ _)
      have eb' : b (idx (p i)) = idx (B (p i)) := (eb (p i).castSucc.succ).trans (pm _ _)
      rw [ea',hp _,eb',hq _] at hh
      exact inj hh
    let s := univ.image A
    have hc : s.card = k := by
      unfold s
      rw [card_image_of_injective _ ma.injective,card_univ,Fintype.card_fin]
    have ht : (s.image q).card = k := by rw [card_image_of_injective _ q.injective,hc]
    have eA := orderEmbOfFin_unique hc (fun i => mem_image_of_mem A (mem_univ i)) ma
    have eB : B = (s.image q).orderEmbOfFin ht := by
      apply orderEmbOfFin_unique ht _ mb
      intro j
      obtain ⟨i,rfl⟩ := p.surjective j
      rw [← eq]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
    refine ⟨s,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,
      (shade hc q ht R).mp ?_⟩⟩
    · intro i j
      simpa only [← eA,eq] using (mb.lt_iff_lt (a := p i) (b := p j))
    · intro r l hm y
      rw [← eA,← eB,← ea,← ea,← eb,← eb]
      have hy := mem_Icc.mp (irange y)
      have hh := hr r.val l.val ((hg _ _).mpr ⟨r,l,rfl,rfl,hm⟩) (idx y) hy.1 hy.2
      rw [hq y] at hh
      exact hh

private theorem lam {w : List ℕ} {t : ℕ → ℕ} (h : ∀ i : Fin w.length, w[i] = t (idx i))
    (i : Fin w.length) (a : ℕ) :
    LambdaSet w.length t (idx i) a ↔ ∃ k : Fin w.length, inLam w i k ∧ a = w[k] := by
  constructor
  · rintro ⟨k,hl,hm,hr,rfl,he⟩
    obtain ⟨r,rfl⟩ := iright (mem_Icc.mpr ⟨hl,hr⟩)
    refine ⟨r,⟨by unfold idx at hm;omega,?_⟩,(h r).symm⟩
    intro j jl jr
    rw [h,h]
    exact le_of_not_gt (he _ (show idx r ≤ idx j by unfold idx;omega) (by unfold idx;omega))
  · rintro ⟨r,⟨hr,he⟩,rfl⟩
    have hi := mem_Icc.mp (irange r)
    refine ⟨idx r,hi.1,by unfold idx;omega,hi.2,h r,?_⟩
    intro j jl jr
    have j₁ : 1 ≤ j := by unfold idx at *;omega
    have j₂ : j ≤ w.length := by unfold idx at *;omega
    obtain ⟨l,rfl⟩ := iright (mem_Icc.mpr ⟨j₁,j₂⟩)
    rw [← h,← h]
    exact not_lt_of_ge (he l (by unfold idx at jl;omega) (by unfold idx at jr;omega))

private theorem rho {w : List ℕ} {t : ℕ → ℕ} (h : ∀ i : Fin w.length, w[i] = t (idx i))
    (i : Fin w.length) (a : ℕ) :
    RhoSet w.length t (idx i) a ↔ ∃ k : Fin w.length, inRho w i k ∧ a = w[k] := by
  constructor
  · rintro ⟨k,hl,hr,rfl,he⟩
    have hl' : 1 ≤ k := by unfold idx at hl;omega
    obtain ⟨r,rfl⟩ := iright (mem_Icc.mpr ⟨hl',hr⟩)
    refine ⟨r,⟨by unfold idx at hl;omega,?_⟩,(h r).symm⟩
    intro j jl jr
    rw [h,h]
    exact le_of_not_gt (he _ (show idx i < idx j by unfold idx;omega) (by unfold idx;omega))
  · rintro ⟨r,⟨hr,he⟩,rfl⟩
    have hi := mem_Icc.mp (irange r)
    refine ⟨idx r,by unfold idx;omega,hi.2,h r,?_⟩
    intro j jl jr
    have j₁ : 1 ≤ j := by unfold idx at jl;omega
    have j₂ : j ≤ w.length := by unfold idx at jr;omega
    obtain ⟨l,rfl⟩ := iright (mem_Icc.mpr ⟨j₁,j₂⟩)
    rw [← h,← h]
    exact not_lt_of_ge (he l (by unfold idx at jl;omega) (by unfold idx at jr;omega))

private theorem byword {w : List ℕ} {t : ℕ → ℕ} (h : ∀ i : Fin w.length, w[i] = t (idx i)) :
    isAndreList w ↔ AndrePermutation w.length t := by
  constructor
  · intro hs i hil hir a ha
    obtain ⟨j,rfl⟩ := iright (mem_Icc.mpr ⟨hil,hir⟩)
    obtain ⟨r,hr,rfl⟩ := (lam h j a).mp ha
    obtain ⟨k,hk,hle⟩ := hs j r hr
    exact ⟨w[k],(rho h j _).mpr ⟨k,hk,rfl⟩,hle⟩
  · intro hs i r hr
    have hi := mem_Icc.mp (irange i)
    obtain ⟨b,hb,hle⟩ := hs _ hi.1 hi.2 w[r] ((lam h i _).mpr ⟨r,hr,rfl⟩)
    obtain ⟨k,hk,rfl⟩ := (rho h i b).mp hb
    exact ⟨k,hk,hle⟩

private theorem sha (i j : ℕ) :
    shadeAndre i j ↔ ∃ r s : Fin 4, i = r.val ∧ j = s.val ∧ (r,s) ∈ andreR := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨1,0,rfl,rfl,by decide⟩
    · exact ⟨1,3,rfl,rfl,by decide⟩
    · exact ⟨2,0,rfl,rfl,by decide⟩
    · exact ⟨2,3,rfl,rfl,by decide⟩
  · rintro ⟨r,s,rfl,rfl,h⟩
    simp only [andreR,mem_insert,mem_singleton,Prod.mk.injEq] at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [shadeAndre]

private theorem shb (i j : ℕ) :
    shadeSecond i j ↔ ∃ r s : Fin 3, i = r.val ∧ j = s.val ∧ (r,s) ∈ lastPatR := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨2,0,rfl,rfl,by decide⟩
    · exact ⟨2,1,rfl,rfl,by decide⟩
    · exact ⟨2,2,rfl,rfl,by decide⟩
  · rintro ⟨r,s,rfl,rfl,h⟩
    simp only [lastPatR,mem_insert,mem_singleton,Prod.mk.injEq] at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [shadeSecond]

private theorem transfer (q : Equiv.Perm (Fin n)) (t : ℕ → ℕ) (hq : matchesPerm t q) :
    (isAndrePerm q ↔ meshCount 3 pat321 andreR n q = 0 ∧ meshCount 2 pat21 lastPatR n q = 0) ↔
    (AndrePermutation n t ↔ Avoids AndreMesh n t ∧ Avoids secondMesh n t) := by
  have h₁ : matchesPerm perm321 pat321 := by intro i; fin_cases i <;> decide
  have h₂ : matchesPerm perm21 pat21 := by intro i; fin_cases i <;> decide
  have h₃ : ∀ i : Fin (permList q).length, (permList q)[i] = t (idx i) := by
    intro i
    let j : Fin n := ⟨i.val,by simpa [permList] using i.isLt⟩
    change (List.ofFn fun r : Fin n => (q r).val+1)[i.val]'(by rw [List.length_ofFn]; exact j.isLt) = _
    rw [List.getElem_ofFn]
    exact (hq j).symm
  have hw := byword h₃
  rw [show (permList q).length = n by simp [permList]] at hw
  rw [isAndrePerm,hw, avoided q t hq pat321 perm321 h₁ andreR shadeAndre sha,
      avoided q t hq pat21 perm21 h₂ lastPatR shadeSecond shb]
  rfl

theorem solution : Audit.A2947.claim_7 ↔ Audit.A2947s7.claim_1 := by
  constructor
  · intro h m t ht
    obtain ⟨q,hq⟩ := extract ht
    exact (transfer q t hq).mp (h m q)
  · intro h m q
    obtain ⟨t,ht,hq⟩ := extend q
    exact (transfer q t hq).mpr (h m t ht)

end Sub.S2947s7
