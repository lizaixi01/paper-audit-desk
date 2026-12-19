import Mathlib
import Audit.A2587

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8397

open Audit.A2587

open Filter Topology

abbrev C01 := Set.Icc (0:ℝ) 1
abbrev J01 := Set.Ioc (0:ℝ) 1

structure Arch (T : ℝ → ℝ → ℝ) : Prop where
  norm : IsTNorm T
  cont : ContOnSq T
  diag : ∀ x ∈ Set.Ioo (0:ℝ) 1, T x x < x

variable {T F : ℝ → ℝ → ℝ} {x y z u v a b : ℝ} {n k : ℕ}

lemma unitJ : (1:ℝ) ∈ J01 := ⟨one_pos,le_rfl⟩
lemma unitC : (1:ℝ) ∈ C01 := ⟨zero_le_one,le_rfl⟩
lemma nullC : (0:ℝ) ∈ C01 := ⟨le_rfl,zero_le_one⟩
lemma closedJ (hx : x ∈ J01) : x ∈ C01 := ⟨hx.1.le,hx.2⟩
lemma mulJ (hx : x ∈ J01) (hy : y ∈ J01) : x*y ∈ J01 :=
  ⟨mul_pos hx.1 hy.1,(icc01_mul_mem (closedJ hx) (closedJ hy)).2⟩

lemma Arch.mem (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01) : T x y ∈ C01 := h.norm.1 _ _ hx hy

lemma Arch.comm (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01) : T x y = T y x :=
  h.norm.2.1 _ _ hx hy

lemma Arch.one (h : Arch T) (hx : x ∈ C01) : T x 1 = x := h.norm.2.2.2.2 _ hx

lemma Arch.le (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01) : T x y ≤ x :=
  (h.norm.2.2.2.1 _ _ _ hx hy unitC hy.2).trans_eq (h.one hx)

lemma Arch.le' (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01) : T x y ≤ y :=
  (h.comm hx hy).trans_le (h.le hy hx)

lemma Arch.zero (h : Arch T) (hx : x ∈ C01) : T x 0 = 0 :=
  le_antisymm (h.le' hx nullC) (h.mem hx nullC).1

lemma Arch.mono (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01)
    (hu : u ∈ C01) (hv : v ∈ C01) (h1 : x ≤ u) (h2 : y ≤ v) : T x y ≤ T u v := by
  rw [h.comm hx hy]
  refine (h.norm.2.2.2.1 _ _ _ hy hx hu h1).trans ?_
  rw [h.comm hy hu]
  exact h.norm.2.2.2.1 _ _ _ hu hy hv h2

lemma Arch.limit (h : Arch T) {f g : ℕ → ℝ}
    (hf : ∀ n, f n ∈ C01) (hg : ∀ n, g n ∈ C01)
    (hx : Tendsto f atTop (𝓝 x)) (hy : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun i => T (f i) (g i)) atTop (𝓝 (T x y)) := by
  have hs : (x,y) ∈ C01 ×ˢ C01 :=
    ⟨isClosed_Icc.mem_of_tendsto hx (.of_forall hf),isClosed_Icc.mem_of_tendsto hy (.of_forall hg)⟩
  exact (h.cont _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx.prodMk_nhds hy,.of_forall fun i => ⟨hf i,hg i⟩⟩)

lemma Arch.divide (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01) (hxy : x ≤ y) :
    ∃ u ∈ C01, T y u = x := by
  have hc : ContinuousOn (fun u => T y u) C01 :=
    h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu => ⟨hy,hu⟩)
  exact intermediate_value_Icc zero_le_one hc
    (show x ∈ Set.Icc (T y 0) (T y 1) by rw [h.zero hy,h.one hy]; exact ⟨hx.1,hxy⟩)

noncomputable def tp (T : ℝ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => T (tp T x k) x

lemma tpSucc (T : ℝ → ℝ → ℝ) (x : ℝ) (n : ℕ) : tp T x (n+1) = T (tp T x n) x := rfl

lemma Arch.tp_mem (h : Arch T) (hx : x ∈ C01) (n : ℕ) : tp T x n ∈ C01 := by
  induction n with
  | zero => exact unitC
  | succ n ih => exact h.mem ih hx

lemma Arch.tp_one (h : Arch T) (hx : x ∈ C01) : tp T x 1 = x :=
  (h.comm unitC hx).trans (h.one hx)

lemma Arch.tp_add (h : Arch T) (hx : x ∈ C01) (n k : ℕ) :
    tp T x (n+k) = T (tp T x n) (tp T x k) := by
  induction k with
  | zero => exact (h.one (h.tp_mem hx n)).symm
  | succ k ih =>
    rw [← Nat.add_assoc,tp,ih,tpSucc T x k]
    exact (h.norm.2.2.1 _ _ _ (h.tp_mem hx _) (h.tp_mem hx _) hx).symm

lemma Arch.tp_anti (h : Arch T) (hx : x ∈ C01) : Antitone (tp T x) :=
  antitone_nat_of_succ_le fun i => h.le (h.tp_mem hx i) hx

lemma Arch.tp_double (h : Arch T) (hx : x ∈ C01) (k : ℕ) :
    tp T x (2*k) = tp T (T x x) k := by
  induction k with
  | zero => simp [tp]
  | succ k ih =>
    rw [Nat.mul_succ,h.tp_add hx,ih,tpSucc T (T x x) k,tpSucc T x 1,h.tp_one hx]

lemma Arch.tp_zero_limit (h : Arch T) (hx : x ∈ C01) (hlt : x < 1) :
    Tendsto (tp T x) atTop (𝓝 0) := by
  let l := ⨅ i, tp T x i
  have hb : BddBelow (Set.range (tp T x)) := ⟨0,by
    rintro _ ⟨k,rfl⟩
    exact (h.tp_mem hx k).1⟩
  have hl : Tendsto (tp T x) atTop (𝓝 l) := tendsto_atTop_ciInf (h.tp_anti hx) hb
  have hi : l ≤ x := (ciInf_le hb 1).trans_eq (h.tp_one hx)
  have h0 : 0 ≤ l := le_ciInf fun i => (h.tp_mem hx i).1
  rcases h0.eq_or_lt with he|he
  · rwa [he]
  have hi' : Tendsto (fun i : ℕ => i+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ i) tendsto_id
  have ht := hl.comp hi'
  simp only [Function.comp_def,h.tp_add hx] at ht
  have he' := tendsto_nhds_unique ht (h.limit (h.tp_mem hx) (h.tp_mem hx) hl hl)
  exact ((h.diag l ⟨he,hi.trans_lt hlt⟩).ne he'.symm).elim

lemma Arch.falls (h : Arch T) (hx : x ∈ C01) (hlt : x < 1) (hy : y ∈ J01) : T y x < y := by
  have hy' := closedJ hy
  apply lt_of_le_of_ne (h.le hy' hx)
  intro he
  have hi (k : ℕ) : T y (tp T x k) = y := by
    induction k with
    | zero => exact h.one hy'
    | succ k ih => rw [tp,h.norm.2.2.1 _ _ _ hy' (h.tp_mem hx k) hx,ih,he]
  obtain ⟨k,hk⟩ := ((h.tp_zero_limit hx hlt).eventually_lt_const hy.1).exists
  exact hk.not_ge ((hi k).symm.trans_le (h.le' hy' (h.tp_mem hx k)))

lemma Arch.exists_root (h : Arch T) (hx : x ∈ J01) (hn : 0 < n) :
    ∃ y ∈ J01, tp T y n = x := by
  have hc (k : ℕ) : ContinuousOn (fun y => tp T y k) C01 := by
    induction k with
    | zero => exact continuousOn_const
    | succ k ih => exact h.cont.comp (ih.prodMk continuousOn_id) fun _ hy => ⟨h.tp_mem hy k,hy⟩
  have h1 : tp T 1 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => exact h.tp_one unitC
      | succ n => rw [tp,ih (Nat.succ_pos _),h.one unitC]
  have h0 : tp T 0 n = 0 := le_antisymm ((h.tp_anti nullC hn).trans_eq (h.tp_one nullC))
    (h.tp_mem nullC _).1
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc zero_le_one (hc n)
    (show x ∈ Set.Icc (tp T 0 n) (tp T 1 n) by rw [h0,h1]; exact closedJ hx)
  exact ⟨y,⟨hx.1.trans_le (he.symm.trans_le ((h.tp_anti hy hn).trans_eq (h.tp_one hy))),hy.2⟩,he⟩

lemma Arch.roots (h : Arch T) (hx : x ∈ J01) :
    ∃ u : ℕ → ℝ, u 0 = x ∧ (∀ n, u n ∈ J01) ∧
      (∀ n, T (u (n+1)) (u (n+1)) = u n) ∧ Tendsto u atTop (𝓝 1) := by
  let s (y : J01) : J01 :=
    ⟨(h.exists_root y.property (by decide : 0<2)).choose,
      (h.exists_root y.property (by decide : 0<2)).choose_spec.1⟩
  let u (n : ℕ) := (s^[n] ⟨x,hx⟩).val
  have hm (n) : u n ∈ J01 := Subtype.property _
  have he (n) : T (u (n+1)) (u (n+1)) = u n := by
    have hy := (h.exists_root (hm n) (by decide : 0<2)).choose_spec.2
    rw [tp,h.tp_one (closedJ (h.exists_root (hm n) (by decide : 0<2)).choose_spec.1)] at hy
    unfold u
    rw [Function.iterate_succ_apply']
    exact hy
  have hmon : Monotone u := monotone_nat_of_le_succ fun n =>
    (he n).symm.trans_le (h.le (closedJ (hm _)) (closedJ (hm _)))
  have hb : BddAbove (Set.range u) := ⟨1,by rintro _ ⟨n,rfl⟩; exact (hm n).2⟩
  have hl := tendsto_atTop_ciSup hmon hb
  have hl' := hl.comp (tendsto_add_atTop_nat 1)
  have ha := h.limit (fun n => closedJ (hm (n+1))) (fun n => closedJ (hm (n+1))) hl' hl'
  simp only [he] at ha
  have hh := tendsto_nhds_unique ha hl
  have hu : (⨆ n, u n) ≤ 1 := ciSup_le fun n => (hm n).2
  have hl0 : 0 < ⨆ n, u n := (hm 0).1.trans_le (le_ciSup hb _)
  have hh1 : (⨆ n, u n) = 1 := hu.eq_or_lt.resolve_right
    (fun hlt => (h.diag _ ⟨hl0,hlt⟩).ne hh)
  exact ⟨u,rfl,hm,he,by rwa [← hh1]⟩

-- Count the first power strictly below x on a nested dyadic family.
structure Mesh (T : ℝ → ℝ → ℝ) where
  arch : Arch T
  u : ℕ → ℝ
  good : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1
  step : ∀ n, T (u (n+1)) (u (n+1)) = u n
  limit : Tendsto u atTop (𝓝 1)

lemma make_mesh (h : Arch T) : Nonempty (Mesh T) := by
  obtain ⟨u,h0,hm,he,hl⟩ := h.roots (show 1/2 ∈ J01 by constructor <;> norm_num)
  refine ⟨⟨h,u,fun n => ⟨(hm n).1,?_⟩,he,hl⟩⟩
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    apply lt_of_le_of_ne (hm _).2
    intro hh
    have hn := he n
    rw [hh,h.one unitC] at hn
    exact ih.ne hn.symm

variable (M : Mesh T)

lemma Mesh.closed (n : ℕ) : M.u n ∈ C01 := ⟨(M.good n).1.le,(M.good n).2.le⟩

lemma Mesh.found (n : ℕ) (hx : x ∈ J01) : ∃ i, tp T (M.u n) i < x :=
  ((M.arch.tp_zero_limit (M.closed _) (M.good _).2).eventually_lt_const hx.1).exists

noncomputable def Mesh.index (x : ℝ) (n : ℕ) :=
  if h : x ∈ J01 then Nat.find (M.found n h) else 0

lemma Mesh.low (hx : x ∈ J01) (n : ℕ) : tp T (M.u n) (M.index x n) < x := by
  rw [Mesh.index,dite_eq_left hx]
  exact Nat.find_spec (M.found n hx)

lemma Mesh.upper (hx : x ∈ J01) (h : tp T (M.u n) k < x) : M.index x n ≤ k := by
  rw [Mesh.index,dite_eq_left hx]
  exact Nat.find_min' (M.found n hx) h

lemma Mesh.lower (hx : x ∈ J01) (h : x ≤ tp T (M.u n) k) : k < M.index x n := by
  by_contra! he
  exact (M.low hx n).not_ge (h.trans (M.arch.tp_anti (M.closed n) he))

lemma Mesh.before (hx : x ∈ J01) (n : ℕ) :
    x ≤ tp T (M.u n) (M.index x n-1) := by
  have : 0 < M.index x n := M.lower hx (k:=0) hx.2
  by_contra! he
  have := M.upper hx he
  omega

lemma Mesh.twice (n k : ℕ) : tp T (M.u (n+1)) (2*k) = tp T (M.u n) k := by
  rw [M.arch.tp_double (M.closed _),M.step]

noncomputable def Mesh.ratio (x : ℝ) (n : ℕ) := (M.index x n:ℝ)/2^n
noncomputable def Mesh.value (x : ℝ) := ⨅ n, M.ratio x n

lemma Mesh.converge (hx : x ∈ J01) : Tendsto (M.ratio x) atTop (𝓝 (M.value x)) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_) ?_
  · have h : M.index x (n+1) ≤ 2 * M.index x n := M.upper hx (by rw [M.twice]; exact M.low hx _)
    unfold Mesh.ratio
    rw [pow_succ]
    have hh : (M.index x (n+1):ℝ) ≤ 2*M.index x n := by exact_mod_cast h
    field_simp
    linarith
  · exact ⟨0,by rintro _ ⟨i,rfl⟩; unfold Mesh.ratio; positivity⟩

lemma Mesh.pos (hx : x ∈ J01) (h1 : x < 1) : 0 < M.value x := by
  obtain ⟨k,hk⟩ := (M.limit.eventually_const_lt h1).exists
  have hlow (n : ℕ) (hn : k ≤ n) :
      x ≤ tp T (M.u n) (2^(n-k)) := by
    induction n,hn using Nat.le_induction with
    | base => rw [Nat.sub_self,pow_zero,M.arch.tp_one (M.closed _)]; exact hk.le
    | succ n hn ih =>
      rw [show n+1-k=n-k+1 by omega,pow_succ',M.twice]
      exact ih
  have hh : (1:ℝ)/2^k ≤ M.value x := by
    refine ge_of_tendsto (M.converge hx) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Mesh.ratio,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hcast : (2:ℝ)^(n-k) ≤ M.index x n := by exact_mod_cast (M.lower hx (hlow n hn)).le
    simpa [← pow_add,Nat.sub_add_cancel hn] using mul_le_mul_of_nonneg_right hcast
      (show (0:ℝ) ≤ 2^k by positivity)
  exact lt_of_lt_of_le (by positivity) hh

lemma Mesh.approx (hx : x ∈ J01) (hy : y ∈ J01) (ht : T x y ∈ J01) (n : ℕ) :
    M.index (T x y) n ≤ M.index x n + M.index y n + 1 ∧
    M.index x n + M.index y n ≤ M.index (T x y) n + 1 := by
  have hm := M.arch.tp_mem (M.closed n)
  constructor
  · apply M.upper ht
    rw [tpSucc,M.arch.tp_add (M.closed n)]
    apply lt_of_le_of_lt _ (M.arch.falls (M.closed n) (M.good n).2 ht)
    exact M.arch.mono (M.arch.mem (hm _) (hm _)) (M.closed n) (closedJ ht) (M.closed n)
      (M.arch.mono (hm _) (hm _) (closedJ hx) (closedJ hy) (M.low hx n).le (M.low hy n).le) le_rfl
  · have h0 : M.index x n-1+(M.index y n-1) < M.index (T x y) n := by
      apply M.lower ht
      rw [M.arch.tp_add (M.closed n)]
      exact M.arch.mono (closedJ hx) (closedJ hy) (hm _) (hm _) (M.before hx n) (M.before hy n)
    omega

lemma Mesh.add (hx : x ∈ J01) (hy : y ∈ J01) (ht : T x y ∈ J01) :
    M.value (T x y) = M.value x + M.value y := by
  have hh : Tendsto (fun n : ℕ => (1:ℝ)/2^n) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_def] using (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ)<2 by norm_num)).inv_tendsto_atTop
  have h1 := M.converge ht
  have h2 := (M.converge hx).add (M.converge hy)
  apply le_antisymm
  · simpa using le_of_tendsto_of_tendsto' h1 (h2.add hh) (fun n => by
      simp only [Mesh.ratio,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (M.approx hx hy ht n).1) (by positivity))
  · simpa using le_of_tendsto_of_tendsto' h2 (h1.add hh) (fun n => by
      simp only [Mesh.ratio,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (M.approx hx hy ht n).2) (by positivity))

lemma Mesh.zero : M.value 1 = 0 := by
  have h := M.arch.one unitC
  have he := M.add unitJ unitJ (by rw [h]; exact unitJ : T 1 1 ∈ J01)
  rw [h] at he
  linarith

lemma Mesh.strict (hx : x ∈ J01) (hy : y ∈ J01) (h : x < y) : M.value y < M.value x := by
  obtain ⟨v,hv,he⟩ := M.arch.divide (closedJ hx) (closedJ hy) h.le
  have hv' : v ∈ J01 := ⟨hx.1.trans_le (he.symm.trans_le (M.arch.le' (closedJ hy) hv)),hv.2⟩
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 (by intro hh; rw [hh,M.arch.one (closedJ hy)] at he; exact h.ne' he)
  have hh := M.add hy hv' (by rwa [he] : T y v ∈ J01)
  rw [he] at hh
  linarith [M.pos hv' hv1]

lemma Mesh.anti (hx : x ∈ J01) (hy : y ∈ J01) (h : x ≤ y) : M.value y ≤ M.value x :=
  h.eq_or_lt.elim (fun he => by rw [he]) (fun hl => (M.strict hx hy hl).le)

lemma Mesh.nonneg (hx : x ∈ J01) : 0 ≤ M.value x := M.zero.ge.trans (M.anti hx unitJ hx.2)

-- Local additive coordinates are proportional. Compare y with consecutive
-- powers of an arbitrary n-th root of x, staying above the cutoff a.
structure Gauge (T : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  zero : f 1 = 0
  anti : AntitoneOn f (Set.Icc a 1)
  add : ∀ {x y}, x ∈ Set.Icc a 1 → y ∈ Set.Icc a 1 → a ≤ T x y →
    f (T x y) = f x + f y

variable {f g : ℝ → ℝ}

lemma Gauge.power (hf : Gauge T a f) (h : Arch T) (hu : u ∈ J01)
    (hn : a ≤ tp T u n) : f (tp T u n) = n * f u := by
  induction n with
  | zero => simp [tp,hf.zero]
  | succ n ih =>
    have hu' := closedJ hu
    have hv := h.tp_mem hu' n
    have hl : a ≤ tp T u n := hn.trans (h.le hv hu')
    have hw : a ≤ u := hn.trans (h.le' hv hu')
    rw [tpSucc,hf.add ⟨hl,hv.2⟩ ⟨hw,hu.2⟩ hn,ih hl]
    push_cast
    ring

lemma Gauge.compare (hf : Gauge T a f) (hg : Gauge T a g) (h : Arch T)
    (ha : 0 < a) (hx : x ∈ Set.Icc a 1) (hy : y ∈ Set.Icc a 1) (hxy : x < y) :
    g x * f y ≤ f x * g y := by
  by_contra! hbad
  have hgap := sub_pos.mpr hbad
  obtain ⟨n,hn⟩ := exists_nat_gt (f x*g x / (g x*f y - f x*g y))
  have h1 : (1:ℝ) ∈ Set.Icc a 1 := ⟨hx.1.trans hx.2,le_rfl⟩
  have hfx : 0 ≤ f x := hf.zero.ge.trans (hf.anti hx h1 hx.2)
  have hgx : 0 ≤ g x := hg.zero.ge.trans (hg.anti hx h1 hx.2)
  have hn' : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  obtain ⟨u,hu,he⟩ := h.exists_root (show x ∈ J01 from ⟨ha.trans_le hx.1,hx.2⟩) hn'
  let I := (Finset.range (n+1)).filter (fun k => y ≤ tp T u k)
  have hI : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hy.2⟩⟩
  let k := I.max' hI
  obtain ⟨hk,hlo⟩ := Finset.mem_filter.mp (I.max'_mem hI)
  have hk' : k < n := by
    have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine lt_of_le_of_ne hle ?_
    intro hh
    change y ≤ tp T u k at hlo
    rw [hh,he] at hlo
    exact hxy.not_ge hlo
  have hhi : tp T u (k+1) ≤ y := by
    by_contra! hh
    have : k+1 ≤ k := I.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hh.le⟩)
    omega
  have hs (j : ℕ) (hj : j ≤ n) : tp T u j ∈ Set.Icc a 1 :=
    ⟨hx.1.trans (he.ge.trans (h.tp_anti (closedJ hu) hj)),(h.tp_mem (closedJ hu) j).2⟩
  have hfy := hf.anti (hs (k+1) hk') hy hhi
  have hgy := hg.anti hy (hs k hk'.le) hlo
  rw [hf.power h hu (hs _ hk').1] at hfy
  rw [hg.power h hu (hs _ hk'.le).1] at hgy
  have hfn := hf.power h hu (hs n le_rfl).1
  have hgn := hg.power h hu (hs n le_rfl).1
  rw [he] at hfn hgn
  push_cast at hfy
  have h2 : (n:ℝ)*f y ≤ (k+1)*f x := by
    rw [hfn]
    linear_combination (n:ℝ)*hfy
  have h3 : (k:ℝ)*g x ≤ n*g y := by
    rw [hgn]
    linear_combination (n:ℝ)*hgy
  have h4 : (n:ℝ)*(g x*f y-f x*g y) ≤ f x*g x := by
    linear_combination (g x)*h2 + (f x)*h3
  exact ((div_lt_iff₀ hgap).mp hn).not_ge h4

lemma Gauge.unique (hf : Gauge T a f) (hg : Gauge T a g) (h : Arch T)
    (ha : 0 < a) (hx : x ∈ Set.Icc a 1) (hy : y ∈ Set.Icc a 1) :
    g x * f y = f x * g y := by
  rcases lt_trichotomy x y with hh|rfl|hh
  · exact le_antisymm (hf.compare hg h ha hx hy hh) (hg.compare hf h ha hx hy hh)
  · exact mul_comm _ _
  rw [mul_comm (g x),mul_comm (f x)]
  exact le_antisymm (hg.compare hf h ha hy hx hh) (hf.compare hg h ha hy hx hh)

def Scales (T : ℝ → ℝ → ℝ) : Prop := ∀ {x y t : ℝ},
  x ∈ C01 → y ∈ C01 → t ∈ C01 → T (t*x) (t*y) = T t (t*T x y)

lemma product_arch : Arch (fun x y => x*y) := by
  refine ⟨⟨fun _ _ => icc01_mul_mem,fun _ _ _ _ => mul_comm _ _,
    fun _ _ _ _ _ _ => (mul_assoc _ _ _).symm,
    fun _ _ _ hx _ _ h => mul_le_mul_of_nonneg_left h hx.1,fun _ _ => mul_one _⟩,
    continuous_fst.mul continuous_snd |>.continuousOn,?_⟩
  exact fun x hx => mul_lt_of_lt_one_right hx.1 hx.2

lemma posI {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a 1) : x ∈ J01 :=
  ⟨ha.trans_le hx.1,hx.2⟩

lemma Mesh.gauge (ha : 0 < a) : Gauge T a M.value :=
  ⟨M.zero, fun _ hx _ hy h => M.anti (posI ha hx) (posI ha hy) h, by
    intro x y hx hy hh
    exact M.add (posI ha hx) (posI ha hy)
      ⟨ha.trans_le hh,(M.arch.mem (closedJ (posI ha hx)) (closedJ (posI ha hy))).2⟩⟩

lemma Mesh.shift (hs : Scales T) (ha : 0 < a) (hu : u ∈ J01) (hp : 0 < T u (u*a)) :
    Gauge T a (fun x => M.value (u*x)-M.value u) := by
  refine ⟨by simp,?_,?_⟩
  · intro x hx y hy he
    exact sub_le_sub (M.anti (mulJ hu (posI ha hx)) (mulJ hu (posI ha hy))
      (mul_le_mul_of_nonneg_left he hu.1.le)) le_rfl
  intro x y hx hy ht
  have hx' := posI ha hx
  have hy' := posI ha hy
  have hv : T x y ∈ J01 :=
    ⟨ha.trans_le ht,(M.arch.mem (closedJ hx') (closedJ hy')).2⟩
  have ht' := mulJ hu hv
  have hpos : T u (u*T x y) ∈ J01 := by
    have h1 := closedJ hu
    have h2 := closedJ ht'
    have h3 := closedJ (mulJ hu (show a ∈ J01 from ⟨ha,hx.1.trans hx.2⟩))
    exact ⟨hp.trans_le (M.arch.mono h1 h3 h1 h2 le_rfl
      (mul_le_mul_of_nonneg_left ht hu.1.le)),(M.arch.mem h1 h2).2⟩
  have he := hs (closedJ hx') (closedJ hy') (closedJ hu)
  have hh := M.add (mulJ hu hx') (mulJ hu hy') (he.symm ▸ hpos : T (u*x) (u*y) ∈ J01)
  rw [he,M.add hu ht' hpos] at hh
  linarith

lemma Mesh.cross (hs : Scales T) (hu : u ∈ J01) (hx : x ∈ J01) (hy : y ∈ J01)
    (hp : 0 < T u (u*x)) (hq : 0 < T u (u*y)) :
    M.value y * (M.value (u*x)-M.value u) = (M.value (u*y)-M.value u) * M.value x := by
  have hm := lt_min hx.1 hy.1
  have hh : 0 < T u (u*min x y) := by rcases min_choice x y with he|he <;> rwa [he]
  exact (M.shift hs hm hu hh).unique (M.gauge hm) M.arch hm
    ⟨min_le_right _ _,hy.2⟩ ⟨min_le_left _ _,hx.2⟩

lemma Mesh.local_law (hs : Scales T) :
    ∃ b K : ℝ, b ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ u x : ℝ, u ∈ J01 → x ∈ J01 → b ≤ u →
      0 < T u (u*x) → M.value (u*x) =
        M.value u + M.value x + K*M.value u*M.value x := by
  have hc := M.arch.limit M.closed (fun n => icc01_mul_mem (M.closed n) (M.closed n))
    M.limit (M.limit.mul M.limit)
  rw [one_mul,M.arch.one unitC] at hc
  obtain ⟨n,hn⟩ := (hc.eventually_const_lt one_pos).exists
  let b := M.u n
  have hb : b ∈ J01 := ⟨(M.good n).1,(M.good n).2.le⟩
  have hg := M.pos hb (M.good n).2
  refine ⟨b,(M.value (b*b)-2*M.value b)/(M.value b)^2,M.good n,?_⟩
  intro u x hu hx hbu hp
  have h1 := closedJ hb
  have h2 := closedJ hu
  have h3 := closedJ (mulJ hb hb)
  have h4 := closedJ (mulJ hu hb)
  have h5 := closedJ (mulJ hb hu)
  have hp1 : 0 < T u (u*b) := hn.trans_le
    (M.arch.mono h1 h3 h2 h4 hbu (mul_le_mul_of_nonneg_right hbu hb.1.le))
  have hp2 : 0 < T b (b*u) := hn.trans_le
    (M.arch.mono h1 h3 h1 h5 le_rfl (mul_le_mul_of_nonneg_left hbu hb.1.le))
  have he := M.cross hs hu hx hb hp hp1
  have he' := M.cross hs hb hu hb hp2 hn
  rw [mul_comm b u] at he'
  rw [← sq b] at he'
  field_simp
  linear_combination (M.value b)*he + (M.value x)*he'

lemma ordinary_roots {s : ℕ → ℝ} (he : ∀ n, s (n+1)*s (n+1) = s n) (n : ℕ) :
    s n^(2^n) = s 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_mul,sq,he,ih]

lemma Mesh.law (hs : Scales T) :
    ∃ K : ℝ, ∀ x y : ℝ, x ∈ J01 → y ∈ J01 → M.value (x*y) =
      M.value x + M.value y + K*M.value x*M.value y := by
  obtain ⟨b,K,hb,h⟩ := M.local_law hs
  refine ⟨K,?_⟩
  intro x y hx hy
  obtain ⟨s,h0,hg,he,hl⟩ := product_arch.roots hx
  have hxy := mulJ hx hy
  have hlim := M.arch.limit (fun n => closedJ (hg n))
    (fun n => closedJ (mulJ (hg n) hxy)) hl (hl.mul tendsto_const_nhds)
  rw [one_mul,M.arch.comm unitC (closedJ hxy),M.arch.one (closedJ hxy)] at hlim
  obtain ⟨n,hn,hp⟩ := ((hl.eventually_const_lt hb.2).and
    (hlim.eventually_const_lt hxy.1)).exists
  let u := s n
  have hu : u ∈ J01 := hg n
  have hpow : u^(2^n) = x := (ordinary_roots he n).trans h0
  have hh (v : ℝ) (hv : v ∈ J01) (hlo : x*y ≤ v) :=
    h u v hu hv hn.le (hp.trans_le (M.arch.mono (closedJ hu) (closedJ (mulJ hu hxy))
      (closedJ hu) (closedJ (mulJ hu hv)) le_rfl (mul_le_mul_of_nonneg_left hlo hu.1.le)))
  have step (k : ℕ) (hk : k ≤ 2^n) : M.value (u^k*y) =
      M.value (u^k)+M.value y+K*M.value (u^k)*M.value y := by
    induction k with
    | zero => simp [M.zero]
    | succ k ih =>
      have hv : u^k ∈ J01 := ⟨pow_pos hu.1 _,pow_le_one₀ hu.1.le hu.2⟩
      have hvx : x ≤ u^k := hpow.ge.trans (pow_le_pow_of_le_one hu.1.le hu.2 (by omega))
      rw [pow_succ',mul_assoc,
        hh _ (mulJ hv hy) (mul_le_mul_of_nonneg_right hvx hy.1.le),
        hh _ hv ((mul_le_of_le_one_right hx.1.le hy.2).trans hvx),ih (by omega)]
      ring
  simpa only [hpow] using step (2^n) le_rfl

lemma Mesh.forced (hx : x ∈ J01) (hy : y ∈ J01) (hz : z ∈ J01)
    (he : M.value z = M.value x + M.value y) : T x y = z := by
  have hzx : z ≤ x := by
    by_contra! h
    linarith [M.strict hx hz h,M.nonneg hy]
  obtain ⟨u,hu,hxu⟩ := M.arch.divide (closedJ hz) (closedJ hx) hzx
  have hu' : u ∈ J01 :=
    ⟨hz.1.trans_le (hxu.symm.trans_le (M.arch.le' (closedJ hx) hu)),hu.2⟩
  have ha := M.add hx hu' (by rwa [hxu] : T x u ∈ J01)
  rw [hxu,he] at ha
  have huy : u = y := by
    rcases lt_trichotomy u y with h|h|h
    · linarith [M.strict hu' hy h]
    · exact h
    · linarith [M.strict hy hu' h]
  rwa [← huy]

lemma log_gauge (ha : 0 < a) :
    Gauge (fun x y => x*y) a (fun x => -Real.log x) := by
  refine ⟨by simp,?_,?_⟩
  · intro x hx y hy he
    exact neg_le_neg (Real.log_le_log (posI ha hx).1 he)
  · intro x y hx hy _
    rw [Real.log_mul (posI ha hx).1.ne' (posI ha hy).1.ne',neg_add]

lemma Mesh.power_form (K : ℝ) (hk : K ≠ 0)
    (h : ∀ x y, x ∈ J01 → y ∈ J01 → M.value (x*y) =
      M.value x + M.value y + K*M.value x*M.value y) :
    ∃ β : ℝ, β ≠ 0 ∧ ∀ x ∈ J01, x ^ β = 1 + K*M.value x := by
  let q (x : ℝ) := 1 + K*M.value x
  have hmul {x y : ℝ} (hx : x ∈ J01) (hy : y ∈ J01) : q (x*y) = q x * q y := by
    unfold q
    rw [h _ _ hx hy]
    ring
  let b : ℝ := 1/2
  have hb : b ∈ J01 := by unfold b; constructor <;> norm_num
  have hb' : b < 1 := by unfold b; norm_num
  have hpos {x : ℝ} (hx : x ∈ J01) : 0 < q x := by
    have hs : Real.sqrt x ∈ J01 :=
      ⟨Real.sqrt_pos.mpr hx.1,Real.sqrt_le_one.mpr hx.2⟩
    have h0 := hmul hs hs
    rw [Real.mul_self_sqrt hx.1.le] at h0
    apply lt_of_le_of_ne (h0.symm ▸ mul_self_nonneg _)
    intro hh
    have he := hmul hx hb
    rw [← hh,zero_mul] at he
    unfold q at hh he
    have hg := M.strict (mulJ hx hb) hx (mul_lt_of_lt_one_right hx.1 hb')
    exact hg.ne (mul_left_cancel₀ hk (by linarith))
  have hq : q b ≠ 1 := by
    intro he
    unfold q at he
    exact (mul_ne_zero hk (M.pos hb hb').ne') (by linarith)
  have hlog := Real.log_ne_zero_of_pos_of_ne_one hb.1 hb'.ne
  refine ⟨Real.log (q b)/Real.log b,
    div_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (hpos hb) hq) hlog,?_⟩
  intro x hx
  let a := min b x
  have ha : 0 < a := lt_min hb.1 hx.1
  have hqg : Gauge (fun x y => x*y) a (fun y => K * Real.log (q y)) := by
    refine ⟨by simp [q,M.zero],?_,?_⟩
    · intro u hu v hv hle
      have h1 := posI ha hu
      have h2 := posI ha hv
      have hg := M.anti h1 h2 hle
      rcases lt_or_gt_of_ne hk with hl|hl
      · apply mul_le_mul_of_nonpos_left _ hl.le
        apply Real.log_le_log (hpos h1)
        exact add_le_add_right (mul_le_mul_of_nonpos_left hg hl.le) _
      apply mul_le_mul_of_nonneg_left _ hl.le
      apply Real.log_le_log (hpos h2)
      exact add_le_add_right (mul_le_mul_of_nonneg_left hg hl.le) _
    intro u v hu hv _
    have h1 := posI ha hu
    have h2 := posI ha hv
    rw [hmul h1 h2,Real.log_mul (hpos h1).ne' (hpos h2).ne',mul_add]
  have he := hqg.unique (log_gauge ha) product_arch ha
    (show b ∈ Set.Icc a 1 from ⟨min_le_left _ _,hb.2⟩)
    (show x ∈ Set.Icc a 1 from ⟨min_le_right _ _,hx.2⟩)
  suffices hh : Real.log (x^(Real.log (q b)/Real.log b)) = Real.log (q x) from
    Real.log_injOn_pos (Real.rpow_pos_of_pos hx.1 _) (hpos hx) hh
  rw [Real.log_rpow hx.1]
  field_simp
  apply mul_left_cancel₀ hk
  linear_combination he

def Shape (T G : ℝ → ℝ → ℝ) :=
  ∀ x y, x ∈ C01 → y ∈ C01 →
    (0 < x → 0 < y → T x y = G x y) ∧ ((x=0 ∨ y=0) → T x y = 0)

def Partner (T F : ℝ → ℝ → ℝ) :=
  ∀ x y, x ∈ C01 → y ∈ C01 → F x y = T x (x*y)

noncomputable def boundedLaw (β x y : ℝ) := (max (x^β+y^β-1) 0) ^ β⁻¹
noncomputable def strictLaw (β x y : ℝ) := (x^β+y^β-1) ^ β⁻¹

lemma zeros (h : Arch T) (hx : x ∈ C01) (hy : y ∈ C01)
    (hz : x=0 ∨ y=0) : T x y = 0 := by
  rcases hz with rfl|rfl
  · rw [h.comm nullC hy,h.zero hy]
  exact h.zero hx

lemma Mesh.formula (K β : ℝ) (hk : K ≠ 0) (hb : β ≠ 0)
    (hf : ∀ x ∈ J01, x^β = 1+K*M.value x) (hx : x ∈ J01) (hy : y ∈ J01)
    (hpos : 0 < x^β + y^β - 1) (hle : (x^β + y^β - 1)^β⁻¹ ≤ 1) :
    T x y = (x^β + y^β - 1)^β⁻¹ := by
  have hz : (x^β+y^β-1)^β⁻¹ ∈ J01 := ⟨Real.rpow_pos_of_pos hpos _,hle⟩
  apply M.forced hx hy hz
  have he := hf _ hz
  rw [Real.rpow_inv_rpow hpos.le hb] at he
  apply mul_left_cancel₀ hk
  linear_combination -he + hf x hx + hf y hy

lemma high_sum {β : ℝ} (hβ : β < 0) (hx : x ∈ J01) (hy : y ∈ J01) :
    1 ≤ x^β + y^β - 1 := by
  linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 hβ.le,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2 hβ.le]

lemma canonical (h : Arch T) (hs : Scales T) :
    (∃ β : ℝ, 0 < β ∧ Shape T (boundedLaw β)) ∨
    (∀ x y, x ∈ C01 → y ∈ C01 → T x y = x*y) ∨
    (∃ β : ℝ, β < 0 ∧ Shape T (strictLaw β)) := by
  obtain ⟨M⟩ := make_mesh h
  obtain ⟨K,hK⟩ := M.law hs
  by_cases hk : K = 0
  · right; left
    intro x y hx hy
    rcases hx.1.eq_or_lt with h0|h0
    · rw [zeros h hx hy (Or.inl h0.symm),← h0,zero_mul]
    rcases hy.1.eq_or_lt with h1|h1
    · rw [zeros h hx hy (Or.inr h1.symm),← h1,mul_zero]
    have hu : x ∈ J01 := ⟨h0,hx.2⟩
    have hv : y ∈ J01 := ⟨h1,hy.2⟩
    exact M.forced hu hv (mulJ hu hv) (by simpa [hk] using hK _ _ hu hv)
  obtain ⟨β,hb,hf⟩ := M.power_form K hk hK
  rcases lt_or_gt_of_ne hb with hβ|hβ
  · refine Or.inr (Or.inr ⟨β,hβ,fun x y hx hy => ⟨?_,zeros h hx hy⟩⟩)
    intro hx0 hy0
    have hu : x ∈ J01 := ⟨hx0,hx.2⟩
    have hv : y ∈ J01 := ⟨hy0,hy.2⟩
    have hd := high_sum hβ hu hv
    exact M.formula K β hk hb hf hu hv (zero_lt_one.trans_le hd)
      (Real.rpow_le_one_of_one_le_of_nonpos hd (inv_nonpos.mpr hβ.le))
  refine Or.inl ⟨β,hβ,fun x y hx hy => ⟨?_,zeros h hx hy⟩⟩
  intro hx0 hy0
  have hu : x ∈ J01 := ⟨hx0,hx.2⟩
  have hv : y ∈ J01 := ⟨hy0,hy.2⟩
  unfold boundedLaw
  rcases lt_or_ge 0 (x^β+y^β-1) with hd|hd
  · rw [max_eq_left hd.le]
    apply M.formula K β hk hb hf hu hv hd
    apply Real.rpow_le_one hd.le _ (inv_nonneg.mpr hβ.le)
    linarith [Real.rpow_le_one hx.1 hx.2 hβ.le,Real.rpow_le_one hy.1 hy.2 hβ.le]
  rw [max_eq_right hd,Real.zero_rpow (inv_ne_zero hb)]
  apply le_antisymm _ (h.mem hx hy).1
  by_contra! ht
  have ht' : T x y ∈ J01 := ⟨ht,(h.mem hx hy).2⟩
  have he := hf _ ht'
  rw [M.add hu hv ht'] at he
  linarith [hf _ hu,hf _ hv,Real.rpow_pos_of_pos ht β]

variable {β : ℝ}

lemma bounded_eq (hb : 0 < β) (hs : Shape T (boundedLaw β))
    (hx : x ∈ C01) (hy : y ∈ C01) : T x y = boundedLaw β x y := by
  have h := hs x y hx hy
  rcases hx.1.eq_or_lt with h1|h1
  · rw [h.2 (Or.inl h1.symm),boundedLaw,← h1,Real.zero_rpow hb.ne',zero_add,
      max_eq_right (sub_nonpos.mpr (Real.rpow_le_one hy.1 hy.2 hb.le)),
      Real.zero_rpow (inv_ne_zero hb.ne')]
  rcases hy.1.eq_or_lt with h2|h2
  · rw [h.2 (Or.inr h2.symm),boundedLaw,← h2,Real.zero_rpow hb.ne',add_zero,
      max_eq_right (sub_nonpos.mpr (Real.rpow_le_one hx.1 hx.2 hb.le)),
      Real.zero_rpow (inv_ne_zero hb.ne')]
  exact h.1 h1 h2

lemma bounded_mem (hb : 0 < β) (hs : Shape T (boundedLaw β))
    (hx : x ∈ C01) (hy : y ∈ C01) : T x y ∈ C01 := by
  rw [bounded_eq hb hs hx hy,boundedLaw]
  have hm : 0 ≤ max (x^β+y^β-1) 0 := le_max_right _ _
  refine ⟨Real.rpow_nonneg hm _,Real.rpow_le_one hm (max_le ?_ zero_le_one) (inv_nonneg.mpr hb.le)⟩
  linarith [Real.rpow_le_one hx.1 hx.2 hb.le,Real.rpow_le_one hy.1 hy.2 hb.le]

lemma bounded_pow (hb : 0 < β) (hs : Shape T (boundedLaw β))
    (hx : x ∈ C01) (hy : y ∈ C01) : T x y ^ β = max (x^β+y^β-1) 0 := by
  rw [bounded_eq hb hs hx hy,boundedLaw,Real.rpow_inv_rpow (le_max_right _ _) hb.ne']

lemma pow_cancel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : β ≠ 0)
    (h : x^β = y^β) : x = y := by
  rw [← Real.rpow_rpow_inv hx hb,h,Real.rpow_rpow_inv hy hb]

lemma bounded_arch (hb : 0 < β) (hs : Shape T (boundedLaw β)) : Arch T ∧ Scales T := by
  have hm {x y} := @bounded_mem T x y β hb hs
  have hp {x y} := @bounded_pow T x y β hb hs
  refine ⟨⟨⟨fun x y => hm,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro x y hx hy
    rw [bounded_eq hb hs hx hy,bounded_eq hb hs hy hx,boundedLaw,boundedLaw,add_comm]
  · intro x y z hx hy hz
    apply pow_cancel (hm hx (hm hy hz)).1 (hm (hm hx hy) hz).1 hb.ne'
    rw [hp hx (hm hy hz),hp (hm hx hy) hz,hp hx hy,hp hy hz]
    have h1 := Real.rpow_le_one hx.1 hx.2 hb.le
    have h2 := Real.rpow_le_one hz.1 hz.2 hb.le
    simp only [max_def]
    split_ifs <;> linarith
  · intro x y z hx hy hz hyz
    rw [← Real.rpow_le_rpow_iff (hm hx hy).1 (hm hx hz).1 hb,hp hx hy,hp hx hz]
    exact max_le_max (sub_le_sub (add_le_add_right
      (Real.rpow_le_rpow hy.1 hyz hb.le) _) le_rfl) le_rfl
  · intro x hx
    apply pow_cancel (hm hx unitC).1 hx.1 hb.ne'
    rw [hp hx unitC,Real.one_rpow,add_sub_cancel_right,max_eq_left (Real.rpow_nonneg hx.1 _)]
  · have hc : Continuous (fun p : ℝ × ℝ => boundedLaw β p.1 p.2) := by
      unfold boundedLaw
      have h1 := continuous_fst.rpow_const (p:=β) (fun _ : ℝ × ℝ => Or.inr hb.le)
      have h2 := continuous_snd.rpow_const (p:=β) (fun _ : ℝ × ℝ => Or.inr hb.le)
      exact (((h1.add h2).sub continuous_const).max continuous_const).rpow_const
        (fun _ => Or.inr (inv_nonneg.mpr hb.le))
    exact hc.continuousOn.congr fun p h => bounded_eq hb hs h.1 h.2
  · intro x hx
    have hx' : x ∈ C01 := ⟨hx.1.le,hx.2.le⟩
    rw [← Real.rpow_lt_rpow_iff (hm hx' hx').1 hx.1.le hb,hp hx' hx']
    exact max_lt (by linarith [Real.rpow_lt_one hx.1.le hx.2 hb]) (Real.rpow_pos_of_pos hx.1 _)
  · intro x y u hx hy hu
    have h1 := icc01_mul_mem hu hx
    have h2 := icc01_mul_mem hu hy
    have h3 := hm hx hy
    have h4 := icc01_mul_mem hu h3
    apply pow_cancel (hm h1 h2).1 (hm hu h4).1 hb.ne'
    rw [hp h1 h2,hp hu h4,Real.mul_rpow hu.1 hx.1,Real.mul_rpow hu.1 hy.1,
      Real.mul_rpow hu.1 h3.1,hp hx hy]
    rcases le_total (x^β+y^β-1) 0 with h|h
    · rw [max_eq_right h,mul_zero,add_zero]
      have hl := Real.rpow_le_one hu.1 hu.2 hb.le
      rw [max_eq_right (sub_nonpos.mpr hl),max_eq_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.1 β) h]
    rw [max_eq_left h]
    congr 1
    ring

lemma zero_x {G : ℝ → ℝ → ℝ} (hs : Shape T G) (hy : y ∈ C01) : T 0 y = 0 :=
  (hs _ _ nullC hy).2 (Or.inl rfl)
lemma zero_y {G : ℝ → ℝ → ℝ} (hs : Shape T G) (hx : x ∈ C01) : T x 0 = 0 :=
  (hs _ _ hx nullC).2 (Or.inr rfl)

lemma strict_mem (hb : β < 0) (hs : Shape T (strictLaw β))
    (hx : x ∈ J01) (hy : y ∈ J01) : T x y ∈ J01 := by
  have hh := high_sum hb hx hy
  rw [(hs x y (closedJ hx) (closedJ hy)).1 hx.1 hy.1,strictLaw]
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _,
    Real.rpow_le_one_of_one_le_of_nonpos hh (inv_nonpos.mpr hb.le)⟩

lemma strict_closed (hb : β < 0) (hs : Shape T (strictLaw β))
    (hx : x ∈ C01) (hy : y ∈ C01) : T x y ∈ C01 := by
  rcases hx.1.eq_or_lt with h1|h1
  · rw [← h1,zero_x hs hy]; exact nullC
  rcases hy.1.eq_or_lt with h2|h2
  · rw [← h2,zero_y hs hx]; exact nullC
  exact closedJ (strict_mem hb hs ⟨h1,hx.2⟩ ⟨h2,hy.2⟩)

lemma strict_pow (hb : β < 0) (hs : Shape T (strictLaw β))
    (hx : x ∈ J01) (hy : y ∈ J01) : T x y ^ β = x^β+y^β-1 := by
  rw [(hs x y (closedJ hx) (closedJ hy)).1 hx.1 hy.1,strictLaw,
    Real.rpow_inv_rpow (zero_le_one.trans (high_sum hb hx hy)) hb.ne]

lemma strict_cont (hb : β < 0) (hs : Shape T (strictLaw β)) (ht : IsTNorm T) : ContOnSq T := by
  have h1 {x y : ℝ} (hx : x ∈ C01) (hy : y ∈ C01) : T x y ≤ x :=
    (ht.2.2.2.1 _ _ _ hx hy unitC hy.2).trans_eq (ht.2.2.2.2 _ hx)
  intro p hp
  have h0 : ∀ᶠ q in 𝓝[C01 ×ˢ C01] p, 0 ≤ T q.1 q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq using (ht.1 _ _ hq.1 hq.2).1
  rcases hp.1.1.eq_or_lt with hx|hx
  · change Tendsto (fun q : ℝ × ℝ => T q.1 q.2) (𝓝[C01 ×ˢ C01] p) (𝓝 (T p.1 p.2))
    rw [(hs _ _ hp.1 hp.2).2 (Or.inl hx.symm),hx]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
      (by rw [← hx]; exact tendsto_const_nhds) continuous_fst.continuousWithinAt h0 ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using h1 hq.1 hq.2
  rcases hp.2.1.eq_or_lt with hy|hy
  · change Tendsto (fun q : ℝ × ℝ => T q.1 q.2) (𝓝[C01 ×ˢ C01] p) (𝓝 (T p.1 p.2))
    rw [(hs _ _ hp.1 hp.2).2 (Or.inr hy.symm),hy]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
      (by rw [← hy]; exact tendsto_const_nhds) continuous_snd.continuousWithinAt h0 ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (ht.2.1 _ _ hq.1 hq.2).trans_le (h1 hq.2 hq.1)
  have hc : ContinuousAt (fun q : ℝ × ℝ => strictLaw β q.1 q.2) p := by
    have c1 := (continuousAt_fst (p:=p)).rpow_const (p:=β) (Or.inl hx.ne')
    have c2 := (continuousAt_snd (p:=p)).rpow_const (p:=β) (Or.inl hy.ne')
    have h3 := high_sum hb (show p.1 ∈ J01 from ⟨hx,hp.1.2⟩) (show p.2 ∈ J01 from ⟨hy,hp.2.2⟩)
    exact ((c1.add c2).sub continuousAt_const).rpow_const
      (Or.inl (zero_lt_one.trans_le h3).ne')
  change Tendsto (fun q : ℝ × ℝ => T q.1 q.2) (𝓝[C01 ×ˢ C01] p) (𝓝 (T p.1 p.2))
  rw [(hs _ _ hp.1 hp.2).1 hx hy]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  have ha := (continuousAt_fst (p:=p)).tendsto.eventually_const_lt hx
  have hb' := (continuousAt_snd (p:=p)).tendsto.eventually_const_lt hy
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
    hb'.filter_mono nhdsWithin_le_nhds] with q hq hq1 hq2
  exact ((hs _ _ hq.1 hq.2).1 hq1 hq2).symm

lemma strict_arch (hb : β < 0) (hs : Shape T (strictLaw β)) : Arch T ∧ Scales T := by
  have hm {x y} := @strict_mem T x y β hb hs
  have hc {x y} := @strict_closed T x y β hb hs
  have hp {x y} := @strict_pow T x y β hb hs
  have ht : IsTNorm T := by
    refine ⟨fun x y => hc,?_,?_,?_,?_⟩
    · intro x y hx hy
      rcases hx.1.eq_or_lt with h1|h1
      · rw [← h1,zero_x hs hy,zero_y hs hy]
      rcases hy.1.eq_or_lt with h2|h2
      · rw [← h2,zero_y hs hx,zero_x hs hx]
      rw [(hs _ _ hx hy).1 h1 h2,(hs _ _ hy hx).1 h2 h1,strictLaw,strictLaw,add_comm]
    · intro x y z hx hy hz
      rcases hx.1.eq_or_lt with h1|h1
      · rw [← h1,zero_x hs (hc hy hz),zero_x hs hy,zero_x hs hz]
      rcases hy.1.eq_or_lt with h2|h2
      · rw [← h2,zero_x hs hz,zero_y hs hx,zero_x hs hz]
      rcases hz.1.eq_or_lt with h3|h3
      · rw [← h3,zero_y hs hy,zero_y hs hx,zero_y hs (hc hx hy)]
      have hu : x ∈ J01 := ⟨h1,hx.2⟩
      have hv : y ∈ J01 := ⟨h2,hy.2⟩
      have hw : z ∈ J01 := ⟨h3,hz.2⟩
      apply pow_cancel (hc hx (hc hy hz)).1 (hc (hc hx hy) hz).1 hb.ne
      rw [hp hu (hm hv hw),hp (hm hu hv) hw,hp hu hv,hp hv hw]
      ring
    · intro x y z hx hy hz hyz
      rcases hx.1.eq_or_lt with h1|h1
      · rw [← h1,zero_x hs hy,zero_x hs hz]
      rcases hy.1.eq_or_lt with h2|h2
      · rw [← h2,zero_y hs hx]
        exact (hc hx hz).1
      have hu : x ∈ J01 := ⟨h1,hx.2⟩
      have hv : y ∈ J01 := ⟨h2,hy.2⟩
      have hw : z ∈ J01 := ⟨h2.trans_le hyz,hz.2⟩
      rw [← Real.rpow_le_rpow_iff_of_neg (hm hu hw).1 (hm hu hv).1 hb,hp hu hv,hp hu hw]
      linarith [Real.rpow_le_rpow_of_nonpos h2 hyz hb.le]
    · intro x hx
      rcases hx.1.eq_or_lt with h1|h1
      · rw [← h1,zero_x hs unitC]
      apply pow_cancel (hc hx unitC).1 hx.1 hb.ne
      rw [hp ⟨h1,hx.2⟩ unitJ,Real.one_rpow,add_sub_cancel_right]
  refine ⟨⟨ht,strict_cont hb hs ht,?_⟩,?_⟩
  · intro x hx
    have hu : x ∈ J01 := ⟨hx.1,hx.2.le⟩
    rw [← Real.rpow_lt_rpow_iff_of_neg hx.1 (hm hu hu).1 hb,hp hu hu]
    linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 hb]
  intro x y t hx hy ht'
  rcases ht'.1.eq_or_lt with h0|h0
  · rw [← h0,zero_mul,zero_mul,zero_mul]
  rcases hx.1.eq_or_lt with h1|h1
  · rw [← h1,mul_zero,zero_x hs (icc01_mul_mem ht' hy),zero_x hs hy,mul_zero,zero_y hs ht']
  rcases hy.1.eq_or_lt with h2|h2
  · rw [← h2,mul_zero,zero_y hs (icc01_mul_mem ht' hx),zero_y hs hx,mul_zero,zero_y hs ht']
  have hu : x ∈ J01 := ⟨h1,hx.2⟩
  have hv : y ∈ J01 := ⟨h2,hy.2⟩
  have hw : t ∈ J01 := ⟨h0,ht'.2⟩
  apply pow_cancel (hm (mulJ hw hu) (mulJ hw hv)).1.le (hm hw (mulJ hw (hm hu hv))).1.le hb.ne
  rw [hp (mulJ hw hu) (mulJ hw hv),hp hw (mulJ hw (hm hu hv)),Real.mul_rpow ht'.1 hx.1,
    Real.mul_rpow ht'.1 hy.1,Real.mul_rpow ht'.1 (hc hx hy).1,hp hu hv]
  ring

lemma paired (hg : GenPseudoHomog T F) : Partner T F := by
  intro x y hx hy
  have h := hg.2.2 1 y x unitC hy hx
  rw [hg.1.2.1 _ _ unitC hy,hg.1.2.2.2.2 _ hy,mul_one] at h
  exact h.symm

lemma pair_shape {G : ℝ → ℝ → ℝ} (hp : Partner T F) (hs : Shape T G) :
    Shape F (fun x y => G x (x*y)) := by
  intro x y hx hy
  rw [hp _ _ hx hy]
  have hh := hs x (x*y) hx (icc01_mul_mem hx hy)
  exact ⟨fun h1 h2 => hh.1 h1 (mul_pos h1 h2),
    fun h => hh.2 (Or.inr (mul_eq_zero.mpr h))⟩

lemma pair_recover {G : ℝ → ℝ → ℝ} (hs : Shape T G)
    (hf : Shape F (fun x y => G x (x*y))) : Partner T F := by
  intro x y hx hy
  have h1 := hs x (x*y) hx (icc01_mul_mem hx hy)
  have h2 := hf x y hx hy
  by_cases h : x=0 ∨ y=0
  · rw [h2.2 h,h1.2 (Or.inr (mul_eq_zero.mpr h))]
  push Not at h
  have h3 := lt_of_le_of_ne hx.1 h.1.symm
  have h4 := lt_of_le_of_ne hy.1 h.2.symm
  exact (h2.1 h3 h4).trans (h1.1 h3 (mul_pos h3 h4)).symm

lemma from_pair (ht : Arch T ∧ Scales T) (hp : Partner T F) :
    ContOnSq T ∧ (∀ x ∈ Set.Ioo (0:ℝ) 1, T x x < x) ∧ GenPseudoHomog T F := by
  refine ⟨ht.1.cont,ht.1.diag,ht.1.norm,?_,?_⟩
  · intro x y hx hy
    rw [hp _ _ hx hy]
    exact ht.1.mem hx (icc01_mul_mem hx hy)
  intro x y u hx hy hu
  rw [hp _ _ hu (ht.1.mem hx hy)]
  exact ht.2 hx hy hu

lemma product_shape (ht : ∀ x y, x ∈ C01 → y ∈ C01 → T x y = x*y) :
    Arch T ∧ Scales T := by
  have h (x y) (hx : x ∈ C01) (hy : y ∈ C01) : T x y ∈ C01 := by
    rw [ht _ _ hx hy]
    exact icc01_mul_mem hx hy
  refine ⟨⟨⟨h,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro x y hx hy
    rw [ht _ _ hx hy,ht _ _ hy hx,mul_comm]
  · intro x y z hx hy hz
    rw [ht _ _ hx (h _ _ hy hz),ht _ _ (h _ _ hx hy) hz,ht _ _ hx hy,ht _ _ hy hz,mul_assoc]
  · intro x y z hx hy hz hyz
    rw [ht _ _ hx hy,ht _ _ hx hz]
    exact mul_le_mul_of_nonneg_left hyz hx.1
  · intro x hx
    rw [ht _ _ hx unitC,mul_one]
  · exact (continuous_fst.mul continuous_snd).continuousOn.congr fun p hp => ht _ _ hp.1 hp.2
  · intro x hx
    have hx' : x ∈ C01 := ⟨hx.1.le,hx.2.le⟩
    rw [ht _ _ hx' hx']
    exact mul_lt_of_lt_one_right hx.1 hx.2
  intro x y u hx hy hu
  rw [ht _ _ (icc01_mul_mem hu hx) (icc01_mul_mem hu hy),
    ht _ _ hu (icc01_mul_mem hu (h _ _ hx hy)),ht _ _ hx hy]
  ring

theorem prove_claim_8 : Audit.A2587.claim_8 := by
  intro T F
  constructor
  · rintro ⟨hc,hd,hg⟩
    have hp := paired hg
    have hh : Arch T := ⟨hg.1,hc,hd⟩
    have hs : Scales T := by
      intro x y u hx hy hu
      rw [hg.2.2 _ _ _ hx hy hu,hp _ _ hu (hh.mem hx hy)]
    rcases canonical hh hs with ⟨β,hβ,hT⟩|hT|⟨β,hβ,hT⟩
    · exact Or.inl ⟨β,hβ,hT,pair_shape hp hT⟩
    · refine Or.inr (Or.inl ⟨hT,fun x y hx hy => ?_⟩)
      rw [hp _ _ hx hy,hT _ _ hx (icc01_mul_mem hx hy)]
      ring
    exact Or.inr (Or.inr ⟨β,hβ,hT,pair_shape hp hT⟩)
  rintro (⟨β,hβ,hT,hF⟩|⟨hT,hF⟩|⟨β,hβ,hT,hF⟩)
  · exact from_pair (bounded_arch hβ hT) (pair_recover (G:=boundedLaw β) hT hF)
  · refine from_pair (product_shape hT) ?_
    intro x y hx hy
    rw [hF _ _ hx hy,hT _ _ hx (icc01_mul_mem hx hy)]
    ring
  exact from_pair (strict_arch hβ hT) (pair_recover (G:=strictLaw β) hT hF)

end Sub.S8397
