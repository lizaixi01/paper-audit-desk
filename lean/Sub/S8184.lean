import Mathlib
import Audit.A3226

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8184

open Audit.A3226 Finset Filter Topology
open scoped Classical ENNReal
variable {a : ℕ → N} {F : W N} {f : CF N}

variable {P : W N → Set (CF N)} {B : W N} {g : CF N}

theorem afterSub (h : subW F B) : aftW F B := by
  obtain ⟨r,mono,rfl⟩ := h
  exact ⟨r,mono,Eventually.of_forall fun _ => rfl⟩

theorem composeW {D : W N} (h : subW F B) (k : subW B D) : subW F D := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  exact ⟨r ∘ s,hr.comp hs,rfl⟩

theorem transferEnergy (h : aftW F B) {f : CF N} {c : ℝ}
    (ev : ∀ᶠ i in atTop, energy F f i ≤ c) : ∀ᶠ i in atTop, energy B f i ≤ c := by
  obtain ⟨r,mono,agree⟩ := h
  filter_upwards [agree,mono.tendsto_atTop.eventually ev] with i e up
  unfold energy avgR at *
  rw [e]
  exact up

theorem frequentSub {p : ℕ → Prop} (h : ∃ᶠ n in atTop, p n) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, p (r n) := by
  choose g hg using frequently_atTop'.mp h
  let r := Nat.rec (motive:=fun _ => ℕ) (g 0) (fun _ k => g k)
  refine ⟨r,strictMono_nat_of_lt_succ (fun n => (hg (r n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (hg 0).2
  | succ n => exact (hg (r n)).2

theorem diagonalWindow (A : ℕ → W N) (link : ∀ n, subW (A n) (A (n+1))) :
    ∃ D, subW (A 0) D ∧ ∀ n, aftW (A n) D := by
  choose r mono eq using link
  let step := fun k => Nat.rec (motive:=fun _ => ℕ → ℕ) id
    (fun n u => u ∘ r (k+n))
  have strict (k n : ℕ) : StrictMono (step k n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (mono (k+n))
  have path (k n : ℕ) : A (k+n) = A k ∘ step k n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,eq (k+n),ih];rfl
  have grow (k t : ℕ) : Monotone (fun n => step k n t) := by
    apply monotone_nat_of_le_succ
    intro n
    exact (strict _ _).monotone ((mono (k+n)).id_le t)
  let σ := fun k i => step k (i-k) i
  have increasing (k) : StrictMono (σ k) := by
    intro i j lt
    exact ((strict k (i-k)) lt).trans_le ((grow k j) (Nat.sub_le_sub_right lt.le k))
  let D := fun i => A i i
  have matchAt (k i) (le : k ≤ i) : D i = A k (σ k i) := by
    have e := path k (i-k)
    rw [Nat.add_sub_of_le le] at e
    exact congrFun e i
  exact ⟨D,⟨_,increasing 0,funext fun i => matchAt _ _ (Nat.zero_le _)⟩,
    fun k => ⟨_,increasing k,(eventually_ge_atTop k).mono (matchAt k)⟩⟩

-- Clip the approximants before taking a limit. One clip to the closed
-- hull of the range of f preserves every interval containing that range.
theorem clipped (hp : family P) (hf : fol F) (hg : g∈P F) (f : CF N) :
    ∃ u∈P F, inheritI f u ∧ ∀ i, energy F (f-u) i ≤ energy F (f-g) i := by
  by_cases ex : ∃ a b : ℝ, a ≤ b ∧ withinI f a b
  case neg =>
    exact ⟨g,hg,fun a b ab h => (ex ⟨a,b,ab,h⟩).elim,fun _ => le_rfl⟩
  obtain ⟨a,b,_,hreal,inside⟩ := ex
  let S := Set.range (fun n => (f n).re)
  let A := sInf S
  let B := sSup S
  have left : BddBelow S := ⟨a,by rintro _ ⟨n,rfl⟩;exact (inside n).1⟩
  have right : BddAbove S := ⟨b,by rintro _ ⟨n,rfl⟩;exact (inside n).2⟩
  have lo (n) : A ≤ (f n).re := csInf_le left (Set.mem_range_self n)
  have hi (n) : (f n).re ≤ B := le_csSup right (Set.mem_range_self n)
  let r := fun n => ((g n).re:ℂ)
  obtain ⟨sub,constant,conj,_,join,_⟩ := hp F hf
  have hr : r∈P F := by
    have eq : r=(1/2:ℂ) • (g+fun i => star (g i)) := by
      funext i
      apply Complex.ext <;> simp [r,Complex.mul_re,Complex.mul_im];ring
    rw [eq]
    exact sub.2.2.2 _ _ (sub.2.2.1 _ hg _ (conj _ hg))
  let v := fun i => (↑(max A (g i).re):ℂ)
  have hV : v∈P F := by
    simpa [r,v] using join _ (constant (A:ℂ)) _ hr (by intro i;simp) (by intro i;simp [r])
  let u := fun i => (↑(min B (max A (g i).re)):ℂ)
  have hu : u∈P F := by
    have neg : -v∈P F := by simpa using sub.2.2.2 (-1) _ hV
    have aux := join _ (constant (-(B:ℂ))) _ neg (by intro i;simp) (by intro i;simp [v])
    have m := sub.2.2.2 (-1) _ aux
    have e : -((fun i => (↑(max (-(B:ℂ)).re ((-v) i).re):ℂ))) = u := by
      funext i
      simp only [v,u,Pi.neg_apply,Complex.ofReal_re,←Complex.ofReal_neg]
      congr 1
      simp only [max_def,min_def]
      split_ifs <;> linarith
    rwa [←e,←neg_one_smul ℂ]
  refine ⟨u,hu,?_,?_⟩
  · intro x y _ h
    have xA : x ≤ A := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩;exact (h.2 n).1)
    have By : B ≤ y := csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩;exact (h.2 n).2)
    refine ⟨fun i => by simp [u],fun i => ?_⟩
    simp only [u,Complex.ofReal_re]
    exact ⟨le_min (xA.trans ((lo i).trans (hi i))) (xA.trans (le_max_left _ _)),
      (min_le_left _ _).trans By⟩
  · intro i
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro n _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [Pi.sub_apply,Pi.sub_apply]
    refine le_trans ?_ (projReal (f n) (g n))
    have eq : f n-u n=↑((f n).re-min B (max A (g n).re)) := by
      apply Complex.ext <;> simp [u,hreal n]
    rw [eq,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by
      have h := le_abs_self ((f n).re-(g n).re)
      have g' := neg_le_abs ((f n).re-(g n).re)
      have p := lo n
      have q := hi n
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith)

-- Optimize over all further subsequences. The infima can increase as
-- the windows are thinned, but never exceed the initial energy bound.
def feasible (P : W N → Set (CF N)) (f : CF N) (F : W N) (r : ℝ) :=
  ∃ B, subW F B ∧ ∃ u∈P B, ∀ᶠ j in atTop, energy B (f-u) j ≤ r

noncomputable def best (P : W N → Set (CF N)) (f : CF N) (F : W N) :=
  sInf {r : ℝ | feasible P f F r}

theorem feasibleBound (P : W N → Set (CF N)) (f : CF N) (F : W N) :
    BddBelow {r : ℝ | feasible P f F r} := by
  refine ⟨0,?_⟩
  rintro r ⟨B,_,u,_,ev⟩
  obtain ⟨i,hi⟩ := ev.exists
  exact (enerPos _ _ _).trans hi

theorem feasibleSelf (hp : family P) (hf : fol F) (finite : inL F f)
    (h : subW F B) : feasible P f B ((sn F f).toReal^2+1) := by
  have hb := folSub _ _ hf h
  refine ⟨B,subSelf _,0,(hp B hb).1.1,?_⟩
  rw [sub_zero]
  exact transferEnergy (afterSub h) ((enerUpper finite 1 one_pos).mono (fun _ e => e.le))

theorem better (hp : family P) (hf : fol F) (finite : inL F f)
    (h : subW F B) {ε : ℝ} (pe : 0 < ε) :
    ∃ D, subW F D ∧ subW B D ∧ ∃ u∈P D, inheritI f u ∧
      ∀ᶠ j in atTop, energy D (f-u) j ≤ best P f B+ε := by
  have ne : {r : ℝ | feasible P f B r}.Nonempty := ⟨_,feasibleSelf hp hf finite h⟩
  obtain ⟨r,⟨D,bd,u,mem,ev⟩,small⟩ := exists_lt_of_csInf_lt ne
    (show best P f B < best P f B+ε by linarith)
  have sub := composeW h bd
  obtain ⟨v,hv,range,dist⟩ := clipped hp (folSub _ _ hf sub) mem f
  exact ⟨D,sub,bd,v,hv,range,ev.mono fun i hi => (dist i).trans (hi.trans small.le)⟩

theorem stableFloor (hp : family P) (hf : fol F) (hg : g∈P F)
    (h : aftW B F) {r : ℝ} (lt : r < best P f B) :
    ∀ᶠ i in atTop, r < energy F (f-g) i := by
  by_contra fail
  obtain ⟨u,inc,eq⟩ := h
  obtain ⟨σ,hs,good⟩ := frequentSub ((not_eventually.mp fail).and_eventually eq)
  have sub : subW F (F ∘ σ) := ⟨σ,hs,rfl⟩
  have enter := (hp F hf).2.2.2.2.2.2 _ (folSub _ _ hf sub) (afterSub sub) hg
  have pick : feasible P f B r := by
    refine ⟨_,⟨u ∘ σ,inc.comp hs,funext fun i => (good i).2⟩,g,enter,?_⟩
    exact Eventually.of_forall fun i => not_lt.mp (good i).1
  exact lt.not_ge (csInf_le (feasibleBound P f B) pick)

noncomputable def err (i : ℕ) := 1/((i:ℝ)+1)
theorem errPos (i) : 0 < err i := by unfold err;positivity

theorem errZero : Tendsto err atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  exact t.const_div_atTop _

structure Approximants (P : W N → Set (CF N)) (F : W N) (f : CF N)
    (M : ℝ) (u : ℕ → CF N) : Prop where
  lower : ∀ g∈P F, ∀ r < M, ∀ᶠ i in atTop, r < energy F (f-g) i
  member : ∀ j, u j∈P F
  bounded : ∀ j, inheritI f (u j)
  upper : ∀ j, ∀ᶠ i in atTop, energy F (f-u j) i ≤ M+err j

theorem approach (hp : family P) (hf : fol F) (finite : inL F f) :
    ∃ D, subW F D ∧ ∃ M u, Approximants P D f M u := by
  let Y := {B : W N // subW F B}
  have step (j : ℕ) (B : Y) : ∃ D : Y, subW B.val D.val ∧ ∃ u∈P D.val,
      inheritI f u ∧ ∀ᶠ i in atTop, energy D.val (f-u) i ≤ best P f B.val + err j := by
    obtain ⟨D,sub,data⟩ := better hp hf finite B.property (errPos j)
    exact ⟨⟨D,sub⟩,data⟩
  choose next link u mem bd le using step
  let chain := Nat.rec (motive:=fun _ => Y) ⟨F,subSelf F⟩ next
  let A := fun j => (chain j).val
  obtain ⟨D,sub,diag⟩ := diagonalWindow A (fun i => link i (chain i))
  have sub' : subW F D := sub
  have fd := folSub F D hf sub'
  let d := fun j => best P f (A j)
  let M := sSup (Set.range d)
  have bdd : BddAbove (Set.range d) := by
    refine ⟨(sn F f).toReal^2+1,?_⟩
    rintro r ⟨j,rfl⟩
    exact csInf_le (feasibleBound P f (A j)) (feasibleSelf hp hf finite (chain j).property)
  refine ⟨D,sub',M,fun j => u j (chain j),⟨?_,?_,fun j => bd _ _,?_⟩⟩
  · intro g hg r lt
    obtain ⟨_,⟨j,rfl⟩,high⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) lt
    exact stableFloor hp fd hg (diag j) high
  · intro j
    have fj := folSub _ _ hf (chain (j+1)).property
    exact (hp _ fj).2.2.2.2.2.2 _ fd (diag (j+1)) (mem j (chain j))
  · intro j
    have h : best P f (A j) ≤ M := le_csSup bdd (Set.mem_range_self j)
    exact transferEnergy (diag (j+1)) ((le j (chain j)).mono
      (fun _ hi => hi.trans (add_le_add h le_rfl)))

variable {M : ℝ} {u : ℕ → CF N}

theorem energyControl {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ i in atTop, energy F f i ≤ c^2) :
    sn F f ≤ ENNReal.ofReal c := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  exact h.mono fun _ le => ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨hc,le⟩)

theorem midEnergy (F : W N) (f a b : CF N) (i : ℕ) :
    energy F (a-b) i + 4*energy F (f-(1/2:ℂ) • (a+b)) i =
      2*energy F (f-a) i + 2*energy F (f-b) i := by
  have mid : f-(1/2:ℂ) • (a+b) = (1/2:ℂ) • ((f-b)+(f-a)) := by
    funext x;simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring
  rw [mid,enerScale,show ‖(1/2:ℂ)‖=(1/2:ℝ) by simp,
    show a-b=(f-b)-(f-a) by abel,enerSub,enerPlus]
  ring

theorem cauchy (hp : family P) (hf : fol F) (h : Approximants P F f M u) : seqC F u := by
  have sub := (hp F hf).1
  refine ⟨fun i => sub.2.1 _ (h.member i),?_⟩
  intro ε pe
  let δ := ε^2/8
  have pd : 0 < δ := by unfold δ;positivity
  obtain ⟨j,bound⟩ := eventually_atTop.mp (errZero.eventually_lt_const pd)
  refine ⟨j,?_⟩
  intro m hm n hn
  have mid := sub.2.2.2 (1/2:ℂ) _ (sub.2.2.1 _ (h.member m) _ (h.member n))
  apply energyControl pe.le
  filter_upwards [h.lower _ mid (M-δ) (by linarith),h.upper m,h.upper n] with i low x y
  have a := bound m hm
  have b := bound n hn
  unfold δ at *
  linarith [midEnergy F f (u m) (u n) i]

theorem lowerBound (h : Approximants P F f M u) (g : CF N) (hg : g∈P F)
    (finite : inL F (f-g)) : M ≤ (sn F (f-g)).toReal^2 := by
  by_contra! lt
  obtain ⟨r,l,rM⟩ := exists_between lt
  obtain ⟨i,lo,hi⟩ := ((h.lower _ hg r rM).and
    (enerUpper finite (r-(sn F (f-g)).toReal^2) (by linarith))).exists
  linarith

theorem residualBound {v : CF N} (h : Approximants P F f M u) (lim : convL F u v) :
    sn F (f-v) ≤ ENNReal.ofReal (Real.sqrt M) := by
  have cv : Tendsto (fun j => ENNReal.ofReal (Real.sqrt (M+err j)) + sn F (v-u j))
      atTop (𝓝 (ENNReal.ofReal (Real.sqrt M))) := by
    simpa only [add_zero] using (ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x:=M)).add errZero).sqrt).add lim.2
  apply ge_of_tendsto' cv
  intro j
  have le : sn F (f-u j) ≤ ENNReal.ofReal (Real.sqrt (M+err j)) := by
    apply energyControl (Real.sqrt_nonneg _)
    exact (h.upper j).mono (fun _ x => x.trans_eq (Real.sq_sqrt ((enerPos _ _ _).trans x)).symm)
  have tri := snAdd F (f-u j) (u j-v)
  rw [show f-u j+(u j-v)=f-v by abel] at tri
  have flip : sn F (u j-v)=sn F (v-u j) := by
    have eq := snScale F (v-u j) (-1)
    simpa using eq
  rw [flip] at tri
  exact tri.trans (add_le_add le le_rfl)

theorem subFinite (hf : inL F f) (hg : inL F g) : inL F (f-g) := by
  have neg : inL F (-g) := by
    rw [inL,←neg_one_smul ℂ g,snScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg
  rw [sub_eq_add_neg]
  exact (snAdd F f (-g)).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,neg⟩)

variable {v : CF N}
theorem costUpper (h : Approximants P F f M u) (lim : convL F u v)
    {ε : ℝ} (pe : 0<ε) : ∀ᶠ i in atTop, energy F (f-v) i < M+ε := by
  have nn : 0 ≤ M := by
    have seq := (tendsto_const_nhds (x:=M)).add errZero
    rw [add_zero] at seq
    apply ge_of_tendsto' seq
    intro j
    obtain ⟨i,upper⟩ := (h.upper j).exists
    exact (enerPos _ _ i).trans upper
  have bound := residualBound h lim
  have finite : inL F (f-v) := bound.trans_lt ENNReal.ofReal_lt_top
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at le
  have sq := pow_le_pow_left₀ ENNReal.toReal_nonneg le 2
  rw [Real.sq_sqrt nn] at sq
  exact (enerUpper finite ε pe).mono fun _ e => e.trans_le (add_le_add sq le_rfl)

-- Perturb in each scalar direction. The lower bound for every
-- subsequence forces the linear term in the squared norm to vanish.
theorem realSmall (hp : family P) (hf : fol F) (h : Approximants P F f M u)
    (lim : convL F u v) (hv : v∈P F) (hg : g∈P F) {ε : ℝ} (pe : 0<ε) :
    ∀ᶠ i in atTop, (pairA F g (f-v) i).re < ε := by
  have sub := (hp F hf).1
  let B := (sn F g).toReal^2 + 1
  have pb : 0 < B := by unfold B;positivity
  let t := ε/B
  have pt : 0 < t := div_pos pe pb
  have ratio : t*B=ε := div_mul_cancel₀ _ pb.ne'
  have can := sub.2.2.1 v hv _ (sub.2.2.2 (t:ℂ) g hg)
  let δ := t*ε/4
  have pd : 0 < δ := by unfold δ;positivity
  filter_upwards [h.lower _ can (M-δ) (by linarith),costUpper h lim pd,
    enerUpper (sub.2.1 _ hg) 1 one_pos] with i lower upper bound
  rw [←sub_sub,enerSub,enerScale,pScale,Complex.norm_real,Real.norm_of_nonneg pt.le,
    Complex.re_ofReal_mul] at lower
  change energy F g i < B at bound
  unfold δ at *
  apply lt_of_mul_lt_mul_left _ pt.le
  linarith [mul_lt_mul_of_pos_left bound (sq_pos_of_pos pt),
    congrArg (fun x => t*x) ratio,mul_pos pt pe]

theorem residualIP (hp : family P) (hf : fol F) (h : Approximants P F f M u)
    (lim : convL F u v) (hv : v∈P F) (hg : g∈P F) : ip F g (f-v) 0 := by
  change Tendsto (pairA F g (f-v)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  have small (c : ℂ) := realSmall hp hf h lim hv ((hp F hf).1.2.2.2 c g hg)
    (show 0 < ε/2 by positivity)
  filter_upwards [small 1,small (-1),small Complex.I,small (-Complex.I)] with i a b c d
  simp only [pScale,one_mul,neg_mul,Complex.neg_re,Complex.I_mul_re] at a b c d
  rw [dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [←add_halves ε]
  exact add_lt_add (abs_lt.mpr ⟨by linarith,a⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem prove_claim_17 : Audit.A3226.claim_17 := by
  intro P hp F hf f finite
  obtain ⟨D,sub,M,u,h⟩ := approach hp hf finite
  have hd := folSub F D hf sub
  have finD : inL D f :=
    (Audit.A3226.prove_claim_58 F D hf hd (afterSub sub) f).trans_lt finite
  obtain ⟨v,lim,bounded⟩ := together D hd u (cauchy hp hd h)
  have mem : v∈P D := by
    apply (hp _ hd).2.2.2.2.2.1 v lim.1
    intro ε pe
    obtain ⟨j,small⟩ := (lim.2.eventually_lt_const (ENNReal.ofReal_pos.mpr pe)).exists
    exact ⟨u j,h.member j,small⟩
  refine ⟨D,v,sub,⟨subFinite finD lim.1,fun g hg => residualIP hp hd h lim mem hg⟩,
    ⟨mem,?_⟩,?_⟩
  · intro g hg
    have fin := subFinite finD ((hp _ hd).1.2.1 g hg)
    exact (residualBound h lim).trans ((ENNReal.ofReal_le_iff_le_toReal fin.ne).mpr
      (Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg,lowerBound h g hg fin⟩))
  · intro a b le inside
    exact bounded _ _ le (fun j => h.bounded j a b le inside)

theorem prove_claim_18 : Audit.A3226.claim_18 := by
  intro P hp F hf f finite
  obtain ⟨B,u,sub,orth,minimal,_⟩ := prove_claim_17 P hp F hf f finite
  refine ⟨B,sub,?_⟩
  intro g hg
  obtain ⟨z,ipz⟩ := (hp B (folSub _ _ hf sub)).2.2.2.1 u minimal.1 g hg
  have a : Tendsto (pairA B (f-u) g) atTop (𝓝 0) := by
    simpa [ip,pairA] using ipFlip (orth.2 g hg)
  have b : Tendsto (pairA B u g) atTop (𝓝 z) := ipz
  refine ⟨z,?_⟩
  change Tendsto (pairA B f g) atTop (𝓝 z)
  have t := a.add b
  rw [zero_add] at t
  exact t.congr (fun i => by rw [pSub,sub_add_cancel])

-- Algebra of finite sums of characters. Reduce frequencies modulo 1
-- so that products and complex conjugates stay in the same convention.
theorem modPhase (θ : ℝ) (n : N) : chi θ n=chi (Int.fract θ) n := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(n.val:ℤ)*⌊θ⌋,?_⟩
  unfold Int.fract
  push_cast
  ring

theorem trigRep {ι : Type} [Fintype ι] (c : ι → ℂ) (θ : ι → ℝ)
    (h : ∀ n, f n = ∑ i, c i * chi (θ i) n) : trig f := by
  let E := Fintype.equivFin ι
  refine ⟨_,fun j => c (E.symm j),fun j => Int.fract (θ (E.symm j)),
    fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  intro n
  rw [h]
  exact Fintype.sum_equiv E _ _ (fun i => by simp only [E.symm_apply_apply];rw [modPhase (θ i)])

theorem trigConstant (z : ℂ) : trig (fun _ => z) :=
  trigRep (fun _ : Fin 1 => z) (fun _ => 0) (by intro n;simp [chi])

theorem trigAdd (hf : trig f) (hg : trig g) : trig (f+g) := by
  obtain ⟨i,c,θ,_,a⟩ := hf
  obtain ⟨j,d,φ,_,b⟩ := hg
  refine trigRep (Sum.elim c d) (Sum.elim θ φ) ?_
  intro n
  rw [Fintype.sum_sum_type,Pi.add_apply,a,b]
  rfl

theorem trigScale (z : ℂ) (hf : trig f) : trig (z • f) := by
  obtain ⟨i,c,θ,_,a⟩ := hf
  refine trigRep (fun j => z*c j) θ ?_
  intro n
  simp [a,mul_sum,mul_assoc]

theorem trigSub (hf : trig f) (hg : trig g) : trig (f-g) := by
  simpa [sub_eq_add_neg] using trigAdd hf (trigScale (-1) hg)

theorem trigStar (hf : trig f) : trig (fun i => star (f i)) := by
  obtain ⟨i,c,θ,_,a⟩ := hf
  refine trigRep (fun j => star (c j)) (fun j => 1-θ j) ?_
  intro n
  rw [a,star_sum]
  exact sum_congr rfl fun j _ => by rw [star_mul,phaseConj,mul_comm]

theorem trigMul (hf : trig f) (hg : trig g) : trig (f*g) := by
  obtain ⟨i,c,θ,_,a⟩ := hf
  obtain ⟨j,d,φ,_,b⟩ := hg
  refine trigRep (fun p : Fin i × Fin j => c p.1*d p.2)
    (fun p => θ p.1+φ p.2) ?_
  intro n
  rw [Fintype.sum_prod_type,Pi.mul_apply,a,b,sum_mul]
  refine sum_congr rfl ?_
  intro l _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k _
  have e : chi (θ l+φ k) n=chi (θ l) n*chi (φ k) n := by
    unfold chi
    rw [←Complex.exp_add,Complex.ofReal_add,mul_add]
  simp only [e]
  ring

theorem trigBound (hf : trig f) : ∃ M : ℝ, 0 < M ∧ ∀ n, ‖f n‖ ≤ M := by
  obtain ⟨i,c,θ,_,a⟩ := hf
  refine ⟨(∑ j, ‖c j‖)+1,by positivity,?_⟩
  intro n
  rw [a]
  exact (norm_sum_le _ _).trans (by simp [phaseUnit])

theorem snMono (F : W N) {f g : CF N} (le : ∀ i, ‖f i‖ ≤ ‖g i‖) :
    sn F f ≤ sn F g := by
  apply limsup_le_limsup (Eventually.of_forall (fun i => ?_))
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (le x) _

theorem uniformSn {B : ℝ} (pn : 0 ≤ B) (h : ∀ n, ‖f n‖ ≤ B) (F : W N) :
    sn F f ≤ ENNReal.ofReal B := by
  apply energyControl pn
  apply Eventually.of_forall
  intro i
  unfold energy avgR
  by_cases e : (F i).card=0
  · rw [e,Nat.cast_zero,div_zero];positivity
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))]
  exact (sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h n) _)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem trigFinite (hf : trig f) (F : W N) : inL F f := by
  obtain ⟨M,p,b⟩ := trigBound hf
  exact (uniformSn p.le b F).trans_lt ENNReal.ofReal_lt_top

theorem trigMem (hf : trig f) (F : W N) : f∈bes F :=
  fun ε pe => ⟨f,hf,by rw [sub_self,snZero];exact ENNReal.ofReal_pos.mpr pe⟩

theorem besFinite (hf : f∈bes F) : inL F f := by
  obtain ⟨v,hv,h⟩ := hf 1 one_pos
  have a : inL F (f-v) := h.trans_le le_top
  have tri := snAdd F (f-v) v
  rw [sub_add_cancel] at tri
  exact tri.trans_lt (ENNReal.add_lt_top.mpr ⟨a,trigFinite hv F⟩)

theorem addHalf {x y : ℝ≥0∞} {ε : ℝ} (pe : 0 < ε)
    (h : x < ENNReal.ofReal (ε/2)) (g : y < ENNReal.ofReal (ε/2)) :
    x+y < ENNReal.ofReal ε := by
  have a := ENNReal.add_lt_add h g
  rwa [←ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at a

theorem besAdd (hf : f∈bes F) (hg : g∈bes F) : f+g∈bes F := by
  intro ε pe
  obtain ⟨a,ha,h⟩ := hf (ε/2) (half_pos pe)
  obtain ⟨b,hb,k⟩ := hg (ε/2) (half_pos pe)
  refine ⟨a+b,trigAdd ha hb,?_⟩
  rw [add_sub_add_comm]
  exact (snAdd F _ _).trans_lt (addHalf pe h k)

theorem besScale (z : ℂ) (hf : f∈bes F) : z • f∈bes F := by
  intro ε pe
  let r := ε/(‖z‖+1)
  have pr : 0 < r := by unfold r;positivity
  obtain ⟨a,ha,h⟩ := hf r pr
  refine ⟨z • a,trigScale z ha,?_⟩
  rw [←smul_sub,snScale]
  apply lt_of_le_of_lt (mul_le_mul_right h.le _)
  rw [←ENNReal.ofReal_mul (norm_nonneg _)]
  apply (ENNReal.ofReal_lt_ofReal_iff pe).mpr
  have e : r*(‖z‖+1)=ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem besStar (hf : f∈bes F) : (fun i => star (f i))∈bes F := by
  intro ε pe
  obtain ⟨a,ha,h⟩ := hf ε pe
  refine ⟨_,trigStar ha,lt_of_le_of_lt (snMono F ?_) h⟩
  intro i
  simp only [Pi.sub_apply,←star_sub,norm_star,le_refl]

theorem besClosed (F : W N) : closedC F (bes F) := by
  intro f _ near ε pe
  obtain ⟨g,hg,h⟩ := near _ (half_pos pe)
  obtain ⟨a,ha,k⟩ := hg _ (half_pos pe)
  refine ⟨a,ha,?_⟩
  rw [show f-a=(f-g)+(g-a) by abel]
  exact (snAdd F _ _).trans_lt (addHalf pe h k)

-- A uniform polynomial approximation to absolute value on a bounded
-- disk. If p is the current approximation and t the target modulus,
-- the update adds (t²-p²)/(2M). Its squared error is at most 2M²/n.
noncomputable def approxMod (M t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => approxMod M t n + (t^2-approxMod M t n^2)/(2*M)

theorem approxBound {t : ℝ} (pos : 0 < M) (pt : 0 ≤ t) (le : t ≤ M) (n : ℕ) :
    0 ≤ approxMod M t n ∧ approxMod M t n ≤ t ∧
      (n:ℝ)*(t-approxMod M t n)^2 ≤ 2*M*approxMod M t n := by
  induction n with
  | zero => simp [approxMod,pt]
  | succ n h =>
    let a := approxMod M t n
    let b := (t^2-a^2)/(2*M)
    have pa : 0 ≤ a := h.1
    have at' : a ≤ t := h.2.1
    have pb : 0 ≤ b := div_nonneg (by nlinarith) (by positivity)
    have id : b*(2*M)=t^2-a^2 := div_mul_cancel₀ _ (by positivity)
    have small : a+b ≤ t := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*M by positivity)
      linarith [mul_nonneg (sub_nonneg.mpr at') (show 0 ≤ 2*M-t-a by linarith)]
    have shrink := pow_le_pow_left₀ (show 0 ≤ t-(a+b) by linarith)
      (show t-(a+b) ≤ t-a by linarith) 2
    rw [approxMod,Nat.cast_succ]
    change 0 ≤ a+b ∧ _ ∧ ((n:ℝ)+1)*(t-(a+b))^2 ≤ 2*M*(a+b)
    have old : (n:ℝ)*(t-a)^2 ≤ 2*M*a := h.2.2
    refine ⟨add_nonneg pa pb,small,?_⟩
    linarith [mul_le_mul_of_nonneg_left shrink (Nat.cast_nonneg n),
      mul_nonneg pa (sub_nonneg.mpr at')]

noncomputable def approxAt (f : CF N) (M : ℝ) (n : ℕ) : CF N :=
  fun i => (approxMod M ‖f i‖ n:ℂ)

theorem trigMod (hf : trig f) (M : ℝ) (n : ℕ) : trig (approxAt f M n) := by
  induction n with
  | zero =>
    have e : approxAt f M 0=(fun _ => 0) := by funext i;simp [approxAt,approxMod]
    exact e.symm ▸ trigConstant _
  | succ n ih =>
    let a := approxAt f M n
    have eq : approxAt f M (n+1) = a + ((↑(2*M:ℝ):ℂ)⁻¹) •
        ((fun i => star (f i))*f-a*a) := by
      funext i
      have e : star (f i)*f i = (‖f i‖:ℂ)^2 := RCLike.conj_mul _
      simp only [a,approxAt,approxMod,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
        smul_eq_mul,e,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow]
      ring
    rw [eq]
    exact trigAdd ih (trigScale _ (trigSub (trigMul (trigStar hf) hf) (trigMul ih ih)))

noncomputable def magnitude (f : CF N) : CF N := fun i => (‖f i‖:ℂ)

theorem uniformMod (hf : trig f) (F : W N) : magnitude f∈bes F := by
  intro ε pe
  obtain ⟨M,pm,bound⟩ := trigBound hf
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M^2/(ε/2)^2)
  refine ⟨_,trigMod hf M n,lt_of_le_of_lt (uniformSn (half_pos pe).le ?_ F)
    ((ENNReal.ofReal_lt_ofReal_iff pe).mpr (half_lt_self pe))⟩
  intro i
  obtain ⟨_,lo,e⟩ := approxBound pm (norm_nonneg _) (bound i) n
  rw [Pi.sub_apply,magnitude,approxAt,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr lo)]
  by_contra! high
  have sq := pow_le_pow_left₀ (half_pos pe).le high.le 2
  linarith [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (lo.trans (bound i)) pm.le,(div_lt_iff₀ (by positivity)).mp hn]

theorem besMod (hf : f∈bes F) : magnitude f∈bes F := by
  intro ε pe
  obtain ⟨u,hu,h⟩ := hf _ (half_pos pe)
  obtain ⟨v,hv,k⟩ := uniformMod hu F _ (half_pos pe)
  refine ⟨v,hv,?_⟩
  have le : sn F (magnitude f-magnitude u) ≤ sn F (f-u) := by
    apply snMono
    intro i
    rw [Pi.sub_apply,Pi.sub_apply,magnitude,magnitude,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  rw [show magnitude f-v=(magnitude f-magnitude u)+(magnitude u-v) by abel]
  exact (snAdd F _ _).trans_lt (addHalf pe (le.trans_lt h) k)

theorem besMax (hf : f∈bes F) (hg : g∈bes F) (rf : realF f) (rg : realF g) :
    (fun i => (↑(max (f i).re (g i).re):ℂ))∈bes F := by
  have sub : f-g∈bes F := by simpa [sub_eq_add_neg] using besAdd hf (besScale (-1) hg)
  have eq : (fun i => (↑(max (f i).re (g i).re):ℂ)) =
      (1/2:ℂ) • ((f+g)+magnitude (f-g)) := by
    funext i
    have x : f i=((f i).re:ℂ) := by apply Complex.ext <;> simp [rf i]
    have y : g i=((g i).re:ℂ) := by apply Complex.ext <;> simp [rg i]
    have form : ‖f i-g i‖=|(f i).re-(g i).re| := by
      have e : f i-g i=↑((f i).re-(g i).re) := by rw [Complex.ofReal_sub,←x,←y]
      rw [e,Complex.norm_real,Real.norm_eq_abs]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,magnitude,Pi.sub_apply,form]
    apply Complex.ext <;> simp [rf i,rg i,Complex.mul_re,Complex.mul_im]
    rcases le_total (f i).re (g i).re with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  rw [eq]
  exact besScale _ (besAdd (besAdd hf hg) (besMod sub))

-- Cauchy-Schwarz transfers existence of the inner product one
-- approximated factor at a time.
theorem swapIP (h : hasIP F f g) : hasIP F g f := by
  obtain ⟨z,hz⟩ := h
  exact ⟨_,ipFlip hz⟩

theorem limitIP (hf : f∈bes F) (hg : inL F g)
    (base : ∀ u, trig u → hasIP F u g) : hasIP F f g := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pe
  obtain ⟨C,finite,bound⟩ := rootBound hg
  let δ := ε/4/(C.toReal+1)
  have pd : 0 < δ := by unfold δ;positivity
  obtain ⟨u,hu,small⟩ := hf δ pd
  obtain ⟨z,hz⟩ := base u hu
  have conv : ∀ᶠ i in atTop, dist (pairA F u g i) z < ε/4 :=
    Metric.tendsto_nhds.mp hz _ (by positivity)
  have residual : ∀ᶠ i in atTop, rootEnergy F (f-u) i < ENNReal.ofReal δ :=
    eventually_lt_of_limsup_lt small
  have close : ∀ᶠ i in atTop, dist (pairA F f g i) z < ε/2 := by
    filter_upwards [bound,conv,residual] with i b c d
    have prod := (rowCS F (f-u) g i).trans (mul_le_mul' d.le b.le)
    rw [←ENNReal.ofReal_toReal finite,←ENNReal.ofReal_mul pd.le] at prod
    have lt : dist (pairA F f g i) (pairA F u g i) < ε/4 := by
      rw [dist_eq_norm,←pSub]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<ε/4)).mp
      apply lt_of_le_of_lt prod
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<ε/4)).mpr
      have eq : δ*(C.toReal+1)=ε/4 := div_mul_cancel₀ _ (by positivity)
      linarith
    exact (dist_triangle _ (pairA F u g i) _).trans_lt (by linarith)
  obtain ⟨j,h⟩ := eventually_atTop.mp close
  refine ⟨j,?_⟩
  intro m hm n hn
  exact (dist_triangle (pairA F f g m) z (pairA F f g n)).trans_lt
    (by rw [dist_comm z];linarith [h m hm,h n hn])

theorem besIP (h : fol F) (hf : f∈bes F) (hg : g∈bes F) : hasIP F f g := by
  refine limitIP hf (besFinite hg) ?_
  intro u hu
  apply swapIP
  exact limitIP hg (trigFinite hu F) (fun v hv => (Audit.A3226.prove_claim_15 F h).2 v u hv hu)

theorem prove_claim_16 : Audit.A3226.claim_16 := by
  intro F hf
  refine ⟨⟨trigMem (trigConstant 0) F,fun _ h => besFinite h,fun _ h _ k => besAdd h k,
    fun c _ h => besScale c h⟩,fun c => trigMem (trigConstant c) F,
    fun _ h => besStar h,fun _ h _ k => besIP hf h k,
    fun _ h _ k => besMax h k,besClosed F,?_⟩
  intro B hb sub g hg ε pe
  obtain ⟨u,hu,le⟩ := hg _ pe
  exact ⟨u,hu,(Audit.A3226.prove_claim_58 F B hf hb sub _).trans_lt le⟩

theorem prove_claim_14 : Audit.A3226.claim_14 := by
  intro F hf f finite
  obtain ⟨B,u,sub,⟨fin,orth⟩,minim,bound⟩ := prove_claim_17 bes prove_claim_16 F hf f finite
  refine ⟨B,u,f-u,sub,minim.1,⟨fin,?_⟩,by abel,minim,bound⟩
  intro θ _ _
  have trigχ : trig (chi θ) :=
    trigRep (fun _ : Fin 1 => 1) (fun _ => θ) (by intro i;simp)
  have h := ipFlip (orth _ (trigMem (trigStar trigχ) B))
  simpa only [ip,star_star,star_zero] using h

-- Uniform in the shift, a trigonometric polynomial has asymptotically
-- constant averages. Only the nonconstant characters contribute to the error.
theorem uniformAv (hf : fol F) (ht : trig f) {ε : ℝ} (pe : 0<ε) :
    ∀ᶠ i in atTop, ∀ x, ‖avr F (shift f x) i - avr F f i‖ ≤ ε := by
  obtain ⟨r,c,θ,bound,rep⟩ := ht
  let E := fun k i => if θ k=0 then (0:ℝ) else 2*‖c k‖*‖avr F (chi (θ k)) i‖
  have van : Tendsto (fun i => ∑ k, E k i) atTop (𝓝 0) := by
    have cv : ∀ k ∈ univ, Tendsto (E k) atTop (𝓝 0) := by
      intro k _
      by_cases z : θ k=0
      · simpa only [E,z,ite_true] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop : Filter ℕ)))
      have lim := phaseAvg F hf (θ k) (by linarith [(bound k).1]) (bound k).2 z
      simpa only [E,ite_eq_right z,norm_zero,mul_zero] using lim.norm.const_mul (2*‖c k‖)
    simpa using tendsto_finsetSum univ cv
  filter_upwards [van.eventually_lt_const pe] with i hi
  intro x
  have eq : avr F (shift f x) i - avr F f i =
      ∑ k, (chi (θ k) x-1)*c k*avr F (chi (θ k)) i := by
    simp only [avr,shift,rep,phaseMul,←sub_div,←sum_sub_distrib,←mul_div_assoc,←sum_div]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl (fun k _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  rw [eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hi.le)
  intro k _
  by_cases z : θ k=0
  · simp [E,z,chi]
  simp only [E,ite_eq_right z,norm_mul]
  have le : ‖chi (θ k) x-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [phaseUnit,norm_one];norm_num)
  gcongr

theorem uniformEn (hf : fol F) (ht : trig f) {ε : ℝ} (pe : 0<ε) :
    ∀ᶠ i in atTop, ∀ x, |energy F (shift f x) i - energy F f i| ≤ ε := by
  filter_upwards [uniformAv hf (trigMul ht (trigStar ht)) pe] with i hi
  intro x
  have le := hi x
  change ‖avr F (fun n => shift f x n * star (shift f x n)) i -
    avr F (fun n => f n * star (f n)) i‖ ≤ ε at le
  rwa [energyEqSelf,energyEqSelf,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at le

-- The pointwise argument works for both addition on positive integers
-- and right translation on a group. Only the two boundary estimates and
-- uniformity of the approximants are required.
variable {Y : Type} {G : W Y} {d e : CF Y} {s : Y → Y → Y} {P₀ : Set (CF Y)}

def trans (s : Y → Y → Y) (d : CF Y) (x : Y) : CF Y := fun n => d (s n x)
def uTrans (s : Y → Y → Y) (d : CF Y) (p : U Y) (a : CF Y) :=
  ∀ n, Tendsto (fun x => d (s n x)) p.toFilter (𝓝 (a n))
def stable (G : W Y) (s : Y → Y → Y) :=
  ∀ n, Function.Injective (s n) ∧ stableShifts G (s n)
def regularEnergy (G : W Y) (s : Y → Y → Y) (d : CF Y) :=
  bd d ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ x,
    |energy G (trans s d x) i - energy G d i| ≤ ε

-- Pass from a small mean square deviation to a small absolute
-- deviation of the two squared magnitudes.
noncomputable def dev (d e : CF Y) (x : Y) : ℝ := |‖d x‖^2-‖e x‖^2|

theorem avMono (G : W Y) (i : ℕ) {a b : Y → ℝ} (le : ∀ x∈G i, a x ≤ b x) :
    avgR G a i ≤ avgR G b i :=
  div_le_div_of_nonneg_right (sum_le_sum le) (by positivity)

theorem avAdd (G : W Y) (i : ℕ) (a b : Y → ℝ) :
    avgR G (fun n => a n + b n) i = avgR G a i + avgR G b i := by
  simp only [avgR,sum_add_distrib,add_div]

theorem avConst (hf : ∀ i, (G i).Nonempty) (i : ℕ) (a : ℝ) :
    avgR G (fun _ => a) i = a := by
  have p : 0 < ((G i).card:ℝ) := by exact_mod_cast card_pos.mpr (hf i)
  rw [avgR,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ p.ne']

theorem avMul (G : W Y) (i : ℕ) (c : ℝ) (a : Y → ℝ) :
    avgR G (fun n => c * a n) i = c * avgR G a i := by
  simp only [avgR,←mul_sum,mul_div_assoc]

theorem devLe {C δ : ℝ} (hf : ∀ x, ‖d x‖ ≤ C) (pd : 0<δ) (e : CF Y) (x : Y) :
    δ * dev d e x ≤ (δ+C)*‖(d-e) x‖^2 + C*δ^2 := by
  let t := ‖(d-e) x‖
  have p : 0 ≤ C := (norm_nonneg _).trans (hf x)
  have le : dev d e x ≤ t * (t+2*C) := by
    have l1 : |‖d x‖ - ‖e x‖| ≤ t := abs_norm_sub_norm_le _ _
    have l2 : ‖d x‖ + ‖e x‖ ≤ t+2*C := by linarith [(abs_le.mp l1).1,hf x]
    rw [dev,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖d x‖+‖e x‖)]
    rw [mul_comm]
    exact mul_le_mul l1 l2 (by positivity) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left le pd.le).trans
  change δ * (t * (t+2*C)) ≤ (δ+C)*t^2+C*δ^2
  nlinarith [mul_nonneg p (sq_nonneg (t-δ))]

theorem devSmall (hf : ∀ i, (G i).Nonempty) (h : nearC P₀ G d) (b : bd d) {ε : ℝ} (pe : 0<ε) :
    ∃ e, e∈P₀ ∧ ∀ᶠ i in atTop, avgR G (dev d e) i ≤ ε := by
  obtain ⟨C,hC⟩ := b
  have pc : 0 ≤ C := (norm_nonneg _).trans (hC (hf 0).choose)
  let δ := min 1 (ε/(1+2*C))
  have pd : 0<δ := by unfold δ;positivity
  have le : δ*(1+2*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨e,hg,small⟩ := h _ pd
  refine ⟨e,hg,?_⟩
  have conv : ∀ᶠ i in atTop, rootEnergy G (d-e) i < ENNReal.ofReal δ :=
    eventually_lt_of_limsup_lt small
  filter_upwards [conv] with i hi
  have lim : energy G (d-e) i ≤ δ^2 :=
    (Real.sqrt_le_iff.mp ((ENNReal.ofReal_lt_ofReal_iff pd).mp hi).le).2
  have row := avMono G i (fun x _ => devLe hC pd e x)
  rw [avMul,avAdd,avMul,avConst hf] at row
  apply le_of_mul_le_mul_left _ pd
  apply row.trans
  change (δ+C)*energy G (d-e) i + C*δ^2 ≤ δ*ε
  calc
    _ ≤ (1+C)*δ^2+C*δ^2 := by
      have one : δ ≤ 1 := min_le_left _ _
      have nn : 0 ≤ energy G (d-e) i := by unfold energy avgR;positivity
      gcongr
    _ = δ*(δ*(1+2*C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le pd.le

theorem devDiff (G : W Y) (d e : CF Y) (i : ℕ) :
    |energy G d i - energy G e i| ≤ avgR G (dev d e) i := by
  unfold energy avgR dev
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((G i).card:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

open MeasureTheory

-- Realize all coordinate limits on the same compact space. On each
-- principal ultrafilter these coordinates are ordinary translates.
theorem shiftExt (s : Y → Y → Y) (bf : bd d) :
    ∃ a : U Y → CF Y, (∀ n, Continuous (fun p => a p n)) ∧
      (∀ x, a (pure x)=trans s d x) ∧ ∀ p, uTrans s d p (a p) := by
  obtain ⟨C,hC⟩ := bf
  let K := Metric.closedBall (0:ℂ) C
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) C)
  let b (n x : Y) : K := ⟨d (s n x),Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hC _)⟩
  have ext (n : Y) : ∃ e : U Y → K, Continuous e ∧ e ∘ pure = b n :=
    (clExt Y K (b n)).exists.imp fun _ h => ⟨h.1,h.2.1⟩
  choose e cg eg using ext
  let a := fun p n => (e n p).val
  have ca : ∀ n, Continuous (fun p => a p n) :=
    fun n => continuous_subtype_val.comp (cg n)
  have eq : ∀ x, a (pure x)=trans s d x := by
    intro x
    funext n
    exact congrArg Subtype.val (congrFun (eg n) x)
  refine ⟨a,ca,eq,?_⟩
  intro p n
  apply ((ca n).tendsto p |>.comp (Ultrafilter.tendsto_pure_self p)).congr
  intro x
  simp only [Function.comp_apply,eq,trans]

theorem contEnergy (D : W Y) {a : U Y → CF Y} (ca : ∀ n, Continuous (fun p => a p n))
    (i : ℕ) : Continuous (fun p => energy D (a p) i) := by
  unfold energy avgR
  exact (continuous_finsetSum _ fun n _ => (ca n).norm.pow 2).div_const _

theorem measSn (D : W Y) {a : U Y → CF Y} (ca : ∀ n, Continuous (fun p => a p n)) :
    letI := borel (U Y)
    Measurable (fun p => sn D (a p)) := by
  let : MeasurableSpace (U Y) := borel (U Y)
  have : BorelSpace (U Y) := ⟨rfl⟩
  exact Measurable.limsup (f:=fun i p => ENNReal.ofReal (Real.sqrt (energy D (a p) i)))
    (fun i => (contEnergy D ca i).measurable.sqrt.ennreal_ofReal)

-- A summable sequence of integral deviations suffices for pointwise
-- convergence outside a null set. Apply this separately to each admissible
-- probability measure, keeping the selected rows independent of the measure.
theorem aeRows {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℕ → X → ℝ) (cr : ∀ i, Continuous (r i))
    (bound : ∀ i, (∫ x, |r i x-M| ∂μ) ≤ (1/2:ℝ)^i) :
    ∀ᵐ x ∂μ, Tendsto (fun i => r i x) atTop (𝓝 M) := by
  let d := fun i x => |r i x-M|
  let e := fun i x => ENNReal.ofReal (d i x)
  have cd (i) : Continuous (d i) := ((cr i).sub continuous_const).abs
  have me (i) : Measurable (e i) := (cd i).measurable.ennreal_ofReal
  have hs : Summable (fun i : ℕ => (1/2:ℝ)^i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have finite : (∫⁻ x, ∑' i, e i x ∂μ) < ∞ := by
    rw [lintegral_tsum (fun i => (me i).aemeasurable)]
    apply lt_of_le_of_lt _ hs.tsum_ofReal_lt_top
    apply tsum_le_tsum
    intro i
    have hi : Integrable (d i) μ := (cd i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => abs_nonneg _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (bound i))
  filter_upwards [ae_lt_top (Measurable.tsum me) finite.ne] with x hx
  have cv := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have real : Tendsto (fun i => |r i x-M|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,e,d,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp cv
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using real)

theorem moveAvg {T : Y → Y} (inj : Function.Injective T) (st : stableShifts G T)
    (f : Y → ℝ) {C : ℝ} (pc : 0 ≤ C) (nn : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ C)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in atTop, |avgR G (fun x => f (T x)) i - avgR G f i| ≤ ε := by
  have lim : Tendsto (fun i => C*gapSet (G i) ((G i).image T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Tendsto.const_mul C st
  filter_upwards [lim.eventually_lt_const pe] with i hi
  let B := (G i).image T
  let D := ((G i) \ B) ∪ (B \ G i)
  have lo (A : Finset Y) : 0 ≤ ∑ x∈A, f x := sum_nonneg fun _ _ => nn _
  have up (A : Finset Y) (ha : A ⊆ D) : ∑ x∈A, f x ≤ C*(D.card:ℝ) :=
    (sum_le_sum (s:=A) (fun x _ => le x)).trans (by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ha)) pc)
  apply le_trans _ hi.le
  unfold avgR gapSet
  rw [←sum_image (g:=T) inj.injOn,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (G i).card : 0 ≤ ((G i).card:ℝ)),
    ←mul_div_assoc,←sum_sdiff_sub_sum_sdiff]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |(∑ x∈B \ G i, f x) - ∑ x∈G i \ B, f x| ≤ C * D.card
  exact abs_le.mpr ⟨by linarith only [up (G i \ B) subset_union_left,lo (B \ G i)],
    (sub_le_self _ (lo _)).trans (up _ subset_union_right)⟩

theorem devShift (st : stable G s) (bf : bd d) (bg : bd e) {ε : ℝ} (pe : 0<ε)
    (small : ∀ᶠ j in atTop, avgR G (dev d e) j ≤ ε) (n : Y) :
    ∀ᶠ j in atTop, avgR G (fun x => dev d e (s n x)) j ≤ 2*ε := by
  obtain ⟨C,hC⟩ := bf
  obtain ⟨D,hD⟩ := bg
  have bound (x : Y) : dev d e x ≤ C^2+D^2 := by
    have h1 : ‖d x‖^2 ≤ C^2 := by gcongr;exact hC _
    have h2 : ‖e x‖^2 ≤ D^2 := by gcongr;exact hD _
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg C],by nlinarith [sq_nonneg D]⟩
  filter_upwards [small,moveAvg (st n).1 (st n).2 (dev d e) (by positivity : 0 ≤ C^2+D^2)
    (fun _ => abs_nonneg _) bound pe] with j hj lj
  linarith only [hj,(abs_le.mp lj).2]

theorem avComm (G : W Y) (i j : ℕ) (a : Y → Y → ℝ) :
    avgR G (fun x => avgR G (fun n => a n x) i) j =
    avgR G (fun n => avgR G (a n) j) i := by
  unfold avgR
  simp only [←sum_div]
  rw [sum_comm]
  ring

theorem avDeviation (G : W Y) (f g : Y → ℝ) (i : ℕ) :
    |avgR G f i - avgR G g i| ≤ avgR G (fun x => |f x - g x|) i := by
  unfold avgR
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((G i).card:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

-- First make i large. The estimate then holds eventually in j,
-- with the threshold for j allowed to depend on this fixed row i.
theorem oscillation (hf : ∀ i, (G i).Nonempty) (st : stable G s)
    (base : ∀ e ∈ P₀, regularEnergy G s e) (h : nearC P₀ G d) (bf : bd d)
    {ε : ℝ} (pe : 0<ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      avgR G (fun x => |energy G (trans s d x) i-energy G d i|) j ≤ ε := by
  let δ := ε/4
  have pd : 0<δ := by unfold δ;positivity
  obtain ⟨g,hg,small⟩ := devSmall hf h bf pd
  filter_upwards [small,(base _ hg).2 δ pd] with i hi uni
  have point (x : Y) : |energy G (trans s d x) i-energy G d i| ≤
      avgR G (fun n => dev d g (s n x)) i + 2*δ := by
    have e := abs_le.mp ((devDiff G d g i).trans hi)
    have l := abs_le.mp (uni x)
    have r := abs_le.mp (devDiff G (trans s d x) (trans s g x) i)
    change |energy G (trans s d x) i-energy G d i| ≤ avgR G (dev (trans s d x) (trans s g x)) i + 2*δ
    exact abs_le.mpr ⟨by linarith only [e,l,r],by linarith only [e,l,r]⟩
  have row : ∀ᶠ j in atTop, ∀ n∈G i, avgR G (fun x => dev d g (s n x)) j ≤ 2*δ :=
    (eventually_all_finset _).mpr fun n _ => devShift st bf (base _ hg).1 pd small n
  filter_upwards [row] with j hj
  apply (avMono G j (fun x _ => point x)).trans
  rw [avAdd,avConst hf,avComm G i j (fun n x => dev d g (s n x))]
  have bound := avMono G i hj
  rw [avConst hf] at bound
  exact (add_le_add bound le_rfl).trans_eq (by unfold δ;ring)

theorem fixedRow (hf : ∀ i, (G i).Nonempty) (st : stable G s) (bf : bd d)
    {ε : ℝ} (pe : 0<ε) (i : ℕ) :
    ∀ᶠ j in atTop, |avgR G (fun x => energy G (trans s d x) i) j-energy G d j| ≤ ε := by
  obtain ⟨C,hC⟩ := bf
  let q (n : Y) := ‖d n‖^2
  have row : ∀ᶠ j in atTop, ∀ n∈G i,
      |avgR G (fun x => q (s n x)) j-avgR G q j| ≤ ε :=
    (eventually_all_finset _).mpr fun n _ =>
      moveAvg (st n).1 (st n).2 q (sq_nonneg C) (fun _ => sq_nonneg _)
        (fun x => by unfold q;gcongr;exact hC _) pe
  filter_upwards [row] with j hj
  change |avgR G (fun x => avgR G (fun n => q (s n x)) i) j - avgR G q j| ≤ ε
  rw [avComm G i j (fun n x => q (s n x))]
  have bound := (avDeviation G (fun n => avgR G (fun x => q (s n x)) j)
    (fun _ => avgR G q j) i).trans (avMono G i hj)
  rwa [avConst hf,avConst hf] at bound

theorem energyLimit (hf : ∀ i, (G i).Nonempty) (st : stable G s)
    (base : ∀ e ∈ P₀, regularEnergy G s e) (h : nearC P₀ G d) (bf : bd d) :
    ∃ M : ℝ, Tendsto (energy G d) atTop (𝓝 M) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pe
  have pd : 0<ε/5 := by positivity
  obtain ⟨i,hi⟩ := (oscillation hf st base h bf pd).exists
  have near : ∀ᶠ j in atTop, dist (energy G d j) (energy G d i) ≤ 2*(ε/5) := by
    filter_upwards [hi,fixedRow hf st bf pd i] with j small fixed
    have le := avDeviation G (fun x => energy G (trans s d x) i) (fun _ => energy G d i) j
    rw [avConst hf] at le
    rw [Real.dist_eq]
    exact (abs_sub_le _ _ _).trans (by rw [abs_sub_comm (energy G d j),two_mul];exact add_le_add fixed (le.trans small))
  obtain ⟨j,hj⟩ := eventually_atTop.mp near
  refine ⟨j,?_⟩
  intro m hm n hn
  apply (dist_triangle _ (energy G d i) _).trans_lt
  rw [dist_comm (energy G d i)]
  linarith only [pe,hj m hm,hj n hn]

theorem pointwise (hf : ∀ i, (G i).Nonempty) (st : stable G s)
    (base : ∀ e ∈ P₀, regularEnergy G s e) {h : CF Y} (bh : nearC P₀ G h) (hb : bd h) :
    ∃ D, subW G D ∧ measured D {p | ∃ g, uTrans s h p g ∧ sn D g = sn D h} true := by
  obtain ⟨M,lim⟩ := energyLimit hf st base bh hb
  have rows : ∀ i : ℕ, ∀ᶠ k in atTop, ∀ᶠ j in atTop,
      avgR G (fun x => |energy G (trans s h x) k-M|) j ≤ (1/2:ℝ)^i := by
    intro i
    let δ := (1/2:ℝ)^i / 2
    have pd : 0 < δ := by unfold δ;positivity
    filter_upwards [oscillation hf st base bh hb pd,Metric.tendsto_nhds.mp lim _ pd] with k hk close
    rw [Real.dist_eq] at close
    filter_upwards [hk] with j hj
    apply (avMono G j (fun x _ => abs_sub_le (energy G (trans s h x) k) (energy G h k) M)).trans
    rw [avAdd,avConst hf]
    exact (add_le_add hj close.le).trans_eq (by unfold δ;ring)
  obtain ⟨σ,inc,good⟩ := extraction_forall_of_eventually rows
  let D := G ∘ σ
  refine ⟨D,⟨σ,inc,rfl⟩,?_⟩
  obtain ⟨a,ca,principal,us⟩ := shiftExt s hb
  have eq : {p | ∃ g, uTrans s h p g ∧ sn D g = sn D h} = {p | sn D (a p)=sn D h} := by
    ext p
    constructor
    · rintro ⟨g,hg,e⟩
      have uniq : a p = g := funext fun n => tendsto_nhds_unique (us p n) (hg n)
      exact (congrArg (sn D) uniq).trans e
    · intro e
      exact ⟨_,us p,e⟩
  rw [eq]
  let : TopologicalSpace (U Y) := topU Y
  have compact : CompactSpace (U Y) := (clBase Y).2.1
  have sep : T2Space (U Y) := (clBase Y).2.2
  let : MeasurableSpace (U Y) := borel (U Y)
  have : BorelSpace (U Y) := ⟨rfl⟩
  refine ⟨fun _ => measurableSet_eq_fun (measSn D ca) measurable_const,?_⟩
  rintro μ hm _ ⟨p,hp,emp⟩
  let r (i : ℕ) (q : U Y) := energy D (a q) i
  have cr (i) : Continuous (r i) := contEnergy D ca i
  have bound : ∀ i, (∫ q, |r i q-M| ∂μ) ≤ (1/2:ℝ)^i := by
    intro i
    have t := emp _ (((cr i).sub (continuous_const (y:=M))).abs)
    apply le_of_tendsto t
    have sub : p.toFilter ≤ atTop := by rw [←Nat.cofinite_eq_atTop];exact hp
    have hi := (inc.tendsto_atTop.mono_left sub).eventually (good i)
    filter_upwards [hi] with j hj
    simpa only [Pi.sub_apply,r,principal,D,avgR,energy,Function.comp_apply] using hj
  have full : {q | sn D (a q)=sn D h} =ᵐ[μ] Set.univ := by
    filter_upwards [aeRows μ r cr bound] with q hq
    have same : sn D (a q)=sn D h :=
      (ENNReal.tendsto_ofReal hq.sqrt).limsup_eq.trans
        (ENNReal.tendsto_ofReal (lim.comp inc.tendsto_atTop).sqrt).limsup_eq.symm
    exact ⟨fun _ => trivial,fun _ => same⟩
  exact (measure_congr full).trans measure_univ


theorem prove_claim_42 : Audit.A3226.claim_42 := by
  intro F hf h bh hb
  have st : stable F (· + ·) := fun n => ⟨fun _ _ e => add_left_cancel e,
    by simpa only [add_comm n] using hf.2 n⟩
  apply pointwise hf.1 st _ bh hb
  intro g hg
  obtain ⟨C,_,le⟩ := trigBound hg
  exact ⟨⟨C,le⟩,fun _ pe => uniformEn hf hg pe⟩

-- The orbit of w in a finite-dimensional unitary representation is
-- totally bounded. A finite net upgrades translation invariance of the
-- squared row averages from each fixed shift to all shifts simultaneously.
theorem matrixRegular [Group Y] (hf : folG G) (hm : matrixCF d) :
    regularEnergy G (· * ·) d := by
  obtain ⟨r,v,w,A,_,mul,rep⟩ := hm
  let C := ‖w‖*‖v‖
  have pc : 0 ≤ C := by unfold C;positivity
  have bd (x) : ‖d x‖ ≤ C := by
    rw [rep]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  refine ⟨⟨C,bd⟩,?_⟩
  intro ε pe
  let δ := ε/2/(2*C*‖v‖+1)
  have pd : 0 < δ := by unfold δ;positivity
  let a := fun x => A x w
  let X := Set.range a
  have tb : TotallyBounded X := by
    apply (isCompact_closedBall (0 : Vec r) ‖w‖).totallyBounded.subset
    rintro _ ⟨x,rfl⟩
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right];simp [a])
  obtain ⟨Z,sub,fin,cover⟩ := Metric.finite_approx_of_totallyBounded tb δ pd
  have stab (x : Y) : ∀ᶠ i in atTop,
      |energy G (trans (· * ·) d x) i - energy G d i| ≤ ε/2 :=
    moveAvg (T:=fun n => n*x) (fun _ _ eq => mul_right_cancel eq) (hf.2 x).1
      (fun y => ‖d y‖^2) (sq_nonneg C) (fun _ => sq_nonneg _)
      (fun _ => by gcongr;exact bd _) (by positivity)
  have all : ∀ᶠ i in atTop, ∀ z∈Z, ∃ x, a x=z ∧
      |energy G (trans (· * ·) d x) i - energy G d i| ≤ ε/2 := by
    apply fin.eventually_all.mpr
    intro z hz
    obtain ⟨x,hx⟩ := sub hz
    exact (stab x).mono fun _ h => ⟨x,hx,h⟩
  filter_upwards [all] with i hi
  intro y
  obtain ⟨z,hz,hclose⟩ := Set.mem_iUnion₂.mp (cover (show a y∈X from ⟨y,rfl⟩))
  obtain ⟨x,rfl,hx⟩ := hi z hz
  have near : ‖a y-a x‖ < δ := by rw [←dist_eq_norm];exact hclose
  have err (n : Y) : dev (trans (· * ·) d y) (trans (· * ·) d x) n ≤ ε/2 := by
    have diff : ‖d (n*y)-d (n*x)‖ ≤ δ*‖v‖ := by
      rw [rep,rep,mul,mul,←inner_sub_left,←map_sub]
      apply (norm_inner_le_norm _ _).trans
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right near.le (norm_nonneg _)
    have le := (abs_norm_sub_norm_le _ _).trans diff
    have ab := add_le_add (bd (n*y)) (bd (n*x))
    simp only [dev,trans,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖d (n*y)‖+‖d (n*x)‖)]
    apply (mul_le_mul ab le (abs_nonneg _) (by positivity)).trans
    have eq : δ*(2*C*‖v‖+1)=ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,pd]
  have small := (devDiff G (trans (· * ·) d y) (trans (· * ·) d x) i).trans
    (avMono G i (fun n _ => err n))
  rw [avConst hf.1] at small
  exact (abs_sub_le _ _ _).trans ((add_le_add small hx).trans_eq (by ring))

theorem prove_claim_49 : Audit.A3226.claim_49 := by
  intro Y _ _ F hf h hb bh
  have st : stable F (· * ·) := fun n => ⟨fun _ _ e => mul_left_cancel e,(hf.2 n).2⟩
  exact pointwise hf.1 st (fun _ he => matrixRegular hf he) bh hb

end Sub.S8184
