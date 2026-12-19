import Mathlib
import Audit.A3226

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8135

open Audit.A3226 Finset Filter Topology
open scoped Classical ENNReal
variable {a : ℕ → N} {F : W N} {f : CF N}

-- The initial intervals [1,a_k] are a Følner sequence.
def intervals (a : ℕ → N) : W N := fun k => seg (a k).val

theorem segMem {x : N} {n : ℕ} : x∈seg n ↔ x.val ≤ n := by
  rw [seg,mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    rw [mem_range] at hl
    exact hl
  · intro h
    have hx : 0 < x.val := x.2
    exact ⟨x.val-1,mem_range.mpr (by omega),PNat.coe_injective (by rw [pluV];omega)⟩

theorem segCard (n : ℕ) : (seg n).card=n := by
  rw [seg,card_image_of_injective,card_range]
  intro i j h
  have e := congrArg PNat.val h
  rw [pluV,pluV] at e
  omega

theorem grow (ha : StrictMono a) : Tendsto (fun k => ((a k).val:ℝ)) atTop atTop := by
  have h : StrictMono (fun k => (a k).val) := fun i j lt => ha lt
  exact tendsto_natCast_atTop_atTop.comp h.tendsto_atTop


theorem folIntervals (ha : StrictMono a) : fol (intervals a) := by
  have h : StrictMono (fun k => (a k).val) := fun i j lt => ha lt
  have t := Audit.A3226.prove_claim_51 (fun _ => 0) (fun k => (a k).val)
    (fun k => (a k).property) (by simpa using h.tendsto_atTop)
  simp only [Nat.Ico_zero_eq_range] at t
  exact t

def piece (a : ℕ → N) (k : ℕ) (n : N) : ℂ :=
  if n.val < (a (k+1)).val/2 then (-1:ℂ)^n.val else -((-1:ℂ)^n.val)

theorem buildBlocks (ha : StrictMono a) : ∃ f, altBlocks a f := by
  let B := fun (n : N) (k : ℕ) => a k ≤ n ∧ n < a (k+1)
  let g := fun n : N => if h : ∃ k, B n k then piece a (Classical.choose h) n else 0
  refine ⟨g,?_⟩
  intro k n l r
  have e : ∃ j, B n j := ⟨k,l,r⟩
  have same : Classical.choose e=k := by
    obtain ⟨low,high⟩ := Classical.choose_spec e
    apply le_antisymm
    · by_contra! h
      exact r.not_ge ((ha.monotone h).trans low)
    · by_contra! h
      exact high.not_ge ((ha.monotone h).trans l)
  unfold g
  rw [dite_eq_left e,same]
  rfl

theorem blockBound (ha : StrictMono a) (alt : altBlocks a f) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n, ‖f n‖ ≤ M := by
  have mono : StrictMono (fun k => (a k).val) := fun i j lt => ha lt
  obtain ⟨w,_,big⟩ := exists_max_image (seg (a 0).val) (fun n => ‖f n‖)
    ⟨a 0,segMem.mpr le_rfl⟩
  refine ⟨max 1 ‖f w‖,le_max_left _ _,?_⟩
  intro n
  by_cases init : n.val ≤ (a 0).val
  · exact (big n (segMem.mpr init)).trans (le_max_right _ _)
  have ex : ∃ k, n.val < (a (k+1)).val := ⟨n.val,
    (show n.val < n.val+1 by omega).trans_le (mono.id_le _)⟩
  let k := Nat.find ex
  have low : a k ≤ n := by
    change (a k).val ≤ n.val
    by_cases z : k=0
    · rw [z];omega
    · exact le_of_not_gt (by
        intro h
        have less : k-1 < Nat.find ex := by change k-1 < k;omega
        exact Nat.find_min ex less (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]))
  rw [alt k n low (show n.val < (a (k+1)).val from Nat.find_spec ex)]
  split <;> simp

def wall (b d : ℕ) : Finset N := seg b \ seg (b-d-1)

theorem wallMem {n : N} {b d : ℕ} : n∈wall b d ↔ n.val ≤ b ∧ b ≤ n.val+d := by
  apply Iff.trans (@Finset.mem_sdiff N instDecidableEqPNat (seg b) (seg (b-d-1)) n)
  rw [segMem,show n∉seg (b-d-1) ↔ ¬n.val ≤ b-d-1 from not_congr segMem]
  have : 0 < n.val := n.2
  omega

theorem wallCard (b d : ℕ) : (wall b d).card ≤ d+1 := by
  have sub : seg (b-d-1) ⊆ seg b := fun n h =>
    segMem.mpr ((segMem.mp h).trans (by omega))
  have h := card_sdiff_add_card_eq_card sub
  rw [segCard,segCard] at h
  unfold wall
  omega

def exceptional (a : ℕ → N) (k d : ℕ) :=
  seg (a k).val ∪ wall ((a (k+1)).val/2) d ∪ wall (a (k+1)).val d

theorem excSize (a : ℕ → N) (k d : ℕ) :
    (exceptional a k d).card ≤ (a k).val+2*(d+1) := by
  unfold exceptional
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) le_rfl).trans
  rw [segCard]
  have x := wallCard ((a (k+1)).val/2) d
  have y := wallCard (a (k+1)).val d
  omega

def transN (n : N) (d : ℕ) : N := ⟨n.val+d,by have : 0 < n.val := n.2;omega⟩

theorem goodPiece (alt : altBlocks a f) {n : N} {k d u : ℕ}
    (hn : n∈seg (a (k+1)).val) (ok : n∉exceptional a k d) (ud : u ≤ d) :
    f (transN n u) = piece a k n * (-1:ℂ)^u := by
  rw [exceptional,mem_union,mem_union,segMem,wallMem,wallMem] at ok
  rw [segMem] at hn
  have lo : a k ≤ transN n u := by
    change (a k).val ≤ n.val+u
    omega
  have hi : transN n u < a (k+1) := by
    change n.val+u < (a (k+1)).val
    omega
  rw [alt k _ lo hi,piece,show (transN n u).val=n.val+u from rfl,pow_add]
  split_ifs <;> first | omega | ring

def rapid (a : ℕ → N) :=
  Tendsto (fun k => ((a k).val : ℝ)/(a (k+1)).val) atTop (𝓝 0)

theorem ratioBound (ha : StrictMono a) (small : rapid a) (d : ℕ) (M : ℝ) :
    Tendsto (fun k => ((a k).val+2*(d+1):ℕ)*M/(a (k+1)).val) atTop (𝓝 0) := by
  have h := (grow ha).comp (tendsto_add_atTop_nat 1)
  have e := small.add (h.const_div_atTop ((2*(d+1):ℕ):ℝ))
  have t := e.mul_const M
  simpa only [Function.comp_apply,←add_div,div_mul_eq_mul_div,zero_add,zero_mul,Nat.cast_add]
    using t

theorem boundedL {M : ℝ} (pm : 0 ≤ M) (bound : ∀ n, ‖f n‖ ≤ M) (F : W N) : inL F f := by
  refine lt_of_le_of_lt (b:=ENNReal.ofReal M) (limsup_le_of_le ?_ ?_) ENNReal.ofReal_lt_top
  · isBoundedDefault
  · apply Eventually.of_forall
    intro k
    apply ENNReal.ofReal_le_ofReal
    apply (Real.sqrt_le_iff.mpr ⟨pm,?_⟩)
    unfold energy avgR
    apply le_trans (div_le_div_of_nonneg_right
      (sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (bound n) 2))
      (Nat.cast_nonneg _))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    by_cases z : (F k).card=0
    · simpa [z] using sq_nonneg M
    · rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr z)]

theorem sumSparse {M : ℝ} {S T : Finset N} {g : N → ℝ}
    (pm : 0 ≤ M) (bound : ∀ n, g n ≤ M) (off : ∀ n∈S, n∉T → g n=0) :
    (∑ n∈S, g n) ≤ T.card*M := by
  rw [←sum_subset (inter_subset_left : S∩T ⊆ S)
    (fun n hn bad => off n hn (fun ht => bad (mem_inter.mpr ⟨hn,ht⟩)))]
  apply le_trans (sum_le_sum (fun i _ => bound i))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) pm

theorem ignoreEdges (ha : StrictMono a) (small : rapid a) {M : ℝ}
    (bound : ∀ n, ‖f n‖ ≤ M) (d : ℕ)
    (zero : ∀ k n, n∈seg (a (k+1)).val → n∉exceptional a k d → f n=0) :
    sn (intervals a) f=0 := by
  have lim : Tendsto (energy (intervals a) f) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine squeeze_zero' (Eventually.of_forall fun k => enerPos _ _ _) ?_ (ratioBound ha small d (M^2))
    apply Eventually.of_forall
    intro k
    unfold energy avgR intervals
    rw [segCard]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (excSize a k d)) (sq_nonneg M))
    exact sumSparse (sq_nonneg M) (fun i => pow_le_pow_left₀ (norm_nonneg _) (bound i) 2)
      (fun n hn off => by rw [zero k n hn off];simp)
  have t := ENNReal.tendsto_ofReal (Real.continuous_sqrt.continuousAt.tendsto.comp lim)
  simpa [sn] using t.limsup_eq

def moved (f : CF N) (d : ℕ) : CF N := fun n => f (transN n d)

theorem periodicShift (ha : StrictMono a) (small : rapid a) (alt : altBlocks a f)
    {u v : ℕ} (same : (-1:ℂ)^u=(-1)^v) :
    sn (intervals a) (moved f u - moved f v)=0 := by
  obtain ⟨M,_,bound⟩ := blockBound ha alt
  refine ignoreEdges ha small (M:=M+M) ?_ (u+v) ?_
  · intro n
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (bound _) (bound _))
  · intro k n hn off
    rw [Pi.sub_apply,moved,moved,goodPiece alt hn off (show u ≤ u+v by omega),
      goodPiece alt hn off (show v ≤ u+v by omega),same,sub_self]

theorem compactBlocks (ha : StrictMono a) (small : rapid a) (alt : altBlocks a f) :
    cmp (intervals a) f := by
  obtain ⟨M,p,bound⟩ := blockBound ha alt
  refine ⟨boundedL (by linarith : 0 ≤ M) bound _,?_⟩
  intro ε he
  refine ⟨2,?_⟩
  intro m
  have eq (n : N) : shift f n=moved f n.val := rfl
  rcases Nat.even_or_odd m.val with even|odd
  · refine ⟨2,le_rfl,?_⟩
    rw [eq,eq,periodicShift ha small alt (by rw [even.neg_one_pow];norm_num)]
    exact ENNReal.ofReal_pos.mpr he
  · refine ⟨1,by decide,?_⟩
    rw [eq,eq,periodicShift ha small alt (by rw [odd.neg_one_pow];norm_num)]
    exact ENNReal.ofReal_pos.mpr he

-- Each half-block is geometric after weighting by a character.
-- At the exceptional frequency the two lengths differ by at most 3.
noncomputable def geom (z : ℂ) (k : ℕ) := ∑ i∈range k, z^(i+1)

theorem plane (θ : ℝ) (n : N) : chi θ n=(chi θ 1)^n.val := by
  unfold chi
  rw [←Complex.exp_nat_mul,show (1:N).val=1 from rfl,Nat.cast_one]
  congr 1
  ring

theorem pieceSum (θ : ℝ) (a : ℕ → N) (k : ℕ) :
    let H := (a (k+1)).val
    let z := -(chi θ 1)
    (∑ n∈seg H, piece a k n*chi θ n)=2*geom z (H/2-1)-geom z H := by
  intro H z
  have inj : Function.Injective plu := fun _ _ h => Nat.succ.inj (congrArg PNat.val h)
  rw [seg,sum_image inj.injOn]
  have changeTerm (i : ℕ) : piece a k (plu i)*chi θ (plu i)=
      2*(if i < H/2-1 then z^(i+1) else 0)-z^(i+1) := by
    rw [piece,plane,pluV]
    have eq : z^(i+1)=(-1:ℂ)^(i+1)*chi θ 1^(i+1) := by
      unfold z
      rw [←mul_pow,neg_one_mul]
    rw [eq]
    unfold H
    split_ifs <;> first | omega | ring
  simp_rw [changeTerm]
  rw [sum_sub_distrib,←mul_sum,←sum_filter]
  have eq : (range H).filter (fun i => i < H/2-1)=range (H/2-1) := by
    ext i;simp only [mem_filter,mem_range];omega
  rw [eq];rfl

theorem cancellation (z : ℂ) (unit : ‖z‖=1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ‖2*geom z (H/2-1)-geom z H‖ ≤ C := by
  by_cases one : z=1
  · subst z
    refine ⟨3,by norm_num,?_⟩
    intro H
    let L := H/2-1
    have b : 2*L ≤ H := by unfold L;omega
    have u : H-2*L ≤ 3 := by unfold L;omega
    have eq (j) : geom 1 j=(j:ℂ) := by simp [geom]
    rw [eq,eq,norm_sub_rev,show (H:ℂ)-2*(L:ℂ) = ((H-2*L:ℕ):ℂ) by
      rw [Nat.cast_sub b];push_cast;rfl,Complex.norm_natCast]
    exact_mod_cast u
  have bd (j) : ‖geom z j‖ ≤ 2/‖z-1‖ := by
    unfold geom
    simp_rw [pow_succ,←sum_mul,geom_sum_eq one,norm_mul,unit,mul_one,norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by simp [norm_pow,unit];norm_num)
  refine ⟨3*(2/‖z-1‖),by positivity,?_⟩
  intro H
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_ofNat]
  linarith [bd (H/2-1),bd H]

theorem phaseLimit (ha : StrictMono a) (small : rapid a) (alt : altBlocks a f) (θ : ℝ) :
    Tendsto (avr (intervals a) (fun n => f n*chi θ n)) atTop (𝓝 0) := by
  obtain ⟨M,p,bound⟩ := blockBound ha alt
  obtain ⟨C,_,cancel⟩ := cancellation (-chi θ 1) (by rw [norm_neg,phaseUnit])
  have lim := (ratioBound ha small 0 (M+1)).add
    (((grow ha).comp (tendsto_add_atTop_nat 1)).const_div_atTop C)
  simp only [zero_add] at lim
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero_norm' (Eventually.of_forall ?_) lim
  intro k
  let g := fun n => f n*chi θ n
  let w := fun n => piece a k n*chi θ n
  let S := seg (a (k+1)).val
  have b (n) : ‖g n-w n‖ ≤ M+1 := by
    unfold g w
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,phaseUnit,mul_one,mul_one]
    refine add_le_add (bound n) ?_
    unfold piece
    split <;> simp
  have off (n) (hn : n∈S) (ok : n∉exceptional a k 0) : ‖g n-w n‖=0 := by
    have e : f n=piece a k n := by
      simpa only [show transN n 0=n from PNat.coe_injective (by rfl),pow_zero,mul_one] using goodPiece alt hn ok (le_refl 0)
    simp [g,w,e]
  have diff : ‖(∑ n∈S, g n)-(∑ n∈S, w n)‖ ≤
      ((a k).val+2*(0+1):ℕ)*(M+1) := by
    rw [←sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sumSparse (by linarith) b off).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (excSize a k 0)) (by linarith)))
  have bd : ‖∑ n∈S, g n‖ ≤ ((a k).val+2*(0+1):ℕ)*(M+1)+C := by
    have m : ‖∑ n∈S, w n‖ ≤ C := by
      unfold w S
      rw [pieceSum]
      exact cancel _
    calc
      _ = ‖((∑ n∈S, g n)-(∑ n∈S, w n))+(∑ n∈S, w n)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add diff m)
  unfold avr intervals
  rw [segCard,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right bd (by positivity)).trans_eq (add_div _ _ _)

theorem prove_claim_25 : Audit.A3226.claim_25 := by
  intro a ha small
  refine ⟨folIntervals ha,buildBlocks ha,?_⟩
  intro f alt
  obtain ⟨M,p,b⟩ := blockBound ha alt
  have zero : sn (intervals a) (shift f 2-f)=0 :=
    periodicShift ha small alt (u:=2) (v:=0) (by norm_num)
  refine ⟨⟨M,b⟩,zero,compactBlocks ha small alt,?_,
    boundedL (by linarith : 0 ≤ M) b _,fun θ _ _ => phaseLimit ha small alt θ⟩
  intro θ _ _
  unfold ip
  simp_rw [phaseConj]
  exact phaseLimit ha small alt _

-- Weak mixing against a bounded character requires care because the
-- given function may be large just outside a Følner set. Work on
-- interiors admitting all of a growing finite list of forward shifts.
def boundary (S : Finset N) (m : N) := S.filter fun x => x+m∉S
def interiorSet (P : Finset N) (k : ℕ) (S : Finset N) :=
  S \ (P ∪ (seg k).biUnion (boundary S))
def past (B : W N) (i : ℕ) := (range (i+1)).biUnion B

theorem windowGrowth (folF : fol F) :
    Tendsto (fun i => ((F i).card:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (cardGrows F folF.1 (·+·) (fun _ _ _ h => add_left_cancel h) folF.2)

theorem boundaryLimit (folF : fol F) (m : N) :
    Tendsto (fun i => ((boundary (F i) m).card:ℝ)/(F i).card) atTop (𝓝 0) := by
  have t := folF.2 m
  unfold stableShifts at t
  have eq : (fun x y : N => Classical.propDecidable (x=y))=instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [eq] at t
  apply squeeze_zero (fun _ => by positivity) _ t
  intro i
  let D := (F i).image (·+m)
  change _ ≤ gapSet (F i) D
  unfold gapSet
  rw [eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => n+m)
  · intro n hn
    obtain ⟨mem,off⟩ := mem_filter.mp hn
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ mem,off⟩)
  · exact fun _ _ _ _ e => add_right_cancel e

theorem interiorSize (P : Finset N) (k : ℕ) (S : Finset N) :
    (S \ interiorSet P k S).card ≤ P.card+∑ m∈seg k, (boundary S m).card := by
  have sub : S \ interiorSet P k S ⊆ P ∪ (seg k).biUnion (boundary S) := by
    intro x h
    obtain ⟨mem,off⟩ := mem_sdiff.mp h
    by_contra ne
    exact off (mem_sdiff.mpr ⟨mem,ne⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

theorem interiorLimit (folF : fol F) (P : Finset N) (k : ℕ) :
    Tendsto (fun i => ((F i \ interiorSet P k (F i)).card:ℝ)/(F i).card) atTop
      (𝓝 0) := by
  have h := tendsto_finsetSum (f:=fun m i => ((boundary (F i) m).card:ℝ)/(F i).card)
    (a:=fun _ => 0) (seg k) (fun m _ => boundaryLimit folF m)
  have lim := ((windowGrowth folF).const_div_atTop (P.card:ℝ)).add h
  simp only [sum_const_zero,add_zero,←sum_div,←Nat.cast_sum,←add_div,←Nat.cast_add] at lim
  apply squeeze_zero (fun _ => by positivity) _ lim
  exact fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (interiorSize P k (F i))) (by positivity)

noncomputable def tol (k : ℕ) := 1/((k:ℝ)+1)

theorem tolZero : Tendsto tol atTop (𝓝 0) := by
  have lim : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  exact lim.const_div_atTop _

def ready (F : W N) (f : CF N) (k i j : ℕ) :=
  i < j ∧
  ((F j \ interiorSet (past F i) k (F j)).card:ℝ)/(F j).card ≤ tol k ∧
  ∀ m∈seg k, (∑ n∈past F i, ‖f (n+m)‖)/(F j).card ≤ tol k

theorem schedule (folF : fol F) (f : CF N) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ k, ready F f k (r k) (r (k+1)) := by
  have find (k i : ℕ) : ∃ j, ready F f k i j := by
    have pt : 0 < tol k := by unfold tol;positivity
    have control : ∀ᶠ j in atTop, ∀ m∈seg k, (∑ n∈past F i, ‖f (n+m)‖)/(F j).card ≤ tol k := by
      apply (eventually_all_finset _).mpr
      intro m _
      exact (((windowGrowth folF).const_div_atTop _).eventually_lt_const pt).mono
        (fun _ h => h.le)
    obtain ⟨j,l,h,v⟩ := ((eventually_gt_atTop i).and
      (((interiorLimit folF (past F i) k).eventually_lt_const pt).and control)).exists
    exact ⟨j,l,h.le,v⟩
  choose next good using find
  let r := fun k => Nat.rec (motive:=fun _ => ℕ) 0 next k
  have data (k : ℕ) : ready F f k (r k) (r (k+1)) := good k (r k)
  exact ⟨r,strictMono_nat_of_lt_succ (fun k => (data k).1),data⟩

def chosen (F : W N) (r : ℕ → ℕ) (k : ℕ) :=
  interiorSet (past F (r k)) k (F (r (k+1)))

def support (F : W N) (r : ℕ → ℕ) := {x : N | ∃ k, x∈chosen F r k}
noncomputable def active (F : W N) (r : ℕ → ℕ) (k : ℕ) :=
  (F (r (k+1))).filter fun x => x∈support F r

variable {r : ℕ → ℕ}

theorem inside (F : W N) (r : ℕ → ℕ) (k : ℕ) : chosen F r k ⊆ active F r k :=
  fun _ hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,k,hx⟩

theorem old (F : W N) (hr : StrictMono r) (k : ℕ) :
    active F r k \ chosen F r k ⊆ past F (r k) := by
  intro x hx
  obtain ⟨mem,no⟩ := mem_sdiff.mp hx
  obtain ⟨xk,l,xl⟩ := mem_filter.mp mem
  rcases lt_trichotomy l k with lt|eq|gt
  · exact mem_biUnion.mpr ⟨r (l+1),mem_range.mpr (Nat.lt_succ_of_le (hr.monotone lt)),(mem_sdiff.mp xl).1⟩
  · exact (no (eq ▸ xl)).elim
  · have mem : x∈past F (r l) := mem_biUnion.mpr
      ⟨r (k+1),mem_range.mpr (Nat.lt_succ_of_le (hr.monotone gt)),xk⟩
    exact ((mem_sdiff.mp xl).2 (mem_union_left _ mem)).elim

theorem forward {k : ℕ} {m : N} (hm : m∈seg k) :
    (chosen F r k).image (·+m) ⊆ F (r (k+1)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨mem,no⟩ := mem_sdiff.mp hy
  by_contra off
  exact no (mem_union_right _ (mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨mem,off⟩⟩))

noncomputable def wave (θ : ℝ) (f : CF N) (x : N) := f x*chi θ x
noncomputable def test (θ : ℝ) (F : W N) (r : ℕ → ℕ) (x : N) :=
  if x∈support F r then star (chi θ x) else 0

theorem waveNorm (θ : ℝ) (f : CF N) (x : N) : ‖wave θ f x‖=‖f x‖ := by
  rw [wave,norm_mul,phaseUnit,mul_one]

theorem testBound (θ : ℝ) (F : W N) (r : ℕ → ℕ) : bd (test θ F r) := by
  refine ⟨1,?_⟩
  intro x
  unfold test
  split <;> simp [phaseUnit]

theorem residual (F : W N) (f : CF N) (j : ℕ) (θ : ℝ) {T : Finset N}
    (sub : T ⊆ F j) :
    ‖∑ x∈T, wave θ f x‖ / (F j).card ≤
    Real.sqrt (energy F f j)*Real.sqrt ((T.card:ℝ)/(F j).card) := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt T (fun x => ‖f x‖) (fun _ => 1)
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at cs
  rw [energy,avgR,Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
    div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (norm_sum_le _ _)
  simp_rw [waveNorm]
  exact cs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))) (by positivity))

theorem compare (θ : ℝ) (f : CF N) (m : N) (S C P : Finset N)
    (ok : C ⊆ S) (old : S \ C ⊆ P) (all : Finset N)
    (good : C.image (·+m) ⊆ all) :
    ‖(∑ x∈S, wave θ f (x+m))-(∑ x∈all, wave θ f x)‖ ≤
      (∑ x∈P, ‖f (x+m)‖) + ‖∑ x∈all \ C.image (·+m), wave θ f x‖ := by
  have inj : Function.Injective (fun x : N => x+m) := fun _ _ e => add_right_cancel e
  have pieces : (∑ x∈S, wave θ f (x+m))-(∑ x∈all, wave θ f x) =
      (∑ x∈S \ C, wave θ f (x+m)) - ∑ x∈all \ C.image (·+m), wave θ f x := by
    rw [←sum_sdiff ok,←sum_sdiff good,sum_image inj.injOn]
    abel
  rw [pieces]
  apply le_trans (norm_sub_le _ _)
  refine add_le_add ?_ le_rfl
  apply le_trans (norm_sum_le _ _)
  simp_rw [waveNorm]
  exact sum_le_sum_of_subset_of_nonneg old fun _ _ _ => norm_nonneg _

def traceWin (F : W N) (r : ℕ → ℕ) : W N := fun k => F (r (k+1))

theorem moveSum (F : W N) (r : ℕ → ℕ) (θ : ℝ) (f : CF N) (k : ℕ) (m : N) :
    chi θ m * (∑ x∈F (r (k+1)), shift f m x * star (test θ F r x)) =
    ∑ x∈active F r k, wave θ f (x+m) := by
  rw [mul_sum,active,sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : x∈support F r
  · rw [ite_eq_left h,test,ite_eq_left h,star_star,shift,wave,phaseMul]
    ring
  · simp [test,h]

theorem close (hr : StrictMono r) (plan : ∀ k, ready F f k (r k) (r (k+1)))
    (θ : ℝ) {m : N} {k : ℕ} (hk : m∈seg k) :
    ‖chi θ m * avr (traceWin F r) (fun x => shift f m x * star (test θ F r x)) k -
        avr (traceWin F r) (wave θ f) k‖ ≤
      tol k + Real.sqrt (energy F f (r (k+1))) * Real.sqrt (tol k) := by
  let C := chosen F r k
  let W := F (r (k+1))
  let J := C.image (·+m)
  have sub : J ⊆ W := forward hk
  have inner : C ⊆ W := sdiff_subset
  have eq : (W \ J).card = (W \ C).card := by
    have card : J.card = C.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
    have x := card_sdiff_add_card_eq_card sub
    have y := card_sdiff_add_card_eq_card inner
    omega
  have small : ((W \ J).card:ℝ)/W.card ≤ tol k := by
    rw [eq]
    exact (plan k).2.1
  have bound := residual F f (r (k+1)) θ (show W \ J ⊆ W from sdiff_subset)
  unfold avr traceWin
  rw [←mul_div_assoc,moveSum,←sub_div,norm_div,Complex.norm_natCast]
  apply le_trans (div_le_div_of_nonneg_right
    (compare θ f m _ _ _ (inside _ _ _) (old F hr k) _ sub) (Nat.cast_nonneg _))
  rw [add_div]
  exact add_le_add ((plan k).2.2 _ hk) (bound.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt small) (Real.sqrt_nonneg _)))

theorem rootControl {f : CF N} (hf : inL F f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, Real.sqrt (energy F f j) ≤ M := by
  obtain ⟨C,ct,upper⟩ := rootBound hf
  exact ⟨C.toReal,ENNReal.toReal_nonneg,upper.mono
    (fun j hj => (ENNReal.ofReal_le_iff_le_toReal ct).mp hj.le)⟩

theorem sampled (hr : StrictMono r) (plan : ∀ k, ready F f k (r k) (r (k+1)))
    (hf : inL F f) {θ : ℝ} {z : ℂ} (lim : Tendsto (avr F (wave θ f)) atTop (𝓝 z))
    (m : N) : ip (traceWin F r) (shift f m) (test θ F r) (z / chi θ m) := by
  let A := avr (traceWin F r) (fun n => shift f m n * star (test θ F r n))
  let B := avr (traceWin F r) (wave θ f)
  have path := hr.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have conv : Tendsto B atTop (𝓝 z) := lim.comp path
  obtain ⟨M,_,bounded⟩ := rootControl hf
  have error : Tendsto (fun k => tol k + M*Real.sqrt (tol k)) atTop (𝓝 0) := by
    simpa using tolZero.add (tolZero.sqrt.const_mul M)
  have gap : Tendsto (fun k => chi θ m*A k - B k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ error
    filter_upwards [path.eventually bounded,eventually_ge_atTop m.val] with k bound large
    exact (close hr plan θ (segMem.mpr large)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)))
  have scaled : Tendsto (fun k => chi θ m*A k) atTop (𝓝 z) := by
    simpa using gap.add conv
  have nz : chi θ m ≠ 0 := norm_ne_zero_iff.mp (by rw [phaseUnit];norm_num)
  have result := scaled.div_const (chi θ m)
  change Tendsto A atTop (𝓝 (z / chi θ m))
  simpa only [mul_div_cancel_left₀ _ nz] using result

theorem cluster (folF : fol F) (hf : inL F f) (θ : ℝ)
    (bad : ¬Tendsto (avr F (wave θ f)) atTop (𝓝 0)) :
    ∃ z : ℂ, 0 < ‖z‖ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (avr (F ∘ σ) (wave θ f)) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds] at bad
  push Not at bad
  obtain ⟨ε,pe,large⟩ := bad
  obtain ⟨M,_,h⟩ := rootControl hf
  let u := avr F (wave θ f)
  have b : ∀ᶠ i in atTop, u i ∈ Metric.closedBall (0:ℂ) M := by
    filter_upwards [h] with i hi
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold u avr
    rw [norm_div,Complex.norm_natCast]
    have le := residual F f i θ (Subset.refl (F i))
    have nonzero : ((F i).card:ℝ)≠0 := (Nat.cast_pos.mpr (card_pos.mpr (folF.1 i))).ne'
    rw [div_self nonzero,Real.sqrt_one,mul_one] at le
    exact le.trans hi
  have compact := (isCompact_closedBall (0:ℂ) M).inter_right
    (isClosed_le (continuous_const (y:=ε)) continuous_norm)
  have freq : ∃ᶠ i in atTop, u i ∈ Metric.closedBall (0:ℂ) M ∩ {z | ε ≤ ‖z‖} :=
    (large.and_eventually b).mono (fun i h => ⟨h.2,by simpa [u] using h.1⟩)
  obtain ⟨z,hz,σ,strict,lim⟩ := compact.tendsto_subseq' freq
  exact ⟨z,pe.trans_le hz.2,σ,strict,lim⟩

theorem upperUniv (folF : fol F) : upper F Set.univ = 1 := by
  have eq (i) : proportion Set.univ (F i)=1 := by
    have h := Nat.cast_ne_zero (R:=ℝ) |>.mpr (card_pos.mpr (folF.1 i)).ne'
    simp [proportion,h]
  simp only [Audit.A3226.upper,upperD,eq,limsup_const]

theorem spectralZero (folF : fol F) (mix : wm F f) (θ : ℝ) :
    Tendsto (avr F (wave θ f)) atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨z,hz,σ,mono,lim⟩ := cluster folF mix.1 θ bad
  let B := F ∘ σ
  have fb : fol B := folSub F B folF ⟨σ,mono,rfl⟩
  have inB : inL B f := (Audit.A3226.prove_claim_58 F B folF fb
    ⟨σ,mono,Eventually.of_forall fun _ => rfl⟩ f).trans_lt mix.1
  obtain ⟨r,hr,plan⟩ := schedule fb f
  have sub : subW F (traceWin B r) :=
    ⟨fun k => σ (r (k+1)),fun _ _ le => mono (hr (Nat.succ_lt_succ le)),rfl⟩
  let t : CF N := fun m => z / chi θ m
  have zero := mix.2 _ (testBound θ B r) _ sub t
    (sampled hr plan inB lim) (‖z‖/2) (half_pos hz)
  have all : {m | ‖z‖/2 < ‖t m‖} = Set.univ := Set.eq_univ_of_forall fun m => by
    change ‖z‖/2 < ‖t m‖
    rw [show t m = z / chi θ m from rfl,norm_div,phaseUnit,div_one]
    linarith
  rw [all,upperUniv (folSub _ _ folF sub)] at zero
  exact one_ne_zero zero

theorem prove_claim_66 : Audit.A3226.claim_66 := by
  intro F hf h mix
  have a : anti F h := ⟨mix.1,fun θ _ _ => spectralZero hf mix θ⟩
  refine ⟨?_,a⟩
  intro f g
  simpa using ipFlip (Audit.A3226.prove_claim_62 F hf f g h a)

-- Orthogonality and the converse via weak limits of weighted averages
-- of an orbit. No surjectivity of the isometry is needed.
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : H →ₗᵢ[ℂ] H} {u v : H}

theorem sameIP (T : H →ₗᵢ[ℂ] H) (i : ℕ) (u v : H) :
    inner ℂ (T^[i] u) (T^[i] v)=inner ℂ u v := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',T.inner_map_map,h]

theorem sameNorm (T : H →ₗᵢ[ℂ] H) (i : ℕ) (u : H) : ‖T^[i] u‖=‖u‖ := by
  simpa only [isoZ,sub_zero] using isoP T i u 0

theorem testDensity (F : W N) (S : Finset N) (P : N → N → Prop)
    (h : ∀ i, hasD F {n | P i n} 0) :
    hasD F {n | ∃ i∈S, P i n} 0 := by
  induction S using Finset.induction_on with
  | empty =>
    apply smallDensity (h 1) (h 1)
    simp
  | @insert i S _ ih =>
    refine smallDensity (h i) ih ?_
    rintro n ⟨j,hj,p⟩
    rcases mem_insert.mp hj with rfl|mem
    · exact Or.inl p
    · exact Or.inr ⟨j,mem,p⟩

theorem orthogonal (hu : hubCompact T u) (hv : hubWeak T v) : inner ℂ u v=0 := by
  by_contra bad
  let d := ‖inner ℂ u v‖
  have pos : 0 < d := norm_pos_iff.mpr bad
  obtain ⟨K,cover⟩ := hu (d/2/(‖v‖+1)) (by positivity)
  have folP : fol (intervals plu) := folIntervals (fun i j h =>
    (show i+1 < j+1 from Nat.succ_lt_succ h))
  let P := fun (i n : N) => d/2 ≤ ‖inner ℂ (T^[n.val] v) (T^[i.val] u)‖
  have zero := testDensity (intervals plu) (seg K.val) P (fun i =>
    hv (d/2) (half_pos pos) _ _ folP)
  have full : {n : N | ∃ i∈seg K.val, P i n}=Set.univ := by
    apply Set.eq_univ_of_forall
    intro n
    obtain ⟨i,hi,close⟩ := cover n
    refine ⟨i,segMem.mpr hi,?_⟩
    have bd := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] u-T^[i.val] u) (T^[n.val] v)
    rw [inner_sub_left,sameIP,sameNorm] at bd
    unfold P
    rw [norm_inner_symm]
    unfold d at *
    rw [le_div_iff₀ (by positivity : 0 < ‖v‖+1)] at close
    linarith [norm_sub_norm_le (inner ℂ u v) (inner ℂ (T^[i.val] u) (T^[n.val] v)),
      norm_nonneg (T^[n.val] u-T^[i.val] u)]
  rw [full] at zero
  have one : hasD (intervals plu) Set.univ 1 := by
    unfold hasD
    apply tendsto_const_nhds.congr
    intro i
    have p := Nat.cast_ne_zero (R:=ℝ) |>.mpr (card_pos.mpr (folP.1 i)).ne'
    simp [Audit.A3226.dens,p]
  exact one_ne_zero (tendsto_nhds_unique one zero)

theorem preserves (hu : hubCompact T u) (k : ℕ) : hubCompact T (T^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply'];exact (compactRules T).2.2 _ ih

theorem perpendicularIterates (hu : hubCompact T u)
    (hv : ∀ x, hubCompact T x → inner ℂ v x=0) (m : ℕ) :
    inner ℂ (T^[m] v) u=0 := by
  by_contra ne
  let d := ‖inner ℂ (T^[m] v) u‖
  have pd : 0<d := norm_pos_iff.mpr ne
  obtain ⟨K,net⟩ := hu (d/2/(‖v‖+1)) (by positivity)
  let L : N := ⟨K.val+m,by have h : 0<K.val := K.2;omega⟩
  obtain ⟨k,hk,near⟩ := net L
  have le : k.val ≤ K.val := hk
  have eq : L.val = k.val+(m+(K.val-k.val)) := by
    change K.val+m=_
    omega
  rw [eq,Function.iterate_add_apply,isoP,norm_sub_rev,Function.iterate_add_apply,
    le_div_iff₀ (by positivity : 0 < ‖v‖+1)] at near
  let y := T^[K.val-k.val] u
  have h := norm_inner_le_norm (𝕜:=ℂ) (T^[m] v) (u-T^[m] y)
  rw [inner_sub_right,sameIP,hv y (preserves hu _),sub_zero,sameNorm] at h
  change ‖u-T^[m] y‖*(‖v‖+1) ≤ d/2 at near
  change d ≤ _ at h
  linarith [norm_nonneg (u-T^[m] y)]

-- If an orbit is not precompact, it must repeatedly have a large
-- component away from every finite-dimensional subspace.
theorem approx (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (T : H →ₗᵢ[ℂ] H) (x : H) {d : ℝ} (p : 0 < d) :
    ∃ K : N, ∀ m : N, ∃ k : N, k ≤ K ∧
      ‖U.starProjection (T^[m.val] x) - U.starProjection (T^[k.val] x)‖ ≤ d := by
  let _ := FiniteDimensional.proper ℂ U
  let g := fun m : N => U.orthogonalProjectionOnto (T^[m.val] x)
  have sub : Set.range g ⊆ Metric.closedBall (0:U) ‖x‖ := by
    rintro _ ⟨m,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans_eq (sameNorm T m.val x)
  have comp := (isCompact_closedBall (0:U) ‖x‖).of_isClosed_subset isClosed_closure
    (closure_minimal sub Metric.isClosed_closedBall)
  obtain ⟨s,inside,finite,cov⟩ := exists_finite_cover_balls_of_isCompact_closure comp p
  let h := Function.invFun g
  obtain ⟨K,upper⟩ := (finite.image h).bddAbove
  refine ⟨K,fun m => ?_⟩
  obtain ⟨y,hy,small⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_range_self m))
  refine ⟨h y,upper (Set.mem_image_of_mem _ hy),?_⟩
  have e : g (h y)=y := Function.invFun_eq (inside hy)
  change ‖g m-g (h y)‖ ≤ d
  rw [e,←dist_eq_norm]
  exact (Metric.mem_ball.mp small).le

theorem escape {d : ℝ} (p : 0 < d)
    (far : ∀ K : N, ∃ m : N, ∀ k : N, k ≤ K → d < ‖T^[m.val] u - T^[k.val] u‖)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] :
    ∃ y ∈ Uᗮ, ‖y‖=1 ∧ ∃ m : N, d/3 ≤ ‖inner ℂ (T^[m.val] u) y‖ := by
  have big : ∃ m : N, d/3 < ‖T^[m.val] u - U.starProjection (T^[m.val] u)‖ := by
    by_contra! all
    obtain ⟨K,hK⟩ := approx U T u (show 0 < d/3 by positivity)
    obtain ⟨m,bad⟩ := far K
    obtain ⟨k,le,near⟩ := hK m
    have last := all k
    rw [norm_sub_rev] at last
    linarith [bad k le,all m,isoTriangle (T^[m.val] u) (U.starProjection (T^[m.val] u))
      (T^[k.val] u),isoTriangle (U.starProjection (T^[m.val] u))
      (U.starProjection (T^[k.val] u)) (T^[k.val] u)]
  obtain ⟨m,hm⟩ := big
  let x := T^[m.val] u
  let v := x-U.starProjection x
  have pos : 0 < ‖v‖ := lt_trans (by positivity) hm
  have orth : v∈Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have zero : inner ℂ (U.starProjection x) v=0 :=
    (U.mem_orthogonal _).mp orth _ (U.orthogonalProjectionOnto x).property
  have ip : inner ℂ x v=(‖v‖:ℂ)^2 := by
    apply Eq.trans _ (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v)
    exact Eq.symm ((inner_sub_left x (U.starProjection x) v).trans (by rw [zero,sub_zero]))
  refine ⟨(‖v‖:ℂ)⁻¹ • v,Uᗮ.smul_mem _ orth,norm_smul_inv_norm (norm_pos_iff.mp pos),m,?_⟩
  change d/3 ≤ ‖inner ℂ x ((‖v‖:ℂ)⁻¹ • v)‖
  rw [inner_smul_right,ip,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,
    sq,←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  exact hm.le

noncomputable def cov (T : H →ₗᵢ[ℂ] H) (b y z : H) (n : N) :=
  star (inner ℂ (T^[n.val] b) y) * inner ℂ (T^[n.val] b) z

noncomputable def amplitude (b y : H) := ‖b‖*‖y‖

theorem covBound (T : H →ₗᵢ[ℂ] H) (b y z : H) (F : W N) (j : ℕ) :
    ‖avr F (cov T b y z) j‖ ≤ amplitude b y * ‖b‖ * ‖z‖ := by
  have point (n : N) : ‖cov T b y z n‖ ≤ amplitude b y * ‖b‖ * ‖z‖ := by
    rw [cov,norm_mul,norm_star,mul_assoc (amplitude b y)]
    have h := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] b) y
    have k := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] b) z
    rw [sameNorm] at h k
    exact mul_le_mul h k (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [avr,norm_div,Complex.norm_natCast]
  by_cases e : (F j).card=0
  · rw [e,Nat.cast_zero,div_zero];unfold amplitude;positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))).mpr
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun n _ => point n)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

variable {L : Ultrafilter ℕ}

theorem weakVector [CompleteSpace H] (T : H →ₗᵢ[ℂ] H) (b y : H)
    (F : W N) (L : Ultrafilter ℕ) :
    ∃ v : H, ∀ z, Tendsto (avr F (cov T b y z)) L.toFilter (𝓝 (inner ℂ v z)) := by
  let M := amplitude b y * ‖b‖
  let g := fun z => avr F (cov T b y z)
  have limit (z) : ∃ c, ‖c‖ ≤ M*‖z‖ ∧ Tendsto (g z) L.toFilter (𝓝 c) := by
    have bound : (L.map (g z)).toFilter ≤ 𝓟 (Metric.closedBall (0:ℂ) (M*‖z‖)) := by
      rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
      apply Eventually.of_forall
      intro j
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact covBound _ _ _ _ _ _)
    obtain ⟨c,hc,lim⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ bound
    refine ⟨c,by simpa [Metric.mem_closedBall] using hc,?_⟩
    rwa [Ultrafilter.coe_map] at lim
  choose w bound lim using limit
  let f : H →ₗ[ℂ] ℂ := {
    toFun := w
    map_add' := fun x z => by
      apply tendsto_nhds_unique (lim _)
      apply ((lim x).add (lim z)).congr
      intro j
      simp [g,avr,cov,mul_add,sum_add_distrib,add_div]
    map_smul' := fun c x => by
      change w (c • x) = c*w x
      apply tendsto_nhds_unique (lim _)
      apply ((lim x).const_mul c).congr
      intro j
      simp only [g,avr,cov,inner_smul_right,←mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring }
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℂ H).surjective (f.mkContinuous M bound)
  refine ⟨v,fun z => ?_⟩
  rw [←InnerProductSpace.toDual_apply_apply,hv]
  exact lim z

-- Translating a bounded scalar average changes it by at most the
-- relative boundary size times the uniform bound.
theorem realShift (S : Finset N) (m : N) (f : N → ℝ)
    {M : ℝ} (p : 0 ≤ M) (nn : ∀ x, 0 ≤ f x) (bd : ∀ x, f x ≤ M) :
    (∑ x∈S, f (x+m))/(S.card:ℝ) ≤
      (∑ x∈S, f x)/(S.card:ℝ)+M*gapSet S (S.image (·+m)) := by
  let B := S.image (·+m)
  have h1 : ∑ x∈B \ S, f x ≤ M*(B \ S).card := by
    exact (sum_le_sum fun x _ => bd x).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
  have h2 : 0 ≤ ∑ x∈S \ B, f x := sum_nonneg fun _ _ => nn _
  have small : (B \ S).card ≤ ((S \ B) ∪ (B \ S)).card := card_le_card subset_union_right
  have eq : (fun x y : N => Classical.propDecidable (x=y))=instDecidableEqPNat :=
    Subsingleton.elim _ _
  unfold gapSet
  rw [eq,←mul_div_assoc,←add_div,←sum_image (g:=fun x : N => x+m)
    (fun _ _ _ _ h => add_right_cancel h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ x∈B, f x) ≤ (∑ x∈S, f x)+M*((S \ B)∪(B \ S)).card
  rw [←sub_le_iff_le_add',←sum_sdiff_sub_sum_sdiff]
  exact le_trans (sub_le_self _ h2) (h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) p))

noncomputable def energyIP (T : H →ₗᵢ[ℂ] H) (b e : H) (n : N) :=
  ‖inner ℂ (T^[n.val] b) e‖^2
noncomputable def shifted (T : H →ₗᵢ[ℂ] H) (b y e : H) (m : ℕ) (n : N) :=
  star (inner ℂ (T^[n.val] b) y)*inner ℂ (T^[m] (T^[n.val] b)) e

variable {b y : H}

theorem shiftedLimit [CompleteSpace H]
    (lim : ∀ z, Tendsto (avr F (cov T b y z)) L.toFilter (𝓝 (inner ℂ v z)))
    (m : ℕ) (e : H) :
    Tendsto (avr F (shifted T b y e m)) L.toFilter (𝓝 (inner ℂ (T^[m] v) e)) := by
  induction m generalizing e with
  | zero => exact lim e
  | succ m ih =>
    specialize ih (ContinuousLinearMap.adjoint T.toContinuousLinearMap e)
    have eq : shifted T b y e (m+1) =
        shifted T b y (ContinuousLinearMap.adjoint T.toContinuousLinearMap e) m := by
      funext n
      rw [shifted,shifted,ContinuousLinearMap.adjoint_inner_right,Function.iterate_succ_apply']
      rfl
    rw [eq,Function.iterate_succ_apply']
    rw [ContinuousLinearMap.adjoint_inner_right] at ih
    exact ih

theorem shiftBound (T : H →ₗᵢ[ℂ] H) (b y e : H) (unit : ‖e‖=1)
    {d : ℝ} (pd : 0<d) (m : N) (F : W N) (folF : fol F) (j : ℕ) :
    2*d*‖avr F (shifted T b y e m.val) j‖ ≤ d^2+
      (amplitude b y)^2*avgR F (energyIP T b e) j+
      (amplitude b y)^2*‖b‖^2*gapSet (F j) ((F j).image (·+m)) := by
  let A := amplitude b y
  let g := energyIP T b e
  let f := shifted T b y e m.val
  let S := F j
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (folF.1 j))
  have point (n : N) : 2*d*‖f n‖ ≤ d^2 + A^2*g (n+m) := by
    let u := inner ℂ (T^[m.val] (T^[n.val] b)) e
    have bound := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] b) y
    rw [sameNorm] at bound
    have le : ‖f n‖ ≤ A*‖u‖ := by
      rw [show f n = star (inner ℂ (T^[n.val] b) y)*u by rfl,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)
    have eq : g (n+m)=‖u‖^2 := by
      unfold g energyIP u
      rw [show (n+m).val=m.val+n.val by exact Nat.add_comm _ _,Function.iterate_add_apply]
    rw [eq]
    linarith [sq_nonneg (d-A*‖u‖),mul_le_mul_of_nonneg_left le pd.le]
  have ge (n : N) : g n ≤ ‖b‖^2 := by
    have h := norm_inner_le_norm (𝕜:=ℂ) (T^[n.val] b) e
    rw [sameNorm,unit,mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have lim := realShift S m g (sq_nonneg _) (fun _ => sq_nonneg _) ge
  have summ := sum_le_sum (s:=S) fun n _ => point n
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at summ
  have first : 2*d*‖avr F f j‖ ≤ d^2 + A^2*((∑ n∈S, g (n+m))/S.card) := by
    rw [avr,norm_div,Complex.norm_natCast,←mul_div_assoc]
    apply (div_le_iff₀ pos).mpr
    rw [add_mul,mul_assoc (A^2),div_mul_cancel₀ _ pos.ne']
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (summ.trans_eq (by rw [mul_comm (S.card:ℝ)]))
  apply first.trans
  change _ ≤ d^2 + A^2*((∑ n∈S,g n)/S.card) + A^2*‖b‖^2*gapSet S (S.image (·+m))
  linarith [mul_le_mul_of_nonneg_left lim (sq_nonneg A)]

theorem visible [CompleteSpace H] (folF : fol F) (late : L.toFilter ≤ atTop)
    (lim : ∀ z, Tendsto (avr F (cov T b y z)) L.toFilter (𝓝 (inner ℂ v z)))
    {d : ℝ} (pd : 0<d) (e : H) (unit : ‖e‖=1)
    (big : ∃ m : N, 3*d ≤ ‖inner ℂ (T^[m.val] v) e‖) :
    ∀ᶠ j in L.toFilter, d^2 ≤ (amplitude b y)^2*avgR F (energyIP T b e) j := by
  obtain ⟨m,hm⟩ := big
  have large := (shiftedLimit lim m.val e).norm.eventually_const_lt
    (show 2*d < ‖inner ℂ (T^[m.val] v) e‖ by linarith)
  have gaps := folF.2 m
  unfold stableShifts at gaps
  have eq : (fun x y : N => Classical.propDecidable (x=y))=instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [eq] at gaps
  have small := gaps.const_mul ((amplitude b y)^2*‖b‖^2)
  rw [mul_zero] at small
  filter_upwards [large,((small.eventually_lt_const (show 0 < d^2 by positivity)).filter_mono late)]
    with j large small
  linarith [shiftBound T b y e unit pd m F folF j,mul_lt_mul_of_pos_left large pd,sq_nonneg d]

theorem finiteEnergy (v : ℕ → H) (hv : Orthonormal ℂ v) (T : H →ₗᵢ[ℂ] H)
    (b : H) (k j : ℕ) (folF : fol F) :
    (∑ i∈range k, avgR F (energyIP T b (v i)) j) ≤ ‖b‖^2 := by
  have point (n : N) : (∑ i∈range k, energyIP T b (v i) n) ≤ ‖b‖^2 := by
    have le := hv.sum_inner_products_le (s:=range k) (T^[n.val] b)
    rw [sameNorm] at le
    unfold energyIP
    simp_rw [norm_inner_symm (T^[n.val] b)]
    exact le
  have sum := sum_le_sum (s:=F j) (fun n _ => point n)
  rw [sum_const,nsmul_eq_mul,mul_comm] at sum
  unfold avgR
  rw [←sum_div,sum_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (folF.1 j)))).mpr sum

-- Otherwise escape produces arbitrarily many orthogonal unit vectors
-- with uniformly positive projected energy on one common averaging set.
theorem compactLimit [CompleteSpace H] (folF : fol F) (late : L.toFilter ≤ atTop)
    (lim : ∀ z, Tendsto (avr F (cov T b y z)) L.toFilter (𝓝 (inner ℂ v z))) :
    hubCompact T v := by
  intro δ p
  by_contra! bad
  let d := δ/9
  have pd : 0<d := by unfold d;positivity
  let P := fun e : H => ‖e‖=1 ∧ ∃ m : N, 3*d ≤ ‖inner ℂ (T^[m.val] v) e‖
  let orth := fun a b : H => inner ℂ a b=0
  have extend (s : Finset H) (_ : ∀ x∈s, P x) : ∃ e, P e ∧ ∀ x∈s, orth x e := by
    let U := Submodule.span ℂ (s:Set H)
    obtain ⟨e,he,unit,m,big⟩ := escape p bad U
    refine ⟨e,⟨unit,m,by unfold d;linarith⟩,?_⟩
    exact fun x hx => (U.mem_orthogonal e).mp he x (Submodule.subset_span hx)
  obtain ⟨w,hw,pair⟩ := exists_seq_of_forall_finset_exists P orth extend
  have basis : Orthonormal ℂ w := by
    refine ⟨fun i => (hw i).1,?_⟩
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact pair i j lt
    · exact inner_eq_zero_symm.mp (pair j i gt)
  obtain ⟨k,hk⟩ := exists_nat_gt ((amplitude b y)^2*‖b‖^2/d^2)
  have common : ∀ᶠ j in L.toFilter, ∀ i∈range k,
      d^2 ≤ (amplitude b y)^2*avgR F (energyIP T b (w i)) j :=
    (eventually_all_finset _).mpr fun i _ => visible folF late lim pd _ (hw i).1 (hw i).2
  obtain ⟨j,all⟩ := common.exists
  have le := sum_le_sum all
  rw [sum_const,nsmul_eq_mul,card_range,←mul_sum] at le
  exact ((div_lt_iff₀ (by positivity : 0 < d^2)).mp hk).not_ge
    (le.trans (mul_le_mul_of_nonneg_left (finiteEnergy w basis T b k j folF) (sq_nonneg _)))

theorem squareAverage (T : H →ₗᵢ[ℂ] H) (b y : H) (F : W N) (j : ℕ) :
    ‖avr F (cov T b y y) j‖ = avgR F (energyIP T b y) j := by
  have point (n : N) : cov T b y y n = (energyIP T b y n:ℂ) := by
    unfold cov energyIP
    rw [Complex.ofReal_pow]
    exact RCLike.conj_mul _
  unfold avr avgR
  simp_rw [point]
  rw [←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_div,
    Complex.norm_real,Real.norm_of_nonneg (by unfold energyIP;positivity)]

theorem tailAverage (T : H →ₗᵢ[ℂ] H) (b y : H) (F : W N) (j : ℕ)
    {d : ℝ} (pd : 0<d) :
    d^2*Audit.A3226.dens F {n | d ≤ ‖inner ℂ (T^[n.val] b) y‖} j ≤ ‖avr F (cov T b y y) j‖ := by
  rw [squareAverage,Audit.A3226.dens,avgR,←mul_div_assoc,mul_comm (d^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←nsmul_eq_mul,←sum_const]
  rw [sum_filter]
  refine sum_le_sum ?_
  intro n _
  split
  next h => exact pow_le_pow_left₀ pd.le h 2
  next => exact sq_nonneg _

theorem perpendicularWeak [CompleteSpace H]
    (hv : ∀ x, hubCompact T x → inner ℂ b x=0) : hubWeak T b := by
  intro d pd y F folF
  let E := {n : N | d ≤ ‖inner ℂ (T^[n.val] b) y‖}
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  by_contra bad
  have fail : ∃ᶠ j in atTop, ε ≤ Audit.A3226.dens F E j := by
    apply (not_eventually.mp bad).mono
    intro j h
    rw [dist_zero_right,Real.norm_eq_abs,
      abs_of_nonneg (by unfold Audit.A3226.dens;positivity)] at h
    exact not_lt.mp h
  let U := atTop ⊓ 𝓟 {j | ε ≤ Audit.A3226.dens F E j}
  have : U.NeBot := frequently_iff_neBot.mp fail
  let L := Ultrafilter.of U
  have late : L.toFilter ≤ atTop := (Ultrafilter.of_le U).trans inf_le_left
  have heavy : ∀ᶠ j in L.toFilter, ε ≤ Audit.A3226.dens F E j :=
    le_principal_iff.mp ((Ultrafilter.of_le U).trans inf_le_right)
  obtain ⟨v,lim⟩ := weakVector T b y F L
  have comp := compactLimit folF late lim
  have vanish (j) : avr F (cov T b y v) j=0 := by
    simp [avr,cov,perpendicularIterates comp hv]
  have self : inner ℂ v v=0 :=
    tendsto_nhds_unique (lim v) (tendsto_const_nhds.congr fun j => (vanish j).symm)
  have zero : v=0 := inner_self_eq_zero.mp self
  have decay := (lim y).norm
  rw [zero,inner_zero_left,norm_zero] at decay
  have contradiction : d^2*ε ≤ 0 := by
    apply ge_of_tendsto decay
    filter_upwards [heavy] with j hi
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg d)).trans (tailAverage T b y F j pd)
  exact (by positivity : 0 < d^2*ε).not_ge contradiction

theorem prove_claim_21 : Audit.A3226.claim_21 := by
  intro H inst innerH complete T
  refine ⟨fun _ _ => orthogonal,?_⟩
  intro x
  obtain ⟨closed,⟨U,defU⟩,_⟩ := compactRules T
  have mem (v : H) : v∈U ↔ hubCompact T v := by
    change v∈(U:Set H) ↔ _
    rw [defU];rfl
  have cl : IsClosed (U : Set H) := by rw [defU];exact closed
  have : CompleteSpace U := cl.completeSpace_coe
  let y := U.starProjection x
  have hy : hubCompact T y := (mem _).mp (U.orthogonalProjectionOnto x).property
  have hz : hubWeak T (x-y) := by
    refine perpendicularWeak ?_
    intro v hv
    exact inner_eq_zero_symm.mp ((U.mem_orthogonal _).mp
      (Submodule.sub_starProjection_mem_orthogonal x) v ((mem v).mpr hv))
  refine ⟨(y,x-y),⟨hy,hz,by simp⟩,?_⟩
  rintro ⟨a,b⟩ ⟨comp,weak,eq⟩
  change x = a+b at eq
  have diff : hubCompact T (a-y) :=
    (mem _).mp (U.sub_mem ((mem _).mpr comp) ((mem _).mpr hy))
  have val : a-y=x-y-b := by rw [eq];abel
  have self : inner ℂ (a-y) (a-y)=0 := by
    have h : inner ℂ (a-y) (x-y-b)=0 := by
      rw [inner_sub_right,orthogonal diff hz,orthogonal diff weak,sub_zero]
    rwa [←val] at h
  have same := sub_eq_zero.mp (inner_self_eq_zero.mp self)
  exact Prod.ext same (by change b=x-y;rw [eq,same];abel)

end Sub.S8135
