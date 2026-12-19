import Mathlib
import Audit.A3226

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8207

open Audit.A3226 Finset Filter Topology
open scoped Classical ENNReal
variable {a : ℕ → N} {F : W N} {f : CF N}

-- v6, Theorem 3.22: the input is arbitrary in l². The discussion
-- of compactness restates shifts for arbitrary functions. The displayed
-- inner product in Section 2 is defined whenever its average converges.
-- The example concerns only this unbounded level of generality.
-- The windows behind k are the k+3 points immediately preceding
-- 2^(k+3). The function is zero on every window and has height k+3
-- for the next k+3 points. The bounded test only sees the final point.
def tip (k : ℕ) : N := ⟨2^(k+3)-1,by have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2);omega⟩
def slab (k : ℕ) (x : N) :=
  2^(k+3) ≤ x.val ∧ x.val < 2^(k+3)+(k+3)
noncomputable def plateau (x : N) : ℂ :=
  if ex : ∃ k, slab k x then ((Nat.find ex:ℕ):ℂ)+3 else 0
noncomputable def test : CF N := ind (Set.range tip)

theorem powGap {i j : ℕ} (lt : i < j) : 2^(i+3)+(i+3) < 2^(j+3)-(j+3) := by
  have b : 4*(j+1) ≤ 2^(j+2) := by rw [pow_succ 2 (j+1)];have := gapWide j;omega
  have c : 2^(i+3) ≤ 2^(j+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ 2 (j+2)]
  omega

theorem slabUnique {i j : ℕ} {x : N} (h : slab i x) (k : slab j x) : i=j := by
  unfold slab at h k
  rcases lt_trichotomy i j with l|e|l
  · have := powGap l;omega
  · exact e
  · have := powGap l;omega

theorem inside (k : ℕ) (x : N) (h : x∈behind k) : plateau x=0 := by
  have win := (tailMem k x).mp h
  have no : ¬∃ i, slab i x := by
    rintro ⟨i,lo,hi⟩
    rcases lt_trichotomy i k with l|e|l
    · have := powGap l;omega
    · subst i;omega
    · have := powGap l;omega
  exact dite_eq_right no

theorem tipMem (k) : tip k ∈ behind k := by
  rw [tailMem]
  change 2^(k+3) ≤ 2^(k+3)-1+(k+3) ∧ 2^(k+3)-1 < 2^(k+3)
  have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
  omega

theorem endpoint (k) (x : N) (h : x∈behind k) :
    test x = if x=tip k then 1 else 0 := by
  by_cases e : x=tip k
  · simp [test,ind,e]
  have no : x ∉ Set.range tip := by
    rintro ⟨i,rfl⟩
    have mem := (tailMem k _).mp h
    change 2^(k+3) ≤ 2^(i+3)-1+(k+3) ∧ 2^(i+3)-1 < 2^(k+3) at mem
    have : 2*(i+3) ≤ 2^(i+3) := gapWide (i+2)
    rcases lt_trichotomy i k with l|eq|l
    · have := powGap l;omega
    · exact e (congrArg tip eq)
    · have := powGap l;omega
  simp [test,ind,no,e]

theorem onRight (k : ℕ) (n : N) (le : n.val ≤ k+3) :
    plateau (tip k+n)=((k:ℂ)+3) := by
  have ok : slab k (tip k+n) := by
    change 2^(k+3) ≤ 2^(k+3)-1+n.val ∧ 2^(k+3)-1+n.val < 2^(k+3)+(k+3)
    have p : 0<n.val := n.2
    have : 2*(k+3) ≤ 2^(k+3) := gapWide (k+2)
    omega
  have ex : ∃ i, slab i (tip k+n) := ⟨k,ok⟩
  unfold plateau
  rw [dite_eq_left ex,slabUnique (Nat.find_spec ex) ok]

theorem testBound : bd test := by
  refine ⟨1,fun x => ?_⟩
  unfold test ind
  split <;> simp

-- In a row of length L, an individual entry of an array of bounded
-- mean square has size O(√L), and hence contributes o(1) after division
-- by L. We use this also for differences between two fixed translates.
variable {Y : Type} {G : W Y} {u v : CF Y}

theorem boundSample (h : inL G u) : ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x∈G i, ‖u x / (G i).card‖ ≤ Real.sqrt (C/((G i).card:ℝ)) := by
  let A := (sn G u).toReal+1
  have pa : 0 < A := by unfold A;positivity
  have le : sn G u < ENNReal.ofReal A := by
    rw [←ENNReal.ofReal_toReal (show sn G u ≠ ⊤ from h.ne)]
    exact (ENNReal.ofReal_lt_ofReal_iff pa).mpr (by unfold A;linarith)
  have rows : ∀ᶠ i in atTop, rootEnergy G u i < ENNReal.ofReal A :=
    eventually_lt_of_limsup_lt le
  refine ⟨A^2,?_⟩
  filter_upwards [rows] with i hi
  intro x hx
  have cost : energy G u i ≤ A^2 :=
    (Real.sqrt_le_iff.mp ((ENNReal.ofReal_lt_ofReal_iff pa).mp hi).le).2
  have entry : ‖u x‖^2 / ((G i).card:ℝ) ≤ energy G u i :=
    div_le_div_of_nonneg_right (single_le_sum (f:=fun y => ‖u y‖^2)
      (fun _ _ => sq_nonneg _) hx) (Nat.cast_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [norm_div,Complex.norm_natCast,div_pow,sq ((G i).card:ℝ),←div_div]
  exact div_le_div_of_nonneg_right (entry.trans cost) (Nat.cast_nonneg _)

theorem twoSamples (hu : inL G u) (hv : inL G v) (grow : grows G) (z : ℕ → ℂ)
    (repr : ∀ᶠ i in atTop, ∃ x∈G i, ∃ y∈G i, z i = u x + v y) :
    Tendsto (fun i => z i/(G i).card) atTop (𝓝 0) := by
  obtain ⟨A,ha⟩ := boundSample hu
  obtain ⟨B,hb⟩ := boundSample hv
  have top : Tendsto (fun i => ((G i).card:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have lim := (top.const_div_atTop A).sqrt.add (top.const_div_atTop B).sqrt
  rw [Real.sqrt_zero,add_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [ha,hb,repr] with i a b e
  obtain ⟨x,hx,y,hy,eq⟩ := e
  rw [eq,add_div]
  exact (norm_add_le _ _).trans (add_le_add (a x hx) (b y hy))

variable {σ : ℕ → ℕ} {b r : CF N}

theorem alongGrows (hs : StrictMono σ) : grows (behind ∘ σ) := by
  unfold grows
  simp only [Function.comp_apply,tailCard]
  exact (tendsto_add_atTop_nat 3).comp hs.tendsto_atTop

-- For a fixed n, compare the translate K+n to a net representative
-- j ≤ K. At x = tip-K the latter samples a point inside the window.
theorem compactEndpoint (hs : StrictMono σ) (hb : cmp (behind ∘ σ) b) (n : N) :
    Tendsto (fun i => b (tip (σ i)+n)/((behind (σ i)).card:ℂ)) atTop (𝓝 0) := by
  obtain ⟨K,net⟩ := hb.2 1 one_pos
  obtain ⟨j,le,near⟩ := net (K+n)
  have fin : inL (behind ∘ σ) (shift b (K+n) - shift b j) :=
    near.trans ENNReal.ofReal_lt_top
  apply twoSamples fin hb.1 (alongGrows hs) (fun i => b (tip (σ i)+n))
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop K.val)] with i hi
  obtain ⟨x,hx,eq⟩ := tailHit (σ i) (K+1) (by change K.val+1 ≤ σ i+3;omega)
  have endEq : x+K=tip (σ i) := by
    have a : x.val+(K.val+1) = 2^(σ i+3) := congrArg PNat.val eq
    apply PNat.coe_injective
    change x.val+K.val = 2^(σ i+3)-1
    omega
  have hy : x+j∈behind (σ i) := by
    have mem := (tailMem _ _).mp hx
    have a : x.val+K.val = 2^(σ i+3)-1 := congrArg PNat.val endEq
    have ej : j.val ≤ K.val := le
    rw [tailMem]
    change 2^(σ i+3) ≤ x.val+j.val+(σ i+3) ∧ x.val+j.val < 2^(σ i+3)
    omega
  refine ⟨x,hx,x+j,hy,?_⟩
  simp only [Pi.sub_apply,shift,sub_add_cancel,←add_assoc,endEq]

theorem correlation (n : N) (r : CF N) (k : ℕ) :
    avr behind (fun x => shift r n x * star (test x)) k =
      r (tip k+n)/(behind k).card := by
  unfold avr
  rw [sum_eq_single_of_mem (tip k) (tipMem k)]
  · simp [endpoint k _ (tipMem k),shift]
  intro x hx ne
  simp [endpoint k x hx,ne]

theorem residualCorrelations (hs : StrictMono σ) (hb : cmp (behind ∘ σ) b)
    (eq : plateau=b+r) (n : N) : ip (behind ∘ σ) (shift r n) test 1 := by
  have cv := (tendsto_const_nhds (x:=(1:ℂ))).sub (compactEndpoint hs hb n)
  rw [sub_zero] at cv
  apply cv.congr'
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop n.val)] with i hi
  change 1-b (tip (σ i)+n)/(behind (σ i)).card =
    avr behind (fun x => shift r n x * star (test x)) (σ i)
  have v := congrFun eq (tip (σ i)+n)
  rw [onRight _ _ (by omega),Pi.add_apply] at v
  have p : ((σ i:ℂ)+3) ≠ 0 := by exact_mod_cast (show σ i+3 ≠ 0 by omega)
  rw [correlation,tailCard,Nat.cast_add,Nat.cast_ofNat,←sub_eq_iff_eq_add'.mpr v,sub_div,div_self p]

theorem refute_claim_26 : ¬ Audit.A3226.claim_26 := by
  intro h
  have finite : inL behind plateau :=
    (snZeroEv _ _ (Eventually.of_forall inside)).trans_lt (by simp)
  obtain ⟨D,b,r,⟨σ,hs,rfl⟩,hb,hr,eq,_⟩ := h behind folTail plateau finite
  have small := hr.2 test testBound _ (subSelf _) (fun _ => 1)
    (residualCorrelations hs hb eq) (1/2) (by norm_num)
  have all : {n : N | 1/2 < ‖(1:ℂ)‖}=Set.univ := by ext;norm_num
  rw [all] at small
  have one : (fun i => proportion Set.univ ((behind ∘ σ) i)) = fun _ => (1:ℝ) := by
    funext i
    simp [proportion,tailCard]
    positivity
  unfold Audit.A3226.upper upperD at small
  rw [one,limsup_const] at small
  norm_num at small

end Sub.S8207
