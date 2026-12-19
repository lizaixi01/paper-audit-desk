import Mathlib
import Audit.A3226

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8191

open Audit.A3226 Finset Filter Topology
open scoped Classical ENNReal
variable {a : ℕ → N} {F : W N} {f : CF N}

open MeasureTheory

-- Each prescribed interval of k+1 residues is repeated with period
-- 4^(k+2). The ambient group has a second infinite factor in which
-- both homomorphisms have trivial image.
abbrev per (k : ℕ) : ℕ := 4^(k+2)
def base (k : ℕ) : ℕ := 4^(k+1)
def band (k x : ℕ) := base k < x ∧ x ≤ base k + k + 1
def hits (x : ℕ) := ∃ k, band k (x % per k)

abbrev H := Multiplicative ((k : ℕ) → ZMod (per k))
abbrev K := H × H
def az (t : ℤ) : H := Multiplicative.ofAdd fun k => (t : ZMod (per k))
def rho : MG →* K where
  toFun := fun t => (az t.toAdd,1)
  map_one' := by
    change (az 0,1)=(1,1)
    congr 1
    apply Multiplicative.toAdd.injective
    funext k
    exact Int.cast_zero
  map_mul' := by
    intro a b
    refine Prod.ext ?_ (one_mul (1:H)).symm
    apply Multiplicative.toAdd.injective
    funext k
    exact Int.cast_add a.toAdd b.toAdd

def openPart : Set H := {x | ∃ k, band k (x.toAdd k).val}
def V : Set K := {x | x.2 ≠ 1 ∨ x.1 ∈ openPart}
theorem openV : IsOpen V := by
  have access : IsOpen openPart := by
    rw [show openPart = ⋃ k : ℕ, (fun x : H => x.toAdd k) ⁻¹'
      {y : ZMod (per k) | band k y.val} by ext x;simp [openPart]]
    apply isOpen_iUnion
    intro k
    exact IsOpen.preimage (continuous_apply k) (isOpen_discrete _)
  exact (isClosed_eq continuous_snd continuous_const).isOpen_compl.union
    (access.preimage continuous_fst)

theorem onAxis (n : ℕ) : rho (gz n) ∈ V ↔ hits n := by
  change (1: H) ≠ 1 ∨ (∃ k, band k ((n : ℤ) : ZMod (per k)).val) ↔ _
  simp [hits,ZMod.val_natCast]

theorem perLarge (k : ℕ) : k < per k := by
  have pow : (2:ℕ)^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  rw [per,pow_add]
  have lt := Nat.lt_two_pow_self (n:=k)
  omega

theorem azInjective : Function.Injective (fun n : ℕ => az n) := by
  intro m n eq
  let k := m+n
  have lt : m+n < per k := perLarge k
  have h := congrArg (fun x : H => (x.toAdd k).val) eq
  change ((m:ℤ) : ZMod (per k)).val = ((n:ℤ) : ZMod (per k)).val at h
  simpa only [Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show m < per k by omega),
    Nat.mod_eq_of_lt (show n < per k by omega)] using h

-- Any boundary point of V lies on H × {1}, which has measure
-- zero in H × H. Intersecting with this axis is therefore consequential.
theorem goodV : goodOpen V false := by
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have inf : Infinite H := Infinite.of_injective _ azInjective
  let μ : Measure H := Measure.haar
  have nul : μ {(1:H)} = 0 := by
    by_contra bad
    have huge : μ Set.univ = ∞ := Set.infinite_univ.meas_eq_top
      ⟨_,bad,fun x _ => (Measure.haar_singleton μ x).ge⟩
    exact isCompact_univ.measure_lt_top.ne huge
  have axis : (μ.prod μ) (Set.univ ×ˢ {(1:H)})=0 := by rw [Measure.prod_prod,nul,mul_zero]
  have thin : frontier V ⊆ Set.univ ×ˢ {(1:H)} := by
    rw [openV.frontier_eq]
    exact fun x hx => ⟨trivial,show x.2=1 from by_contra fun ne => hx.2 (Or.inl ne)⟩
  unfold goodOpen
  have eq : borel K = (inferInstance : MeasurableSpace K) := BorelSpace.measurable_eq.symm
  rw [eq]
  refine ⟨openV,⟨rho (gz 5),(onAxis 5).mpr ⟨0,?_⟩⟩,by simp,μ.prod μ,inferInstance,
    measure_mono_null thin axis⟩
  norm_num [band,base,per]

def embedN (x : N) := gz x.val
def BN : Set N := (fun x => rho (embedN x)) ⁻¹' V
def BG : Set MG := rho ⁻¹' V
theorem inN (x : N) : x∈BN ↔ hits x.val := onAxis x.val

theorem bohrN : bohr BN false := by
  let m := TopologicalSpace.metrizableSpaceMetric K
  refine ⟨K,inferInstance,m,inferInstance,inferInstance,fun x => rho (embedN x),V,?_,goodV,rfl⟩
  intro x y
  rw [←map_mul]
  congr 1

theorem bohrG : gBohr BG false :=
  ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,rho,V,goodV,rfl⟩

-- A full period at level n meets at most (k+1) · 4^(n-k)
-- of the residues prescribed at any lower level k.
noncomputable def level (n k : ℕ) := (range (per n)).filter (fun j => band k ((j+1)%per k))
def subtotal (n : ℕ) := ∑ k∈range (n+1), (k+1)*4^(n-k)

theorem splitPer {k n : ℕ} (h : k ≤ n) : per n = 4^(n-k)*per k := by
  rw [per,per,←pow_add]
  congr 1
  omega

theorem levelCard (n k : ℕ) (le : k ≤ n) : (level n k).card ≤ (k+1)*4^(n-k) := by
  let A := Ioc (base k) (base k + k + 1)
  let B := range (4^(n-k))
  have count : (A ×ˢ B).card = (k+1)*4^(n-k) := by
    rw [card_product,Nat.card_Ioc,card_range]
    congr 1
    omega
  rw [←count]
  apply card_le_card_of_injOn (fun j => ((j+1)%per k,(j+1)/per k))
  · intro x hx
    obtain ⟨hx,lo,hi⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by unfold per;positivity),←splitPer le]
    have lt := mem_range.mp hx
    by_contra! bad
    have eq : x+1 = per n := by omega
    rw [eq,splitPer le,Nat.mul_mod_left] at lo
    omega
  · intro a _ b _ eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    have ha := Nat.mod_add_div (a+1) (per k)
    rw [e₁,e₂,Nat.mod_add_div] at ha
    omega

theorem subtotalLe (n : ℕ) : subtotal n + 2^n ≤ 2*4^n := by
  induction n with
  | zero => norm_num [subtotal]
  | succ n ih =>
    have eq : subtotal (n+1) = 4*subtotal n+(n+1+1) := by
      unfold subtotal
      rw [sum_range_succ,mul_sum]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [show n+1-k=n-k+1 by omega,pow_succ]
        ring
      · simp
    rw [eq,pow_succ,pow_succ]
    have := Nat.lt_two_pow_self (n:=n+1)
    rw [pow_succ] at this
    omega

theorem lowCard (n : ℕ) :
    ((range (per n)).filter (fun j => hits (j+1))).card ≤ 2 * 4^n := by
  have sub : (range (per n)).filter (fun j => hits (j+1)) ⊆
      (range (n+1)).biUnion (level n) := by
    intro j hj
    obtain ⟨mem,k,hk⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨k,mem_range.mpr ?_,mem_filter.mpr ⟨mem,hk⟩⟩
    by_contra! l
    have le : per n ≤ base k := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 4) (by omega)
    have m := mem_range.mp mem
    have lt := hk.1
    have b := Nat.mod_le (j+1) (per k)
    omega
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun k h => levelCard n k (Nat.le_of_lt_succ (mem_range.mp h))).trans
      ((Nat.le_add_right (subtotal n) _).trans (subtotalLe n))))

-- Alternate long intervals entirely in the chosen residues with
-- ordinary prefixes. Both windows are genuine Følner sequences.
def start (i : ℕ) := if Even i then base i else 0
def slot (i j : ℕ) := plu (start i+j)
def windows : W N := fun i => (range (i+1)).image (slot i)
def groupWindows : W MG := fun i => (windows i).image embedN

theorem slotInj (i : ℕ) : Function.Injective (slot i) := by
  intro j k eq
  have h : start i+j+1 = start i+k+1 := congrArg PNat.val eq
  omega

theorem windowsFol : fol windows := by
  have eq : windows = fun i => (Ico (start i) (start i+i+1)).image plu := by
    funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have le := mem_range.mp hj
      exact mem_image.mpr ⟨start i+j,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨lo,hi⟩ := mem_Ico.mp hj
      refine mem_image.mpr ⟨j-start i,mem_range.mpr (by omega),?_⟩
      unfold slot
      rw [Nat.add_sub_of_le lo]
  rw [eq]
  apply Audit.A3226.prove_claim_51 start (fun i => start i+i+1) (by intro i;omega)
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  omega

theorem groupWindowsFol : folG groupWindows := by
  let u := fun i => (start i : ℤ)+1
  have eq : groupWindows = block50 u := by
    funext i
    ext x
    unfold groupWindows windows block50
    rw [gsegMem,image_image,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have le := mem_range.mp hj
      change (start i : ℤ)+1 ≤ ((start i+j+1:ℕ):ℤ) ∧
        ((start i+j+1:ℕ):ℤ) < (start i : ℤ)+1+i+1
      omega
    · rintro ⟨lo,hi⟩
      unfold u at *
      refine ⟨(x.toAdd-start i-1).toNat,mem_range.mpr (by omega),?_⟩
      apply Multiplicative.toAdd.injective
      change ((start i+(x.toAdd-start i-1).toNat+1:ℕ):ℤ)=x.toAdd
      omega
  rw [eq]
  exact fol50 u

theorem densityFormula (i : ℕ) :
    dens windows BN i =
    (((range (i+1)).filter (fun j => hits (start i+j+1))).card:ℝ) / (i+1:ℕ) := by
  unfold Audit.A3226.dens windows
  rw [filter_image,card_image_of_injective _ (slotInj i),card_image_of_injective _ (slotInj i),card_range]
  congr 3
  exact filter_congr (fun j _ => inN (slot i j))

theorem densityGroup : dens groupWindows BG = dens windows BN := by
  have inj : Function.Injective embedN := by
    intro x y eq
    have h : (x.val:ℤ)=y.val := congrArg Multiplicative.toAdd eq
    exact PNat.coe_injective (by exact_mod_cast h)
  funext i
  unfold Audit.A3226.dens groupWindows
  rw [filter_image,card_image_of_injective _ inj,card_image_of_injective _ inj]
  rfl

theorem high (n : ℕ) : dens windows BN (2*n) = 1 := by
  rw [densityFormula,filter_eq_self.mpr,card_range,div_self]
  · positivity
  intro j hj
  have h : start (2*n) = base (2*n) := ite_eq_left (even_two_mul n)
  rw [h]
  have e := mem_range.mp hj
  have size : 2*n < base (2*n) := by
    have a := Nat.lt_two_pow_self (n:=2*n)
    have b := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 4) (2*n)
    rw [base,pow_succ]
    omega
  have eq : per (2*n) = base (2*n)*4 := pow_succ _ _
  refine ⟨2*n,?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,by omega⟩

theorem low (n : ℕ) : dens windows BN (per n-1) ≤ 1/8 := by
  have hs : per n-1+1 = per n := by have := perLarge n;omega
  have odd : ¬Even (per n-1) := by
    rw [Nat.even_iff,per,pow_add]
    have h : 0 < (4:ℕ)^n := by positivity
    omega
  rw [densityFormula,hs,start,ite_eq_right odd]
  simp only [zero_add]
  rw [div_le_div_iff₀ (by unfold per;positivity) (by norm_num)]
  have le : (((range (per n)).filter (fun j => hits (j+1))).card:ℝ) ≤ 2*4^n := by
    exact_mod_cast lowCard n
  refine (mul_le_mul_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [per,pow_add]
  push_cast
  ring

theorem notConvergent (d : ℝ) : ¬ hasD windows BN d := by
  intro h
  have hd : 1 ≤ d := by
    by_contra! p
    obtain ⟨n,hn⟩ := eventually_atTop.mp (Tendsto.eventually_lt_const p h)
    exact (hn (2*n) (by omega)).ne (high n)
  have lt : 1/8 < d := by linarith
  obtain ⟨n,hn⟩ := eventually_atTop.mp (Tendsto.eventually_const_lt lt h)
  exact (low n).not_gt (hn _ (show n ≤ per n-1 by have := perLarge n;omega))

theorem refute_claim_36 : ¬ Audit.A3226.claim_36 := by
  intro h
  have nonempty : BN.Nonempty := ⟨5,(inN 5).mpr ⟨0,by norm_num [band,base,per]⟩⟩
  obtain ⟨d,hd,_⟩ := (h BN nonempty bohrN windows windowsFol).2
  exact notConvergent d hd

theorem refute_claim_73 : ¬ Audit.A3226.claim_73 := by
  intro h
  have nonempty : BG.Nonempty :=
    ⟨gz 5,(onAxis 5).mpr ⟨0,by norm_num [band,base,per]⟩⟩
  obtain ⟨d,hd,_⟩ := ((h MG groupWindows groupWindowsFol).2 BG nonempty bohrG).2
  apply notConvergent d
  unfold hasD at *
  rwa [densityGroup] at hd

end Sub.S8191
