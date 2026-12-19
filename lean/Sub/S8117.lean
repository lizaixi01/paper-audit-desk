import Mathlib
import Audit.A7280

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8117

open Audit.A7280

open Polynomial Finset Filter Topology

variable {c d : ℕ → ℤ} {k p : ℕ}

theorem squareCriterion (x : ℤ) :
    Squarefree x ↔ ∀ p : Nat.Primes, ¬ ((p.val:ℤ)^2 ∣ x) := by
  rw [← Int.squarefree_natAbs,Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p
    rw [← Nat.cast_pow,Int.natCast_dvd,sq]
    exact h _ p.property
  · intro h p hp
    have he := h ⟨p,hp⟩
    change ¬(p:ℤ)^2 ∣ x at he
    rwa [← Nat.cast_pow,Int.natCast_dvd,sq] at he

theorem separatedFactors (ha : Squarefree (linProdPoly c d k)) {i j : ℕ}
    (hi : i ∈ range k) (hj : j ∈ range k) (hne : j ≠ i) (hn : c i ≠ 0) :
    c i*d j-c j*d i ≠ 0 := by
  let f (a : ℕ) := C (c a)*X+C (d a)
  have hs : Squarefree (f i * ∏ a ∈ (range k).erase i, f a) := by
    rw [mul_prod_erase _ _ hi]; exact ha
  have hr : IsRelPrime (f i) (f j) := by
    have hm := IsRelPrime.of_squarefree_mul hs
    intro z hzi hzj
    exact hm hzi (hzj.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hne,hj⟩)))
  intro hh
  have he : f j * C (c i) = f i * C (c j) := by
    have h := congrArg C (sub_eq_zero.mp hh)
    rw [map_mul,map_mul] at h
    unfold f
    rw [add_mul,add_mul,mul_comm (C (d j)),h]
    ring
  have hd := hr.dvd_of_dvd_mul_left (show f i ∣ f j * C (c i) by rw [he]; exact dvd_mul_right _ _)
  have h := natDegree_le_of_dvd hd (C_ne_zero.mpr hn)
  rw [natDegree_C] at h
  change (C (c i)*X+C (d i)).natDegree ≤ 0 at h
  rw [natDegree_linear hn] at h
  omega

def coeffBound (c d : ℕ → ℤ) (k : ℕ) : ℕ :=
  1 + (range k).sup (fun i => (c i).natAbs + (d i).natAbs)

theorem coeffBounds {i : ℕ} (hi : i ∈ range k) :
    (c i).natAbs ≤ coeffBound c d k ∧ (d i).natAbs ≤ coeffBound c d k := by
  have h := Finset.le_sup (f:=fun j => (c j).natAbs+(d j).natAbs) hi
  unfold coeffBound
  omega

-- Beyond a fixed cutoff the prime can meet just one linear factor.
theorem isolatedFactor (ha : Squarefree (linProdPoly c d k)) (hp : p.Prime)
    (hb : coeffBound c d k + 2*coeffBound c d k^2 < p)
    (x : ℤ) (hx : (p:ℤ)^2 ∣ linProd c d k x) :
    ∃ i ∈ range k, c i ≠ 0 ∧ (p:ℤ)^2 ∣ c i*x+d i := by
  let f (i : ℕ) := c i*x+d i
  let W := coeffBound c d k
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨i,hi,hp'⟩ := (prime.dvd_finsetProd_iff f (S:=range k)).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hx)
  have hc : c i ≠ 0 := by
    intro hz
    have hd : d i ≠ 0 := by
      intro h
      exact ha.ne_zero (prod_eq_zero hi (by simp [hz,h]))
    have ht : (p:ℤ) ∣ d i := by simpa [f,hz] using hp'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp ht)
    have := (coeffBounds (c:=c) (d:=d) hi).2
    omega
  have hf : ¬(p:ℤ) ∣ ∏ a ∈ (range k).erase i, f a := by
    intro h
    obtain ⟨j,hj,hj'⟩ := (prime.dvd_finsetProd_iff f).mp h
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have ht : (p:ℤ) ∣ c i*d j-c j*d i := by
      rw [show c i*d j-c j*d i = c i*f j-c j*f i by unfold f; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hj' _) (dvd_mul_of_dvd_right hp' _)
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (separatedFactors ha hi hj hne hc))
      (Int.natCast_dvd.mp ht)
    obtain ⟨h₁,h₂⟩ := coeffBounds (c:=c) (d:=d) hi
    obtain ⟨h₃,h₄⟩ := coeffBounds (c:=c) (d:=d) hj
    have hu := Int.natAbs_add_le (c i*d j) (-(c j*d i))
    rw [← sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul] at hu
    nlinarith only [hl,hu,Nat.mul_le_mul h₁ h₄,Nat.mul_le_mul h₃ h₂,hb,Nat.zero_le W]
  refine ⟨i,hi,hc,prime.pow_dvd_of_dvd_mul_right 2 hf ?_⟩
  change (p:ℤ)^2 ∣ f i * _
  rw [mul_prod_erase _ _ hi]
  exact hx

open scoped Classical

def box (N : ℕ) := Finset.Icc (-(N:ℤ)) (N:ℤ)

theorem boxCard (N : ℕ) : (box N).card = 2*N+1 := by
  rw [box,Int.card_Icc]; omega

noncomputable def rootsAt (c d : ℕ → ℤ) (N i : ℕ) :=
  (box N).filter fun x => c i ≠ 0 ∧ c i*x + d i = 0

noncomputable def largeAt (c d : ℕ → ℤ) (N p i : ℕ) :=
  (box N).filter fun x => c i ≠ 0 ∧ c i*x + d i ≠ 0 ∧ (p:ℤ)^2 ∣ c i*x+d i

theorem rootsBound (c d : ℕ → ℤ) (N k : ℕ) :
    ((range k).biUnion (rootsAt c d N)).card ≤ k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range k, 1 := by
      apply sum_le_sum
      intro i _
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨_,hn,hx⟩ := mem_filter.mp hx
      obtain ⟨_,_,hy⟩ := mem_filter.mp hy
      exact mul_left_cancel₀ hn (add_right_cancel (hx.trans hy.symm))
    _ = _ := by simp

-- A nonzero value divisible by p² determines a nonzero quotient
-- in a short symmetric interval, with no rounding loss per prime.
theorem largeBound (c d : ℕ → ℤ) (N : ℕ) (hp : 0 < p) {i : ℕ} (hi : i ∈ range k) :
    (largeAt c d N p i).card ≤ 2 * (coeffBound c d k * (2*N+1) / p^2) := by
  let W := coeffBound c d k
  let Q := W * (2*N+1) / p^2
  have hcard : ((box Q).erase 0).card = 2*Q := by
    rw [card_erase_of_mem (by simp [box]),boxCard]; omega
  rw [← show ((box Q).erase 0).card = 2 * (coeffBound c d k * (2*N+1) / p^2) from hcard]
  let f (x : ℤ) := (c i*x+d i)/(p:ℤ)^2
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx,_,hn,hd⟩ := mem_filter.mp hx
    have he : f x * (p:ℤ)^2 = c i*x+d i := Int.ediv_mul_cancel hd
    have hx' : x.natAbs ≤ N := by rw [box,mem_Icc] at hx; omega
    obtain ⟨ha,hb⟩ := coeffBounds (c:=c) (d:=d) hi
    have hf : (f x).natAbs ≤ Q := by
      unfold Q
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hu := Int.natAbs_add_le (c i*x) (d i)
      rw [← he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at hu
      unfold W
      nlinarith only [hu,hb,Nat.mul_le_mul ha hx',Nat.zero_le (coeffBound c d k*N)]
    exact mem_erase.mpr ⟨fun h => hn (by rw [← he,h,zero_mul]),mem_Icc.mpr (by omega)⟩
  · intro x hx y hy h
    obtain ⟨_,hn,_,hx⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,hy⟩ := mem_filter.mp hy
    have he := congrArg (fun z => z * (p:ℤ)^2) h
    change f x * (p:ℤ)^2 = f y * (p:ℤ)^2 at he
    unfold f at he
    rw [Int.ediv_mul_cancel hx,Int.ediv_mul_cancel hy] at he
    exact mul_left_cancel₀ hn (add_right_cancel he)

noncomputable def errorRate (c d : ℕ → ℤ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  (2*k*coeffBound c d k:ℝ)/(p.val:ℝ)^2

theorem largeRate (c d : ℕ → ℤ) (N k : ℕ) (p : Nat.Primes) :
    (((range k).biUnion (largeAt c d N p.val)).card:ℝ) ≤ errorRate c d k p * (2*N+1) := by
  have h : ((range k).biUnion (largeAt c d N p.val)).card ≤
      k * (2*(coeffBound c d k * (2*N+1)/p.val^2)) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun i hi => largeBound c d N p.property.pos hi)).trans
    rw [sum_const,smul_eq_mul,card_range]
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le
    (Nat.cast_nonneg 2)) (Nat.cast_nonneg k)).trans
  unfold errorRate
  push_cast
  exact le_of_eq (by ring)

theorem sparseTail (ha : Squarefree (linProdPoly c d k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Nat.Primes, ∀ (N : ℕ) (B : Finset ℤ), B ⊆ box N →
    (∀ x ∈ B, ∃ p : Nat.Primes, p ∉ S ∧ (p.val:ℤ)^2 ∣ linProd c d k x) →
    (B.card:ℝ) ≤ k + ε*(2*N+1) := by
  have hs : Summable (errorRate c d k) := by
    have h : Summable (fun p : Nat.Primes => (1:ℝ)/(p.val:ℝ)^2) := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => p.val))
    exact (h.mul_left (2*k*coeffBound c d k:ℝ)).congr fun p => by simp only [errorRate,mul_one_div]
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs _ hε
  let W := coeffBound c d k
  let E : Finset Nat.Primes := (range (W+2*W^2+1)).subtype Nat.Prime
  refine ⟨S ∪ E,?_⟩
  intro N B hB hm
  choose q hq using fun x : B => hm x.val x.property
  let T := B.attach.image q
  have ht (p) (hp : p ∈ T) : p ∉ S ∪ E := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact (hq x).1
  have he : (∑ p ∈ T, errorRate c d k p) ≤ ε := by
    have hdis : Disjoint T S := disjoint_left.mpr fun _ h h' => ht _ h (mem_union_left _ h')
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hS T hdis).le)
  let Z := (range k).biUnion (rootsAt c d N)
  let L (p : Nat.Primes) := (range k).biUnion (largeAt c d N p.val)
  have hsub : B ⊆ Z ∪ T.biUnion L := by
    intro x hx
    let y : B := ⟨x,hx⟩
    have hy : q y ∈ T := mem_image_of_mem _ (mem_attach _ y)
    have hne : q y ∉ E := fun h => ht _ hy (mem_union_right _ h)
    have hlt : W+2*W^2 < (q y).val := by
      by_contra! hl
      apply hne
      exact Finset.mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le hl))
    obtain ⟨i,hi,hc,hd⟩ := isolatedFactor ha (q y).property hlt x (hq y).2
    by_cases hz : c i*x+d i = 0
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hB hx,hc,hz⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,hy,mem_biUnion.mpr
      ⟨i,hi,mem_filter.mpr ⟨hB hx,hc,hz,hd⟩⟩⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (rootsBound c d N k) card_biUnion_le))
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add_right
  apply (sum_le_sum (fun p _ => largeRate c d N k p)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

def avoid (c d : ℕ → ℤ) (k : ℕ) (S : Finset Nat.Primes) (x : ℤ) :=
  ∀ p ∈ S, ¬(p.val:ℤ)^2 ∣ linProd c d k x

def localOK (c d : ℕ → ℤ) (k : ℕ) (p : Nat.Primes) (x : ZMod (p.val^2)) : Prop :=
  ∏ i ∈ range k, ((c i:ZMod (p.val^2))*x + d i) ≠ 0

theorem localInt (c d : ℕ → ℤ) (k : ℕ) (p : Nat.Primes) (x : ℤ) :
    localOK c d k p (x:ZMod (p.val^2)) ↔ ¬ (p.val:ℤ)^2 ∣ linProd c d k x := by
  rw [← Nat.cast_pow,← CharP.intCast_eq_zero_iff (ZMod (p.val^2))]
  simp only [localOK,linProd,Int.cast_prod,Int.cast_add,Int.cast_mul,ne_eq]

theorem blockCard {m : ℕ} [NeZero m] (A : ZMod m → Prop) (z : ZMod m) :
    ((range m).filter (fun i : ℕ => A (z+i))).card = Nat.card {x // A x} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply card_bij (fun (i : ℕ) _ => z + (i:ZMod m))
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi j hj he
    have ht := congrArg ZMod.val (add_left_cancel he)
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at ht
  · intro x hx
    have h : z + (((x-z).val:ℕ):ZMod m) = x := by rw [ZMod.natCast_zmod_val,add_sub_cancel]
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),by rw [h]; exact (mem_filter.mp hx).2⟩,h⟩

theorem localRatio (c d : ℕ → ℤ) (k : ℕ) (p : Nat.Primes) :
    ap c d k p.val = (Nat.card {x // localOK c d k p x}:ℝ) / ((p.val^2:ℕ):ℝ) := by
  have : NeZero (p.val^2) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  rw [ap,← blockCard (localOK c d k p) 0,Nat.cast_pow]
  congr 2
  apply congrArg Finset.card
  exact filter_congr fun i _ => by
    simpa only [zero_add,Int.cast_natCast] using (localInt c d k p (i:ℤ)).symm

theorem finiteModel (c d : ℕ → ℤ) (k : ℕ) (S : Finset Nat.Primes) :
    ∃ (m : ℕ) (A : ZMod m → Prop), 0 < m ∧
      (∀ x : ℤ, A x ↔ avoid c d k S x) ∧
      (∏ p ∈ S, ap c d k p.val) = (Nat.card {x // A x}:ℝ)/m := by
  let f (i : S) := i.val.val^2
  have hf (i : S) : 0 < f i := pow_pos i.val.property.pos _
  have hp : Pairwise (Function.onFun Nat.Coprime f) := by
    intro i j h
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes i.val.property j.val.property).mpr
      (fun e => h (Subtype.ext (Subtype.ext e))))
  let M := ∏ i, f i
  let e := ZMod.prodEquivPi f hp
  let A (x : ZMod M) := ∀ i : S, localOK c d k i.val (e x i)
  refine ⟨M,A,Finset.prod_pos (fun i _ => hf i),?_,?_⟩
  · intro x
    have he (i : S) : localOK c d k i.val (e x i) ↔ ¬(i.val.val:ℤ)^2 ∣ linProd c d k x := by
      rw [show e x i = (x:ZMod (f i)) by rw [map_intCast]; rfl,localInt]
    exact ⟨fun h p hp => (he ⟨p,hp⟩).mp (h _),fun h i => (he i).mpr (h _ i.property)⟩
  · have (i : S) : NeZero (f i) := ⟨(hf i).ne'⟩
    let a (i : S) (x : ZMod (f i)) := localOK c d k i.val x
    let E : {x // A x} ≃ (∀ i : S, {x // a i x}) :=
      (e.toEquiv.subtypeEquiv (q:=fun v => ∀ i, a i (v i)) (fun _ => Iff.rfl)).trans
        Equiv.subtypePiEquivPi
    rw [Nat.card_congr E,Nat.card_pi,Nat.cast_prod,← prod_coe_sort]
    unfold M
    rw [Nat.cast_prod,← prod_div_distrib]
    exact prod_congr rfl fun i _ => localRatio c d k i.val

noncomputable def localProd (c d : ℕ → ℤ) (k : ℕ) (S : Finset Nat.Primes) :=
  ∏ p ∈ S, ap c d k p.val

noncomputable def sieveCount (c d : ℕ → ℤ) (k : ℕ) (S : Finset Nat.Primes) (N : ℕ) :=
  ((box N).filter (avoid c d k S)).card

theorem countBound {m : ℕ} [NeZero m] (A : ZMod m → Prop) (z : ZMod m) (n : ℕ) :
    |(∑ i ∈ range n, if A (z + (i:ℕ)) then (1:ℝ) else 0) -
      n * ((Nat.card {x // A x}:ℝ)/m)| ≤ m := by
  have h₀ : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  let C : ℝ := Nat.card {x // A x}
  have hlo : 0 ≤ C := Nat.cast_nonneg _
  have hhi : C ≤ m := by
    unfold C
    rw [← blockCard A z]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · rw [sum_boole]
      have h₁ : (((range n).filter (fun i : ℕ => A (z+i))).card:ℝ) ≤ n :=
        Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
      have h₂ : (n:ℝ) ≤ m := by exact_mod_cast hn.le
      have h₃ : (n:ℝ)*(C/m) ≤ m := by
        rw [← mul_div_assoc,div_le_iff₀ h₀]
        exact mul_le_mul h₂ hhi hlo h₀.le
      have h₄ : 0 ≤ n*(C/m) := by positivity
      apply abs_le.mpr
      have h₅ := Nat.cast_nonneg (α:=ℝ) ((range n).filter (fun i : ℕ => A (z+i))).card
      unfold C at *
      constructor <;> linarith
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
    have h' := ih l (by have := NeZero.pos m; omega)
    rw [hl,sum_range_add,Nat.cast_add,add_mul,mul_div_cancel₀ _ h₀.ne']
    simp only [Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [sum_boole,blockCard,add_sub_add_left_eq_sub]
    exact h'

theorem boxRange {S : Finset Nat.Primes} (N : ℕ) {m : ℕ} [NeZero m] (A : ZMod m → Prop)
    (h : ∀ x : ℤ, A x ↔ avoid c d k S x) :
    (sieveCount c d k S N:ℝ) =
    ∑ i ∈ range (2*N+1), if A (((-(N:ℤ):ℤ):ZMod m) + ((i:ℕ):ZMod m)) then (1:ℝ) else 0 := by
  rw [sieveCount,sum_boole]
  apply congrArg Nat.cast
  symm
  apply card_bij (fun (i : ℕ) _ => -(N:ℤ)+i)
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),(h _).mp (by
      rw [Int.cast_add,Int.cast_natCast];exact ha)⟩
  · intro i _ j _ he
    omega
  · intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    rw [box,mem_Icc] at hx
    let i := (x+N).toNat
    have hi : -(N:ℤ)+i=x := by unfold i;omega
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by unfold i;omega),?_⟩,hi⟩
    have he := (h x).mpr ha
    rw [← hi,Int.cast_add,Int.cast_natCast] at he
    exact he

theorem denomTendsto : Tendsto (fun N : ℕ => (2*N+1:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem finiteDensity (c d : ℕ → ℤ) (k : ℕ) (S : Finset Nat.Primes) :
    Tendsto (fun N : ℕ => (sieveCount c d k S N:ℝ)/(2*N+1)) atTop (𝓝 (localProd c d k S)) := by
  obtain ⟨m,A,hm,h,hP⟩ := finiteModel c d k S
  have : NeZero m := ⟨hm.ne'⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (m:ℝ)/(2*n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop denomTendsto
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hn
  refine lt_of_le_of_lt ?_ hn
  have h₀ : 0 < (2*N+1:ℝ) := by positivity
  rw [Real.dist_eq,localProd,hP,boxRange N A h,div_sub' h₀.ne',abs_div,abs_of_pos h₀]
  apply div_le_div_of_nonneg_right _ h₀.le
  have hh := countBound A ((-(N:ℤ):ℤ):ZMod m) (2*N+1)
  push_cast at hh
  simpa only [Int.cast_neg,Int.cast_natCast] using hh

theorem productOrder (c d : ℕ → ℤ) (k : ℕ) : Antitone (localProd c d k) := by
  intro S T h
  apply le_of_tendsto_of_tendsto (finiteDensity c d k T) (finiteDensity c d k S)
  filter_upwards with N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun p hp => ha p (h hp)⟩

theorem productLimit (c d : ℕ → ℤ) (k : ℕ) :
    HasProd (fun p : Nat.Primes => ap c d k p.val) (⨅ S, localProd c d k S) := by
  have h : BddBelow (Set.range (localProd c d k)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨S,rfl⟩
    apply prod_nonneg
    intro p _
    unfold ap
    positivity
  exact tendsto_atTop_ciInf (productOrder c d k) h

theorem productPositive (ha : Squarefree (linProdPoly c d k))
    (hp : ∀ p : ℕ, p.Prime → 0 < ap c d k p) :
    0 < ∏' p : Nat.Primes, ap c d k p.val := by
  obtain ⟨S,hS⟩ := sparseTail ha (by norm_num : (0:ℝ) < 1/2)
  have hlow (T : Finset Nat.Primes) (hd : Disjoint T S) : 1/2 ≤ localProd c d k T := by
    have h₁ : Tendsto (fun N : ℕ => (1:ℝ)/2-k/(2*N+1)) atTop (𝓝 (1/2)) := by
      have h₀ : Tendsto (fun N : ℕ => (k:ℝ)/(2*N+1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop denomTendsto
      simpa using (tendsto_const_nhds (x:=(1:ℝ)/2)).sub h₀
    apply le_of_tendsto_of_tendsto h₁ (finiteDensity c d k T)
    filter_upwards with N
    let B := (box N).filter (fun x => ¬avoid c d k T x)
    have hh := hS N B (filter_subset _ _) (by
      intro x hx
      have hn := (mem_filter.mp hx).2
      unfold avoid at hn
      push Not at hn
      obtain ⟨p,hp,hx⟩ := hn
      exact ⟨p,disjoint_left.mp hd hp,hx⟩)
    have hcard : sieveCount c d k T N + B.card = 2*N+1 :=
      (card_filter_add_card_filter_not (s:=box N) (avoid c d k T)).trans (boxCard N)
    have he := congrArg (Nat.cast : ℕ → ℝ) hcard
    push_cast at he
    have hd' : 0 < (2*N+1:ℝ) := by positivity
    rw [sub_div' (ne_of_gt hd'),div_le_div_iff_of_pos_right hd']
    linarith
  have hpos : 0 < localProd c d k S := prod_pos (fun p _ => hp _ p.property)
  rw [(productLimit c d k).tprod_eq]
  apply lt_of_lt_of_le (show 0 < (1/2)*localProd c d k S by positivity)
  apply le_ciInf
  intro T
  apply le_trans _ (productOrder c d k (subset_union_left (s₁:=T) (s₂:=S)))
  have hmul : localProd c d k ((T ∪ S) \ S) * localProd c d k S = localProd c d k (T ∪ S) :=
    prod_sdiff subset_union_right
  rw [← hmul]
  exact mul_le_mul_of_nonneg_right (hlow _ sdiff_disjoint) hpos.le

theorem finiteError (ha : Squarefree (linProdPoly c d k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Nat.Primes, ∀ T ⊇ S, ∀ N : ℕ,
    (sqfreeCount c d k N:ℝ) ≤ sieveCount c d k T N ∧
    (sieveCount c d k T N:ℝ) ≤ sqfreeCount c d k N + (k + ε*(2*N+1)) := by
  obtain ⟨S,hS⟩ := sparseTail ha hε
  refine ⟨S,?_⟩
  intro T ht N
  let G := (box N).filter (avoid c d k T)
  let A := (box N).filter (fun x => Squarefree (linProd c d k x))
  have hs : A ⊆ G := by
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun p _ => (squareCriterion _).mp hg p⟩
  have hu := hS N (G \ A) (sdiff_subset.trans (filter_subset _ _)) (by
    intro x hx
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hg
    have hns : ¬ Squarefree (linProd c d k x) := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [squareCriterion] at hns
    push Not at hns
    obtain ⟨p,hp⟩ := hns
    exact ⟨p,fun hp' => hg p (ht hp') hp,hp⟩)
  have hh : G.card = A.card + (G \ A).card := by
    rw [card_sdiff_of_subset hs,Nat.add_sub_of_le (card_le_card hs)]
  refine ⟨Nat.cast_le.mpr (card_le_card hs),?_⟩
  change (G.card:ℝ) ≤ A.card + _
  rw [hh,Nat.cast_add]
  exact add_le_add_right hu _

theorem prove_claim_5 : Audit.A7280.claim_5 := by
  intro _ c d k _ ha hp
  refine ⟨?_,productPositive ha hp⟩
  let P := ∏' p : Nat.Primes, ap c d k p.val
  have hP : Tendsto (localProd c d k) atTop (𝓝 P) := (productLimit c d k).multipliable.hasProd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ : 0 < ε/4 := by positivity
  obtain ⟨S,hS⟩ := finiteError ha h₀
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop S).and ((Metric.tendsto_nhds.mp hP) _ h₀)).exists
  have h₁ : Tendsto (fun N : ℕ => (k:ℝ)/(2*N+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop denomTendsto
  filter_upwards [h₁.eventually (gt_mem_nhds h₀),
    (Metric.tendsto_nhds.mp (finiteDensity c d k T)) _ h₀] with N hk hN
  obtain ⟨hs,hb⟩ := hS T hT N
  have hd : 0 < (2*N+1:ℝ) := by positivity
  have hu := div_le_div_of_nonneg_right hs hd.le
  have hl := div_le_div_of_nonneg_right hb hd.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hd.ne'] at hl
  rw [Real.dist_eq,abs_lt] at ht hN ⊢
  change -(ε) < (sqfreeCount c d k N:ℝ)/(2*N+1) - P ∧ _ - P < ε
  constructor <;> linarith

end Sub.S8117
