import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10645

def paritySpace (b r α : ℕ) (K : Type) [Field K] :
    Submodule K ((Fin b × Fin (r + 1)) → Fin α → K) where
  carrier := {v | ∀ i, ∑ j, v (i, j) = 0}
  zero_mem' := by
    intro i
    simp
  add_mem' := by
    intro v w hv hw i
    change ∑ j, (v (i, j) + w (i, j)) = 0
    rw [Finset.sum_add_distrib, hv i, hw i, add_zero]
  smul_mem' := by
    intro c v hv i
    let f := DistribSMul.toAddMonoidHom (Fin α → K) c
    change ∑ j, f (v (i, j)) = 0
    rw [← map_sum, hv i, map_zero]

theorem paritySurj {b r α : ℕ} {K : Type} [Field K]
    (s : Finset (Fin b × Fin (r + 1))) (hs : ∀ i, ∃ j, (i, j) ∉ s) :
    Function.Surjective (fun v : paritySpace b r α K => fun u : ↥s => v.val u.val) := by
  intro y
  let gap := fun i => Classical.choose (hs i)
  let g (u : Fin b × Fin (r + 1)) : Fin α → K := if h : u ∈ s then y ⟨u, h⟩ else 0
  let v (u : Fin b × Fin (r + 1)) : Fin α → K :=
    g u - if u.2 = gap u.1 then ∑ j, g (u.1, j) else 0
  refine ⟨⟨v, ?_⟩, ?_⟩
  · intro i
    simp [v, Finset.sum_sub_distrib]
  · funext u
    have h : u.val.2 ≠ gap u.val.1 := by
      intro he
      apply Classical.choose_spec (hs u.val.1)
      change (u.val.1, gap u.val.1) ∈ s
      rw [← he]
      exact u.property
    change v u.val = y u
    simp [v, h, g, u.property]

theorem parityRepair {b r α : ℕ} {K : Type} [Field K]
    (u : Fin b × Fin (r + 1)) :
    ∃ D : Finset (Fin b × Fin (r + 1)), D.card = r ∧ u ∉ D ∧
      ∃ recover : (↥D → Fin α → K) → Fin α → K,
        ∀ v : paritySpace b r α K, recover (fun w => v.val w.val) = v.val u := by
  let e : Fin (r + 1) ↪ Fin b × Fin (r + 1) :=
    ⟨fun j => (u.1, j), fun _ _ h => congrArg Prod.snd h⟩
  let D := (Finset.univ.erase u.2).map e
  refine ⟨D, ?_, ?_, fun y => -∑ w, y w, ?_⟩
  · simp [D, Finset.card_erase_of_mem]
  · intro hu
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hu
    exact (Finset.mem_erase.mp hj).1 (congrArg Prod.snd hj')
  · intro v
    change -(∑ w : ↥D, v.val w.val) = v.val u
    rw [Finset.sum_coe_sort D v.val, Finset.sum_map]
    apply neg_eq_of_add_eq_zero_right
    exact (Finset.sum_erase_add Finset.univ (fun j => v.val (u.1, j))
      (Finset.mem_univ u.2)).trans (v.property u.1)

theorem chooseIndependent {K V I : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype I] (W : I → Type)
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] (p : ∀ i, V →ₗ[K] W i) (M : ℕ)
    (hs : ∀ i, Function.Surjective (p i)) (hd : ∀ i, M ≤ Module.finrank K (W i))
    (hq : Fintype.card I < Fintype.card K) :
    ∃ e : (Fin M → K) →ₗ[K] V, ∀ i, Function.Injective ((p i).comp e) := by
  classical
  have build : ∀ n : ℕ, n ≤ M → ∃ v : Fin n → V, ∀ i, LinearIndependent K (p i ∘ v) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun _ => linearIndependent_empty_type⟩
    | succ n ih =>
      intro hn
      obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn)
      -- For each projection, exclude the preimage of the span already chosen.
      let bad (i : I) := (Submodule.span K (Set.range (p i ∘ v))).comap (p i)
      have hproper : ∀ i, bad i ≠ ⊤ := by
        intro i
        have hdim : Module.finrank K (Submodule.span K (Set.range (p i ∘ v))) ≤ n := by
          refine (finrank_span_le_card _).trans ?_
          rw [Set.toFinset_card]
          simpa only [Fintype.card_fin] using Fintype.card_range_le (p i ∘ v)
        have hlt := Submodule.lt_top_of_finrank_lt_finrank
          (hdim.trans_lt (lt_of_lt_of_le (Nat.lt_of_succ_le hn) (hd i)))
        intro h
        exact hlt.ne (Submodule.comap_injective_of_surjective (hs i)
          (h.trans (Submodule.comap_top (p i)).symm))
      obtain ⟨x, _, hx⟩ := Set.exists_of_ssubset
        (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ bad hproper (by
          rwa [Finset.card_univ, ENat.card_eq_coe_fintype_card, ENat.natCast_lt_natCast]))
      refine ⟨Fin.cons x v, fun i => ?_⟩
      rw [Fin.comp_cons]
      apply (hv i).finCons
      intro h
      exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, h⟩⟩)
  obtain ⟨v, hv⟩ := build M le_rfl
  refine ⟨Fintype.linearCombination K v, fun i => ?_⟩
  have hcomp : (p i).comp (Fintype.linearCombination K v) =
      Fintype.linearCombination K (p i ∘ v) := by
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul,
      Function.comp_apply]
  rw [hcomp]
  exact (hv i).fintypeLinearCombination_injective

open Finset in
theorem smallPartial {b r k : ℕ} (hr : 0 < r) (hk : k + k / r < b * (r + 1)) :
    ∃ s u : Finset (Fin b × Fin (r + 1)), s.card = k + k / r ∧ u.card = k ∧
      ∀ p ∈ s, p ∈ u ∨ ∀ j, j ≠ p.2 → (p.1, j) ∈ u := by
  have hdata : k / r * r + k % r = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have htotal : k / r * (r + 1) + k % r = k + k / r := by
    rw [Nat.mul_succ, Nat.add_right_comm, hdata]
  have hg : k / r < b :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (htotal.trans_lt hk))
  let g : Fin b := ⟨k / r, hg⟩
  let q : Fin (r + 1) := ⟨k % r, Nat.lt_succ_of_lt (Nat.mod_lt k hr)⟩
  -- Both sets share the same incomplete group.
  let blocks (t : Finset (Fin (r + 1))) :=
    (Iio g ×ˢ t) ∪ (({g} : Finset (Fin b)) ×ˢ Iio q)
  have count (t : Finset (Fin (r + 1))) : (blocks t).card = k / r * t.card + k % r := by
    have hd : Disjoint (Iio g) ({g} : Finset (Fin b)) :=
      disjoint_singleton_right.mpr notMem_Iio_self
    unfold blocks
    rw [card_union_of_disjoint (disjoint_product.mpr (.inl hd)), card_product, card_product,
      Fin.card_Iio, card_singleton, Fin.card_Iio, Nat.one_mul]
  refine ⟨blocks (Iic (Fin.last r)), blocks (Iio (Fin.last r)), ?_, ?_, ?_⟩
  · rw [count, Fin.card_Iic, Fin.val_last, htotal]
  · rw [count, Fin.card_Iio, Fin.val_last, hdata]
  · intro p hp
    rcases mem_union.mp hp with h | h
    · have hi := (mem_product.mp h).1
      by_cases he : p.2 = Fin.last r
      · right
        intro j hj
        exact mem_union.mpr (.inl (mem_product.mpr
          ⟨hi, mem_Iio.mpr (Fin.lt_last_iff_ne_last.mpr (he ▸ hj))⟩))
      · exact .inl (mem_union.mpr (.inl (mem_product.mpr
          ⟨hi, mem_Iio.mpr (Fin.lt_last_iff_ne_last.mpr he)⟩)))
    · exact .inl (mem_union.mpr (.inr h))

theorem largePartial {b r k : ℕ} (hr : 0 < r)
    (s : Finset (Fin b × Fin (r + 1))) (hs : k + k / r + 1 ≤ s.card) :
    ∃ u : Finset (Fin b × Fin (r + 1)), u ⊆ s ∧ u.card = k + 1 ∧
      ∀ i, ∃ j, (i, j) ∉ u := by
  let full := Finset.univ.filter fun i : Fin b => ∀ j : Fin (r + 1), (i, j) ∈ s
  have hfull : full ×ˢ (Finset.univ : Finset (Fin (r + 1))) ⊆ s := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 p.2
  have hcount := Finset.card_le_card hfull
  rw [Finset.card_product, Finset.card_fin, Nat.mul_succ] at hcount
  let drop := full ×ˢ ({0} : Finset (Fin (r + 1)))
  have hdrop : drop ⊆ s := by
    intro p hp
    exact hfull (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1, Finset.mem_univ _⟩)
  have hsize : k + 1 ≤ (s \ drop).card := by
    rw [Finset.card_sdiff_of_subset hdrop, show drop.card = full.card by simp [drop]]
    by_cases h : full.card ≤ k / r
    · omega
    · have := Nat.lt_mul_of_div_lt (Nat.lt_of_not_ge h) hr
      omega
  obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq hsize
  have hus : u ⊆ s := Finset.Subset.trans hu Finset.sdiff_subset
  refine ⟨u, hus, hcard, fun i => ?_⟩
  apply not_forall.mp
  intro hall
  have hi : i ∈ full := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hus (hall j)⟩
  exact (Finset.mem_sdiff.mp (hu (hall 0))).2
    (Finset.mk_mem_product hi (Finset.mem_singleton_self _))

theorem smallFailure {b r M α k : ℕ} {K : Type} [Field K] [Fintype K]
    (hr : 0 < r) (hk : k + k / r < b * (r + 1)) (hm : k * α < M)
    (enc : (Fin M → K) → (Fin b × Fin (r + 1)) → Fin α → K)
    (hp : ∀ x i, ∑ j, enc x (i, j) = 0) :
    ∃ s : Finset (Fin b × Fin (r + 1)), s.card = k + k / r ∧
      ¬ Function.Injective (fun x => fun i : ↥s => enc x i.val) := by
  obtain ⟨s, u, hs, hu, hrecover⟩ := smallPartial hr hk
  refine ⟨s, hs, ?_⟩
  intro hinj
  have huinj : Function.Injective (fun x => fun i : ↥u => enc x i.val) := by
    intro x y heq
    apply hinj
    funext p
    rcases hrecover p.val p.property with h | h
    · exact congrFun heq ⟨p.val, h⟩
    · have hsum : (∑ j ∈ Finset.univ.erase p.val.2, enc x (p.val.1, j)) =
          ∑ j ∈ Finset.univ.erase p.val.2, enc y (p.val.1, j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact congrFun heq ⟨(p.val.1, j), h j (Finset.mem_erase.mp hj).1⟩
      have hzero (z : Fin M → K) :
          (∑ j ∈ Finset.univ.erase p.val.2, enc z (p.val.1, j)) + enc z p.val = 0 :=
        (Finset.sum_erase_add Finset.univ (fun j => enc z (p.val.1, j))
          (Finset.mem_univ p.val.2)).trans (hp z p.val.1)
      have hx := hzero x
      rw [hsum] at hx
      exact add_left_cancel (hx.trans (hzero y).symm)
  have hcard := Fintype.card_le_of_injective _ huinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hu, ← pow_mul] at hcard
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card (by rwa [Nat.mul_comm] : α * k < M)).not_ge hcard

-- Prescribe injectivity on every set of k + 1 coordinates omitting at least
-- one position in each group. Every sufficiently large set contains one.
theorem parityEncoder {b r α k M : ℕ} {K : Type} [Field K] [Fintype K]
    (hr : 0 < r) (hm : M ≤ (k + 1) * α)
    (hq : 2 ^ (b * (r + 1)) < Fintype.card K) :
    ∃ e : (Fin M → K) →ₗ[K] paritySpace b r α K,
      ∀ s : Finset (Fin b × Fin (r + 1)), k + k / r + 1 ≤ s.card →
        Function.Injective (fun x => fun i : ↥s => (e x).val i.val) := by
  classical
  let I := {s : Finset (Fin b × Fin (r + 1)) //
    s.card = k + 1 ∧ ∀ i, ∃ j, (i, j) ∉ s}
  let W (i : I) := ↥i.val → Fin α → K
  let p (i : I) : paritySpace b r α K →ₗ[K] W i :=
    { toFun := fun v u => v.val u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs (i : I) : Function.Surjective (p i) :=
    paritySurj i.val i.property.2
  have hd (i : I) : M ≤ Module.finrank K (W i) := by
    change M ≤ Module.finrank K (↥i.val → Fin α → K)
    rw [Module.finrank_pi_fintype K]
    simpa only [Module.finrank_pi K, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, i.property.1, smul_eq_mul] using hm
  have hi : Fintype.card I < Fintype.card K := by
    have h := Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_lt hq
  obtain ⟨e, he⟩ := chooseIndependent W p M hs hd hi
  refine ⟨e, fun s h x y hxy => ?_⟩
  obtain ⟨u, hus, hu, hgap⟩ := largePartial hr s h
  apply he ⟨u, hu, hgap⟩
  funext j
  exact congrFun hxy ⟨j.val, hus j.property⟩

-- [REPAIR] TYPO_FIX Theorem 2 prints ra. Read a as α, as in Theorem 1's rα.
-- [REPAIR] IMPLICIT_GUARD Use positive integer code parameters, including d.
-- All finite fields with more than 2^n elements suffice for this construction.
-- For M,t > 0, ceil(M/t) = (M-1)/t + 1 with natural-number division.
-- Adding the two ceilings to d avoids truncated subtraction. For a uniform
-- file, a projection retains full entropy exactly when it is injective.
def claim_1 : Prop :=
  ∀ n r α M d : ℕ, 0 < n → 0 < r → 0 < α → 0 < M → 0 < d →
    r + d ≤ n → (r + 1) ∣ n →
    d + ((M - 1) / α + 1) + ((M - 1) / (α * r) + 1) = n + 2 →
    ∀ (K : Type) [Field K] [Fintype K], 2 ^ n < Fintype.card K →
    ∃ (J : Type) (inst : Fintype J), @Fintype.card J inst = n ∧
      ∃ enc : (Fin M → K) → J → Fin α → K,
        Function.Injective enc ∧
        (∀ u : J, ∃ D : Finset J, D.card = r ∧ u ∉ D ∧
          ∃ recover : (↥D → Fin α → K) → Fin α → K,
            ∀ x, recover (fun w => enc x w.val) = enc x u) ∧
        (∀ s : Finset J, n < s.card + d →
          Function.Injective (fun x => fun i : ↥s => enc x i.val)) ∧
        ∃ s : Finset J, s.card + d = n ∧
          ¬ Function.Injective (fun x => fun i : ↥s => enc x i.val)

theorem prove_claim_1 : claim_1 := by
  intro n r α M d _hn hr hα hM hd _hrd hdiv heq K _ _ hq
  obtain ⟨b, hb⟩ := hdiv
  have hn : b * (r + 1) = n := (Nat.mul_comm _ _).trans hb.symm
  let J := Fin b × Fin (r + 1)
  have hJ : Fintype.card J = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn]
  let k := (M - 1) / α
  rw [← Nat.div_div_eq_div_mul] at heq
  change d + (k + 1) + (k / r + 1) = n + 2 at heq
  have hk : k + k / r < b * (r + 1) := by omega
  have hlo : k * α < M := (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have hhi : M ≤ (k + 1) * α := by
    have ht := Nat.lt_mul_of_div_lt (show (M - 1) / α < k + 1 from Nat.lt_succ_self k) hα
    omega
  obtain ⟨e, he⟩ := parityEncoder (b := b) (K := K) hr hhi (by rwa [hn])
  let enc (x : Fin M → K) : J → Fin α → K := (e x).val
  refine ⟨J, inferInstance, hJ, enc, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply he Finset.univ (by rw [Finset.card_univ, hJ]; omega)
    funext i
    exact congrFun hxy i.val
  · intro u
    obtain ⟨D, hD, hu, f, hf⟩ := parityRepair (α := α) (K := K) u
    exact ⟨D, hD, hu, f, fun x => hf (e x)⟩
  · intro s hs
    exact he s (by omega)
  · obtain ⟨s, hs, hbad⟩ := smallFailure hr hk hlo enc (fun x => (e x).property)
    exact ⟨s, by omega, hbad⟩

end Audit.A10645
