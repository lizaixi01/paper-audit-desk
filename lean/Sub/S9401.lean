import Audit.A4065
import Audit.A4065s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9401

open Audit.A4065

def repr {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : Prop :=
  ∃ a : Fin k → F, ∀ i, x i = v i *
    ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t))

lemma codeBridge {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : x ∈ tgrsCode k α v t h η ↔ repr (t := t) hh α v η x := by
  change (∃ a : Fin k → F, (tgrsGen k α v t h η).mulVec a = x) ↔ _
  unfold repr
  apply exists_congr
  intro a
  rw [eq_comm, funext_iff]
  apply forall_congr'
  intro i
  have he : (tgrsGen k α v t h η).mulVec a i =
      v i * ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t)) := by
    simp only [Matrix.mulVec, dotProduct, tgrsGen, mul_assoc, ← Finset.mul_sum,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    have test (j : Fin k) : j.val = h ↔ j = ⟨h, hh⟩ := ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    simp [test, mul_comm]
  rw [he]

open Audit.A4065

variable {F : Type} [Field F] {n k t : ℕ}

theorem words47 (ht : k - t < k) (a v : Fin n → F) (η : F) :
    Audit.A4065s3.words k t a v η = (fun x => x ∈ tgrsCode k a v t (k - t) η) := by
  funext x
  apply propext
  rw [codeBridge ht]
  constructor
  · rintro ⟨c,h,hh,hc⟩
    have e : h = ⟨k - t,ht⟩ := Fin.ext hh
    subst h
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,⟨k - t,ht⟩,rfl,hc⟩

theorem dual47 (C : Submodule F (Fin n → F)) :
    Audit.A4065s3.dual (fun x => x ∈ C) = (fun x => x ∈ dualCode C) := by
  funext x
  apply propext
  change (∀ y ∈ C, ∑ i, y i * x i = 0) ↔ ∀ y ∈ C, ∑ i, x i * y i = 0
  simp only [mul_comm]

theorem self47 (C : Submodule F (Fin n → F)) :
    (∀ x, x ∈ C ↔ x ∈ dualCode C) ↔ C = dualCode C :=
  ⟨fun h => SetLike.ext h, fun h => SetLike.ext_iff.mp h⟩

theorem nonzero47 (ht : k - t < k) (a v : Fin n → F) (η : F)
    (h : tgrsCode k a v t (k - t) η = dualCode (tgrsCode k a v t (k - t) η)) :
    ∀ i, v i ≠ 0 := by
  let C := tgrsCode k a v t (k - t) η
  intro i hi
  have zero (x : Fin n → F) (hx : x ∈ C) : x i = 0 := by
    obtain ⟨c,hc⟩ := (codeBridge (t := t) ht a v η x).mp hx
    rw [hc i, hi, zero_mul]
  let u : Fin n → F := Pi.single i 1
  have hu : u ∈ dualCode C := by
    intro x hx
    change ∑ j, u j * x j = 0
    simp [u, Pi.single_apply, zero x hx]
  have huc : u ∈ C := (show C = dualCode C from h).symm ▸ hu
  have e := zero u huc
  simp [u] at e

theorem col47 (m : ℕ) (a : Fin n → F) (i : Fin n) :
    Audit.A4065s3.columnFactor m a i =
      ∑ j ∈ Finset.univ.erase i, ((a i - a j) ^ (2 ^ (m - 1)))⁻¹ := by
  simp only [Audit.A4065s3.columnFactor, inv_pow]


open Polynomial in
theorem roots47 {s m : ℕ} (hs : 0 < s) (hm : 0 < m) {F : Type} [Field F] [Fintype F]
    (hc : Fintype.card F = 2^m) (a : Fin (2^s) → F) (ha : Function.Injective a) :
    (∃ K : Subfield F, Nat.card K = 2 ^ s ∧ Set.range a = (K : Set F)) ↔
      (∀ x : F, (∃ i, a i = x) ↔ x ^ (2^s : ℕ) = x) := by
  classical
  constructor
  · rintro ⟨K, hk, hr⟩ x
    let _ := Fintype.ofFinite K
    have hcard : Fintype.card K = 2^s := by rwa [← Nat.card_eq_fintype_card]
    have hlt : 1 < (2:ℕ)^s := one_lt_pow₀ (by decide) hs.ne'
    have hsp : (X ^ (2^s : ℕ) - X : K[X]).Splits := by
      rw [splits_iff_card_roots, natDegree_X_pow_sub_X hlt, ← hcard,
        FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ]
    have hh : (X ^ (2^s : ℕ) - X : F[X]).roots =
        (Finset.univ : Finset K).val.map K.subtype := by
      simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, ← hcard,
        FiniteField.roots_X_pow_card_sub_X] using hsp.roots_map K.subtype
    change x ∈ Set.range a ↔ _
    rw [hr, ← sub_eq_zero]
    have eq : x ^ (2^s : ℕ) - x = 0 ↔ x ∈ (X ^ (2^s : ℕ) - X : F[X]).roots := by
      rw [mem_roots (X_pow_sub_X_ne_zero hlt), IsRoot.def, eval_sub, eval_pow, eval_X]
    rw [eq, hh, Multiset.mem_map]
    exact ⟨fun hx => ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩, by
      rintro ⟨z,_,rfl⟩; exact z.property⟩
  · intro h
    have : CharP F 2 := ringChar.of_eq ((FiniteField.even_card_iff_char_two).mpr (by
      rw [hc]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hm.ne')))
    let K := (iterateFrobenius F 2 s).eqLocusField (RingHom.id F)
    have hr : Set.range a = (K : Set F) := Set.ext h
    refine ⟨K, ?_, hr⟩
    change Nat.card ↥(K : Set F) = _
    rw [← hr, Nat.card_congr (Equiv.ofInjective a ha).symm]
    simp


theorem rank47 {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F))
    (h : C = Audit.A4065.dualCode C) :
    Module.finrank F C + Module.finrank F C = n := by
  let E := dotProductEquiv F (Fin n)
  have he : C.dualAnnihilator = C.map E.toLinearMap := by
    ext φ
    obtain ⟨y, rfl⟩ := E.surjective φ
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro hy
      exact ⟨y, h.symm ▸ (show y ∈ Audit.A4065.dualCode C from hy), rfl⟩
    · rintro ⟨x, hx, eq⟩
      have e : x = y := E.injective eq
      subst x
      rw [h] at hx
      exact hx
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  rw [he, E.finrank_map_eq, Module.finrank_pi, Fintype.card_fin] at hd
  exact hd


open Audit.A4065

theorem metric47 {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (P : (Fin n → F) → Prop)
    (hCP : ∀ x, x ∈ C ↔ P x) (hr : 0 < Module.finrank F C) (d : ℕ) :
    minDist C = d ↔ Audit.A4065s3.distance P d := by
  classical
  have hw (x : Fin n → F) : Audit.A4065.wt x = Audit.A4065s3.wt x := by
    unfold Audit.A4065.wt Audit.A4065s3.wt
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (fun i => x i ≠ 0)
  let : Nontrivial C := (Module.finrank_pos_iff_of_free F C).mp hr
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  have hz : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  let W : Set ℕ := { w : ℕ | ∃ y ∈ C, y ≠ 0 ∧ Audit.A4065.wt y = w }
  have hW : W.Nonempty := ⟨_, x.val, x.property, hz, rfl⟩
  obtain ⟨y,hy,hy0,hyw⟩ := Nat.sInf_mem hW
  change sInf W = d ↔ _
  constructor
  · intro hd
    refine ⟨⟨y, (hCP y).mp hy, hy0, (hw y).symm.trans (hyw.trans hd)⟩, ?_⟩
    intro z hp hn
    rw [← hd, ← hw]
    exact Nat.sInf_le (s := W) ⟨z,(hCP z).mpr hp,hn,rfl⟩
  · rintro ⟨⟨z,hzP,hz0,hzw⟩,hl⟩
    refine le_antisymm (Nat.sInf_le (s := W) ⟨z,(hCP z).mpr hzP,hz0,(hw z).trans hzw⟩) ?_
    exact (hl y ((hCP y).mp hy) hy0).trans_eq ((hw y).symm.trans hyw)

theorem mmds347 {F : Type} [Field F] {n k t : ℕ}
    (C : Submodule F (Fin n → F)) (P : (Fin n → F) → Prop)
    (hCP : ∀ x, x ∈ C ↔ P x) (hself : C = dualCode C)
    (hrank : Module.finrank F C = k) (hk : 0 < k) :
    (∃ δ : ℕ, δ ≤ t ∧ isMMDS C δ) ↔
      ∃ d δ : ℕ, δ ≤ t ∧ d + δ + k = n + 1 ∧
        Audit.A4065s3.distance P d ∧ Audit.A4065s3.distance (Audit.A4065s3.dual P) d := by
  have heq : Audit.A4065s3.dual P = P := by
    funext x
    apply propext
    rw [← hCP x]
    conv_rhs => rw [hself]
    change (∀ y, P y → ∑ i, y i * x i = 0) ↔ ∀ y ∈ C, ∑ i, x i * y i = 0
    simp only [← hCP, mul_comm]
  have hdim : 0 < Module.finrank F C := by rw [hrank]; exact hk
  have hdef (δ : ℕ) : isMMDS C δ ↔ minDist C + δ + k = n + 1 := by
    rw [isMMDS, ← hself, and_self, singletonDefect, hrank]
    omega
  simp only [heq, and_self, ← metric47 C P hCP hdim, hdef]
  constructor
  · rintro ⟨δ,hδ,hd⟩
    exact ⟨minDist C,δ,hδ,hd,rfl⟩
  · rintro ⟨d,δ,hδ,hd,rfl⟩
    exact ⟨δ,hδ,hd⟩


theorem conclusion47 {s : ℕ} (hs : 0 < s) (ht : 0 < t) (a v : Fin (2^s) → F) (η : F) :
    let k := 2^(s-1)
    let C := tgrsCode k a v t (k-t) η
    let W := Audit.A4065s3.words k t a v η
    (∃ m' : ℕ, m' ≤ t ∧ C = dualCode C ∧ isMMDS C m') ↔
      (∀ i, v i ≠ 0) ∧ (∀ x, W x ↔ Audit.A4065s3.dual W x) ∧
        ∃ d δ : ℕ, δ ≤ t ∧ d + δ + k = 2^s + 1 ∧ Audit.A4065s3.distance W d ∧
          Audit.A4065s3.distance (Audit.A4065s3.dual W) d := by
  let k := 2^(s-1)
  let C := tgrsCode k a v t (k-t) η
  have hk : 0 < k := pow_pos (by decide) _
  have hlt := Nat.sub_lt hk ht
  have hn : 2^s = 2*k := by
    unfold k
    conv => lhs; rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
  have dualRel : (∀ x, x ∈ C ↔ Audit.A4065s3.dual (fun y => y ∈ C) x) ↔ C = dualCode C := by
    rw [dual47, self47]
  have bridge (sd : C = dualCode C) :=
    mmds347 (k:=k) (t:=t) C (fun x => x ∈ C) (fun _ => Iff.rfl) sd
      (by have dim := rank47 C sd; omega) hk
  dsimp only
  rw [words47 hlt, dualRel]
  constructor
  · rintro ⟨δ,hδ,sd,defect⟩
    exact ⟨nonzero47 hlt a v η sd, sd, (bridge sd).mp ⟨δ,hδ,defect⟩⟩
  · rintro ⟨_,sd,dist⟩
    obtain ⟨δ,hδ,defect⟩ := (bridge sd).mpr dist
    exact ⟨δ,hδ,sd,defect⟩


theorem solution : Audit.A4065.claim_3 ↔ Audit.A4065s3.claim_1 := by
  constructor
  · intro H s m t hs hm ht hsdiv hbound F _ _ hc a η ha hroot hη
    obtain ⟨K,card,range⟩ := (roots47 hs hm hc a ha).mpr hroot
    have fromOrig := H t 1 s m ht one_pos hs hm hsdiv (by omega) F hc K card a ha range η hη
      (Audit.A4065s3.columnFactor m a) (col47 m a)
    exact (conclusion47 (t:=t) hs ht a _ η).mp fromOrig
  · intro H t _ s m ht _ hs hm hsdiv hbound F _ _ hc K card a ha range η hη v hv
    have hroot := (roots47 hs hm hc a ha).mp ⟨K,card,range⟩
    have fromSecond := H s m t hs hm ht hsdiv (by omega) F hc a η ha hroot hη
    have ev : v = Audit.A4065s3.columnFactor m a := funext fun i => (hv i).trans (col47 m a i).symm
    subst v
    exact (conclusion47 (t:=t) hs ht a (Audit.A4065s3.columnFactor m a) η).mpr fromSecond

end Sub.S9401
