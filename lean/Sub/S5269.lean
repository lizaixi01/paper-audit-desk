import Audit.A2889

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5269

open Audit.A2889
open Module
open scoped BigOperators Classical
open Filter Topology

variable {q n k c d : ℕ}

def qpSwap (F : Type) [Field F] {n : ℕ} (i j : Fin n) : QSpace F n →ₗ[F] QSpace F n where
  toFun x t := x (Equiv.swap i j t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma qpInj {F : Type} [Field F] (i j : Fin n) : Function.Injective (qpSwap F i j) := by
  intro x y h
  funext a
  simpa [qpSwap] using congrFun h (Equiv.swap i j a)

lemma qpPair {F : Type} [Field F] (x y : QSpace F n) (i j : Fin n) :
    (∑ t, qpSwap F i j y t * x t) =
    (∑ t, y t * x t) - (y i - y j) * (x i - x j) := by
  by_cases h : i = j
  · subst j; simp [qpSwap]
  have hs : (∑ t, (qpSwap F i j y t * x t - y t * x t)) =
      ∑ t ∈ ({i,j} : Finset (Fin n)), (qpSwap F i j y t * x t - y t * x t) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    simp [qpSwap,Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
  rw [Finset.sum_sub_distrib,Finset.sum_pair h] at hs
  simp only [qpSwap,LinearMap.coe_mk,AddHom.coe_mk,Equiv.swap_apply_left,Equiv.swap_apply_right] at hs ⊢
  linear_combination hs

lemma qpCommon {F : Type} [Field F] (x y : QSpace F n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : ∃ i, x i = 0) (hy0 : ∃ i, y i = 0) :
    ∃ i j, x i ≠ x j ∧ y i ≠ y j := by
  obtain ⟨a,ha⟩ := hx0
  obtain ⟨b,hb⟩ := hy0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  by_contra! h
  have ha' : y j = y a := h j a (by rwa [ha])
  have e (i) : y i = y a := by
    by_cases hi : x i = x a
    · exact (h i j (by rw [hi,ha]; exact hj.symm)).trans ha'
    · exact h i a hi
  exact hy (funext fun i => (e i).trans ((e b).symm.trans hb))

lemma qpDim {F : Type} [Field F] {C D : QCode F n}
    (e : finrank F C = finrank F D) :
    finrank F ↥(C ⊓ qEuclid D) = finrank F ↥(D ⊓ qEuclid C) := by
  have hp : qEuclid (C ⊔ qEuclid D) = D ⊓ qEuclid C := by
    rw [inf_comm,←qDoubleEuclid D]
    rw [qDoubleEuclid (qEuclid D)]
    ext v
    constructor
    · intro h
      exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),fun x hx => h x (Submodule.mem_sup_right hx)⟩
    · rintro ⟨h1,h2⟩ x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,h1 a ha,h2 b hb,add_zero]
  have h := qEuclidDim (C ⊔ qEuclid D)
  rw [hp] at h
  have := qEuclidDim D
  have := Submodule.finrank_sup_add_finrank_inf_eq C (qEuclid D)
  omega

def qpZero {F : Type} [Field F] (C : QCode F n) : Prop :=
  ∀ x ∈ C, ∃ i, x i = 0

lemma qpExists {F : Type} [Field F] {C : QCode F n} (hc : 0 < finrank F C) :
    ∃ x ∈ C, x ≠ 0 := by
  by_contra! h
  have : C = ⊥ := by
    apply le_bot_iff.mp
    exact fun x hx => (Submodule.mem_bot F).mpr (h x hx)
  rw [this,finrank_bot] at hc
  omega

lemma qpDrop {F : Type} [Field F] {C D : QCode F n}
    (e : finrank F C = finrank F D) (hd : qWeak D d) (zc : qpZero C) (zd : qpZero D)
    (ht : 0 < finrank F ↥(C ⊓ qEuclid D)) :
    ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧ qpZero B ∧
      finrank F ↥(C ⊓ qEuclid B) + 1 = finrank F ↥(C ⊓ qEuclid D) := by
  obtain ⟨x,⟨hc,hx⟩,hn⟩ := qpExists ht
  obtain ⟨y,⟨hy,hc'⟩,hn'⟩ := qpExists (show 0 < finrank F ↥(D ⊓ qEuclid C) from qpDim e ▸ ht)
  obtain ⟨i,j,hi,hj⟩ := qpCommon x y hn hn' (zc x hc) (zd y hy)
  let T := qpSwap F i j
  let B := D.map T
  have hb : finrank F C = finrank F B := e.trans (D.equivMapOfInjective T (qpInj i j)).finrank_eq
  refine ⟨B,hb,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ hnz
    refine (hd v hv (fun hv0 => hnz (by rw [hv0,map_zero]))).trans ?_
    apply Finset.card_le_card_of_injOn (Equiv.swap i j)
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simpa [T,qpSwap] using (Finset.mem_filter.mp ha).2
    · exact (Equiv.swap i j).injective.injOn
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨a,ha⟩ := zd v hv
    exact ⟨Equiv.swap i j a, by simpa [T,qpSwap] using ha⟩
  let L : QSpace F n →ₗ[F] F := {
    toFun := fun v => v i - v j
    map_add' := fun a b => by simp; ring
    map_smul' := fun a v => by simp [mul_sub] }
  have hk (v : QSpace F n) : v ∈ LinearMap.ker L ↔ v i = v j := by
    simp [LinearMap.mem_ker,L,sub_eq_zero]
  let X := C ⊓ qEuclid D
  have eq : C ⊓ qEuclid B = X ⊓ LinearMap.ker L := by
    ext v
    constructor
    · rintro ⟨hv,hw⟩
      have hu := hw _ (show T y ∈ B from ⟨y,hy,rfl⟩)
      have h0 : (∑ t, y t * v t) = 0 := by
        simpa only [RingHom.id_apply,mul_comm] using hc' v hv
      change (∑ t, qpSwap F i j y t * v t) = 0 at hu
      rw [qpPair,h0,zero_sub,neg_eq_zero,mul_eq_zero] at hu
      have ev := hu.resolve_left (sub_ne_zero.mpr hj)
      refine ⟨⟨hv,?_⟩,(hk v).mpr (sub_eq_zero.mp ev)⟩
      intro w h
      have tt := hw _ (show T w ∈ B from ⟨w,h,rfl⟩)
      change (∑ t, qpSwap F i j w t * v t) = 0 at tt
      rw [qpPair,ev,mul_zero,sub_zero] at tt
      exact tt
    · rintro ⟨⟨hc0,hv⟩,hw⟩
      refine ⟨hc0,?_⟩
      rintro _ ⟨w,hw',rfl⟩
      change (∑ t, qpSwap F i j w t * v t) = 0
      rw [qpPair,(hk v).mp hw,sub_self,mul_zero,sub_zero]
      exact hv w hw'
  rw [eq]
  have strict : X ⊓ LinearMap.ker L < X :=
    lt_of_le_not_ge inf_le_left fun h => hi ((hk x).mp (h (show x ∈ X from ⟨hc,hx⟩)).2)
  have hp := Submodule.finrank_lt_finrank_of_lt strict
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  have h3 := Submodule.finrank_le (X ⊔ LinearMap.ker L)
  rw [finrank_self] at h2
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq X (LinearMap.ker L)
  change finrank F ↥(X ⊓ LinearMap.ker L) + 1 = finrank F X
  omega

lemma qpReach {F : Type} [Field F] (C : QCode F n) (hc : qWeak C d) (zc : qpZero C)
    (m : ℕ) (hm : m ≤ finrank F ↥(C ⊓ qEuclid C)) :
    ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧
      finrank F ↥(C ⊓ qEuclid B) = m := by
  suffices a : ∀ t : ℕ, ∀ D : QCode F n, finrank F C = finrank F D → qWeak D d → qpZero D →
      finrank F ↥(C ⊓ qEuclid D) = m+t →
      ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧ finrank F ↥(C ⊓ qEuclid B) = m from
    a (finrank F ↥(C ⊓ qEuclid C) - m) C rfl hc zc (by omega)
  intro t
  induction t with
  | zero => exact fun D e hd _ h => ⟨D,e,hd,h⟩
  | succ t ih =>
    intro D e hd zd h
    obtain ⟨B,eb,hb,zb,he⟩ := qpDrop e hd zc zd (by omega)
    exact ih B eb hb zb (by omega)

lemma qpPad {F : Type} [Field F] {C : QCode F n}
    (hc : qLinear C k d) {u : ℕ} (hu : 0 < u) :
    let D := C.map (qPad F n u)
    qWeak D d ∧ qpZero D ∧ finrank F D = k ∧
    finrank F ↥(D ⊓ qEuclid D) = finrank F ↥(C ⊓ qEuclid C) := by
  intro D
  let E := qPad F n u
  have hi : Function.Injective E := by
    intro x y h
    funext i
    exact (qPadL x u i).symm.trans ((congrFun h _).trans (qPadL y u i))
  refine ⟨qPadWeak hc.2.2.2.2.1 u,?_,(C.equivMapOfInjective E hi).finrank_eq.symm.trans hc.2.2.2.1,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,qPadR x (⟨0,hu⟩ : Fin u)⟩
  · have hx : D ⊓ qEuclid D = (C ⊓ qEuclid C).map E := by
      ext v
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,⟨hx,(qPadCheck C u x).mp hy⟩,rfl⟩
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(qPadCheck C u x).mpr hy⟩
    rw [hx]
    exact ((C ⊓ qEuclid C).equivMapOfInjective E hi).finrank_eq.symm

def qpSymmetric (F : Type) [Field F] [Fintype F] (n : ℕ) (K : ℤ) (d : ℕ) : Prop :=
  ∃ r : ℕ, ∃ H : QMat F r n,
    H.rank = r ∧ qRows H ≤ LinearMap.ker H.mulVecLin ∧
    qLinear (LinearMap.ker H.mulVecLin) (n-r) d ∧
    K = (n:ℤ) - 2*r ∧ qEA (Fintype.card F) n K d 0

def claim_11 : Prop :=
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F],
    alphabet F q → 0 < k → k ≤ n → 0 < d →
    (qpSymmetric F n (2*(k:ℤ)-n) d ↔ ∃ C : QCode F n, qLinear C k d ∧ qEuclid C ≤ C) ∧
    (qpSymmetric F n (2*(k:ℤ)-n) d → qRemark q n k d)

lemma qpOnce {F : Type} [Field F] [Fintype F] {C : QCode F n}
    (hc : qLinear C k d) (hl : qEuclid C ≤ C) (lo : 0 < c) (hi : c ≤ n-k+1) :
    qEA (Fintype.card F) (n+1) (2*(k:ℤ)-n-1+c) d c := by
  let A := C.map (qPad F n 1)
  obtain ⟨hw,hz,hk,hm⟩ := qpPad hc (show 0 < 1 by decide)
  rw [inf_eq_right.mpr hl] at hm
  have hf := qEuclidDim C
  rw [hc.2.2.2.1] at hf
  let r := n-k+1-c
  have hh : r ≤ finrank F ↥(A ⊓ qEuclid A) := by
    dsimp [A,r]
    rw [hm]
    omega
  obtain ⟨B,hb,hB,he⟩ := qpReach A hw hz r hh
  have ha : finrank F A = k := hk
  have h := qCssEA hc.2.2.1 (show qWeak A d from hw) hB
  rw [he,← hb,ha] at h
  dsimp [r] at h
  convert h using 1 <;> omega
lemma qpAnyPad {F : Type} [Field F] [Fintype F] {C : QCode F n} (hc : qLinear C k d)
    (u : ℕ) (hu : 0 < u ∨ k = n) :
    qCan (Fintype.card F) (n+u) k d (n+u-k) := by
  by_cases hp : 0 < u
  · obtain ⟨hw,hz,hk,_⟩ := qpPad hc hp
    obtain ⟨B,hb,hB,he⟩ := qpReach _ hw hz 0 (Nat.zero_le _)
    have hh := qEuclidDim B
    rw [←hb,hk] at hh
    have h := qBuildCSS hc.2.2.1 hw hB
    rw [he,hk,show finrank F (qEuclid B) = n+u-k by omega] at h
    exact h
  obtain rfl : u = 0 := by omega
  have he := qEuclidDim C
  rw [hc.2.2.2.1] at he
  have hz := Submodule.finrank_mono (show C ⊓ qEuclid C ≤ qEuclid C from inf_le_right)
  have hw : qWeak C d := hc.2.2.2.2.1
  have h := qBuildCSS hc.2.2.1 hw hw
  rw [hc.2.2.2.1,show finrank F ↥(C ⊓ qEuclid C) = 0 by omega] at h
  convert h using 1 <;> omega

theorem solution : claim_25 := by
  intro F _ _ n k d C hc s hs
  have hn := hc.2.1
  have hd := hc.2.2.1
  refine ⟨d,le_rfl,?_,?_⟩
  · rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> omega
  have e := qpAnyPad hc ((s-1)*(n-k)) (by
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> omega)
  rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> convert e using 1 <;> omega

end Sub.S5269
