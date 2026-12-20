import Mathlib
import Audit.A1640
import Audit.A1640s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1640s8

-- Revalidation of the structural proof in Sub.S8236 originally submitted by ysuny1172.
open Audit.A1640
open Audit.A1640s8
open Finset
open scoped Classical
variable {m k a b n : ℕ} {M : FinMatroid m} {I X Y : Finset (Fin m)} {B : Bases m}

def family (M : FinMatroid m) : Bases m := {X | isBasis M X}

theorem extendToBase (h : M.indep I) : ∃ X ∈ family M, I ⊆ X := by
  let s := univ.filter (fun X => M.indep X ∧ I ⊆ X)
  obtain ⟨X,hx,e⟩ := exists_max_image s card (show s.Nonempty from
    ⟨I,mem_filter.mpr ⟨mem_univ _,h,Subset.refl _⟩⟩)
  obtain ⟨i,j⟩ := (mem_filter.mp hx).2
  refine ⟨X,⟨i,?_⟩,j⟩
  intro Y r le
  exact (eq_of_subset_of_card_le le (e Y (mem_filter.mpr ⟨mem_univ _,r,j.trans le⟩))).symm

theorem boundBase (i : M.indep I) (h : isBasis M X) : I.card ≤ X.card := by
  by_contra! lt
  obtain ⟨x,hx,ok⟩ := M.exchange h.1 i lt
  have w := h.2 _ ok (subset_insert _ _)
  exact (mem_sdiff.mp hx).2 (w ▸ mem_insert_self x X)

theorem basisSize (h : isBasis M X) : matroidRank M = X.card := by
  unfold matroidRank matroidRankFun
  simp only [univ_inter]
  refine le_antisymm (Finset.sup_le ?_) (le_sup (show X ∈ basesFinset M from
    mem_filter.mpr ⟨mem_univ _,h⟩))
  intro Y hy
  exact boundBase (mem_filter.mp hy).2.1 h

theorem basisIffSize (h : isBasis M Y) : isBasis M X ↔ M.indep X ∧ X.card=Y.card := by
  constructor
  · intro q
    exact ⟨q.1,(basisSize q).symm.trans (basisSize h)⟩
  rintro ⟨i,e⟩
  refine ⟨i,fun T hT sub => (eq_of_subset_of_card_le sub ?_).symm⟩
  exact (boundBase hT h).trans_eq e.symm

theorem familyRank (M : FinMatroid m) : ofRank (matroidRank M) (family M) := by
  obtain ⟨X,h,_⟩ := extendToBase M.empty_indep
  refine ⟨⟨X,h⟩,fun _ r => (basisSize r).symm,?_⟩
  intro R r S s x hx nx
  have equal := (basisSize r).symm.trans (basisSize s)
  have sub := M.subset_indep (erase_subset x R) r.1
  have size : (R.erase x).card < S.card := (card_erase_lt_of_mem hx).trans_eq equal
  obtain ⟨y,hy,w⟩ := M.exchange sub s.1 size
  obtain ⟨ys,no⟩ := mem_sdiff.mp hy
  have ny : y ≠ x := fun e => nx (e ▸ ys)
  refine ⟨y,ys,fun t => no (mem_erase.mpr ⟨ny,t⟩),(basisIffSize r).mpr ⟨w,?_⟩⟩
  rw [card_insert_of_notMem no,card_erase_add_one hx]

theorem fromBases (h : ofRank k B) : ∃ M : FinMatroid m, matroidRank M=k ∧ family M=B := by
  let P : Set (Fin m) → Prop := fun S => ∃ X ∈ B, (X : Set (Fin m))=S
  obtain ⟨W,w⟩ := h.1
  have ex : Matroid.ExchangeProperty P := by
    rintro _ _ ⟨R,r,rfl⟩ ⟨S,s,rfl⟩ x ⟨hx,ns⟩
    obtain ⟨y,hy,ny,b⟩ := h.2.2 R r S s x hx ns
    exact ⟨y,⟨hy,ny⟩,_,b,by rw [coe_insert,coe_erase]⟩
  let A := Matroid.ofIsBaseOfFinite (Set.finite_univ : (Set.univ : Set (Fin m)).Finite)
    P ⟨_,W,w,rfl⟩ ex (fun _ _ => Set.subset_univ _)
  let N : FinMatroid m :=
    { indep := fun s => A.Indep ↑s
      empty_indep := by simp
      subset_indep := fun l i => i.subset (coe_subset.mpr l)
      exchange := by
        intro I J i j lt
        obtain ⟨x,hx,ok⟩ := i.exists_insert_of_encard_lt j (by simpa using lt)
        exact ⟨x,mem_sdiff.mpr hx,by rwa [coe_insert]⟩ }
  have convertI (I : Finset (Fin m)) : N.indep I ↔ ∃ X ∈ B, I ⊆ X := by
    change (∃ S, P S ∧ (I : Set (Fin m)) ⊆ S) ↔ _
    constructor
    · rintro ⟨_,⟨X,b,rfl⟩,l⟩
      exact ⟨X,b,coe_subset.mp l⟩
    rintro ⟨X,b,l⟩
    exact ⟨_,⟨X,b,rfl⟩,coe_subset.mpr l⟩
  have eq : family N=B := by
    ext X
    constructor
    · intro base
      obtain ⟨Y,y,le⟩ := (convertI X).mp base.1
      rwa [←base.2 Y ((convertI Y).mpr ⟨Y,y,Subset.refl _⟩) le]
    intro b
    refine ⟨(convertI X).mpr ⟨X,b,Subset.refl _⟩,?_⟩
    intro Y hi sub
    obtain ⟨Z,z,u⟩ := (convertI Y).mp hi
    exact (eq_of_subset_of_card_le sub ((card_le_card u).trans_eq
      ((h.2.1 Z z).trans (h.2.1 X b).symm))).symm
  have hw : W ∈ family N := eq.symm ▸ w
  exact ⟨N,(basisSize hw).trans (h.2.1 W w),eq⟩

theorem sameIndicator (M : FinMatroid m) : matroidIndicator M = indic (family M) := by
  have e : matroidPolytope M = poly (family M) := by
    unfold matroidPolytope poly
    apply congrArg (convexHull ℝ)
    ext x
    exact ⟨fun ⟨X,b,t⟩ => ⟨X,b,t.symm⟩,fun ⟨X,b,t⟩ => ⟨X,b,t.symm⟩⟩
  funext x
  unfold matroidIndicator setIndicator indic
  rw [e]

theorem sameHull (k m : ℕ) : labeledMatroidPolytope k m = labelled k m := by
  unfold labeledMatroidPolytope labelled
  apply congrArg (convexHull ℝ)
  ext f
  constructor
  · rintro ⟨M,rfl,rfl⟩
    exact ⟨family M,familyRank M,(sameIndicator M).symm⟩
  rintro ⟨B,r,rfl⟩
  obtain ⟨M,e,rfl⟩ := fromBases r
  exact ⟨M,e,(sameIndicator M).symm⟩

open Filter Topology

-- Finite polytopes can live in an infinite product of copies of ℝ.
-- Use a chart only on their finite-dimensional affine span.
theorem hullHasInterior {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {S : Set V} (fin : S.Finite) (h : (convexHull ℝ S).Nonempty) :
    (intrinsicInterior ℝ (convexHull ℝ S)).Nonempty := by
  let P := convexHull ℝ S
  let A := affineSpan ℝ P
  let : Nonempty P := h.to_subtype
  obtain ⟨x,hx⟩ := h
  let x₀ : A := ⟨x,subset_affineSpan _ _ hx⟩
  let : Nonempty A := ⟨x₀⟩
  have : FiniteDimensional ℝ A.direction := by
    unfold A P
    rw [affineSpan_convexHull,direction_affineSpan]
    exact finiteDimensional_vectorSpan_of_finite _ fin
  let ψ := (Module.finBasis ℝ A.direction).equivFun.toContinuousLinearEquiv.symm
  let φ := ψ.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x₀)
  let e := ψ.toHomeomorph.trans (Homeomorph.vaddConst x₀)
  have cv : Convex ℝ (φ ⁻¹' (Subtype.val ⁻¹' P)) :=
    (convex_convexHull ℝ S).affine_preimage (A.subtype.comp φ.toAffineMap)
  have inside := cv.interior_nonempty_iff_affineSpan_eq_top.mpr (by
    rw [← AffineSubspace.comap_span,affineSpan_coe_preimage_eq_top,AffineSubspace.comap_top])
  change (interior (e ⁻¹' (Subtype.val ⁻¹' P))).Nonempty at inside
  rw [← e.preimage_interior] at inside
  obtain ⟨y,hy⟩ := inside
  exact ⟨(e y).val,mem_intrinsicInterior.mpr ⟨e y,hy,rfl⟩⟩

theorem sameInterior {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {S : Set V} (fin : S.Finite) (x : V) :
    isRelInterior (convexHull ℝ S) x ↔ x ∈ intrinsicInterior ℝ (convexHull ℝ S) := by
  let P := convexHull ℝ S
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨y,hy⟩ := hullHasInterior fin ⟨x,hx⟩
    obtain ⟨z,hz,t,pos,lt,eq⟩ := h y (intrinsicInterior_subset hy)
    apply (convex_convexHull ℝ S).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hy (subset_intrinsicClosure hz)
    exact ⟨1-t,t,sub_pos.mpr lt,pos,by ring,eq.symm⟩
  intro hx
  refine ⟨intrinsicInterior_subset hx,?_⟩
  intro y hy
  let A := affineSpan ℝ P
  have xA : x ∈ A := subset_affineSpan _ _ (intrinsicInterior_subset hx)
  have yA : y ∈ A := subset_affineSpan _ _ hy
  let F : ℝ → A := fun t => ⟨t • (x-y)+x, A.smul_vsub_vadd_mem t xA yA xA⟩
  have cont : Continuous F := Continuous.subtype_mk (by fun_prop) _
  have on : F 0 ∈ interior (Subtype.val ⁻¹' P) := by
    obtain ⟨v,hv,rfl⟩ := mem_intrinsicInterior.mp hx
    have e : F 0=v := Subtype.ext (by simp [F])
    rwa [e]
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ∈ Subtype.val ⁻¹' P :=
    (cont.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp on))
  obtain ⟨t,ht,pos⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < t at pos
  have tp : 0 < t+1 := by linarith
  refine ⟨(F t).val,ht,(t+1)⁻¹,inv_pos.mpr tp,inv_lt_one_of_one_lt₀ (by linarith),?_⟩
  change x = _ + _ • (t • (x-y)+x)
  have e : (t+1)⁻¹ * t = 1-(t+1)⁻¹ := by field_simp;ring
  rw [smul_add,smul_smul,e]
  module

def below (X : Finset (Fin m)) (p : ℕ) := (X.filter (fun x => x.val < p)).card
def within (X : Finset (Fin m)) (p q : ℕ) :=
  X.filter fun x => p ≤ x.val ∧ x.val < q

theorem belowEnd (X : Finset (Fin m)) {p : ℕ} (h : m ≤ p) : below X p = X.card := by
  unfold below
  rw [filter_true_of_mem (fun x _ => x.isLt.trans_le h)]

theorem belowTail (X : Finset (Fin m)) (i : Fin m) :
    below X i.val + (X.filter (fun j => i ≤ j)).card = X.card := by
  simpa only [below,not_lt,Fin.le_def] using card_filter_add_card_filter_not
    (s := X) (fun x => x.val < i.val)

theorem schubertBases (S X : Finset (Fin m)) :
    X ∈ family (schubertMatroid m S) ↔
    X.card=S.card ∧ ∀ p, below S p ≤ below X p := by
  have le {I} (i : (schubertMatroid m S).indep I) : I.card ≤ S.card := by
    by_cases h : m=0
    · subst m
      rw [Subsingleton.elim I S]
    have t := i ⟨0,Nat.pos_of_ne_zero h⟩
    simpa [Fin.le_def] using t
  have base : isBasis (schubertMatroid m S) S :=
    ⟨fun _ => le_rfl,fun _ i u => (eq_of_subset_of_card_le u (le i)).symm⟩
  change isBasis _ _ ↔ _
  rw [basisIffSize base]
  constructor
  · rintro ⟨i,e⟩
    refine ⟨e,fun p => ?_⟩
    by_cases hp : p < m
    · let t : Fin m := ⟨p,hp⟩
      have := i t
      have := belowTail X t
      have := belowTail S t
      change below S t.val ≤ below X t.val
      omega
    rw [belowEnd _ (by omega),belowEnd _ (by omega),e]
  rintro ⟨e,l⟩
  refine ⟨fun p => ?_,e⟩
  have := l p.val
  have := belowTail X p
  have := belowTail S p
  omega

theorem belowSplit (X : Finset (Fin m)) {p q : ℕ} (h : p ≤ q) :
    below X p + (within X p q).card=below X q := by
  have e : within X p q = (X.filter fun x => x.val<q) \ (X.filter fun x => x.val<p) := by
    ext x
    simp [within]
    grind
  have sub : (X.filter fun x => x.val<p) ⊆ (X.filter fun x => x.val<q) :=
    fun _ g => mem_filter.mpr ⟨(mem_filter.mp g).1,(mem_filter.mp g).2.trans_le h⟩
  rw [e,card_sdiff_of_subset sub]
  exact Nat.add_sub_of_le (card_le_card sub)

theorem belowMono (X : Finset (Fin m)) {p q : ℕ} (h : p ≤ q) :
    below X p ≤ below X q := (Nat.le_add_right _ _).trans_eq (belowSplit X h)

theorem belowGrowth (X : Finset (Fin m)) {p q : ℕ} (h : p ≤ q) :
    below X q ≤ below X p+(q-p) := by
  rw [←belowSplit X h]
  apply Nat.add_le_add_left
  rw [← Nat.card_Ico]
  exact card_le_card_of_injOn Fin.val (fun _ w => mem_Ico.mpr (mem_filter.mp w).2)
    (fun _ _ _ _ e => Fin.ext e)

theorem belowFull (X : Finset (Fin m)) {p q : ℕ} (h : p ≤ q) (w : q ≤ m)
    (full : ∀ i : Fin m, p ≤ i.val → i.val < q → i ∈ X) :
    below X q = below X p+(q-p) := by
  refine le_antisymm (belowGrowth X h) ?_
  rw [← belowSplit X h]
  apply Nat.add_le_add_left
  rw [←Nat.card_Ico]
  apply card_le_card_of_surjOn (f := Fin.val)
  intro i hi
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  let a : Fin m := ⟨i,r.trans_le w⟩
  exact ⟨a,mem_filter.mpr ⟨full a l r,l,r⟩,rfl⟩

theorem inBlock {q t i : ℕ} (l : t*q ≤ i) (g : i < (t+1)*q) : i%q=i-t*q := by
  rw [Nat.succ_mul] at g
  have e := Nat.add_mul_mod_self_right (i-t*q) t q
  rw [Nat.sub_add_cancel l,Nat.mod_eq_of_lt (show i-t*q < q by omega)] at e
  exact e

theorem countZeros (n a b t : ℕ) :
    below (catalanSet n a b) (t*(a+b)+a)=below (catalanSet n a b) (t*(a+b)) := by
  rw [←belowSplit _ (Nat.le_add_right _ a)]
  have e : within (catalanSet n a b) (t*(a+b)) (t*(a+b)+a) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨w,l,r⟩ := mem_filter.mp hi
    have u := (mem_filter.mp w).2
    change a ≤ i.val%(a+b) at u
    rw [inBlock l (by rw [Nat.succ_mul];omega)] at u
    omega
  simp [e]

theorem countOnes {t p : ℕ} (l : t*(a+b)+a ≤ p) (h : p ≤ (t+1)*(a+b)) (bnd : t+1 ≤ n) :
    below (catalanSet n a b) ((t+1)*(a+b)) =
      below (catalanSet n a b) p + ((t+1)*(a+b)-p) := by
  apply belowFull _ h (Nat.mul_le_mul_right _ bnd)
  intro i hi lt
  simp only [catalanSet,mem_filter,mem_univ,true_and]
  rw [inBlock (by omega) lt]
  omega

theorem blocksCount (a b : ℕ) {j : ℕ} (h : j ≤ n) :
    below (catalanSet n a b) (j*(a+b)) = j*b := by
  induction j with
  | zero => simp [below]
  | succ j ih =>
    rw [countOnes (t:=j) (le_refl (j*(a+b)+a)) (by rw [Nat.succ_mul];omega) h,
      countZeros,ih (by omega),Nat.succ_mul,Nat.succ_mul]
    omega

theorem catBases (n a b : ℕ) (hb : 1 ≤ b) :
    family (catalanMatroid n a b) = catalan a b n := by
  have whole := blocksCount a b (le_refl n)
  rw [belowEnd _ le_rfl] at whole
  ext X
  rw [catalanMatroid,schubertBases,whole]
  change _ ↔ X.card=n*b ∧ ∀ j : ℕ, j ≤ n → j*b ≤ below X (j*(a+b))
  refine and_congr_right (fun eq => ⟨fun h j hj => ?_,?_⟩)
  · rw [← blocksCount a b hj]
    exact h _
  intro h p
  by_cases full : n*(a+b) ≤ p
  · rw [belowEnd _ full,belowEnd _ full,whole,eq]
  let t := p/(a+b)
  have lo : t*(a+b) ≤ p := Nat.div_mul_le_self _ _
  have hi : p < (t+1)*(a+b) :=
    (Nat.div_lt_iff_lt_mul (show 0 < a+b by omega)).mp (Nat.lt_succ_self t)
  have limit : t+1 ≤ n := (Nat.div_lt_iff_lt_mul (by omega : 0 < a+b)).mpr (by omega)
  by_cases left : p ≤ t*(a+b)+a
  · apply le_trans (belowMono _ left)
    rw [countZeros,blocksCount _ _ (show t ≤ n by omega)]
    exact (h t (by omega)).trans (belowMono _ lo)
  have e := countOnes (show t*(a+b)+a ≤ p by omega) hi.le limit
  rw [blocksCount _ _ limit] at e
  have := (h _ limit).trans (belowGrowth X hi.le)
  omega

theorem catInd (n a b : ℕ) (h : 1 ≤ b) :
    matroidIndicator (catalanMatroid n a b) = indic (catalan a b n) := by
  rw [sameIndicator,catBases _ _ _ h]

theorem maximalIff (M : FinMatroid m) (X : Finset (Fin m)) :
    isBasis M X ↔ M.indep X ∧ ∀ e, M.indep (insert e X) → e ∈ X := by
  constructor
  · intro h
    exact ⟨h.1,fun e i => h.2 _ i (subset_insert e X) ▸ mem_insert_self e X⟩
  rintro ⟨hi,u⟩
  refine ⟨hi,fun Y t le => Subset.antisymm ?_ le⟩
  intro e he
  exact u e (M.subset_indep (insert_subset he le) t)

theorem uniBase (k : ℕ) (X : Finset (Fin m)) :
    isBasis (uniformMatroid k m) X ↔ X.card=min k m := by
  rw [maximalIff]
  change X.card ≤ k ∧ (∀ e, (insert e X).card ≤ k → e ∈ X) ↔ _
  have bound : X.card ≤ m := by simpa using card_le_card (subset_univ X)
  constructor
  · rintro ⟨w,f⟩
    by_cases eq : X.card=k
    · omega
    have all : X=univ := eq_univ_of_forall (fun i => by
      by_contra u
      exact u (f i (by rw [card_insert_of_notMem u];omega)))
    have size : X.card=m := by rw [all,card_univ,Fintype.card_fin]
    exact size.trans (min_eq_right (size ▸ w : m ≤ k)).symm
  intro e
  refine ⟨by omega,fun x w => ?_⟩
  by_contra u
  rw [card_insert_of_notMem u] at w
  have := card_le_card (subset_univ (insert x X))
  rw [card_insert_of_notMem u,card_univ,Fintype.card_fin] at this
  omega

def leftP (a b : ℕ) (X : Finset (Fin (a+b))) :=
  univ.filter (fun i : Fin a => Fin.castAdd b i ∈ X)
def rightP (a b : ℕ) (X : Finset (Fin (a+b))) :=
  univ.filter (fun j : Fin b => Fin.natAdd a j ∈ X)

theorem fourSlices (a b : ℕ) (X : Finset (Fin (a+b))) :
    (∀ i, leftP a b (insert (Fin.castAdd b i) X) = insert i (leftP a b X) ∧
      rightP a b (insert (Fin.castAdd b i) X) = rightP a b X) ∧
    (∀ j, leftP a b (insert (Fin.natAdd a j) X) = leftP a b X ∧
      rightP a b (insert (Fin.natAdd a j) X) = insert j (rightP a b X)) := by
  constructor <;> intro j <;> constructor <;> ext x <;>
    simp only [leftP,rightP,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,
      Fin.val_castAdd,Fin.val_natAdd,add_right_inj] <;> grind

theorem splitBase (A : FinMatroid a) (D : FinMatroid b) (X : Finset (Fin (a+b))) :
    isBasis (directSumMatroid A D) X ↔ isBasis A (leftP a b X) ∧ isBasis D (rightP a b X) := by
  simp only [maximalIff]
  let L := leftP a b
  let R := rightP a b
  obtain ⟨l,r⟩ := fourSlices a b X
  change (A.indep (L X) ∧ D.indep (R X)) ∧
    (∀ i, A.indep (L (insert i X)) ∧ D.indep (R (insert i X)) → i ∈ X) ↔ _
  constructor
  · rintro ⟨⟨ia,id⟩,h⟩
    refine ⟨⟨ia,fun i ni => ?_⟩,⟨id,fun j nj => ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,h _ ⟨by rwa [show L _ = _ from (l i).1],by rwa [show R _ = _ from (l i).2]⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,h _ ⟨by rwa [show L _ = _ from (r j).1],by rwa [show R _ = _ from (r j).2]⟩⟩
  rintro ⟨⟨ia,ha⟩,⟨id,hd⟩⟩
  refine ⟨⟨ia,id⟩,?_⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    apply (mem_filter.mp (ha j ?_)).2
    rw [← (l j).1]
    exact hj.1
  intro j hj
  apply (mem_filter.mp (hd j ?_)).2
  rw [← (r j).2]
  exact hj.2

theorem leftCount (X : Finset (Fin (a+b))) :
    (within X 0 a).card=(leftP a b X).card := by
  symm
  apply card_bij (fun i _ => Fin.castAdd b i)
  · intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,Nat.zero_le _,i.isLt⟩
  · intro i _ j _ e
    exact Fin.ext (congrArg (@Fin.val (a+b)) e)
  intro i h
  obtain ⟨u,_,r⟩ := mem_filter.mp h
  let x : Fin a := ⟨i.val,r⟩
  have eq : Fin.castAdd b x=i := Fin.ext rfl
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ u⟩,eq⟩

theorem rightCount (X : Finset (Fin (a+b))) (p q : ℕ) :
    (within X (a+p) (a+q)).card=(within (rightP a b X) p q).card := by
  symm
  apply card_bij (fun i _ => Fin.natAdd a i)
  · intro i h
    obtain ⟨u,l,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp u).2,Nat.add_le_add_left l a,Nat.add_lt_add_left r a⟩
  · intro i _ j _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  intro i h
  obtain ⟨u,l,r⟩ := mem_filter.mp h
  let x : Fin b := ⟨i.val-a,by omega⟩
  have eq : Fin.natAdd a x=i := Fin.ext (show a+(i.val-a)=i.val by omega)
  have t : x ∈ rightP a b X := mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩
  exact ⟨x,mem_filter.mpr ⟨t,show p ≤ i.val-a by omega,show i.val-a < q by omega⟩,eq⟩

def quotas (a b : ℕ) (ps : List ℕ) (X : Finset (Fin m)) :=
  ∀ j : Fin ps.length,
    let c := (ps.take j.val).sum*(a+b)
    (within X c (c+ps[j]*(a+b))).card=ps[j]*b

theorem quotaCons (a b w : ℕ) (ps : List ℕ) (X : Finset (Fin (w*(a+b)+m))) :
    quotas a b (w::ps) X ↔ (leftP (w*(a+b)) m X).card=w*b ∧
      quotas a b ps (rightP (w*(a+b)) m X) := by
  have base : (within X 0 (w*(a+b))).card=(leftP (w*(a+b)) m X).card := leftCount X
  have rest (j : Fin ps.length) :
      (within X (((w::ps).take j.succ.val).sum*(a+b))
        (((w::ps).take j.succ.val).sum*(a+b)+(w::ps)[j.succ]*(a+b))).card =
      (within (rightP (w*(a+b)) m X) ((ps.take j.val).sum*(a+b))
        ((ps.take j.val).sum*(a+b)+ps[j]*(a+b))).card := by
    simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,
      add_mul,add_assoc]
    exact rightCount X _ _
  constructor
  · intro h
    refine ⟨?_,fun j => ?_⟩
    · simpa [base] using h ⟨0,by simp⟩
    dsimp only
    rw [← rest j]
    exact h j.succ
  rintro ⟨u,v⟩ j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [base] using u
  dsimp only
  rw [rest i]
  exact v i

def chunks (a b : ℕ) (ps : List ℕ) := ps.map (fun i => (i*b,i*(a+b)))

theorem listBase (a b : ℕ) (ps : List ℕ) (X : Finset (Fin ((chunks a b ps).map Prod.snd).sum)) :
    isBasis (directSumUniformList (chunks a b ps)) X ↔ quotas a b ps X := by
  induction ps with
  | nil =>
    change isBasis emptyMatroid X ↔ _
    exact ⟨fun _ i => Fin.elim0 i,fun _ => ⟨trivial,fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | cons w ps ih =>
    change Finset (Fin (w*(a+b)+((chunks a b ps).map Prod.snd).sum)) at X
    change isBasis (directSumMatroid (uniformMatroid (w*b) (w*(a+b)))
      (directSumUniformList (chunks a b ps))) X ↔ quotas a b (w::ps) X
    rw [splitBase,uniBase,min_eq_left (Nat.mul_le_mul_left w (Nat.le_add_left b a)),ih]
    exact (quotaCons a b w ps X).symm

theorem castList (a b : ℕ) (ps : List ℕ) (eq : ((chunks a b ps).map Prod.snd).sum=m) :
    family (castMatroid eq (directSumUniformList (chunks a b ps))) =
      {X : Finset (Fin m) | quotas a b ps X} := by
  subst m
  ext X
  exact listBase a b ps X

theorem sameSum (a b : ℕ) (part : Nat.Partition n) :
    matroidIndicator (directSumUniformPart n a b part)=indic (sumUniform a b part) := by
  rw [sameIndicator]
  have e : ((chunks a b (orderedParts part)).map Prod.snd).sum=n*(a+b) := by
    simp only [chunks,List.map_map,Function.comp_def]
    rw [listMapMulSum]
    have w : (orderedParts part).sum=n := by
      rw [← Multiset.sum_coe]
      simpa [orderedParts] using part.parts_sum
    rw [w]
  exact congrArg indic (castList a b (orderedParts part) e)

theorem zSame (p : Nat.Partition n) : zLambda p = zFactor p := by
  symm
  apply prod_bij (fun i _ => i+1)
  · intro i hi
    simp at hi
    simp [hi]
  · intro i _ j _ eq
    omega
  · intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  intro _ _
  rfl

def formula (k n : ℕ) (C : FinMatroid m) (U : Nat.Partition n → FinMatroid m) : Prop :=
  (∀ x, matroidIndicator C x =
    ∑ p : Nat.Partition n, ((1:ℝ)/(zLambda p:ℝ))*matroidIndicator (U p) x) ∧
  isRelInterior (labeledMatroidPolytope k m) (matroidIndicator C)

theorem formulaIff (a b n : ℕ) (hb : 1 ≤ b) :
    formula (n*b) n (catalanMatroid n a b) (directSumUniformPart n a b) ↔ assertion a b n := by
  have loc (k d : ℕ) (x : Point d → ℝ) :
      isRelInterior (labelled k d) x ↔ x ∈ intrinsicInterior ℝ (labelled k d) :=
    sameInterior ((Set.toFinite {B : Bases d | ofRank k B}).image indic) x
  simp only [formula,assertion,catInd n a b hb,sameSum,sameHull,loc,zSame,one_div]

theorem transportFormula {m' : ℕ} (e : m=m') (C : FinMatroid m)
    (U : Nat.Partition n → FinMatroid m) :
    formula k n C U ↔ formula k n (castMatroid e C) (fun p => castMatroid e (U p)) := by
  subst m'
  rfl

theorem stdTransport {m' : ℕ} (e : m=m') :
    castMatroid e (schubertMatroid m (univ.filter (fun i => i.val%2=1))) =
      schubertMatroid m' (univ.filter (fun i => 1 ≤ i.val%(1+1))) := by
  subst m'
  change schubertMatroid m _ = _
  apply congrArg (schubertMatroid m)
  ext i
  simp
  omega

theorem listTransport {m' : ℕ} {L R : List (ℕ × ℕ)} (e : m=m')
    (l : (L.map Prod.snd).sum=m) (r : (R.map Prod.snd).sum=m') (same : L=R) :
    castMatroid e (castMatroid l (directSumUniformList L)) =
      castMatroid r (directSumUniformList R) := by
  subst R m' m
  rfl

theorem transferStd (n : ℕ) :
    formula n n (catalanMatroidStd n) (directSumUniformPartStd n) ↔ assertion 1 1 n := by
  have e : 2*n=n*(1+1) := by omega
  have c : castMatroid e (catalanMatroidStd n) = catalanMatroid n 1 1 := stdTransport e
  have u : (fun p => castMatroid e (directSumUniformPartStd n p))=directSumUniformPart n 1 1 := by
    funext p
    unfold directSumUniformPartStd directSumUniformPart
    dsimp only
    apply listTransport
    apply List.map_congr_left
    intro i _
    simp [mul_comm]
  rw [transportFormula (k:=n) e,c,u]
  simpa using formulaIff 1 1 n le_rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1640.claim_8 ↔ Audit.A1640s8.claim_1 := by
  constructor
  · intro h n hn
    exact (transferStd n).mp (h n hn)
  intro h n hn
  exact (transferStd n).mpr (h n hn)

end Sub.S1640s8
