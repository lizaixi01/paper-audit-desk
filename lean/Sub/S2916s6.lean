import Mathlib
import Audit.A2916
import Audit.A2916s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s6

open Audit.A2916 Finset
open scoped Classical

private def headAt {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (j : Fin k) : Fin n :=
  if h : j.val = 0 then i else f ⟨j.val-1,by omega⟩

private theorem atPos {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (a : Fin (k-1)) :
    headAt hk i f ⟨a.val+1,by omega⟩ = f a := by
  simp [headAt]

private theorem headSet {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n) :
    univ.image (headAt hk i f) = insert i (univ.image f) := by
  ext v
  rw [mem_insert,mem_image,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    unfold headAt
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,mem_univ _,rfl⟩
  · rintro (rfl|⟨a,_,rfl⟩)
    · exact ⟨⟨0,hk⟩,mem_univ _,by simp [headAt]⟩
    · exact ⟨_,mem_univ _,atPos hk i f a⟩

private theorem scalarPart {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (i : Fin n) (x : Fin n → ℝ) (r : ℝ) :
    tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i =
      r * x i ^ (k-1) - (G.degree i : ℝ) * x i ^ (k-1) := by
  let a : Fin (k-1) → Fin n := fun _ => i
  unfold tensorApply
  change (∑ f, (r * idTensor k n (headAt hk i f) - degTensor G (headAt hk i f)) *
    ∏ j, x (f j)) = _
  rw [Finset.sum_eq_single a]
  · have h : headAt hk i a = fun _ => i := by
      funext j
      simp [headAt,a]
    simp [h,idTensor,degTensor,a,sub_mul]
  · intro f _ ne
    have bad : ¬∀ b c, headAt hk i f b = headAt hk i f c := by
      intro all
      apply ne
      funext j
      rw [← atPos hk i f j,all _ ⟨0,hk⟩]
      simp [headAt,a]
    simp [idTensor,degTensor,bad]
  · simp

private theorem weigh {m n : ℕ} (s : Finset (Fin n)) (num : s.card = m)
    (x : Fin n → ℝ) :
    (∑ f : Fin m → Fin n with univ.image f = s,
      1 / (m.factorial : ℝ) * ∏ j, x (f j)) = ∏ u ∈ s, x u := by
  let p : Fin m ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,num])).symm
  let t (a : Fin m ≃ s) (i : Fin m) := (a i).val
  have eq : (∑ a : Fin m ≃ s, (1 / (m.factorial : ℝ)) * ∏ u ∈ s, x u) =
      ∏ u ∈ s, x u := by
    rw [sum_const,card_univ,Fintype.card_equiv p,Fintype.card_fin,nsmul_eq_mul]
    have nonzero : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← eq]
  symm
  refine Finset.sum_bij (fun a _ => t a) ?_ ?_ ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext u
    rw [mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (a i).property
    · intro h
      exact ⟨a.symm ⟨u,h⟩,mem_univ _,by simp [t]⟩
  · intro a _ b _ h
    apply Equiv.ext
    intro j
    exact Subtype.ext (congrFun h j)
  · intro f hf
    have img := (mem_filter.mp hf).2
    let g : Fin m → s := fun j => ⟨f j,by rw [← img]; exact mem_image_of_mem _ (mem_univ _)⟩
    have onto : Function.Surjective g := by
      rintro ⟨u,h⟩
      rw [← img] at h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨i,Subtype.ext hi⟩
    have bij := (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨onto,by rw [Fintype.card_fin,Fintype.card_coe,num]⟩
    exact ⟨Equiv.ofBijective g bij,mem_univ _,rfl⟩
  · intro a _
    have h := (a.prod_comp (fun u => x u.val)).trans (prod_coe_sort s x)
    exact congrArg (fun v : ℝ => 1 / (m.factorial : ℝ) * v) h.symm

private theorem contribution {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (i : Fin n) (x : Fin n → ℝ) :
    tensorApply hk (adjTensor G) x i =
      ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  let tag (f : Fin (k-1) → Fin n) := insert i (univ.image f)
  let val (f : Fin (k-1) → Fin n) :=
    1 / ((k-1).factorial : ℝ) * ∏ j, x (f j)
  let E := G.edges.filter (fun e => i ∈ e)
  have regroup : tensorApply hk (adjTensor G) x i =
      ∑ f with tag f ∈ E, val f := by
    rw [sum_filter]
    unfold tensorApply
    apply Finset.sum_congr rfl
    intro f _
    change adjTensor G (headAt hk i f) * _ = _
    simp only [adjTensor,headSet,E,mem_filter,tag,mem_insert_self,and_true,val]
    split <;> simp_all only [zero_mul]
  rw [regroup,← sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨mem,hi⟩ := mem_filter.mp he
  have num : (e.erase i).card = k-1 := by rw [card_erase_of_mem hi,G.uniform _ mem]
  have sel : (univ.filter (fun f => tag f = e)) =
      univ.filter (fun f : Fin (k-1) → Fin n => univ.image f = e.erase i) := by
    ext f
    simp only [mem_filter,mem_univ,true_and,tag]
    constructor
    · intro eq
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        rw [← eq] at mem
        exact (mem_insert.mp mem).resolve_left ne
      · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin,num])
    · intro eq
      rw [eq,insert_erase hi]
  rw [sel]
  exact weigh _ num x

private theorem vectorEq {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (r : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (laplacianTensor G) r x ↔
      x ≠ 0 ∧ ∀ i, r * x i ^ (k-1) =
        (G.degree i : ℝ) * x i ^ (k-1) -
          ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => r * idTensor k n j - laplacianTensor G j) x i =
      tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i +
      tensorApply hk (adjTensor G) x i := by
    unfold tensorApply
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    unfold laplacianTensor
    ring
  rw [expand, scalarPart, contribution]
  constructor <;> intro h <;> linarith
private theorem signEq {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (r : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (signlessLaplacianTensor G) r x ↔
      x ≠ 0 ∧ ∀ i, r * x i ^ (k-1) =
        (G.degree i : ℝ) * x i ^ (k-1) +
          ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => r * idTensor k n j - signlessLaplacianTensor G j) x i =
      tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i -
      tensorApply hk (adjTensor G) x i := by
    unfold tensorApply
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    unfold signlessLaplacianTensor
    ring
  rw [expand, scalarPart, contribution]
  constructor <;> intro h <;> linarith
private theorem flat {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k)
    (i : Fin n) (f : Fin (k-1) → Fin n) :
    degTensor G (headAt hk i f) =
      if ∀ j, f j = i then (G.degree i : ℝ) else 0 := by
  by_cases z : ∀ j, f j = i
  · have eq : headAt hk i f = fun _ => i := by funext j; simp [headAt,z]
    simp [degTensor,eq,z]
  · have ne : ¬∀ b c,headAt hk i f b = headAt hk i f c := by
      intro a
      apply z
      intro j
      rw [← atPos hk i f j,a _ ⟨0,hk⟩]
      simp [headAt]
    simp [degTensor,z,ne]

private theorem fixed {k n : ℕ} (G : KUniformHypergraph k n) (T : Tensor k n)
    (hk : 1 ≤ k) (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk T b x ↔ x ≠ 0 ∧ ∀ i, b * x i ^ (k-1) = tensorApply hk T x i := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => b * idTensor k n j - T j) x i =
      tensorApply hk (fun j => b * idTensor k n j - degTensor G j) x i -
      tensorApply hk (fun j => 0 * idTensor k n j - degTensor G j) x i -
      tensorApply hk T x i := by
    unfold tensorApply
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    ring
  rw [expand,scalarPart,scalarPart]
  constructor <;> intro h <;> linarith

private theorem topBound {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k)
    (T : Tensor k n) : BddAbove {b : ℝ | IsHEigenvalue hk T b} := by
  let cost (i : Fin n) := ∑ f, |T (headAt hk i f)|
  refine ⟨∑ i, cost i,?_⟩
  rintro b ⟨x,p⟩
  obtain ⟨nx,eq⟩ := (fixed G T hk b x).mp p
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |x i|) ⟨j,mem_univ _⟩
  have gt : 0 < |x i| := lt_of_lt_of_le (abs_pos.mpr nj) (hi j (mem_univ _))
  have le : cost i ≤ ∑ t, cost t :=
    single_le_sum (f := cost) (fun a _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  apply le_trans (le_abs_self b)
  apply le_trans _ le
  apply le_of_mul_le_mul_right _ (pow_pos gt (k-1))
  rw [← abs_pow,← abs_mul,eq]
  change |∑ f, T (headAt hk i f) * ∏ j, x (f j)| ≤ cost i * _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold cost
  rw [sum_mul,abs_pow]
  apply sum_le_sum
  intro f _
  rw [abs_mul,abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have prodMax (s : Finset (Fin (k-1))) :
      (∏ j ∈ s, |x (f j)|) ≤ |x i| ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
      exact mul_le_mul (hi _ (mem_univ _)) ih
        (prod_nonneg fun _ _ => abs_nonneg _) gt.le
  simpa using prodMax univ

private theorem existsDegree {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    {b : ℝ | IsHEigenvalue hk (laplacianTensor G) b}.Nonempty ∧
    {b : ℝ | IsHEigenvalue hk (signlessLaplacianTensor G) b}.Nonempty := by
  have sz := G.hk
  let v : Fin n := ⟨0,by have := G.hn;omega⟩
  let x : Fin n → ℝ := fun j => if j = v then 1 else 0
  have nx : x ≠ 0 := Function.ne_iff.mpr ⟨v,by simp [x]⟩
  have eraseZero (i : Fin n) :
      (∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i,x s) = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨m,hi⟩ := mem_filter.mp he
    have large : 1 < (e.erase i).card := by rw [card_erase_of_mem hi,G.uniform e m];omega
    obtain ⟨u,hu,ne⟩ := exists_mem_ne large v
    exact prod_eq_zero hu (if_neg ne)
  have diag (i : Fin n) :
      (G.degree v : ℝ) * x i ^ (k-1) = (G.degree i : ℝ) * x i ^ (k-1) := by
    by_cases z : i = v
    · rw [z]
    · simp [x,z,zero_pow (by omega : k-1 ≠ 0)]
  constructor
  · refine ⟨_,x,(vectorEq G hk (G.degree v) x).mpr ⟨nx,?_⟩⟩
    intro i
    rw [eraseZero,sub_zero,diag]
  · refine ⟨_,x,(signEq G hk (G.degree v) x).mpr ⟨nx,?_⟩⟩
    intro i
    rw [eraseZero,add_zero,diag]

private theorem hom {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (x : Fin n → ℝ)
    (i : Fin n) (c : ℝ) :
    tensorApply hk T (c • x) i = c ^ (k-1) * tensorApply hk T x i := by
  unfold tensorApply
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [Pi.smul_apply, smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin]
  ring


private theorem topAny {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) (T : Tensor k n)
    (ne : {b : ℝ | IsHEigenvalue hk T b}.Nonempty) :
    IsGreatest {b : ℝ | IsHEigenvalue hk T b} (largestHEigenvalue hk T) := by
  let S := {r : ℝ | IsHEigenvalue hk T r}
  let B := Metric.sphere (0 : Fin n → ℝ) 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (i : Fin n) (p : ℝ × B) :=
    tensorApply hk (fun j => p.1 * idTensor k n j - T j) p.2.val i
  let D := ⋂ i, {p | F i p = 0}
  have closeD : IsClosed D := by
    apply isClosed_iInter
    intro i
    apply isClosed_eq _ continuous_const
    unfold F tensorApply
    apply continuous_finsetSum
    intro f _
    apply Continuous.mul
    · exact (continuous_fst.mul continuous_const).sub continuous_const
    refine continuous_finsetProd (f := fun j (a : ℝ × B) => a.2.val (f j)) univ ?_
    intro j _
    exact (continuous_apply (f j)).comp (continuous_subtype_val.comp continuous_snd)
  have imageD : S = Prod.fst '' D := by
    ext r
    constructor
    · rintro ⟨x,hx,eq⟩
      have mem : ‖x‖⁻¹ • x ∈ B := by
        simpa [B,Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hx
      refine ⟨(r,⟨_,mem⟩),Set.mem_iInter.mpr ?_,rfl⟩
      intro i
      change tensorApply hk (fun j => r * idTensor k n j - T j) (‖x‖⁻¹ • x) i = 0
      rw [hom,eq,mul_zero]
    · rintro ⟨⟨a,x⟩,mem,rfl⟩
      refine ⟨x.val,?_,fun i => Set.mem_iInter.mp mem i⟩
      have hx := x.property
      intro z
      simp [B,Metric.mem_sphere,z] at hx
  have cls : IsClosed S := imageD.symm ▸ isClosedMap_fst_of_compactSpace D closeD
  have bd := topBound G hk T
  exact ⟨cls.csSup_mem ne bd,fun {_} hb => le_csSup bd hb⟩

open Audit.A2916s6 hiding laplacianTensor signlessLaplacianTensor

private theorem compareL {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (laplacianTensor G) b x ↔
    isHEigenpair (k := k) (Audit.A2916s6.laplacianTensor (k := k) G.edges) b x := by
  rw [fixed G]
  unfold isHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply iff_of_eq
  apply congrArg (fun t => b * x i ^ (k-1) = t)
  unfold tensorApply applyTensor
  apply sum_congr rfl
  intro f _
  apply congrArg (fun t => t * ∏ j, x (f j))
  change laplacianTensor G (headAt hk i f) = _
  unfold laplacianTensor Audit.A2916s6.laplacianTensor degreeTensor adjacencyTensor adjTensor
  rw [flat,headSet,one_div]
  rfl

private theorem compareSetL {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    {b : ℝ | IsHEigenvalue hk (laplacianTensor G) b} =
    {b : ℝ | ∃ x, isHEigenpair (k := k) (Audit.A2916s6.laplacianTensor (k := k) G.edges) b x} := by
  ext b
  exact exists_congr (compareL G hk b)
private theorem compareQ {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (signlessLaplacianTensor G) b x ↔
    isHEigenpair (k := k) (Audit.A2916s6.signlessLaplacianTensor (k := k) G.edges) b x := by
  rw [fixed G]
  unfold isHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply iff_of_eq
  apply congrArg (fun t => b * x i ^ (k-1) = t)
  unfold tensorApply applyTensor
  apply sum_congr rfl
  intro f _
  apply congrArg (fun t => t * ∏ j, x (f j))
  change signlessLaplacianTensor G (headAt hk i f) = _
  unfold signlessLaplacianTensor Audit.A2916s6.signlessLaplacianTensor degreeTensor adjacencyTensor adjTensor
  rw [flat,headSet,one_div]
  rfl

private theorem compareSetQ {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    {b : ℝ | IsHEigenvalue hk (signlessLaplacianTensor G) b} =
    {b : ℝ | ∃ x, isHEigenpair (k := k) (Audit.A2916s6.signlessLaplacianTensor (k := k) G.edges) b x} := by
  ext b
  exact exists_congr (compareQ G hk b)

theorem solution : Audit.A2916.claim_6 ↔ Audit.A2916s6.claim_1 := by
  constructor
  · intro h k n E hk hn he ev hu core f hf u v topL topQ
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,he⟩
    have p := h G ev core f hf
    have leq := topL.csSup_eq
    have qeq := topQ.csSup_eq
    have hk1 : 1 ≤ k := by omega
    have ee : largestHEigenvalue hk1 (laplacianTensor G) = u :=
      (congrArg sSup (compareSetL G hk1)).trans leq
    have ff : largestHEigenvalue hk1 (signlessLaplacianTensor G) = v :=
      (congrArg sSup (compareSetQ G hk1)).trans qeq
    rw [ee,ff] at p
    constructor
    · intro x nonneg pair
      have t := (compareL G hk1 u _).mp (p.1 x nonneg ((compareQ G hk1 _ _).mpr pair))
      refine ⟨_,t,?_,?_⟩
      · intro e m
        exact if_pos (mem_image_of_mem f m)
      · intro j off
        apply if_neg
        intro a
        obtain ⟨e,m,eq⟩ := mem_image.mp a
        exact off e m eq.symm
    · intro x pair
      exact ⟨fun j => |x j|,fun _ => abs_nonneg _,
        (compareQ G hk1 v _).mp (p.2 x ((compareL G hk1 _ _).mpr pair)),fun _ => rfl⟩
  · intro h k n G ev core f hf
    have hk : 1 ≤ k := by have := G.hk;omega
    obtain ⟨nl,nq⟩ := existsDegree G hk
    have tl := topAny G hk _ nl
    have tq := topAny G hk _ nq
    rw [compareSetL G hk] at tl
    rw [compareSetQ G hk] at tq
    obtain ⟨pl,pq⟩ := h k n G.edges G.hk G.hn G.nonempty_edges ev G.uniform core f hf _ _ tl tq
    constructor
    · intro x pos px
      obtain ⟨y,py,a,b⟩ := pl x pos ((compareQ G hk _ _).mp px)
      have ey : y = fun j => if j ∈ G.edges.image f then -x j else x j := by
        funext j
        by_cases z : j ∈ G.edges.image f
        · rw [if_pos z]
          obtain ⟨e,m,rfl⟩ := mem_image.mp z
          exact a e m
        · rw [if_neg z]
          exact b j (fun e m eq => z (mem_image.mpr ⟨e,m,eq.symm⟩))
      rw [← ey]
      exact (compareL G hk _ _).mpr py
    · intro x px
      obtain ⟨y,_,py,a⟩ := pq x ((compareL G hk _ _).mp px)
      have ey : y = fun j => |x j| := funext a
      rw [← ey]
      exact (compareQ G hk _ _).mpr py

end Sub.S2916s6
