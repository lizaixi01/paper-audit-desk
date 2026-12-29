import Mathlib
import Audit.A3636
import Audit.A3636s74

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s74

open Audit.A3636 Audit.A3636s74 Finset Matrix
variable {V E : Type} [Fintype V] [Fintype E]

private theorem val_abs {x : ℝ} (h : sgEntry x) :
    |x| = (if x ≠ 0 then 1 else 0) := by
  rcases h with h|(h|h) <;> simp [h]

private theorem overlap {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    {i j : V} (hij : i ≠ j) :
    ((univ : Finset E).filter (fun e => H i e ≠ 0 ∧ H j e ≠ 0)).card =
      if A i j ≠ 0 then 1 else 0 := by
  have hu := (h.2.2.2 i j hij).1
  have eq (e : E) : |H i e| * |H j e| = (if H i e ≠ 0 ∧ H j e ≠ 0 then (1:ℝ) else 0) := by
    rw [val_abs (h.2.1 i e),val_abs (h.2.1 j e)]
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> tauto
  simp only [eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hu
  rw [val_abs (h.1.2.2 i j)] at hu
  exact_mod_cast hu


variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem pair74 (e : sgpEdge G) :
    ∃ i j, i ≠ j ∧ ∀ v : V, e.val v = true ↔ v = i ∨ v = j := by
  obtain ⟨i,j,h,r⟩ := card_eq_two.mp e.property.1
  refine ⟨i,j,h,?_⟩
  intro v
  have z : v ∈ sgpEdgeSupport e.val ↔ v ∈ ({i,j} : Finset V) := by rw [r]
  simpa [sgpEdgeSupport] using z

private theorem unique74 {e f : sgpEdge G} {i j : V} (h : i ≠ j)
    (a : e.val i = true) (b : e.val j = true) (c : f.val i = true) (d : f.val j = true) :
    e = f := by
  obtain ⟨x,y,_,u⟩ := pair74 e
  obtain ⟨z,w,_,v⟩ := pair74 f
  have aa := (u _).mp a
  have bb := (u _).mp b
  have cc := (v _).mp c
  have dd := (v _).mp d
  apply Subtype.ext
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [u,v];grind

private theorem edge74 {i j : V} (h : G.Adj i j) :
    ∃ e : sgpEdge G, e.val i = true ∧ e.val j = true := by
  let a := fun v => decide (v = i ∨ v = j)
  have ha : sgpEdgeSupport a = {i,j} := by ext v;simp [sgpEdgeSupport,a]
  refine ⟨⟨a,?_,?_⟩,by simp [a],by simp [a]⟩
  · rw [ha]
    simp [h.ne]
  · intro u v hu hv hn
    simp only [a,decide_eq_true_eq] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact h | exact h.symm | contradiction

-- The support of a column is exactly a two-element edge.
private def support74 (G : SimpleGraph V) [DecidableRel G.Adj] (η : sgpEdge G → V → ℝ) :=
  (∀ e v, e.val v = true → sgSign (η e v)) ∧ (∀ e v, e.val v = false → η e v = 0)
private def inc74 (η : sgpEdge G → V → ℝ) : Matrix V (sgpEdge G) ℝ := Matrix.of fun i e => η e i

private theorem entry74 {η : sgpEdge G → V → ℝ} (h : support74 G η) (e : sgpEdge G) (i : V) :
    sgEntry (η e i) ∧ (η e i ≠ 0 ↔ e.val i = true) ∧
      |η e i| = if e.val i = true then (1:ℝ) else 0 := by
  cases t : e.val i
  · simp [h.2 e i t,sgEntry]
  · rcases h.1 e i t with u|u <;> norm_num [sgEntry,sgSign,u]

private theorem col74 {η : sgpEdge G → V → ℝ} (h : support74 G η) (e : sgpEdge G) :
    ∑ i, |η e i| = 2 := by
  simp_rw [fun i => (entry74 h e i).2.2]
  have eq : (univ.filter fun i => e.val i = true).card = 2 := e.property.1
  rw [← sum_filter,sum_const,eq]
  norm_num

private theorem line74 {η : sgpEdge G → V → ℝ} (h : support74 G η) [DecidableEq (sgpEdge G)] :
    sgpLineAdjOfIncidence G η = sgLine (inc74 η) := by
  ext e f
  by_cases a : e = f
  · subst f
    have q (i : V) : η e i * η e i = |η e i| := by
      rcases (entry74 h e i).1 with u|(u|u) <;> norm_num [u]
    simp [sgpLineAdjOfIncidence,sgLine,inc74,q,col74 h]
  · simp [sgpLineAdjOfIncidence,sgLine,inc74,a]

private theorem val74 {η : sgpEdge G → V → ℝ} (h : support74 G η)
    [DecidableEq (sgpEdge G)] (e f : sgpEdge G) :
    (sgpLineRel G e f → sgUL (inc74 η) e f = 1) ∧
    (¬ sgpLineRel G e f → sgUL (inc74 η) e f = 0) := by
  have zero (i : V) (m : ¬(e.val i = true ∧ f.val i = true)) : |η e i| * |η f i| = 0 := by
    rw [(entry74 h e i).2.2,(entry74 h f i).2.2]
    split_ifs <;> simp_all only [zero_mul,mul_zero] <;> tauto
  rw [sgUL,of_apply]
  change (sgpLineRel G e f → (if e = f then 0 else ∑ i, |η e i| * |η f i|) = 1) ∧
    (¬ sgpLineRel G e f → (if e = f then 0 else ∑ i, |η e i| * |η f i|) = 0)
  constructor
  · rintro ⟨hne,i,u,v⟩
    rw [if_neg hne,sum_eq_single_of_mem i (mem_univ _)]
    · rw [(entry74 h e i).2.2,(entry74 h f i).2.2,if_pos u,if_pos v,one_mul]
    · intro j _ hj
      exact zero j (fun t => hne (unique74 hj t.1 u t.2 v))
  · intro hn
    split
    · rfl
    next hne => exact sum_eq_zero fun i _ => zero i (fun t => hn ⟨hne,i,t⟩)

private theorem pos74 {η : sgpEdge G → V → ℝ} (h : support74 G η)
    [DecidableEq (sgpEdge G)] :
    sgpIsAllPositiveLineAdj G (sgpLineAdjOfIncidence G η) ↔ sgLine (inc74 η) = sgUL (inc74 η) := by
  rw [line74 h]
  constructor
  · rintro ⟨a,c⟩
    ext e f
    by_cases m : sgpLineRel G e f
    · exact (a e f m).trans ((val74 h e f).1 m).symm
    · exact (c e f m).trans ((val74 h e f).2 m).symm
  · intro eq
    rw [eq]
    exact ⟨fun i j => (val74 h i j).1,fun i j => (val74 h i j).2⟩

private noncomputable def mat74 (G : SimpleGraph V) [DecidableRel G.Adj] : SgM V :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

private theorem positive74 (G : SimpleGraph V) [DecidableRel G.Adj] : sgPositive (mat74 G) := by
  refine ⟨⟨fun i => by simp [mat74],fun i j => ?_,fun i j => ?_⟩,fun i j => ?_⟩
  · rw [mat74,of_apply,of_apply]
    exact if_congr (G.adj_comm i j) rfl rfl
  · by_cases h : G.Adj i j <;> simp [mat74,h,sgEntry,sgSign]
  · by_cases h : G.Adj i j <;> simp [mat74,h]

private theorem valid74 {η : sgpEdge G → V → ℝ} (h : support74 G η)
    [Fintype (sgpEdge G)] {A : SgM V} (g : sgGraph A)
    (a : ∀ i j, |A i j| = mat74 G i j)
    (u : ∀ e : sgpEdge G, ∀ i j, i ≠ j → e.val i = true → e.val j = true →
      η e i * η e j = -A i j) : sgInc A (inc74 η) := by
  refine ⟨g,fun i e => (entry74 h e i).1,col74 h,?_⟩
  intro i j hn
  constructor
  · rw [a,mat74,of_apply]
    have zero (e : sgpEdge G) (q : ¬(e.val i = true ∧ e.val j = true)) :
        |η e i| * |η e j| = 0 := by
      rw [(entry74 h e i).2.2,(entry74 h e j).2.2]
      split_ifs <;> simp_all only [zero_mul,mul_zero] <;> tauto
    by_cases hij : G.Adj i j
    · obtain ⟨e,b,c⟩ := edge74 hij
      rw [if_pos hij,sum_eq_single_of_mem e (mem_univ _)]
      · change |η e i| * |η e j| = 1
        rw [(entry74 h e i).2.2,(entry74 h e j).2.2,if_pos b,if_pos c,one_mul]
      · exact fun f _ hf => zero f (fun t => hf (unique74 hn t.1 t.2 b c))
    · rw [if_neg hij]
      exact sum_eq_zero fun e _ => zero e (fun t => hij (e.property.2 i j t.1 t.2 hn))
  · intro e p q
    exact u e i j hn ((entry74 h e i).2.1.mp p) ((entry74 h e j).2.1.mp q)


private theorem third74 (T : Audit.A3636.claim_74) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let N := sgpLineAdjOfIncidence G (sgpNegativeIncidence G)
    sgpIsAllNegativeLineAdj G N ∧ sgpIsAllPositiveLineAdj G (sgpNegateSignedAdj N) := by
  classical
  let η := sgpNegativeIncidence G
  have h : support74 G η := by
    exact ⟨fun e i t => Or.inl (by simp [η,sgpNegativeIncidence,t]),
      fun e i t => by simp [η,sgpNegativeIncidence,t]⟩
  letI : Fintype (sgpEdge G) := Fintype.ofFinite _
  have a := positive74 G
  have g : sgGraph (-mat74 G) := by
    refine ⟨fun i => by simp [a.1.1],fun i j => by simp [a.1.2.1 i j],?_⟩
    intro i j
    by_cases e : G.Adj i j <;> simp [mat74,e,sgEntry,sgSign]
  have q : sgInc (-mat74 G) (inc74 η) := by
    apply valid74 h g
    · exact fun i j => by rw [Matrix.neg_apply,abs_neg,abs_of_nonneg (a.2 i j)]
    · intro e i j hn u v
      simp [η,sgpNegativeIncidence,u,v,mat74,e.property.2 i j u v hn]
  have t := (T.1 V _ _ _ a q).1.2
  have l : sgAbsH (inc74 η) = inc74 η := by
    ext i e
    cases u : e.val i <;> simp [sgAbsH,inc74,η,sgpNegativeIncidence,u]
  rw [l] at t
  have eq : sgpLineAdjOfIncidence G η = -sgUL (inc74 η) := by rw [line74 h,← t,neg_neg]
  change sgpIsAllNegativeLineAdj G (sgpLineAdjOfIncidence G η) ∧
    sgpIsAllPositiveLineAdj G (-(sgpLineAdjOfIncidence G η))
  rw [eq,neg_neg]
  refine ⟨⟨?_,?_⟩,fun i j => (val74 h i j).1,fun i j => (val74 h i j).2⟩
  · intro i j u
    rw [Matrix.neg_apply,(val74 h i j).1 u]
  · intro i j u
    rw [Matrix.neg_apply,(val74 h i j).2 u,neg_zero]

private theorem back74 (T : Audit.A3636s74.claim_1) : Audit.A3636.claim_74 := by
  classical
  constructor
  · intro V E _ _ _ A H _ _
    have he : sgU (sgUL H) = sgUL H := by
      ext i j
      rw [sgU,of_apply,abs_of_nonneg]
      simp only [sgUL,of_apply]
      split
      · exact le_rfl
      · exact sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hl : -sgLine (sgAbsH H) = sgUL H := by
      ext i j
      by_cases h : i = j <;> simp [sgLine,sgAbsH,sgUL,h]
    exact ⟨⟨he,hl⟩,by rw [he],by rw [he],by rw [he],by rw [he]⟩
  · by_contra hn
    apply T.2.1
    intro V _ _ G _ M e
    obtain ⟨η,h,rfl⟩ := e
    letI : Fintype (sgpEdge G) := Fintype.ofFinite _
    have u : support74 G η := ⟨h.1,h.2.1⟩
    have a := positive74 G
    have q : sgInc (mat74 G) (inc74 η) := by
      apply valid74 u a.1 (fun i j => abs_of_nonneg (a.2 i j))
      intro e i j ne p y
      rw [h.2.2 e i j ne p y]
      simp [mat74,e.property.2 i j p y ne]
    apply (pos74 u).mpr
    by_contra bad
    exact hn ⟨V,sgpEdge G,inferInstance,inferInstance,inferInstance,mat74 G,inc74 η,a,q,bad⟩

-- Recover each column by its support. Simplicity follows from the
-- absolute row overlap being one for adjacent vertices and zero otherwise.
private theorem columns74 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    (g : ∀ i j, G.Adj i j ↔ A i j ≠ 0) :
    ∃ f : E ≃ sgpEdge G, ∀ e i, (f e).val i = true ↔ H i e ≠ 0 := by
  classical
  let b := fun e i => decide (H i e ≠ 0)
  have c (e : E) : (sgpEdgeSupport (b e)).card = 2 := by
    have hs := h.2.2.1 e
    simp only [fun i => val_abs (h.2.1 i e),← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
    simp only [sgpEdgeSupport,b,decide_eq_true_eq]
    exact_mod_cast hs
  have adj (e : E) (i j : V) (u : b e i = true) (v : b e j = true) (hn : i ≠ j) : G.Adj i j := by
    have hi : H i e ≠ 0 := of_decide_eq_true u
    have hj : H j e ≠ 0 := of_decide_eq_true v
    rw [g]
    intro m
    exact mul_ne_zero hi hj (((h.2.2.2 i j hn).2 _ hi hj).trans (by simp [m]))
  let f := fun e => (⟨b e,c e,adj e⟩ : sgpEdge G)
  have p (e i) : (f e).val i = true ↔ H i e ≠ 0 := by simp [f,b]
  have one (i j) (hn : i ≠ j) (u : G.Adj i j) :
      (univ.filter fun e => H i e ≠ 0 ∧ H j e ≠ 0).card = 1 := by
    rw [overlap h hn,if_pos ((g i j).mp u)]
  have bij : Function.Bijective f := by
    constructor
    · intro e d he
      obtain ⟨i,j,hn,t⟩ := pair74 (f e)
      have u := (t i).mpr (Or.inl rfl)
      have v := (t j).mpr (Or.inr rfl)
      have hg := (f e).property.2 _ _ u v hn
      apply card_le_one.mp (one i j hn hg).le e _ d _
      · exact mem_filter.mpr ⟨mem_univ _,(p e _).mp u,(p e _).mp v⟩
      · rw [he] at u v
        exact mem_filter.mpr ⟨mem_univ _,(p d _).mp u,(p d _).mp v⟩
    · intro e
      obtain ⟨i,j,hn,t⟩ := pair74 e
      have u := (t i).mpr (Or.inl rfl)
      have v := (t j).mpr (Or.inr rfl)
      have hg := e.property.2 _ _ u v hn
      obtain ⟨d,hd⟩ := card_pos.mp (show 0 < _ by rw [one i j hn hg];decide :
        0 < (univ.filter fun e => H i e ≠ 0 ∧ H j e ≠ 0).card)
      obtain ⟨x,y⟩ := (mem_filter.mp hd).2
      exact ⟨d,unique74 hn ((p d i).mpr x) ((p d j).mpr y) u v⟩
  exact ⟨Equiv.ofBijective f bij,p⟩

private theorem transfer74 [DecidableEq E] {A : SgM V} {H : Matrix V E ℝ}
    (a : sgPositive A) (h : sgInc A H) (g : ∀ i j, G.Adj i j ↔ A i j ≠ 0)
    (univPos : ∀ M, sgpIsPositiveLineAdj G M → sgpIsAllPositiveLineAdj G M) :
    sgLine H = sgUL H := by
  classical
  obtain ⟨f,p⟩ := columns74 h g
  let η := fun (e : sgpEdge G) i => H i (f.symm e)
  have r (e : sgpEdge G) (i : V) : e.val i = true ↔ η e i ≠ 0 := by simpa [η] using p (f.symm e) i
  have u : sgpIsIncidencePositive G η := by
    refine ⟨?_,?_,?_⟩
    · intro e i t
      exact (h.2.1 i (f.symm e)).resolve_left ((r _ _).mp t)
    · intro e i t
      by_contra n
      exact Bool.false_ne_true (t.symm.trans ((r _ _).mpr n))
    · intro e i j hn x y
      have ne := (g i j).mp (e.property.2 _ _ x y hn)
      have t := (h.2.2.2 _ _ hn).2 (f.symm e) ((r _ _).mp x) ((r _ _).mp y)
      rcases (a.1.2.2 i j).resolve_left ne with z|z
      · rw [z] at t;exact t
      · have s := a.2 i j
        linarith
  have eq := (pos74 (G := G) (η := η) ⟨u.1,u.2.1⟩).mp (univPos _ ⟨η,u,rfl⟩)
  ext e d
  have z := congrArg (fun M : SgM (sgpEdge G) => M (f e) (f d)) eq
  simpa [sgLine,sgUL,inc74,η,f.injective.eq_iff] using z

theorem solution : Audit.A3636.claim_74 ↔ Audit.A3636s74.claim_1 := by
  classical
  refine ⟨?_,back74⟩
  intro T
  refine ⟨?_,?_,?_⟩
  · intro V _ _ G _
    rfl
  · intro H
    obtain ⟨V,E,v,e,d,A,K,a,h,t⟩ := T.2
    let G : SimpleGraph V := ⟨fun i j => A i j ≠ 0,⟨fun i j u => by rwa [a.1.2.1 j i]⟩,
      ⟨fun i u => u (a.1.1 i)⟩⟩
    exact t (transfer74 a h (G := G) (fun _ _ => Iff.rfl) (H G))
  · intro V _ _ G _
    exact third74 T G

end Sub.S3636s74
