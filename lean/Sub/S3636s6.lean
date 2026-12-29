import Mathlib
import Audit.A3636
import Audit.A3636s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s6

open Audit.A3636 Audit.A3636s6 Finset Matrix
variable {V : Type}

private def chain1 (A : Matrix V V ℝ) (v : ℕ → V) (n : ℕ) : Prop :=
  ∀ i, i < n → A (v i) (v (i+1)) ≠ 0

private noncomputable def weight1 (A : Matrix V V ℝ) (v : ℕ → V) (n : ℕ) :=
  ∏ i ∈ range n, A (v i) (v (i+1))

private theorem split1 (A : Matrix V V ℝ) (v : ℕ → V) (i j : ℕ) :
    weight1 A v (i+j) = weight1 A v i * weight1 A (fun k => v (i+k)) j := by
  simp only [weight1,prod_range_add,Nat.add_assoc]

private theorem walk1 (A : Matrix V V ℝ) (v : ℕ → V) (n : ℕ) (h : chain1 A v n) :
    ∃ k, rdWalk A (v 0) (v n) n k (weight1 A v n) := by
  induction n generalizing v with
  | zero =>
    simp only [weight1,range_zero,prod_empty]
    exact ⟨_,rdWalk.stop _⟩
  | succ n ih =>
    obtain ⟨k,w⟩ := ih (fun i => v (i+1)) (fun i hi => h _ (by omega))
    have he : weight1 A v (n+1) = A (v 0) (v 1) * weight1 A (fun i => v (i+1)) n := by
      unfold weight1
      rw [prod_range_succ',mul_comm]
    rw [he]
    exact ⟨_,rdWalk.step (h 0 (by omega)) w⟩

private theorem chainOf1 {A : Matrix V V ℝ} {x y : V} {n k : ℕ} {t : ℝ} (w : rdWalk A x y n k t) :
    ∃ v, v 0 = x ∧ v n = y ∧ chain1 A v n ∧ weight1 A v n = t := by
  induction w with
  | stop x =>
    exact ⟨fun _ => x,rfl,rfl,by simp [chain1],by simp [weight1]⟩
  | @step x y z m k t e r ih =>
    obtain ⟨v,h0,hm,h,hs⟩ := ih
    let u : ℕ → V := fun i => if i = 0 then x else v (i-1)
    have hu : ∀ i, u (i+1) = v i := by simp [u]
    refine ⟨u,by simp [u],(hu m).trans hm,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa [u,h0] using e
      | succ i => rw [hu,hu]; exact h i (by omega)
    · unfold weight1 at *
      rw [prod_range_succ']
      simp only [hu]
      rw [hs,mul_comm]
      simp [u,h0]

private theorem short1 (A : Matrix V V ℝ) (g : rdGraph A) (v : ℕ → V) (n : ℕ)
    (c : v n = v 0) (h : chain1 A v n) (hn : n < 3) : weight1 A v n = 1 := by
  interval_cases n
  · simp [weight1]
  · exact (h 0 (by decide) (by simpa only [zero_add,c] using g.diag (v 0))).elim
  · have he := h 0 (by decide)
    rw [show (0:ℕ)+1=1 by rfl] at he
    have sy := g.sym (v 1) (v 0)
    rcases g.sign _ _ he with e|e <;> norm_num [weight1,prod_range_succ,c,sy,e]
private theorem concat14 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z a b (s*t) := by
  induction w with
  | stop => rw [one_mul];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [mul_assoc]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x a b s := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    have q := concat14 v (rdWalk.step he (rdWalk.stop x))
    rwa [mul_one,g.sym y x,mul_comm] at q

private theorem stable14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} (h : rdLocal A x)
    (hy : y ∈ rdComp A x) : rdLocal A y := by
  obtain ⟨_,_,s,w⟩ := hy
  obtain ⟨_,_,r⟩ := reverse14 g w
  obtain ⟨_,_,q⟩ := concat14 w r
  have a := h _ _ _ q
  intro n k t p
  obtain ⟨_,_,v⟩ := concat14 w p
  obtain ⟨_,_,c⟩ := concat14 v r
  have b := h _ _ _ c
  rwa [mul_right_comm,a,one_mul] at b


private theorem trans6 {A : Matrix V V ℝ} {x y z : V} (h : y ∈ rdComp A x) (t : z ∈ rdComp A y) :
    z ∈ rdComp A x := by
  obtain ⟨_,_,_,w⟩ := h
  obtain ⟨_,_,_,q⟩ := t
  obtain ⟨_,_,v⟩ := concat14 w q
  exact ⟨_,_,_,v⟩

private theorem refl6 {A : Matrix V V ℝ} {x : V} : x ∈ rdComp A x :=
  ⟨_,_,_,rdWalk.stop _⟩

private theorem cut6 {A : Matrix V V ℝ} {x : V} {n : ℕ} {v : ℕ → V} (h : chain1 A v n)
    (r : v 0 ∈ rdComp A x) (i : ℕ) (hi : i ≤ n) : v i ∈ rdComp A x := by
  obtain ⟨_,w⟩ := walk1 A v i (fun j hj => h j (by omega))
  exact trans6 r ⟨_,_,_,w⟩


private theorem reduce6 (A : Matrix V V ℝ) (g : rdGraph A) (x : V)
    (sc : ∀ n : ℕ, 3 ≤ n → ∀ v : ℕ → V, v n = v 0 → chain1 A v n → v 0 ∈ rdComp A x →
      Function.Injective (fun i : Fin n => v i.val) → weight1 A v n = 1) :
    rdLocal A x := by
  have all : ∀ n : ℕ, ∀ v : ℕ → V, v n = v 0 → chain1 A v n → v 0 ∈ rdComp A x → weight1 A v n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hc h root
      by_cases hn : 3 ≤ n
      case neg => exact short1 A g v n hc h (by omega)
      by_cases inj : Function.Injective (fun i : Fin n => v i.val)
      · exact sc n hn v hc h root inj
      have rep : ∃ i j : ℕ, i < j ∧ j < n ∧ v i = v j := by
        unfold Function.Injective at inj
        push Not at inj
        obtain ⟨x,y,he,hne⟩ := inj
        rcases lt_or_gt_of_ne hne with t|t
        · exact ⟨x.val,y.val,t,y.isLt,he⟩
        · exact ⟨y.val,x.val,t,x.isLt,he.symm⟩
      obtain ⟨i,j,hij,hj,hv⟩ := rep
      let u : ℕ → V := fun k => if k < i then v k else v (j + (k-i))
      have pre : ∀ k, k ≤ i → u k = v k := by
        intro k hk
        rcases hk.eq_or_lt with rfl|t
        · simp [u,hv]
        · simp [u,t]
      have post : ∀ k, u (i+k) = v (j+k) := by
        intro k
        simp [u]
      have middle : weight1 A (fun k => v (i+k)) (j-i) = 1 := by
        apply ih (j-i) (by omega)
        · simpa [Nat.add_sub_of_le hij.le] using hv.symm
        · intro k hk
          exact h (i+k) (by omega)
        · simpa using cut6 h root i (by omega)
      have rest : weight1 A u (i+(n-j)) = 1 := by
        apply ih (i+(n-j)) (by omega)
        · rw [post,Nat.add_sub_of_le hj.le,pre 0 (by omega),hc]
        · intro k hk
          by_cases t : k < i
          · rw [pre k t.le,pre (k+1) t]
            exact h k (by omega)
          · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
            rw [post,add_assoc,post]
            exact h (j+m) (by omega)
        · rw [pre 0 (by omega)];exact root
      have first : weight1 A u i = weight1 A v i := by
        apply prod_congr rfl
        intro k hk
        rw [pre k (mem_range.mp hk).le,pre (k+1) (mem_range.mp hk)]
      rw [split1,first,show (fun k => u (i+k)) = (fun k => v (j+k)) from funext post] at rest
      have pref : weight1 A v j = weight1 A v i := by
        have he := split1 A v i (j-i)
        rwa [Nat.add_sub_of_le hij.le,middle,mul_one] at he
      have he := split1 A v j (n-j)
      rwa [Nat.add_sub_of_le hj.le,pref,rest] at he
  intro n k t w
  obtain ⟨v,hx,hy,h,ht⟩ := chainOf1 w
  exact ht.symm.trans (all n v (hy.trans hx.symm) h (by rw [hx];exact refl6))

variable {n : ℕ}

private theorem reach6 (A : Matrix V V ℝ) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0) (i j : Fin n) :
    SgReachable S i j ↔ e j ∈ rdComp A (e i) := by
  constructor
  · intro r
    induction r with
    | refl => exact refl6
    | @tail x y _ h ih =>
      have step := rdWalk.step ((ad _ _).mp h) (rdWalk.stop _)
      exact trans6 ih ⟨_,_,_,step⟩
  · have aux : ∀ x y k l t, rdWalk A x y k l t → SgReachable S (e.symm x) (e.symm y) := by
      intro x y k l t r
      induction r with
      | stop => exact Relation.ReflTransGen.refl
      | @step x y z k l t h _ ih =>
        exact Relation.ReflTransGen.head ((ad _ _).mpr (by simpa using h)) ih
    rintro ⟨k,l,t,w⟩
    simpa using aux _ _ _ _ _ w

private theorem local6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (s : Fin n → Fin n → ℤ)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0)
    (hs : ∀ i j, A (e i) (e j) = (s i j : ℝ)) (x : Fin n) :
    rdLocal A (e x) ↔ SgComponentBalancedWith S s x := by
  have r := reach6 A S e ad
  have link : ∀ m (hm : 3 ≤ m) (f : Fin m → Fin n) (v : ℕ → V),
      (∀ i : Fin m, v i.val = e (f i)) → v m = v 0 →
      (chain1 A v m ↔ ∀ i : Fin m, S.adj (f i) (f (SgNextFin hm i)) = true) ∧
      weight1 A v m = ((∏ i, s (f i) (f (SgNextFin hm i))) : ℤ) := by
    intro m hm f v hv hc
    have hnext : ∀ i : Fin m, e (f (SgNextFin hm i)) = v (i.val+1) := by
      intro i
      rw [← hv]
      unfold SgNextFin
      dsimp only
      by_cases hi : i.val+1 < m
      · rw [Nat.mod_eq_of_lt hi]
      · rw [show i.val+1=m by omega,Nat.mod_self,hc]
    constructor
    · constructor
      · intro t i
        rw [ad,hnext,← hv]
        exact t _ i.isLt
      · intro t i hi
        have tt := t ⟨i,hi⟩
        rwa [ad,hnext,← hv] at tt
    · rw [weight1,← Fin.prod_univ_eq_prod_range,Int.cast_prod]
      apply prod_congr rfl
      intro i _
      rw [hv,← hnext,hs]
  constructor
  · intro t m hm f hh hf
    let v := fun i : ℕ => e (f ⟨i%m,Nat.mod_lt _ (by omega)⟩)
    have hv : ∀ i : Fin m, v i.val = e (f i) := by
      intro i
      simp [v,Nat.mod_eq_of_lt i.isLt]
    have he : v m = v 0 := by simp [v]
    have rel := link m hm f v hv he
    obtain ⟨k,w⟩ := walk1 A v m (rel.1.mpr hf.2)
    rw [he] at w
    have h0 : v 0 ∈ rdComp A (e x) := by
      simpa [v] using (r _ _).mp (hh ⟨0,by omega⟩)
    have q := rel.2.symm.trans (stable14 g t h0 _ _ _ w)
    exact_mod_cast q
  · intro t
    apply reduce6 A g
    intro m hm v hc h root inj
    let f : Fin m → Fin n := fun j => e.symm (v j.val)
    have hv : ∀ i : Fin m, v i.val = e (f i) := by simp [f]
    have rel := link m hm f v hv hc
    have hh : ∀ i, SgReachable S x (f i) := fun i =>
      (r _ _).mpr (by rw [← hv];exact cut6 h root _ i.isLt.le)
    have hf : SgIsCycle S m hm f := by
      refine ⟨?_,rel.1.mp h⟩
      intro i j he
      exact inj (e.symm.injective he)
    rw [rel.2,t m hm f hh hf,Int.cast_one]

private theorem comp6 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} (h : y ∈ rdComp A x) :
    rdComp A y = rdComp A x := by
  have r : x ∈ rdComp A y := by
    obtain ⟨_,_,_,w⟩ := h
    obtain ⟨_,_,q⟩ := reverse14 g w
    exact ⟨_,_,_,q⟩
  exact Set.Subset.antisymm (fun _ t => trans6 h t) (fun _ t => trans6 r t)

private theorem reps6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0) (p : V → Prop) (q : Fin n → Prop)
    (pq : ∀ x i, e i ∈ rdComp A x → (p x ↔ q i)) :
    Nat.card (rdSets A p) = (by classical exact (univ.filter (fun i => SgComponentMinimum S i ∧ q i)).card) := by
  classical
  let R := univ.filter fun i => SgComponentMinimum S i ∧ q i
  let f := fun i => rdComp A (e i)
  have reach := reach6 A S e ad
  have bij : Set.BijOn f (R : Set (Fin n)) (rdSets A p) := by
    constructor
    · intro i hi
      exact ⟨e i,(pq _ i refl6).mpr (mem_filter.mp hi).2.2,rfl⟩
    constructor
    · intro i hi j hj h
      have t : rdComp A (e i) = rdComp A (e j) := h
      exact le_antisymm
        ((mem_filter.mp hi).2.1 j ((reach _ _).mpr (by rw [t];exact refl6)))
        ((mem_filter.mp hj).2.1 i ((reach _ _).mpr (by rw [← t];exact refl6)))
    · rintro C ⟨x,hx,rfl⟩
      let U := univ.filter fun i => e i ∈ rdComp A x
      have hn : U.Nonempty := ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,by simp only [Equiv.apply_symm_apply];exact refl6⟩⟩
      let i := U.min' hn
      have hi : e i ∈ rdComp A x := (mem_filter.mp (U.min'_mem hn)).2
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_,(pq _ i hi).mp hx⟩,comp6 g hi⟩
      intro j hj
      exact U.min'_le _ (mem_filter.mpr ⟨mem_univ _,trans6 hi ((reach _ _).mp hj)⟩)
  have he := Nat.card_congr (bij.equiv f)
  change Nat.card (↥R) = Nat.card (rdSets A p) at he
  rw [← he,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem bcount6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (s : Fin n → Fin n → ℤ)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0)
    (hs : ∀ i j, A (e i) (e j) = (s i j : ℝ)) :
    rdB A = SgBalancedComponentCountWith S s := by
  apply reps6 A g S e ad (rdLocal A) (SgComponentBalancedWith S s)
  intro x i hi
  rw [← local6 A g S e s ad hs i]
  exact ⟨fun h => stable14 g h hi,fun h => stable14 g h (by rw [comp6 g hi];exact refl6)⟩

variable [Fintype V]

private theorem order6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0) (p : ℕ → Prop) :
    rdCountOrder A p =
      (by classical exact (univ.filter (fun i => SgComponentMinimum S i ∧ p (SgComponentOrder S i))).card) := by
  classical
  let T := fun x => p (Nat.card (rdComp A x))
  have eq : rdCountOrder A p = Nat.card (rdSets A T) := by
    let B := univ.filter (fun C : ↥(rdCC A) => p (Nat.card C.val))
    have bij : Set.BijOn Subtype.val (B : Set (↥(rdCC A))) (rdSets A T) := by
      refine ⟨?_,Subtype.val_injective.injOn,?_⟩
      · intro C hc
        obtain ⟨x,_,hx⟩ := C.property
        exact ⟨x,by unfold T;rw [hx];exact (mem_filter.mp hc).2,hx⟩
      · rintro c ⟨x,hx,rfl⟩
        exact ⟨⟨_,x,trivial,rfl⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have h := Nat.card_congr (bij.equiv Subtype.val)
    change Nat.card (↥B) = Nat.card (rdSets A T) at h
    rw [← h,Nat.card_eq_fintype_card,Fintype.card_coe,rdCountOrder]
    exact (Finset.card_filter _ _).symm
  rw [eq]
  apply reps6 A g S e ad T (fun i => p (SgComponentOrder S i))
  intro x i hi
  have ht : e '' (SgComponentVertexSet S i : Set (Fin n)) = rdComp A x := by
    rw [← comp6 g hi]
    ext v
    obtain ⟨j,rfl⟩ := e.surjective v
    simpa [SgComponentVertexSet] using reach6 A S e ad i j
  have h := Nat.card_congr (Equiv.Set.image e (SgComponentVertexSet S i : Set (Fin n)) e.injective)
  rw [ht] at h
  change Nat.card (↥(SgComponentVertexSet S i)) = Nat.card (↥(rdComp A x)) at h
  unfold T
  rw [← h,Nat.card_eq_fintype_card,Fintype.card_coe,SgComponentOrder]

private theorem iso6 (S : FiniteSignedGraph n) (i : Fin n) :
    SgDegree S i = 0 ↔ SgComponentMinimum S i ∧ SgComponentOrder S i = 1 := by
  have m : ∀ j, j ∈ SgComponentVertexSet S i ↔ SgReachable S i j := by
    intro j
    simp [SgComponentVertexSet]
  have self := (m i).mpr Relation.ReflTransGen.refl
  constructor
  · intro hz
    have z : ∀ j, S.adj i j ≠ true := by
      simpa [SgDegree,Finset.filter_eq_empty_iff] using hz
    have u : ∀ j, SgReachable S i j → j = i := by
      intro j h
      induction h with
      | refl => rfl
      | @tail a b _ h ih => subst a;exact (z b h).elim
    refine ⟨fun j h => (u j h).ge,?_⟩
    exact card_eq_one.mpr ⟨i,Finset.ext fun j => by
      rw [m,mem_singleton]
      exact ⟨u j,fun he => he.symm ▸ Relation.ReflTransGen.refl⟩⟩
  · rintro ⟨_,h⟩
    unfold SgDegree
    rw [card_eq_zero,filter_eq_empty_iff]
    intro j _ he
    have hj := (m j).mpr (Relation.ReflTransGen.single he)
    obtain ⟨k,hk⟩ := card_eq_one.mp h
    rw [hk,mem_singleton] at hj self
    rw [hj.trans self.symm,S.adj_loopless] at he
    contradiction

private theorem deg6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0) (k : ℕ) :
    rdRegular A k ↔ SgRegular S k := by
  have t : ∀ i, rdDeg A (e i) = (SgDegree S i : ℝ) := by
    intro i
    unfold rdDeg SgDegree
    rw [← e.sum_comp,Finset.card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : A (e i) (e j) = 0
    · simp [ad,h]
    · rcases g.sign _ _ h with he|he <;> simp [ad,he]
  unfold rdRegular SgRegular
  rw [← e.forall_congr_right (q := fun v => rdDeg A v = (k:ℝ))]
  simp only [t,Nat.cast_inj]

private def primary6 (A : Matrix V V ℝ) : Prop :=
    (rdCountOrder A (fun n => n = 1) ≤ rdCountOrder A (fun n => 3 ≤ n) →
      rdB (-A) + rdB A ≤ Fintype.card V) ∧
    (∀ d, rdRegular A d → Fintype.card V < rdB (-A) + rdB A → d = 0)

private def second6 (S : FiniteSignedGraph n) : Prop :=
    (¬ (SgIsolatedVertexCount S > SgComponentsAtLeastThreeCount S) →
      SgNegBCount S + SgBCount S ≤ n) ∧
    (∀ k, SgRegular S k → SgNegBCount S + SgBCount S > n → k = 0)

private theorem bridge6 (A : Matrix V V ℝ) (g : rdGraph A) (S : FiniteSignedGraph n) (e : Fin n ≃ V)
    (hs : ∀ i j, A (e i) (e j) = (S.sgn i j : ℝ)) :
    primary6 A ↔ second6 S := by
  classical
  have ad : ∀ i j, S.adj i j = true ↔ A (e i) (e j) ≠ 0 := by
    intro i j
    cases h : S.adj i j
    · simp [hs,S.sgn_of_not_adj _ _ h]
    · rcases S.sgn_of_adj _ _ h with t|t <;> simp [hs,t]
  have gn : rdGraph (-A) := by
    refine ⟨fun x => by simp [g.diag],fun x y => by simp only [Matrix.neg_apply,g.sym x y],?_⟩
    intro i j h
    have t : A i j ≠ 0 := by simpa using h
    rcases g.sign _ _ t with k|k <;> simp [rdPM,k]
  have bp : rdB A = SgBCount S := bcount6 A g S e S.sgn ad hs
  have bn : rdB (-A) = SgNegBCount S := bcount6 (-A) gn S e (fun x y => -S.sgn x y)
    (fun i j => by simpa using ad i j) (fun i j => by simp [hs])
  have ii : rdCountOrder A (fun n => n = 1) = SgIsolatedVertexCount S := by
    rw [order6 A g S e ad,SgIsolatedVertexCount]
    congr 1
    ext i
    simp [iso6]
  have three : rdCountOrder A (fun n => 3 ≤ n) = SgComponentsAtLeastThreeCount S := by
    rw [order6 A g S e ad,SgComponentsAtLeastThreeCount]
    congr 1
    ext i
    simp
  have card : Fintype.card V = n := by rw [← Fintype.card_congr e,Fintype.card_fin]
  unfold primary6 second6
  simp only [ii,three,bp,bn,card,gt_iff_lt,not_lt,deg6 A g S e ad]

theorem solution : Audit.A3636.claim_6 ↔ Audit.A3636s6.claim_1 := by
  constructor
  · intro H n S
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (S.sgn i j : ℝ)
    have g : rdGraph A := by
      constructor
      · intro i
        simp [A,S.sgn_of_not_adj i i (S.adj_loopless i)]
      · intro i j
        simp only [A,Matrix.of_apply,S.sgn_symm i j]
      · intro i j h
        cases t : S.adj i j
        · simp [A,S.sgn_of_not_adj i j t] at h
        · rcases S.sgn_of_adj i j t with he|he <;> simp [A,rdPM,he]
    exact (bridge6 A g S (Equiv.refl _) (fun _ _ => rfl)).mp (H _ A g)
  · intro H V _ _ A g
    classical
    let n := Fintype.card V
    let e : Fin n ≃ V := (Fintype.equivFin V).symm
    let D := fun i j => A (e i) (e j)
    let adj := fun i j => decide (D i j ≠ 0)
    let s := fun i j => if D i j = 0 then (0:ℤ) else if D i j = 1 then 1 else -1
    have sy : ∀ i j, D i j = D j i := fun _ _ => g.sym _ _
    let S : FiniteSignedGraph n :=
      {adj := adj,sgn := s
       adj_symm := fun i j => by simp only [adj,sy i j]
       adj_loopless := fun i => by simp [adj,D,g.diag]
       sgn_symm := fun i j => by simp only [s,sy i j]
       sgn_of_adj := fun i j h => by
        have hn : D i j ≠ 0 := of_decide_eq_true h
        simp only [s,if_neg hn]
        split <;> simp
       sgn_of_not_adj := fun i j h => by
        have hz : D i j = 0 := by simpa [adj] using h
        simp [s,hz]}
    have hs : ∀ i j, A (e i) (e j) = (S.sgn i j : ℝ) := by
      intro i j
      by_cases h : A (e i) (e j) = 0
      · simp [S,s,D,h]
      · rcases g.sign _ _ h with he|he <;> norm_num [S,s,D,he]
    exact (bridge6 A g S e hs).mpr (H _ S)

end Sub.S3636s6
