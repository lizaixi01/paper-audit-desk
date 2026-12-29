import Mathlib
import Audit.A3636
import Audit.A3636s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s47

open Audit.A3636 Audit.A3636s47 Finset Matrix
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

private theorem reduce1 (A : Matrix V V ℝ) (g : rdGraph A)
    (sc : ∀ n : ℕ, 3 ≤ n → ∀ v : ℕ → V, v n = v 0 → chain1 A v n →
      Function.Injective (fun i : Fin n => v i.val) → weight1 A v n = 1) :
    rdBal A := by
  have all : ∀ n : ℕ, ∀ v : ℕ → V, v n = v 0 → chain1 A v n → weight1 A v n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hc h
      by_cases hn : 3 ≤ n
      case neg => exact short1 A g v n hc h (by omega)
      by_cases inj : Function.Injective (fun i : Fin n => v i.val)
      · exact sc n hn v hc h inj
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
  intro x n k t w
  obtain ⟨v,hx,hy,h,ht⟩ := chainOf1 w
  exact ht.symm.trans (all n v (hy.trans hx.symm) h)

private theorem bip47 (A : Matrix V V ℝ) (G : SimpleGraph V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : rdBip A ↔ IsBipartiteGraph G := by
  constructor
  · intro h
    have g : G.IsBipartite := by
      apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
      intro v p
      obtain ⟨k,w⟩ := walk1 A p.getVert p.length
        (fun i hi => (adj _ _).mp (p.adj_getVert_succ hi))
      have he : p.getVert p.length = p.getVert 0 := by simp
      rw [he] at w
      exact h _ _ _ _ w
    obtain ⟨c⟩ := g
    refine ⟨fun x => decide (c x = 0),?_⟩
    intro a b hab
    have inj : Function.Injective (fun i : Fin 2 => decide (i = 0)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact inj.ne (c.valid hab)
  · rintro ⟨c,hc⟩ x n k t w
    obtain ⟨v,hx,hy,step,_⟩ := chainOf1 w
    have he := hy.trans hx.symm
    have alt (i : ℕ) (hi : i ≤ n) : c (v i) = c (v 0) ↔ Even i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have diff := hc _ _ ((adj _ _).mpr (step i hi))
        have sw : c (v (i+1)) = c (v 0) ↔ c (v i) ≠ c (v 0) := by
          revert diff
          generalize c (v i) = a, c (v (i+1)) = b, c (v 0) = d
          cases a <;> cases b <;> cases d <;> decide
        rw [sw,ne_eq,ih (by omega),Nat.even_iff,Nat.even_iff]
        omega
    exact (alt n le_rfl).mp (by rw [he])

private theorem bal47 (S : SignedGraph V) (A : Matrix V V ℝ) (g : rdGraph A)
    (adj : ∀ i j, S.graph.Adj i j ↔ A i j ≠ 0)
    (ht : ∀ i j (h : S.graph.Adj i j), A i j = (S.sign ⟨(i,j),h⟩ : ℝ)) :
    rdBal A ↔ Balanced S := by
  have h : ∀ C : CycleIn S.graph, weight1 A C.c C.k = (cycleSign S C : ℝ) := by
    intro C
    rw [weight1,← Fin.prod_univ_eq_prod_range,cycleSign,Int.cast_prod]
    exact prod_congr rfl fun i _ => ht _ _ (C.adjacent i.val i.isLt)
  constructor
  · intro t C
    obtain ⟨k,w⟩ := walk1 A C.c C.k (fun i hi => (adj _ _).mp (C.adjacent i hi))
    rw [C.closed] at w
    have e : (cycleSign S C : ℝ) = 1 := (h C).symm.trans (t _ _ _ _ w)
    exact_mod_cast e
  · intro b
    apply reduce1 _ g
    intro n hn v hv step inj
    let C : CycleIn S.graph := ⟨n,v,hn,hv,fun i j hi hj hn he =>
      hn (congrArg Fin.val (inj (show v (⟨i,hi⟩ : Fin n).val = v (⟨j,hj⟩ : Fin n).val from he))),
      fun i hi => (adj _ _).mpr (step i hi)⟩
    exact (h C).trans (by rw [b C,Int.cast_one])

private theorem flip47 (A : Matrix V V ℝ) (g : rdGraph A) {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) :
    (∃ l, rdWalk (-A) x y n l ((-1)^n * t)) ∧ ((-1)^n * t = t ↔ Even n) := by
  obtain ⟨v,hx,hy,step,rfl⟩ := chainOf1 w
  constructor
  · have hn : chain1 (-A) v n := fun i hi => by simpa using step i hi
    obtain ⟨l,r⟩ := walk1 _ _ _ hn
    have he : weight1 (-A) v n = (-1)^n * weight1 A v n := by
      unfold weight1
      simp only [Matrix.neg_apply,prod_neg,card_range]
    rw [hx,hy,he] at r
    exact ⟨l,r⟩
  · have hne : weight1 A v n ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => step i (mem_range.mp hi)
    constructor
    · intro he
      exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
        (mul_right_cancel₀ hne (he.trans (one_mul _).symm))
    · intro h
      rw [h.neg_one_pow,one_mul]

private def pair47 (A : Matrix V V ℝ) : Prop :=
  (rdBal A ∧ rdBal (-A)) ↔ rdBip A ∧ (rdBal A ∨ rdBal (-A))

private theorem link47 (A : Matrix V V ℝ) (S : SignedGraph V) (g : rdGraph A)
    (adj : ∀ i j, S.graph.Adj i j ↔ A i j ≠ 0)
    (ht : ∀ i j (h : S.graph.Adj i j), A i j = (S.sign ⟨(i,j),h⟩ : ℝ)) :
    pair47 A ↔ ((Balanced S ∧ Balanced S.neg) ↔
      IsBipartiteGraph S.graph ∧ (Balanced S ∨ Balanced S.neg)) := by
  have gn : rdGraph (-A) := by
    constructor
    · intro i
      simp [g.diag]
    · intro i j
      simp only [Matrix.neg_apply,g.sym i j]
    · intro i j hn
      have h : A i j ≠ 0 := by simpa using hn
      rcases g.sign i j h with hp|hp <;> simp [rdPM,hp]
  have b : rdBal (-A) ↔ Balanced S.neg := by
    apply bal47 _ _ gn
    · intro i j
      simpa [SignedGraph.neg] using adj i j
    · intro i j h
      simp only [SignedGraph.neg,Matrix.neg_apply,Int.cast_neg]
      exact congrArg Neg.neg (ht i j h)
  rw [pair47,bal47 S A g adj ht,b,bip47 A _ adj]

private theorem forward47 (H : Audit.A3636.claim_47) : Audit.A3636s47.claim_1 := by
  intro V _ S hs
  classical
  let A : Matrix V V ℝ := Matrix.of fun i j =>
    if h : S.graph.Adj i j then (S.sign ⟨(i,j),h⟩ : ℝ) else 0
  have ht : ∀ i j (h : S.graph.Adj i j), A i j = (S.sign ⟨(i,j),h⟩ : ℝ) :=
    fun i j h => dif_pos h
  have adj : ∀ i j, S.graph.Adj i j ↔ A i j ≠ 0 := by
    intro i j
    by_cases h : S.graph.Adj i j
    · rcases hs.2 ⟨(i,j),h⟩ with he|he <;> simp [h,ht _ _ h,he]
    · simp [A,h]
  have g : rdGraph A := by
    constructor
    · intro i
      simp [A]
    · intro i j
      by_cases h : S.graph.Adj i j
      · rw [ht _ _ h,ht _ _ h.symm,hs.1 _ _ h h.symm]
      · have hn : ¬S.graph.Adj j i := fun k => h k.symm
        simp [A,h,hn]
    · intro i j h
      have t := (adj i j).mpr h
      rw [ht i j t,rdPM]
      exact_mod_cast (show S.sign ⟨(i,j),t⟩ = 1 ∨ S.sign ⟨(i,j),t⟩ = -1 from hs.2 _)
  obtain ⟨_,ho,hb⟩ := H V A g
  apply (link47 A S g adj ht).mp
  constructor
  · intro t
    exact ⟨fun x n k u w => Nat.not_odd_iff_even.mp fun hn => ho ⟨x,n,k,u,w,hn⟩ t,Or.inl t.1⟩
  · rintro ⟨b,h|h⟩
    · exact ⟨h,(hb b).mp h⟩
    · exact ⟨(hb b).mpr h,h⟩

private theorem back47 (H : Audit.A3636s47.claim_1) : Audit.A3636.claim_47 := by
  intro V _ A g
  classical
  let G : SimpleGraph V := ⟨fun i j => A i j ≠ 0,⟨fun i j h => by rwa [g.sym j i]⟩,
    ⟨fun i h => h (g.diag i)⟩⟩
  let S : SignedGraph V := ⟨G,fun p => if A p.val.1 p.val.2 = 1 then 1 else -1⟩
  have hs : S.IsValid := by
    constructor
    · intro i j h h'
      simp only [S,g.sym i j]
    · intro q
      simp only [S,IsSign]
      split <;> simp
  have ht : ∀ i j (h : S.graph.Adj i j), A i j = (S.sign ⟨(i,j),h⟩ : ℝ) := by
    intro i j h
    rcases g.sign i j h with he|he <;> norm_num [S,he]
  have p : pair47 A := (link47 A S g (fun i j => Iff.rfl) ht).mpr (H V S hs)
  refine ⟨fun x n k t w => flip47 A g w,?_,?_⟩
  · rintro ⟨x,n,k,t,w,hn⟩ h
    exact Nat.not_odd_iff_even.mpr ((p.mp h).1 _ _ _ _ w) hn
  · intro b
    exact ⟨fun h => (p.mpr ⟨b,Or.inl h⟩).2,fun h => (p.mpr ⟨b,Or.inr h⟩).1⟩

theorem solution : Audit.A3636.claim_47 ↔ Audit.A3636s47.claim_1 := by
  exact ⟨forward47,back47⟩

end Sub.S3636s47
