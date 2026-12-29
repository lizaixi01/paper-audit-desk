import Mathlib
import Audit.A3636
import Audit.A3636s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s1

open Audit.A3636 Audit.A3636s1 Finset Matrix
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

private theorem bal1 (S : SignedGraph) (A : Matrix S.V S.V ℝ) (g : rdGraph A)
    (h : ∀ i j, A i j = (S.adjMatrix i j : ℝ)) :
    rdBal A ↔ S.Balanced := by
  have edge : ∀ x y, A x y ≠ 0 ↔ S.adj x y := by
    intro x y
    rw [h,SignedGraph.adjMatrix]
    by_cases t : S.adj x y
    · rcases S.sigma_edge t with e|e <;> simp [t,e]
    · simp [t]
  have link : ∀ n (hn : 0 < n) (c : Fin n → S.V) (v : ℕ → S.V),
      (∀ i : Fin n, v i.val = c i) → v n = v 0 →
      (chain1 A v n ↔ ∀ i : Fin n, S.adj (c i) (c (cyclicSucc n hn i))) ∧
      (chain1 A v n → weight1 A v n = (S.cycleSign n hn c : ℝ)) := by
    intro n hn c v hv hc
    have hnext : ∀ i : Fin n, c (cyclicSucc n hn i) = v (i.val+1) := by
      intro i
      rw [← hv]
      unfold cyclicSucc
      dsimp only
      by_cases he : i.val+1 < n
      · rw [Nat.mod_eq_of_lt he]
      · rw [show i.val+1=n by omega,Nat.mod_self,hc]
    constructor
    · constructor
      · intro t i
        rw [hnext,← hv]
        exact (edge _ _).mp (t i.val i.isLt)
      · intro t i hi
        apply (edge _ _).mpr
        have tt := t ⟨i,hi⟩
        rwa [hnext,← hv] at tt
    · intro t
      rw [weight1,← Fin.prod_univ_eq_prod_range,SignedGraph.cycleSign,Int.cast_prod]
      apply prod_congr rfl
      intro i _
      have a := (edge _ _).mp (t i.val i.isLt)
      rw [hnext,← hv,h,SignedGraph.adjMatrix,if_pos a]
  constructor
  · intro hb n hn c hc
    have hp : 0 < n := by omega
    let v := fun i : ℕ => c ⟨i%n,Nat.mod_lt _ hp⟩
    have hv : ∀ i : Fin n, v i.val = c i := by
      intro i
      simp [v,Nat.mod_eq_of_lt i.isLt]
    have he : v n = v 0 := by simp [v]
    have rel := link n hp c v hv he
    have t := rel.1.mpr hc.2
    obtain ⟨k,w⟩ := walk1 A v n t
    rw [he] at w
    have q : (S.cycleSign n hp c : ℝ) = 1 := (rel.2 t).symm.trans (hb _ _ _ _ w)
    have m : S.cycleSign n hp c = 1 := by exact_mod_cast q
    rw [m]
    exact zero_lt_one
  · intro hb
    apply reduce1 A g
    intro n hn v hv t inj
    let c : Fin n → S.V := fun i => v i.val
    have hp : 0 < n := by omega
    have rel := link n hp c v (fun _ => rfl) hv
    have q : 0 < weight1 A v n := by
      rw [rel.2 t]
      exact_mod_cast (hb n hn c ⟨inj,rel.1.mp t⟩)
    have ht : |weight1 A v n| = 1 := by
      rw [weight1,abs_prod]
      apply prod_eq_one
      intro i hi
      rcases g.sign _ _ (t i (mem_range.mp hi)) with e|e <;> simp [e]
    rwa [abs_of_pos q] at ht

private def orig1 [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Prop :=
    (rdBal A ↔ ∃ f, (∀ x, rdPM (f x)) ∧ ∀ x y, 0 ≤ rdSwitch A f x y) ∧
    ∀ f, (∀ x, rdPM (f x)) → (∀ x y, 0 ≤ rdSwitch A f x y) → rdSwitch A f = rdAbs A

private def other1 (G : SignedGraph) : Prop :=
    letI := G.fintypeV
    (G.Balanced ↔ ∃ T, IsSignDiagonal T ∧ MatrixNonnegative (T * G.adjMatrix * T)) ∧
    ∀ T, IsSignDiagonal T → MatrixNonnegative (T * G.adjMatrix * T) →
      T * G.adjMatrix * T = G.underlyingAdjMatrix

private theorem toDiag1 [DecidableEq V] (f : V → ℝ) (h : ∀ i, rdPM (f i)) :
    ∃ T : Matrix V V ℤ, IsSignDiagonal T ∧ ∀ i, f i = (T i i : ℝ) := by
  classical
  let x := fun i => if f i = 1 then (1 : ℤ) else -1
  refine ⟨diagonal x,⟨fun i j h => diagonal_apply_ne _ h,?_⟩,?_⟩
  · intro i
    rcases h i with t|t <;> norm_num [x,t]
  · intro i
    rcases h i with t|t <;> norm_num [x,t]

private theorem diag1 (G : SignedGraph) [DecidableEq G.V] (A : Matrix G.V G.V ℝ)
    (ha : ∀ i j, A i j = (G.adjMatrix i j : ℝ))
    (T : Matrix G.V G.V ℤ) (ht : IsSignDiagonal T)
    (f : G.V → ℝ) (hf : ∀ i, f i = (T i i : ℝ)) :
    letI := G.fintypeV
    ((∀ i j, 0 ≤ rdSwitch A f i j) ↔ MatrixNonnegative (T * G.adjMatrix * T)) ∧
    (rdSwitch A f = rdAbs A ↔ T * G.adjMatrix * T = G.underlyingAdjMatrix) := by
  letI := G.fintypeV
  have td : T = diagonal (fun i => T i i) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · rw [diagonal_apply_ne _ h,ht.1 _ _ h]
  have t : ∀ i j, rdSwitch A f i j = ((T * G.adjMatrix * T) i j : ℝ) := by
    intro i j
    rw [rdSwitch,mul_diagonal,diagonal_mul,hf,hf,ha]
    conv_rhs => rw [td,mul_diagonal,diagonal_mul]
    simp
  have u : ∀ i j, rdAbs A i j = (G.underlyingAdjMatrix i j : ℝ) := by
    intro i j
    rw [rdAbs,Matrix.of_apply,ha,SignedGraph.adjMatrix,SignedGraph.underlyingAdjMatrix]
    by_cases h : G.adj i j
    · rcases G.sigma_edge h with e|e <;> simp [h,e]
    · simp [h]
  constructor
  · unfold MatrixNonnegative
    simp only [t]
    exact_mod_cast Iff.rfl
  · rw [← Matrix.ext_iff,← Matrix.ext_iff]
    simp only [t,u,Int.cast_inj]

private theorem bridge1 (G : SignedGraph) [DecidableEq G.V] (A : Matrix G.V G.V ℝ)
    (g : rdGraph A) (ha : ∀ i j, A i j = (G.adjMatrix i j : ℝ)) :
    letI := G.fintypeV
    orig1 A ↔ other1 G := by
  letI := G.fintypeV
  have hf : ∀ T : Matrix G.V G.V ℤ, IsSignDiagonal T → ∀ i, rdPM ((T i i : ℤ) : ℝ) := by
    intro T h i
    unfold rdPM
    exact_mod_cast h.2 i
  have he : (∃ f, (∀ i, rdPM (f i)) ∧ ∀ i j, 0 ≤ rdSwitch A f i j) ↔
      ∃ T, IsSignDiagonal T ∧ MatrixNonnegative (T * G.adjMatrix * T) := by
    constructor
    · rintro ⟨f,h,n⟩
      obtain ⟨T,ht,k⟩ := toDiag1 f h
      exact ⟨T,ht,(diag1 G A ha T ht f k).1.mp n⟩
    · rintro ⟨T,h,n⟩
      exact ⟨_,hf T h,(diag1 G A ha T h (fun i => (T i i : ℝ)) (fun _ => rfl)).1.mpr n⟩
  unfold orig1 other1
  rw [bal1 G A g ha,he]
  apply and_congr_right'
  constructor
  · intro sw T h n
    have d := diag1 G A ha T h (fun i => (T i i : ℝ)) (fun _ => rfl)
    exact d.2.mp (sw _ (hf T h) (d.1.mpr n))
  · intro sw f h n
    obtain ⟨T,ht,k⟩ := toDiag1 f h
    have d := diag1 G A ha T ht f k
    exact d.2.mpr (sw T ht (d.1.mp n))

theorem solution : Audit.A3636.claim_1 ↔ Audit.A3636s1.claim_1 := by
  constructor
  · intro H G
    classical
    letI := G.fintypeV
    let A : Matrix G.V G.V ℝ := Matrix.of fun i j => (G.adjMatrix i j : ℝ)
    have g : rdGraph A := by
      constructor
      · intro i
        simp [A,SignedGraph.adjMatrix,G.loopless]
      · intro i j
        by_cases h : G.adj i j
        · simp [A,SignedGraph.adjMatrix,h,G.symm h,G.sigma_symm h]
        · have hn : ¬ G.adj j i := fun t => h (G.symm t)
          simp [A,SignedGraph.adjMatrix,h,hn]
      · intro i j t
        by_cases h : G.adj i j
        · rcases G.sigma_edge h with e|e <;> simp [A,rdPM,SignedGraph.adjMatrix,h,e]
        · simp [A,SignedGraph.adjMatrix,h] at t
    exact (bridge1 G A g (fun _ _ => rfl)).mp (H _ A g)
  · intro H V inst _ A g
    classical
    let G : SignedGraph :=
      { V := V, fintypeV := inst
        adj := fun i j => A i j ≠ 0
        adjDec := fun i j => inferInstanceAs (Decidable (A i j ≠ 0))
        symm := fun {i j} h => by rwa [g.sym j i]
        loopless := fun i h => h (g.diag i)
        sigma := fun i j => if A i j = 1 then 1 else -1
        sigma_symm := fun {i j} _ => by rw [g.sym i j]
        sigma_edge := fun {i j} _ => by split <;> simp }
    have ha : ∀ i j, A i j = (G.adjMatrix i j : ℝ) := by
      intro i j
      by_cases h : A i j = 0
      · simp [G,SignedGraph.adjMatrix,h]
      · rcases g.sign i j h with e|e <;> norm_num [G,SignedGraph.adjMatrix,e]
    exact (bridge1 G A g ha).mpr (H G)

end Sub.S3636s1
