import Mathlib
import Audit.A3636
import Audit.A3636s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s5

open Audit.A3636 Audit.A3636s5

variable {V : Type}

private theorem walkEven5 (A : SgM V) (ha : ∀ i, A i i = 0) (h : sgBip A) :
    ∀ n (v : ℕ → V), v n = v 0 → (∀ i < n, A (v i) (v (i+1)) ≠ 0) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v he step
    by_cases short : n < 3
    · have hn : n ≠ 1 := by
        rintro rfl
        exact step 0 (by decide) (by rw [he,ha])
      rw [Nat.even_iff]; omega
    by_cases simple : Set.InjOn v (Set.Iio n)
    · exact h n v ⟨by omega,he,simple,step⟩
    have rep : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      unfold Set.InjOn at simple
      push Not at simple
      obtain ⟨i,hi,j,hj,e,ne⟩ := simple
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact ⟨i,j,lt,hj,e⟩
      · exact ⟨j,i,gt,hi,e.symm⟩
    obtain ⟨i,j,lt,hj,e⟩ := rep
    let d := j-i
    have d0 : 0 < d := by unfold d;omega
    have idj : i+d=j := by unfold d;omega
    have hd : Even d := ih d (by omega) (fun k => v (i+k))
      (by simp [idj,e]) (fun k hk => by simpa [Nat.add_assoc] using step (i+k) (by omega))
    let q := fun k => if k < i then v k else v (k+d)
    have aux (k) (le : k ≤ i) : q k = v k := by
      unfold q
      split
      · rfl
      · rw [show k = i by omega,idj,e]
    have hq : Even (n-d) := by
      apply ih _ (by omega) q
      · rw [aux 0 (by omega)]
        unfold q
        rw [if_neg (by omega),Nat.sub_add_cancel (by omega),he]
      · intro k hk
        by_cases b : k < i
        · rw [aux k b.le,aux (k+1) (by omega)]
          exact step k (by omega)
        · unfold q
          rw [if_neg b,if_neg (show ¬ k+1 < i by omega),show k+1+d=k+d+1 by omega]
          exact step _ (by omega)
    rw [Nat.even_iff] at hd hq ⊢
    omega

private theorem bip5 (A : SgM V) (G : SimpleGraph V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgBip A ↔ IsBipartite G := by
  constructor
  · intro h
    have h0 (i : V) : A i i = 0 := by by_contra nz; exact (adj i i).mpr nz |>.ne rfl
    have g : G.IsBipartite := by
      apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
      intro v p
      exact walkEven5 A h0 h p.length p.getVert (by simp)
        (fun i hi => (adj _ _).mp (p.adj_getVert_succ hi))
    obtain ⟨c⟩ := g
    refine ⟨fun x => decide (c x = 0),?_⟩
    intro a b hab
    have inj : Function.Injective (fun i : Fin 2 => decide (i = 0)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    exact inj.ne (c.valid hab)
  · rintro ⟨c,hc⟩ n v ⟨_,he,_,step⟩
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

private def words5 {n : ℕ} (v : ℕ → V) (i : Fin n) := v i.val
private def loop5 {n : ℕ} (hn : 0 < n) (c : Fin n → V) (i : ℕ) := c ⟨i%n,Nat.mod_lt _ hn⟩

private theorem path5 {n : ℕ} (v : ℕ → V) (he : v n = v 0) (i : Fin n) :
    words5 v (nextIndex n i) = v (i.val+1) := by
  unfold words5 nextIndex
  dsimp only
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
  · rw [show i.val+1=n by omega,Nat.mod_self,he]

private theorem cycle5 (G : SimpleGraph V) (A : SgM V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0)
    {n : ℕ} (v : ℕ → V) (he : v n = v 0) :
    sgCycle A n v ↔ IsCycle G (words5 v : Fin n → V) := by
  constructor
  · rintro ⟨hn,_,hi,hs⟩
    refine ⟨hn,fun i j e => Fin.ext (hi i.isLt j.isLt e),?_⟩
    intro i
    rw [path5 v he,adj]
    exact hs _ i.isLt
  · rintro ⟨hn,hi,hs⟩
    refine ⟨hn,he,?_,?_⟩
    · intro i ei j ej e
      exact congrArg Fin.val (hi (a₁:=⟨i,ei⟩) (a₂:=⟨j,ej⟩) e)
    · intro i ei
      have g := hs ⟨i,ei⟩
      rw [path5 v he,adj] at g
      exact g

private theorem sign5 (G : SimpleGraph V) (s : V → V → ℤ) (A : SgM V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (eq : ∀ i j, G.Adj i j → A i j = s i j) :
    sgBalanced A ↔ IsBalanced G s := by
  have e (n : ℕ) (v : ℕ → V) (hv : sgCycle A n v) :
      sgProd A n v = (cycleSign s (words5 v : Fin n → V) : ℝ) := by
    rw [sgProd,← Fin.prod_univ_eq_prod_range,cycleSign,Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [path5 v hv.2.1]
    exact eq _ _ ((adj _ _).mpr (hv.2.2.2 i.val i.isLt))
  constructor
  · intro h n c hc
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hc.1
    let v := loop5 hn c
    have he : v n = v 0 := by simp [v,loop5]
    have ev : (words5 v : Fin n → V) = c := by
      funext i
      simp [words5,v,loop5,Nat.mod_eq_of_lt i.isLt]
    have hv := (cycle5 G A adj v he).mpr (by rwa [ev])
    have hs := h n v hv
    rw [e n v hv,ev] at hs
    exact_mod_cast hs
  · intro h n v hv
    have g := h n _ ((cycle5 G A adj v hv.2.1).mp hv)
    rw [e n v hv,g,Int.cast_one]

private def Pair5 (A : SgM V) : Prop :=
  sgBalanced A ∧ sgBalanced (-A) ↔ sgBip A ∧ (sgBalanced A ∨ sgBalanced (-A))

private theorem bridge5 (G : SimpleGraph V) (s : V → V → ℤ) (A : SgM V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (eq : ∀ i j, G.Adj i j → A i j = s i j) :
    Pair5 A ↔ ((IsBalanced G s ∧ IsBalanced G (negSign s)) ↔
      (IsBipartite G ∧ (IsBalanced G s ∨ IsBalanced G (negSign s)))) := by
  have neg (i j) : G.Adj i j ↔ (-A) i j ≠ 0 := by simp [adj]
  have ne (i j) (h : G.Adj i j) : (-A) i j = (negSign s i j : ℝ) := by simp [negSign,eq i j h]
  rw [Pair5,bip5 A G adj,sign5 G s A adj eq,sign5 G _ _ neg ne]

private theorem finite5 (h : Audit.A3636s5.claim_1) (W : Type) [Fintype W] (A : SgM W)
    (ha : sgGraph A) : Pair5 A := by
  classical
  let G : SimpleGraph W := {
    Adj := fun i j => A i j ≠ 0
    symm := ⟨fun i j q => by rwa [ha.2.1]⟩
    loopless := ⟨fun i e => e (ha.1 i)⟩ }
  let s := fun i j => if A i j = 1 then (1:ℤ) else -1
  have eq (i j) (e : G.Adj i j) : A i j = (s i j : ℝ) := by
    rcases (ha.2.2 i j).resolve_left e with p|p <;> norm_num [s,p]
  have sign : IsSigning G s := by
    intro i j _
    refine ⟨?_,?_⟩
    · simp only [s,ha.2.1 i j]
    · unfold s
      split <;> simp
  exact (bridge5 G s A (fun _ _ => Iff.rfl) eq).mpr (h W G s sign)

private def pull5 {W : Type} (A : SgM V) (c : W → V) : SgM W := A.submatrix c c

private theorem lift5 {W : Type} (A : SgM V) (c : W → V) (hc : Function.Injective c)
    {n} (v : ℕ → W) (hv : sgCycle (pull5 A c) n v) :
    sgCycle A n (c ∘ v) := by
  refine ⟨hv.1,congrArg c hv.2.1,?_,hv.2.2.2⟩
  intro i hi j hj e
  exact hv.2.2.1 hi hj (hc e)

private theorem pos5 {W : Type} (A : SgM V) (c : W → V) (hc : Function.Injective c)
    (h : sgBalanced A) : sgBalanced (pull5 A c) :=
  fun n v hv => h n _ (lift5 A c hc v hv)

private theorem neg5 {W : Type} (A : SgM V) (c : W → V) (hc : Function.Injective c)
    (h : sgBalanced (-A)) : sgBalanced (-(pull5 A c)) :=
  pos5 (-A) c hc h

private theorem all5 (A : SgM V)
    (h : ∀ (n : ℕ) (c : Fin n → V), Function.Injective c → sgBalanced (pull5 A c)) :
    sgBalanced A := by
  intro n v hv
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hv.1
  let c := (words5 v : Fin n → V)
  let w := loop5 hn (id : Fin n → Fin n)
  have hc : Function.Injective c := fun i j e => Fin.ext (hv.2.2.1 i.isLt j.isLt e)
  have e (i : ℕ) (hi : i ≤ n) : c (w i) = v i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [c,w,loop5,words5,hv.2.1]
    · simp [c,w,loop5,words5,Nat.mod_eq_of_lt lt]
  have hw : sgCycle (pull5 A c) n w := by
    refine ⟨hv.1,by simp [w,loop5],?_,?_⟩
    · intro i hi j hj h0
      have e' := congrArg c h0
      rw [e i (le_of_lt hi),e j (le_of_lt hj)] at e'
      exact hv.2.2.1 hi hj e'
    · intro i hi
      change A (c (w i)) (c (w (i+1))) ≠ 0
      rw [e _ hi.le,e _ hi]
      exact hv.2.2.2 _ hi
  refine Eq.trans ?_ (h n c hc n w hw)
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change _ = A (c (w i)) (c (w (i+1)))
  rw [e _ hi'.le,e _ hi']

private theorem unlimited5 (A : SgM V)
    (h : ∀ (n : ℕ) (c : Fin n → V), Function.Injective c → Pair5 (pull5 A c)) : Pair5 A := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨?_,Or.inl p⟩
    intro n v hv
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hv.1
    let c := (words5 v : Fin n → V)
    let w := loop5 hn (id : Fin n → Fin n)
    have hc : Function.Injective c := fun i j e => Fin.ext (hv.2.2.1 i.isLt j.isLt e)
    have bip := ((h n c hc).mp ⟨pos5 A c hc p,neg5 A c hc q⟩).1
    apply bip n w
    refine ⟨hv.1,by simp [w,loop5],?_,?_⟩
    · intro i hi j hj e
      have z := congrArg Fin.val e
      simpa only [w,loop5,id_eq,Nat.mod_eq_of_lt (show i < n from hi),Nat.mod_eq_of_lt (show j < n from hj)] using z
    · intro i hi
      have x : c (w i) = v i := by simp [c,w,loop5,words5,Nat.mod_eq_of_lt hi]
      have y : c (w (i+1)) = v (i+1) := path5 v hv.2.1 ⟨i,hi⟩
      change A (c (w i)) (c (w (i+1))) ≠ 0
      rw [x,y]
      exact hv.2.2.2 _ hi
  · rintro ⟨b,s⟩
    have a (n : ℕ) (c : Fin n → V) (hc : Function.Injective c) :
        sgBalanced (pull5 A c) ∧ sgBalanced (-(pull5 A c)) := by
      apply (h n c hc).mpr
      exact ⟨fun m v hv => b m _ (lift5 A c hc v hv),s.imp (pos5 A c hc) (neg5 A c hc)⟩
    exact ⟨all5 A (fun n c hc => (a n c hc).1),all5 (-A) (fun n c hc => (a n c hc).2)⟩

theorem solution : Audit.A3636.claim_5 ↔ Audit.A3636s5.claim_1 := by
  classical
  constructor
  · intro H W _ G s hs
    let A : SgM W := Matrix.of fun i j => if G.Adj i j then (s i j : ℝ) else 0
    have eq (i j : W) (h : G.Adj i j) : A i j = (s i j : ℝ) := by simp [A,h]
    have adj (i j : W) : G.Adj i j ↔ A i j ≠ 0 := by
      by_cases h : G.Adj i j
      · rcases (hs i j h).2 with z|z <;> norm_num [A,h,z]
      · simp [A,h]
    have ga : sgGraph A := by
      refine ⟨fun i => by simp [A],?_,?_⟩
      · intro i j
        by_cases e : G.Adj i j
        · rw [eq i j e,eq j i e.symm,(hs i j e).1]
        · have e' : ¬ G.Adj j i := fun h => e h.symm
          simp [A,e,e']
      · intro i j
        by_cases e : G.Adj i j
        · rcases (hs i j e).2 with z|z <;> norm_num [sgEntry,sgSign,eq i j e,z]
        · simp [sgEntry,A,e]
    exact (bridge5 G s A adj eq).mp (H W A ga)
  · intro h W A ha
    apply unlimited5 A
    intro n c _
    exact finite5 h _ _ ⟨fun i => ha.1 (c i),fun i j => ha.2.1 (c i) (c j),fun i j => ha.2.2 (c i) (c j)⟩

end Sub.S3636s5
