import Mathlib
import Audit.A3636
import Audit.A3636s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s57

open Audit.A3636 Audit.A3636s57 Finset Matrix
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

variable {ν : ℕ} {W : Type}


private theorem reach57 (G : SignedGraph V) (A : Matrix V V ℝ)
    (ad : ∀ i j, G.1 i j ↔ A i j ≠ 0) (x y : V) :
    SameComponent G x y ↔ y ∈ rdComp A x := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact refl6
    | head u _ ih =>
      obtain ⟨_,_,_,w⟩ := ih
      exact ⟨_,_,_,rdWalk.step ((ad _ _).mp u) w⟩
  · rintro ⟨_,_,_,w⟩
    induction w with
    | stop => exact .refl
    | step h _ ih => exact Relation.ReflTransGen.head ((ad _ _).mpr h) ih

private theorem local57 (G : SignedGraph V) (A : Matrix V V ℝ) (g : rdGraph A)
    (ad : ∀ i j, G.1 i j ↔ A i j ≠ 0)
    (s : ∀ i j, G.1 i j → A i j = (G.2 i j : ℝ)) (x : V) :
    ComponentBalanced G x ↔ rdLocal A x := by
  have link (k : ℕ) (c v : ℕ → V) (hc : ∀ i, i < k → v i = c i) (h : v k = v 0) :
      (chain1 A v k ↔ ∀ i, i < k → G.1 (c i) (c ((i+1)%k))) ∧
      (chain1 A v k → weight1 A v k = (CycleSign G k c : ℝ)) := by
    have ne (i : ℕ) (hi : i < k) : v (i+1) = c ((i+1)%k) := by
      by_cases t : i+1 < k
      · rw [Nat.mod_eq_of_lt t,hc _ t]
      · rw [show i+1 = k by omega,Nat.mod_self,h,hc _ (by omega)]
    have eq : chain1 A v k ↔ ∀ i, i < k → G.1 (c i) (c ((i+1)%k)) := by
      unfold chain1
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hc i hi,ne i hi,ad]
    refine ⟨eq,?_⟩
    intro t
    rw [weight1,CycleSign,Int.cast_prod]
    apply prod_congr rfl
    intro i hi
    have a := mem_range.mp hi
    rw [hc i a,ne i a,s _ _ (eq.mp t i a)]
  constructor
  · intro h
    apply reduce6 A g
    intro k hk v hc edge root inj
    have l := link k v v (fun _ _ => rfl) hc
    have u : IsCycle G k v :=
      ⟨hk,fun i j hi hj he => congrArg Fin.val (@inj ⟨i,hi⟩ ⟨j,hj⟩ he),l.1.mp edge⟩
    rw [l.2 edge,h k v u ((reach57 _ _ ad _ _).mpr root),Int.cast_one]
  · intro h k c t hx
    let v := fun i => c (i%k)
    have hv (i : ℕ) (hi : i < k) : v i = c i := by simp [v,Nat.mod_eq_of_lt hi]
    have e : v k = v 0 := by simp [v]
    have l := link k c v hv e
    have a := l.1.mpr t.2.2
    obtain ⟨_,w⟩ := walk1 A v k a
    rw [e] at w
    have r : v 0 ∈ rdComp A x := by simpa [v] using (reach57 _ _ ad _ _).mp hx
    have eq := (l.2 a).symm.trans (stable14 g h r _ _ _ w)
    exact_mod_cast eq

private theorem map57 {A : Matrix V V ℝ} {x y : V} {n k : ℕ} {t : ℝ}
    (h : rdWalk A x y n k t) {B : Matrix W W ℝ} (f : V → W)
    (eq : ∀ a b, A a b = B (f a) (f b)) : rdWalk B (f x) (f y) n k t := by
  induction h with
  | stop => exact rdWalk.stop _
  | @step a b c _ _ _ e _ ih =>
    rw [eq] at e ⊢
    exact rdWalk.step e ih

-- A finite set suffices to retain every vertex of a chosen walk.
-- Lifting it along an induced embedding also retains the product of signs.
private theorem finite57 {A : Matrix V V ℝ} {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) :
    ∃ s : Finset V, x ∈ s ∧ y ∈ s ∧
      ∀ {W : Type} (B : Matrix W W ℝ) (f : W → V), Function.Injective f →
        (∀ i j, B i j = A (f i) (f j)) → (∀ i ∈ s, ∃ j, f j = i) →
          ∀ a b, f a = x → f b = y → rdWalk B a b n k t := by
  classical
  induction w with
  | stop x =>
    refine ⟨{x},by simp,by simp,?_⟩
    intro W B f inj _ _ a b h1 h2
    rw [inj (h1.trans h2.symm)]
    exact rdWalk.stop _
  | @step x y z n k t e _ ih =>
    obtain ⟨s,hy,hz,u⟩ := ih
    refine ⟨insert x s,mem_insert_self _ _,mem_insert_of_mem hz,?_⟩
    intro W B f inj eq cov a b ha hb
    have sub : ∀ i ∈ s, ∃ j, f j = i := fun i hi => cov i (mem_insert_of_mem hi)
    obtain ⟨c,hc⟩ := sub y hy
    have q : B a c = A x y := by rw [eq,ha,hc]
    rw [← q] at e ⊢
    exact rdWalk.step e (u B f inj eq sub c b hc hb)


variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, DecidableEq (X i)]
private def cart57 (P : ∀ i, Matrix (X i) (X i) ℝ) : Prop :=
  ∀ u, (∀ v, v ∈ rdComp (rdNE P (rdCart I)) u ↔ ∀ i, v i ∈ rdComp (P i) (u i)) ∧
    (rdLocal (rdNE P (rdCart I)) u ↔ ∀ i, rdLocal (P i) (u i))

private noncomputable def slice57 (P : ∀ i, Matrix (X i) (X i) ℝ) (s : ∀ i, Finset (X i)) :
    ∀ i, Matrix ↥(s i) ↥(s i) ℝ :=
  fun i => (P i).submatrix Subtype.val Subtype.val

private def inc57 (s : ∀ i, Finset (X i)) (u : ∀ i, ↥(s i)) : ∀ i, X i :=
  fun i => (u i).val

private theorem inj57 (s : ∀ i, Finset (X i)) : Function.Injective (inc57 s) := by
  intro u v h
  exact funext fun i => Subtype.ext (congrFun h i)

private theorem entry57 (P : ∀ i, Matrix (X i) (X i) ℝ) (s : ∀ i, Finset (X i))
    (u v : ∀ i, ↥(s i)) : rdNE (slice57 P s) (rdCart I) u v =
      rdNE P (rdCart I) (inc57 s u) (inc57 s v) := by
  have eq : rdDiff u v = rdDiff (inc57 s u) (inc57 s v) := by
    funext i
    simp [rdDiff,inc57,Subtype.val_inj]
  rw [rdNE,rdNE,Matrix.of_apply,Matrix.of_apply,eq]
  rfl

private theorem sliceCart57 [Nonempty I] (T : Audit.A3636.claim_57)
    (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i)) (s : ∀ i, Finset (X i))
    (h : ∀ i, Nonempty ↥(s i)) : cart57 (slice57 P s) := by
  letI := h
  exact T I _ (slice57 P s)
    (fun i => ⟨fun _ => (g i).diag _,fun _ _ => (g i).sym _ _,fun _ _ => (g i).sign _ _⟩)

private theorem lifted57 (P : ∀ i, Matrix (X i) (X i) ℝ) {u v : ∀ i, X i}
    {n k : ℕ} {t : ℝ} (w : rdWalk (rdNE P (rdCart I)) u v n k t) :
    ∃ (s : ∀ i, Finset (X i)) (a b : ∀ i, ↥(s i)), inc57 s a = u ∧ inc57 s b = v ∧
      rdWalk (rdNE (slice57 P s) (rdCart I)) a b n k t := by
  obtain ⟨r,hu,hv,h⟩ := finite57 w
  let s := fun i => r.image (fun y => y i)
  have cov (y) (hy : y ∈ r) : ∃ z, inc57 s z = y :=
    ⟨fun i => ⟨y i,mem_image_of_mem _ hy⟩,rfl⟩
  obtain ⟨a,ha⟩ := cov _ hu
  obtain ⟨b,hb⟩ := cov _ hv
  exact ⟨s,a,b,ha,hb,h _ (inc57 s) (inj57 s) (entry57 P s) cov a b ha hb⟩

private theorem all57 [Nonempty I] (T : Audit.A3636.claim_57)
    (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i)) : cart57 P := by
  intro u
  constructor
  · intro v
    constructor
    · rintro ⟨n,k,t,w⟩
      obtain ⟨s,a,b,ha,hb,q⟩ := lifted57 P w
      have h := (sliceCart57 T P g s (fun i => ⟨a i⟩) a).1 b
      intro i
      obtain ⟨_,_,_,z⟩ := h.mp ⟨n,k,t,q⟩ i
      rw [← ha,← hb]
      exact ⟨_,_,_,map57 z Subtype.val (fun _ _ => rfl)⟩
    · intro h
      have each (i) : ∃ s : Finset (X i), ∃ (hx : u i ∈ s) (hy : v i ∈ s),
          (⟨v i,hy⟩ : ↥s) ∈ rdComp ((P i).submatrix Subtype.val Subtype.val) ⟨u i,hx⟩ := by
        obtain ⟨n,k,t,w⟩ := h i
        obtain ⟨r,hx,hy,z⟩ := finite57 w
        refine ⟨r,hx,hy,n,k,t,?_⟩
        exact z _ Subtype.val Subtype.val_injective (fun _ _ => rfl)
          (fun j hj => ⟨⟨j,hj⟩,rfl⟩) _ _ rfl rfl
      choose s hx hy y using each
      let a : ∀ i, ↥(s i) := fun i => ⟨u i,hx i⟩
      let b : ∀ i, ↥(s i) := fun i => ⟨v i,hy i⟩
      obtain ⟨_,_,_,q⟩ := ((sliceCart57 T P g s (fun i => ⟨a i⟩) a).1 b).mpr y
      exact ⟨_,_,_,map57 q (inc57 s) (entry57 P s)⟩
  constructor
  · intro h i n k t w
    obtain ⟨r,hx,_,z⟩ := finite57 w
    let s := fun j => insert (u j) (r.image (fun y => (Function.update u i y) j))
    let a : ∀ j, ↥(s j) := fun j => ⟨u j,mem_insert_self _ _⟩
    have localA : rdLocal (rdNE (slice57 P s) (rdCart I)) a := by
      intro _ _ _ q
      exact h _ _ _ (map57 q (inc57 s) (entry57 P s))
    have hy (y) (h : y ∈ r) : ∃ b : ↥(s i), b.val = y := by
      refine ⟨⟨y,mem_insert_of_mem (mem_image.mpr ⟨y,h,?_⟩)⟩,rfl⟩
      simp
    have q := z (slice57 P s i) Subtype.val Subtype.val_injective
      (fun _ _ => rfl) hy (a i) (a i) rfl rfl
    exact (sliceCart57 T P g s (fun j => ⟨a j⟩) a).2.mp localA i _ _ _ q
  · intro h n k t w
    obtain ⟨s,a,b,ha,hb,q⟩ := lifted57 P w
    have l : ∀ i, rdLocal (slice57 P s i) (a i) := by
      intro i _ _ _ v
      have z := h i
      rw [← ha] at z
      exact z _ _ _ (map57 v Subtype.val (fun _ _ => rfl))
    rw [inj57 s (hb.trans ha.symm)] at q
    exact (sliceCart57 T P g s (fun j => ⟨a j⟩) a).2.mpr l _ _ _ q


private theorem eval57 (P : ∀ i, Matrix (X i) (X i) ℝ) {u v : ∀ i, X i} {i : I}
    (hi : rdDiff u v = rdUnit i) :
    rdNE P (rdCart I) u v = P i (u i) (v i) := by
  have m : rdUnit i ∈ rdCart I := mem_image_of_mem _ (mem_univ _)
  rw [rdNE,Matrix.of_apply,hi,if_pos m,prod_eq_single_of_mem i (mem_univ _)]
  · simp [rdUnit]
  · intro j _ hj
    simp [rdUnit,hj]

private theorem event57 (P : ∀ i, Matrix (X i) (X i) ℝ) {u v : ∀ i, X i}
    (h : rdNE P (rdCart I) u v ≠ 0) :
    ∃ i, rdDiff u v = rdUnit i ∧ P i (u i) (v i) ≠ 0 ∧ ∀ j, j ≠ i → u j = v j := by
  have m : rdDiff u v ∈ rdCart I := by
    by_contra k
    simp [rdNE,k] at h
  obtain ⟨i,_,t⟩ := mem_image.mp m
  rw [eval57 P t.symm] at h
  refine ⟨i,t.symm,h,?_⟩
  intro j hj
  simpa [rdUnit,rdDiff,hj] using congrFun t.symm j

private theorem diff57 {u v : ∀ i, X i} {i : I} (h : u i ≠ v i)
    (r : ∀ j, j ≠ i → u j = v j) : rdDiff u v = rdUnit i := by
  funext j
  by_cases q : j = i
  · subst j;simp [rdDiff,rdUnit,h]
  · simp [rdDiff,rdUnit,q,r j q]

private theorem graph57 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i)) :
    rdGraph (rdNE P (rdCart I)) := by
  constructor
  · intro u
    by_contra h
    obtain ⟨i,_,e,_⟩ := event57 P h
    exact e ((g i).diag _)
  · intro u v
    have d : rdDiff u v = rdDiff v u := by funext i; simp [rdDiff,ne_comm]
    rw [rdNE,Matrix.of_apply,Matrix.of_apply,d]
    simp only [fun i => (g i).sym (u i) (v i)]
  · intro u v h
    obtain ⟨i,d,e,_⟩ := event57 P h
    rw [eval57 P d]
    exact (g i).sign _ _ e

private def enc57 (G : SignedGraph V) (A : Matrix V V ℝ) : Prop :=
  (∀ u v, G.1 u v ↔ A u v ≠ 0) ∧ ∀ u v, G.1 u v → A u v = (G.2 u v : ℝ)

private theorem makeMat57 (G : SignedGraph V) (h : IsSignedGraph G) :
    ∃ A, rdGraph A ∧ enc57 G A := by
  classical
  let A : Matrix V V ℝ := Matrix.of fun u v => if G.1 u v then (G.2 u v : ℝ) else 0
  have e (i j) (q : G.1 i j) : A i j = (G.2 i j : ℝ) := by simp [A,q]
  have a (i j) : G.1 i j ↔ A i j ≠ 0 := by
    by_cases t : G.1 i j
    · rcases h.2.2.1 _ _ t with u|u <;> simp [A,t,u]
    · simp [A,t]
  refine ⟨A,⟨fun i => by simp [A,h.1 i],?_,?_⟩,a,e⟩
  · intro i j
    by_cases t : G.1 i j
    · rw [e _ _ t,e _ _ (h.2.1 _ _ t),h.2.2.2.1 _ _ t]
    · simp [A,t,mt (h.2.1 j i) t]
  · intro i j t
    have u := (a _ _).mpr t
    rcases h.2.2.1 _ _ u with q|q <;> simp [e _ _ u,q,rdPM]

private theorem makeGraph57 (A : Matrix V V ℝ) (g : rdGraph A) :
    ∃ G, IsSignedGraph G ∧ enc57 G A := by
  let s := fun i j => if A i j = -1 then (-1:ℤ) else 1
  let G : SignedGraph V := (fun i j => A i j ≠ 0,s)
  refine ⟨G,⟨fun i q => q (g.diag _),?_,?_,?_,?_⟩,fun _ _ => Iff.rfl,?_⟩
  · intro i j e
    change A j i ≠ 0
    rw [g.sym]; exact e
  · intro i j _
    dsimp [G,s];split <;> simp
  · intro i j _
    simp [G,s,g.sym i j]
  · intro i
    simp [G,s,g.diag]
  · intro i j e
    rcases g.sign _ _ e with u|u <;> norm_num [G,s,u]

variable {Y : Fin ν → Type} [∀ i, DecidableEq (Y i)]
private theorem encCart57 (S : ∀ i, SignedGraph (Y i)) (h : ∀ i, IsSignedGraph (S i))
    (P : ∀ i, Matrix (Y i) (Y i) ℝ) (a : ∀ i, enc57 (S i) (P i)) :
    enc57 (CartesianProduct S) (rdNE P (rdCart (Fin ν))) := by
  have diff (u v : ∀ i, Y i) (i : Fin ν) (e : (S i).1 (u i) (v i))
      (r : ∀ j, j ≠ i → u j = v j) : rdDiff u v = rdUnit i :=
    diff57 (fun q => (h i).1 _ (q ▸ e)) r
  constructor
  · intro u v
    constructor
    · rintro ⟨i,t,r⟩
      rw [eval57 P (diff _ _ i t r)]
      exact ((a i).1 _ _).mp t
    · intro t
      obtain ⟨i,_,e,r⟩ := event57 P t
      exact ⟨i,((a i).1 _ _).mpr e,r⟩
  · rintro u v ⟨i,t,r⟩
    change _ = (CartesianSign S u v : ℝ)
    rw [eval57 P (diff _ _ i t r),(a i).2 _ _ t,CartesianSign,prod_eq_single_of_mem i (mem_univ _)]
    intro j _ hj
    rw [r j hj,(h j).2.2.2.2]

private def signed57 (S : ∀ i, SignedGraph (Y i)) : Prop :=
  ∀ x, (∀ y, SameComponent (CartesianProduct S) x y ↔
    ∀ i, SameComponent (S i) (x i) (y i)) ∧
    (ComponentBalanced (CartesianProduct S) x ↔ ∀ i, ComponentBalanced (S i) (x i))

private theorem bridge57 (S : ∀ i, SignedGraph (Y i)) (h : ∀ i, IsSignedGraph (S i))
    (P : ∀ i, Matrix (Y i) (Y i) ℝ) (g : ∀ i, rdGraph (P i)) (a : ∀ i, enc57 (S i) (P i)) :
    signed57 S ↔ cart57 P := by
  have q := encCart57 S h P a
  unfold signed57 cart57
  apply forall_congr'
  intro x
  apply and_congr
  · apply forall_congr'
    intro y
    rw [reach57 _ _ q.1]
    apply iff_congr Iff.rfl
    exact forall_congr' (fun i => reach57 _ _ (a i).1 _ _)
  · rw [local57 _ _ (graph57 P g) q.1 q.2]
    apply iff_congr Iff.rfl
    exact forall_congr' (fun i => local57 _ _ (g i) (a i).1 (a i).2 _)

private theorem reindex57 (P : ∀ i, Matrix (X i) (X i) ℝ) (e : Fin ν ≃ I)
    (h : cart57 (X := fun j => X (e j)) (fun j => P (e j))) : cart57 P := by
  let Q : ∀ j, Matrix (X (e j)) (X (e j)) ℝ := fun j => P (e j)
  let f := (Equiv.piCongrLeft X e).symm
  let A := rdNE P (rdCart I)
  let B := rdNE Q (rdCart (Fin ν))
  have eq (u v : ∀ i, X i) : A u v = B (f u) (f v) := by
    have val (j) : rdDiff (f u) (f v) j = rdDiff u v (e j) := rfl
    have mem : rdDiff u v ∈ rdCart I ↔ rdDiff (f u) (f v) ∈ rdCart (Fin ν) := by
      constructor
      · intro t
        obtain ⟨i,_,w⟩ := mem_image.mp t
        obtain ⟨j,rfl⟩ := e.surjective i
        apply mem_image.mpr
        refine ⟨j,mem_univ _,?_⟩
        funext k
        rw [val,← w]
        simp [rdUnit,e.injective.eq_iff]
      · intro t
        obtain ⟨j,_,w⟩ := mem_image.mp t
        apply mem_image.mpr
        refine ⟨e j,mem_univ _,?_⟩
        funext i
        obtain ⟨k,rfl⟩ := e.surjective i
        rw [← val,← w]
        simp [rdUnit,e.injective.eq_iff]
    unfold A B rdNE
    rw [Matrix.of_apply,Matrix.of_apply]
    by_cases m : rdDiff u v ∈ rdCart I
    · rw [if_pos m,if_pos (mem.mp m),← e.prod_comp]
      rfl
    · rw [if_neg m,if_neg (mt mem.mpr m)]
  have eq' (u v) : B u v = A (f.symm u) (f.symm v) := by rw [eq];simp
  intro x
  obtain ⟨r,l⟩ := h (f x)
  constructor
  · intro y
    have z : y ∈ rdComp A x ↔ f y ∈ rdComp B (f x) := by
      constructor
      · rintro ⟨_,_,_,w⟩
        exact ⟨_,_,_,map57 w f eq⟩
      · rintro ⟨_,_,_,w⟩
        have q := map57 w f.symm eq'
        rw [f.symm_apply_apply,f.symm_apply_apply] at q
        exact ⟨_,_,_,q⟩
    exact z.trans ((r (f y)).trans (e.forall_congr_right (q := fun i => y i ∈ rdComp (P i) (x i))))
  · have z : rdLocal A x ↔ rdLocal B (f x) := by
      constructor
      · intro a _ _ _ w
        have q := map57 w f.symm eq'
        rw [f.symm_apply_apply] at q
        exact a _ _ _ q
      · intro a _ _ _ w
        exact a _ _ _ (map57 w f eq)
    exact z.trans (l.trans (e.forall_congr_right (q := fun i => rdLocal (P i) (x i))))

theorem solution : Audit.A3636.claim_57 ↔ Audit.A3636s57.claim_1 := by
  classical
  constructor
  · intro H n hn V S h
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    choose P g a using fun i => makeMat57 (S i) (h i)
    exact (bridge57 S h P g a).mpr (all57 H P g)
  · intro T I _ _ _ X _ _ _ P g
    let e := (Fintype.equivFin I).symm
    apply reindex57 P e
    choose S h a using fun j => makeGraph57 (P (e j)) (g (e j))
    exact (bridge57 S h (fun j => P (e j)) (fun j => g (e j)) a).mp (T _ Fintype.card_pos _ S h)

end Sub.S3636s57
