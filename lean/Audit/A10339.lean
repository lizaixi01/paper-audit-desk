import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10339

open Finset Colex
open scoped Classical symmDiff
abbrev Word:= Finset ℕ
abbrev Fam:= Finset Word
variable {I J x y z D:Word} {A B H S:Fam} {r d:ℕ}

-- 支集的对称差对应向量相加。
def plus (A B:Fam):= (A ×ˢ B).image fun p => p.1 ∆ p.2
def joins (A B:Fam):= (A ×ˢ B).image fun p => p.1∪p.2
noncomputable def doubling (A:Fam):ℝ:= ((plus A A).card:ℝ)/A.card
def down (A:Fam):= ∀ x∈A, ∀ y⊆x, y∈A
def stable (I:Word) (A:Fam):= ∀ x∈A, ∀ j∈x, ∀ i∈I,
  i < j → i∉x → insert i (x.erase j)∈A
def smd (I:Word) (A:Fam):= down A ∧ stable I A
def ball (I:Word) (r:ℕ):= I.powerset.filter fun x => x.card ≤ r
def fiber (J:Word) (A:Fam) (x:Word):= A.filter fun y => y \ J=x \ J
def before (J:Word) (A:Fam) (x:Word):=
  (fiber J A x).filter fun y => toColex y < toColex x
-- [REPAIR] 空纤维的压缩仍为空。第235行要求每条纤维等势替换，第254行也按长度取段，长度零只能取空集。
def comp (I J:Word) (A:Fam):= I.powerset.filter fun x =>
  (before J I.powerset x).card < (fiber J A x).card
-- [REPAIR] 依第235行的全称条件把 r 压缩也用于 r>|I|，使第263–264行在小维数仍有意义。这时与全压缩等价。
def packed (I:Word) (A:Fam) (r:ℕ):= ∀ J⊆I, J.card ≤ r → comp I J A=A

-- Colex 比较最大不同位。
def segment (I:Word) (A:Fam):= ∃ y⊆I, ∀ x, x∈A ↔ x⊆I ∧ toColex x ≤ toColex y

-- [REPAIR] 第265行与第210行在空族处冲突。保留有端点定义，明确写出非空时的双向等价，并单列全压缩固定的空族。
-- [REPAIR] 第122、167行允许用有限坐标集和支集表示向量。坐标也允许从0起，按顺序整体加1即回到正指标。
def claim_1 : Prop := ∀ I:Word, ∀ A⊆I.powerset,
  packed I A 0 ∧ (packed I A 1 ↔ down A) ∧ (packed I A 2 ↔ smd I A) ∧
  ((A.Nonempty ∧ packed I A I.card) ↔ segment I A) ∧
  (packed I A I.card ↔ A=∅ ∨ segment I A)

-- [REPAIR] 第401行闭球外的严格式与同句“至少”在 r=0 冲突。第437、462行用的是后者。
-- [REPAIR] 全部 r≥0 保留“至少”，r>0 另证第408行严格式。r=0 的见证达到满重量。用加法避免自然数减法截断。
-- [REPAIR] 第417–429行按整数计数。这里保守推广到任意实半径和含0的自然数坐标，整数情形全含在内。
def claim_2 : Prop := ∀ (I:Word) (r:ℝ), 0 ≤ r → ∀ A⊆I.powerset,
    ∀ B⊆I.powerset, ∀ C⊆I.powerset,
    (2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^r*A.card*B.card*C.card →
    ∃ x∈plus (plus A B) C, (I.card:ℝ) ≤ x.card+r ∧ (0 < r → (I.card:ℝ) < x.card+r)

-- [REPAIR] 第478行两次使用 m。按第482行和第190行用 n 表示环境维数，m 专指 floor(log₂ |A|)。
-- [REPAIR] range n 用0至n-1等序表示1至n，前 m 个坐标取 range m。第118行只对非空集定义倍增常数。
-- [REPAIR] 证明中从 σ[A]≤K 推出 K≥1，故可在第479行两侧乘正数 K^29。
def claim_3 : Prop := ∃ c:ℝ, 0 < c ∧ ∀ K:ℝ, ∀ n:ℕ,
  ∀ A⊆(range n).powerset, A.Nonempty → smd (range n) A → doubling A ≤ K →
  c*A.card ≤ K^29*((A∩(range (Nat.log 2 A.card)).powerset).card:ℝ)

lemma xorIn (s:x⊆I) (t:y⊆I):x ∆ y⊆I:= by
  intro i h
  exact (mem_symmDiff.mp h).elim (fun l => s l.1) (fun l => t l.1)

lemma sumM:z∈plus A B ↔ ∃ x∈A, ∃ y∈B, x ∆ y=z:= by
  simp [plus,Finset.mem_image,mem_product]
  grind

lemma sumIn (a:A⊆I.powerset) (b:B⊆I.powerset):plus A B⊆I.powerset:= by
  intro z t
  obtain ⟨_,u,_,v,rfl⟩:= sumM.mp t
  exact mem_powerset.mpr (xorIn (mem_powerset.mp (a u)) (mem_powerset.mp (b v)))

def sect (I J:Word) (A:Fam):=
  ∀ x∈A, ∀ y⊆I, y \ J=x \ J → toColex y < toColex x → y∈A

lemma compIn (I J:Word) (A:Fam):comp I J A⊆I.powerset:= filter_subset _ _

lemma compMono (I J:Word) (u:A⊆B):comp I J A⊆comp I J B:= by
  intro x t
  obtain ⟨h,l⟩:= mem_filter.mp t
  exact mem_filter.mpr ⟨h,l.trans_le (card_le_card (filter_subset_filter _ u))⟩

lemma fixS (u:A⊆I.powerset) (s:sect I J A):comp I J A=A:= by
  ext x
  constructor
  · intro t
    obtain ⟨m,h⟩:= mem_filter.mp t
    by_contra n
    apply not_le.mpr h
    apply card_le_card
    intro y a
    obtain ⟨b,c⟩:= mem_filter.mp a
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨u b,c⟩,?_⟩
    rcases lt_trichotomy (toColex y) (toColex x) with l|l|l
    · exact l
    · exact (n ((show y=x from congrArg ofColex l) ▸ b)).elim
    exact (n (s _ b _ (mem_powerset.mp m) c.symm l)).elim
  intro m
  refine mem_filter.mpr ⟨u m,card_lt_card ⟨?_,?_⟩⟩
  · intro y a
    obtain ⟨l,k⟩:= mem_filter.mp a
    obtain ⟨h,c⟩:= mem_filter.mp l
    exact mem_filter.mpr ⟨s x m y (mem_powerset.mp h) c k,c⟩
  intro p
  exact lt_irrefl _ (mem_filter.mp (p (mem_filter.mpr ⟨m,rfl⟩))).2

lemma sectC (I J:Word) (A:Fam):sect I J (comp I J A):= by
  intro x v y h e l
  have eq:fiber J A y=fiber J A x:= by simp [fiber,e]
  refine mem_filter.mpr ⟨mem_powerset.mpr h,?_⟩
  rw [eq]
  apply lt_of_le_of_lt _ (mem_filter.mp v).2
  apply card_le_card
  intro z u
  obtain ⟨b,p⟩:= mem_filter.mp u
  obtain ⟨f,k⟩:= mem_filter.mp b
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨f,k.trans e⟩,p.trans l⟩

lemma fixIff (a:A⊆I.powerset):comp I J A=A ↔ sect I J A:=
  ⟨fun e => e ▸ sectC I J A,fixS a⟩

variable {i j:ℕ}
def topB (D:Word) (i:ℕ):= i∈D ∧ ∀ j∈D, j ≤ (i)
def pick (i:ℕ) (D:Word) (A:Fam) (x:Word):=
  if i∈x ∧ x ∆ D∉A then x ∆ D else x
def push (i:ℕ) (D:Word) (A:Fam):= A.image (pick i D A)
def wtX (x:Word):= ∑ i∈x, (2:ℕ)^i
def cost (A:Fam):= ∑ x∈A, wtX x

lemma flipAt (h:i∈D):i∈x ∆ D ↔ i∉x:= by simp [mem_symmDiff,h]
lemma xorOut (j:D⊆J):(x ∆ D) \ J=x \ J:= by
  ext k
  by_cases s:k∈D
  · simp [j s]
  simp [mem_symmDiff,s]

lemma xorDrop (h:topB D i) (p:i∈x):toColex (x ∆ D) < toColex x:= by
  refine toColex_lt_toColex_iff_exists_forall_lt.mpr
    ⟨i,p,fun e => (flipAt h.1).mp e p,?_⟩
  intro j u v
  have t:= ((mem_symmDiff.mp u).resolve_left (fun l => v l.1)).1
  exact lt_of_le_of_ne (h.2 _ t) (fun z => v (z.symm ▸ p))

lemma pickInj (i:ℕ) (D:Word) (A:Fam):Set.InjOn (pick i D A) ↑A:= by
  intro x a y b h
  unfold pick at h
  split at h <;> rename_i p <;> split at h <;> rename_i q
  · simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ D) h
  · exact (p.2 (h.symm ▸ b)).elim
  · exact (q.2 (h ▸ a)).elim
  exact h

lemma pushSz (i:ℕ) (D:Word) (A:Fam):(push i D A).card=A.card:=
  card_image_of_injOn (pickInj i D A)

lemma pushIn (d:D⊆I) (a:A⊆I.powerset):push i D A⊆I.powerset:= by
  intro x u
  obtain ⟨y,m,rfl⟩:= mem_image.mp u
  unfold pick
  split
  · exact mem_powerset.mpr (xorIn (mem_powerset.mp (a m)) d)
  exact a m

lemma compP (i:ℕ) (j:D⊆J):comp I J (push i D A)=comp I J A:= by
  ext x
  have eq:fiber J (push i D A) x = (fiber J A x).image (pick i D A):= by
    have f (y):pick i D A y \ J=y \ J:= by unfold pick;split;exact xorOut j;rfl
    ext z
    simp only [fiber,push,mem_filter,mem_image]
    exact ⟨fun ⟨⟨y,b,e⟩,s⟩ => ⟨y,⟨b,(f y).symm.trans (by rw [e];exact s)⟩,e⟩,
      fun ⟨y,⟨b,s⟩,e⟩ => ⟨⟨y,b,e⟩,by rw [←e,f,s]⟩⟩
  have sub:↑(fiber J A x)⊆(A:Set Word):= fun _ h => (mem_filter.mp h).1
  simp only [comp,mem_filter,eq,card_image_of_injOn ((pickInj i D A).mono sub)]

lemma pushM (h:i∈D):
    x∈push i D A ↔ (x∈A ∨ x ∆ D∈A) ∧ (i∈x → x∈A ∧ x ∆ D∈A):= by
  constructor
  · intro m
    obtain ⟨z,t,rfl⟩:= mem_image.mp m
    by_cases z':i∈z ∧ z ∆ D∉A
    · rw [pick,ite_eq_left z',symmDiff_symmDiff_cancel_right]
      exact ⟨Or.inr t,fun n => ((flipAt h).mp n z'.1).elim⟩
    rw [pick,ite_eq_right z']
    exact ⟨Or.inl t,fun e => ⟨t,by_contra fun u => z' ⟨e,u⟩⟩⟩
  rintro ⟨p,q⟩
  by_cases m:x∈A
  · exact mem_image.mpr ⟨x,m,ite_eq_right fun a => a.2 (q a.1).2⟩
  have u:i∉x:= fun e => m (q e).1
  exact mem_image.mpr ⟨x ∆ D,p.resolve_left m,by
    rw [pick,ite_eq_left ⟨(flipAt h).mpr u,by rwa [symmDiff_symmDiff_cancel_right]⟩,
      symmDiff_symmDiff_cancel_right]⟩

lemma both (h:x∈A) (h':x ∆ D∈A) (k:y∈B ∨ y ∆ D∈B):
    x ∆ y∈plus A B ∧ (x ∆ y) ∆ D∈plus A B:= by
  rcases k with k|k
  · exact ⟨sumM.mpr ⟨x,h,y,k,rfl⟩,sumM.mpr ⟨_,h',_,k,symmDiff_right_comm _ _ _⟩⟩
  refine ⟨sumM.mpr ⟨_,h',_,k,?_⟩,sumM.mpr ⟨_,h,_,k,(symmDiff_assoc _ _ _).symm⟩⟩
  rw [←symmDiff_assoc,symmDiff_right_comm x D y,symmDiff_symmDiff_cancel_right]

lemma sumSym (A B:Fam):plus A B=plus B A:= by
  have p (U V:Fam):plus U V⊆plus V U:= by
    intro x h
    obtain ⟨a,m,b,t,rfl⟩:= sumM.mp h
    exact sumM.mpr ⟨b,t,a,m,symmDiff_comm _ _⟩
  exact Subset.antisymm (p _ _) (p _ _)

lemma two (h:i∈D):
    plus (push i D A) (push i D B)⊆push i D (plus A B):= by
  intro z t
  obtain ⟨x,l,y,r,rfl⟩:= sumM.mp t
  obtain ⟨a,b⟩:= (pushM h).mp l
  obtain ⟨c,d⟩:= (pushM h).mp r
  apply (pushM h).mpr
  by_cases p:i∈x
  · have k:= both (b p).1 (b p).2 c
    exact ⟨Or.inl k.1,fun _ => k⟩
  by_cases q:i∈y
  · have k:= both (d q).1 (d q).2 a
    rw [sumSym,symmDiff_comm x y]
    exact ⟨Or.inl k.1,fun _ => k⟩
  refine ⟨?_,by simp [mem_symmDiff,p,q]⟩
  rcases a with a|a <;> rcases c with c|c
  · exact Or.inl (sumM.mpr ⟨_,a,_,c,rfl⟩)
  · exact Or.inr (sumM.mpr ⟨_,a,_,c,(symmDiff_assoc _ _ _).symm⟩)
  · exact Or.inr (sumM.mpr ⟨_,a,_,c,symmDiff_right_comm _ _ _⟩)
  exact Or.inl (sumM.mpr ⟨_,a,_,c,by rw [←symmDiff_assoc,symmDiff_right_comm x D y,symmDiff_symmDiff_cancel_right]⟩)

lemma smaller (h:topB D i) (v:i∈x):wtX (x ∆ D) < wtX x:=
  (geomSum_lt_geomSum_iff_toColex_lt_toColex (by decide:2 ≤ (2:ℕ))).mpr (xorDrop h v)

lemma costP (h:topB D i) (A:Fam) (x:Word):
    wtX (pick i D A x) ≤ wtX x:= by
  unfold pick
  split
  · rename_i p; exact (smaller h p.1).le
  exact le_rfl

lemma noninc (h:topB D i) (A:Fam):cost (push i D A) ≤ cost A:= by
  rw [cost,push,sum_image (pickInj _ _ _)]
  exact sum_le_sum fun _ _ => costP h A _

lemma fixed (h:∀ x∈A, pick i D A x=x):push i D A=A:=
  (Finset.image_congr (g:=id) h).trans image_id

lemma less (h:topB D i) (t:push i D A ≠ A):
    cost (push i D A) < cost A:= by
  rw [cost,push,sum_image (pickInj _ _ _)]
  refine sum_lt_sum (fun _ _ => costP h A _) ?_
  by_contra! e
  apply t
  apply fixed
  intro x a
  unfold pick
  split <;> rename_i p
  · have le:= e x a
    rw [pick,ite_eq_left p] at le
    exact (not_lt.mpr le (smaller h p.1)).elim
  rfl

lemma fixedP (h:topB D i):
    push i D A=A ↔ ∀ x∈A, i∈x → x ∆ D∈A:= by
  constructor
  · intro e x t u
    have p:x∈push i D A:= by rwa [e]
    exact ((pushM h.1).mp p).2 u |>.2
  intro f
  apply fixed
  exact fun x t => ite_eq_right (fun m => m.2 (f x t m.1))

lemma invS (a:A⊆I.powerset) (j:J⊆I):
    sect I J A ↔ ∀ D⊆J, ∀ i, topB D i → push i D A=A:= by
  constructor
  · intro h D s i t
    apply (fixedP t).mpr
    intro x u v
    exact h x u _ (xorIn (mem_powerset.mp (a u)) (s.trans j)) (xorOut s) (xorDrop t v)
  intro h x p y _ e l
  obtain ⟨n,u⟩:= toColex_lt_toColex_iff_max'_mem.mp l
  have sub:y ∆ x⊆J:= by
    intro i t
    by_contra g
    have z:i∈y ↔ i∈x:= by simpa [g] using (show i∈y \ J ↔ i∈x \ J by rw [e])
    simp [mem_symmDiff,z] at t
  have ne:(y ∆ x).Nonempty:= by
    obtain ⟨i,b,k,_⟩:= toColex_lt_toColex_iff_exists_forall_lt.mp l
    exact ⟨i,mem_symmDiff.mpr (Or.inr ⟨b,k⟩)⟩
  have hi:topB (y ∆ x) ((y ∆ x).max' ne):=
    ⟨max'_mem _ ne,fun _ m => le_max' _ _ m⟩
  have r:= (fixedP hi).mp (h _ sub _ hi) x p u
  rwa [symmDiff_comm y x,symmDiff_symmDiff_cancel_left] at r

lemma sumS (a:A⊆I.powerset) (b:B⊆I.powerset)
    (j:J⊆I) (x:sect I J A) (y:sect I J B):
    sect I J (plus A B):= by
  apply (invS (sumIn a b) j).mpr
  intro D d i t
  have sub:= two (A:=A) (B:=B) t.1
  rw [(invS a j).mp x _ d _ t,(invS b j).mp y _ d _ t] at sub
  exact (eq_of_subset_of_card_le sub (pushSz _ _ _).le).symm

lemma minC (I J:Word) (j:J⊆I) (A B:Fam)
    (a:A⊆I.powerset) (b:B⊆I.powerset):
    (comp I J A).card=A.card ∧ cost (comp I J A) ≤ cost A ∧
    (comp I J A ≠ A → cost (comp I J A) < cost A) ∧
    plus (comp I J A) (comp I J B)⊆comp I J (plus A B):= by
  generalize eq:cost A+cost B=k
  induction k using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    by_cases h:sect I J A ∧ sect I J B
    · rw [fixS a h.1,fixS b h.2,fixS (sumIn a b) (sumS a b j h.1 h.2)]
      simp
    have w:∃ D⊆J, ∃ i, topB D i ∧ (push i D A ≠ A ∨ push i D B ≠ B):= by
      by_contra! n
      exact h ⟨(invS a j).mpr (fun D d i p => (n D d i p).1),
        (invS b j).mpr (fun D d i p => (n D d i p).2)⟩
    obtain ⟨D,d,i,t,u⟩:= w
    have l:cost (push i D A)+cost (push i D B) < k:= by
      rw [←eq]
      rcases u with u|u
      · exact Nat.add_lt_add_of_lt_of_le (less t u) (noninc t B)
      exact Nat.add_lt_add_of_le_of_lt (noninc t A) (less t u)
    obtain ⟨p,q,m,f⟩:= ih _ l _ _ (pushIn (d.trans j) a) (pushIn (d.trans j) b) rfl
    rw [compP i d] at p q m
    rw [compP i d,compP i d] at f
    refine ⟨p.trans (pushSz _ _ _),q.trans (noninc t A),?_,?_⟩
    · intro g
      by_cases e:push i D A=A
      · rw [e] at m
        exact m g
      exact q.trans_lt (less t e)
    exact f.trans ((compMono I J (two t.1)).trans_eq (compP i d))

lemma compSz (a:A⊆I.powerset) (j:J⊆I):(comp I J A).card=A.card:=
  (minC _ _ j _ _ a a).1

lemma asJoin:∀ A B, down A → down B → plus A B=joins A B:= by
  intro A B a b
  ext z
  constructor
  · intro h
    obtain ⟨x,u,y,v,rfl⟩:= sumM.mp h
    exact mem_image.mpr ⟨(x \ y,y \ x),mem_product.mpr
      ⟨a x u _ sdiff_subset,b y v _ sdiff_subset⟩,(Finset.symmDiff_def x y).symm⟩
  intro h
  obtain ⟨⟨x,y⟩,w,rfl⟩:= mem_image.mp h
  obtain ⟨p,q⟩:= mem_product.mp w
  refine sumM.mpr ⟨x,p,y \ x,b y q _ sdiff_subset,?_⟩
  ext i
  simp only [mem_symmDiff,mem_sdiff,mem_union]
  tauto

lemma diffB (e:y \ J=x \ J) {i:ℕ} (p:i∈x) (q:i∉y):i∈J:= by
  by_contra t
  have h:i∈y \ J:= e.symm ▸ mem_sdiff.mpr ⟨p,t⟩
  exact q (mem_sdiff.mp h).1

lemma down1 (a:A⊆I.powerset) (h:packed I A 1):down A:= by
  have eraseOne (x) (b:x∈A) (j) (v:j∈x):x.erase j∈A:= by
    have g:= (fixIff a).mp (h {j} (singleton_subset_iff.mpr (mem_powerset.mp (a b) v)) (by simp))
    apply g x b _ ((erase_subset _ _).trans (mem_powerset.mp (a b)))
    · ext t;simp [mem_sdiff];tauto
    exact toColex_lt_toColex_of_ssubset (erase_ssubset v)
  intro x b y v
  suffices ∀ k:ℕ, ∀ z∈A, y⊆z → z.card ≤ k → y∈A from this _ _ b v le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z u t l
    by_cases e:z⊆y
    · exact Subset.antisymm e t ▸ u
    obtain ⟨j,p,q⟩:= not_subset.mp e
    exact ih _ ((card_lt_card (erase_ssubset p)).trans_le l) _ (eraseOne z u j p)
      (fun i m => mem_erase.mpr ⟨fun g => q (g ▸ m),t m⟩) le_rfl

lemma pack1 (a:A⊆I.powerset) (h:down A):packed I A 1:= by
  intro J _ c
  apply fixS a
  intro x m y _ e l
  obtain ⟨j,p,q,_⟩:= toColex_lt_toColex_iff_exists_forall_lt.mp l
  refine h x m y (fun i v => ?_)
  by_contra n
  have eq:= card_le_one.mp c i (diffB e.symm v n) j (diffB e p q)
  exact q (eq ▸ v)

lemma left2 (a:A⊆I.powerset) (h:packed I A 2):stable I A:= by
  intro x m j p i q l n
  have u:= mem_powerset.mp (a m)
  have g:= (fixIff a).mp (h {i,j} (insert_subset q (singleton_subset_iff.mpr (u p))) card_le_two)
  refine g x m _ (insert_subset q ((erase_subset _ _).trans u)) ?_ ?_
  · ext t;simp [mem_sdiff];grind
  apply toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨j,p,by simp [l.ne.symm],?_⟩
  intro k t v
  rcases mem_insert.mp t with rfl|t
  · exact l
  exact (v (mem_of_mem_erase t)).elim

lemma pack2 (a:A⊆I.powerset) (h:smd I A):packed I A 2:= by
  intro J t c
  apply fixS a
  intro x m y u e l
  by_cases s:y⊆x
  · exact h.1 x m y s
  obtain ⟨i,p,b⟩:= not_subset.mp s
  obtain ⟨j,q,d,f⟩:= toColex_lt_toColex_iff_exists_forall_lt.mp l
  have ij:= f i p b
  have v:({i,j}:Word)⊆J:=
    insert_subset (diffB e.symm p b) (singleton_subset_iff.mpr (diffB e q d))
  have z:= eq_of_subset_of_card_le v (by simpa [ij.ne] using c)
  apply h.1 _ (h.2 x m j q i (u p) ij b)
  intro k w
  by_cases kx:k∈x
  · exact mem_insert_of_mem (mem_erase.mpr ⟨fun g => d (g ▸ w),kx⟩)
  have kJ:= diffB e.symm w kx
  rw [←z] at kJ
  rcases mem_insert.mp kJ with rfl|h
  · exact mem_insert_self _ _
  exact (d ((mem_singleton.mp h) ▸ w)).elim

theorem prove_claim_1 : claim_1 := by
  intro I A a
  refine ⟨?_,⟨down1 a,pack1 a⟩,⟨fun h =>
    ⟨down1 a fun J j l => h J j (by omega),left2 a h⟩,pack2 a⟩,?_⟩
  · intro J _ n
    have q:= card_eq_zero.mp (Nat.eq_zero_of_le_zero n)
    subst J
    apply fixS a
    intro x m y _ e _
    simp at e
    exact e.symm ▸ m
  have fromSeg:segment I A → A.Nonempty ∧ packed I A I.card:= by
    rintro ⟨y,b,t⟩
    refine ⟨⟨y,(t _).mpr ⟨b,le_rfl⟩⟩,fun J _ _ => fixS a ?_⟩
    exact fun _ p _ q _ l => (t _).mpr ⟨q,l.le.trans ((t _).mp p).2⟩
  have toSeg:A.Nonempty ∧ packed I A I.card → segment I A:= by
    rintro ⟨b,h⟩
    obtain ⟨y,m,u⟩:= exists_max_image A toColex b
    refine ⟨y,mem_powerset.mp (a m),fun x => ⟨fun t => ⟨mem_powerset.mp (a t),u x t⟩,?_⟩⟩
    rintro ⟨s,l⟩
    rcases l.eq_or_lt with e|e
    · exact (show x=y from congrArg ofColex e).symm ▸ m
    exact (fixIff a).mp (h I (Subset.refl _) le_rfl) y m x s (by
      rw [sdiff_eq_empty_iff_subset.mpr s,sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp (a m))]) e
  refine ⟨⟨toSeg,fromSeg⟩,fun h => A.eq_empty_or_nonempty.imp_right (fun b => toSeg ⟨b,h⟩),?_⟩
  rintro (rfl|t)
  · exact fun _ _ _ => fixS a (by simp [sect])
  exact (fromSeg t).2

lemma sumP (a:A⊆I.powerset) (b:B⊆I.powerset) (x:packed I A r)
    (y:packed I B r):packed I (plus A B) r:= by
  intro J j l
  exact fixS (sumIn a b) (sumS a b j ((fixIff a).mp (x J j l))
    ((fixIff b).mp (y J j l)))

lemma ballSub (I:Word) (r:ℕ):ball I r⊆I.powerset:= filter_subset _ _
lemma ball2 (I:Word) (r:ℕ):packed I (ball I r) 2:= by
  apply pack2 (ballSub _ _)
  constructor
  · intro x m y p
    obtain ⟨s,t⟩:= mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powerset.mpr (p.trans (mem_powerset.mp s)),(card_le_card p).trans t⟩
  intro x m j p i q _ n
  obtain ⟨s,t⟩:= mem_filter.mp m
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset q ((erase_subset _ _).trans (mem_powerset.mp s))),?_⟩
  have:= card_pos.mpr (show x.Nonempty from ⟨j,p⟩)
  rw [card_insert_of_notMem (fun w => n (mem_of_mem_erase w)),card_erase_of_mem p]
  omega

lemma sumC (j:J⊆I) (a:A⊆I.powerset) (b:B⊆I.powerset):
    plus (comp I J A) (comp I J B)⊆comp I J (plus A B):= (minC I J j A B a b).2.2.2

lemma sum3C {C:Fam} (j:J⊆I) (a:A⊆I.powerset) (b:B⊆I.powerset)
    (c:C⊆I.powerset):
    plus (plus (comp I J A) (comp I J B)) (comp I J C)⊆comp I J (plus (plus A B) C):= by
  apply Subset.trans _ (sumC j (sumIn a b) c)
  intro z u
  obtain ⟨x,p,y,t,rfl⟩:= sumM.mp u
  exact sumM.mpr ⟨x,sumC j a b p,y,t,rfl⟩

lemma stepC (j:J⊆I) (a:A⊆I.powerset):
    cost (comp I J A) ≤ cost A ∧
    (cost (comp I J A) = cost A → comp I J A=A):= by
  have h:= minC _ _ j _ _ a a
  exact ⟨h.2.1,fun e => by_contra fun g => ne_of_lt (h.2.2.1 g) e⟩

lemma reduce3 {C:Fam} (a:A⊆I.powerset) (b:B⊆I.powerset) (c:C⊆I.powerset)
    (P:Fam → Fam → Fam → Prop)
    (lift:∀ A B C, A⊆I.powerset → B⊆I.powerset → C⊆I.powerset →
      ∀ J⊆I, J.card ≤ 2 → P (comp I J A) (comp I J B) (comp I J C) → P A B C)
    (base:∀ A B C, A⊆I.powerset → B⊆I.powerset → C⊆I.powerset →
      smd I A → smd I B → smd I C → P A B C):P A B C:= by
  generalize e:cost A+cost B+cost C=k
  induction k using Nat.strong_induction_on generalizing A B C with
  | ind k ih =>
    by_cases h:∀ J⊆I, J.card ≤ 2 → comp I J A=A ∧ comp I J B=B ∧ comp I J C=C
    · exact base A B C a b c
        ((prove_claim_1 I A a).2.2.1.mp (fun _ j l => (h _ j l).1))
        ((prove_claim_1 I B b).2.2.1.mp (fun _ j l => (h _ j l).2.1))
        ((prove_claim_1 I C c).2.2.1.mp (fun _ j l => (h _ j l).2.2))
    push Not at h
    obtain ⟨J,j,t,n⟩:= h
    have x:= stepC j a
    have y:= stepC j b
    have z:= stepC j c
    apply lift _ _ _ a b c J j t
    refine ih _ ?_ (compIn _ _ _) (compIn _ _ _) (compIn _ _ _) rfl
    by_contra! w
    exact n (x.2 (by omega)) (y.2 (by omega)) (z.2 (by omega))

abbrev Triple:= Word × Word × Word
abbrev Bits:= Bool × Bool × Bool
def roof (j:ℕ) (x:Word):= x.filter (j ≤ ·)
def loss (I:Word) (r:ℕ) (x y z:Word):=
  r=0 ∨ ∃ j∈I \ (x∪y∪z), r+(roof j x).card+(roof j y).card+(roof j z).card ≤ (roof j I).card
noncomputable def bad (I:Word) (r:ℕ):=
  (I.powerset ×ˢ I.powerset ×ˢ I.powerset).filter fun t => loss I r t.1 t.2.1 t.2.2
def bit (i:ℕ) (x:Word):= decide (i∈x)
def bits (i:ℕ) (t:Triple):Bits:= (bit i t.1,bit i t.2.1,bit i t.2.2)
def wt (b:Bits):= b.1.toNat+b.2.1.toNat+b.2.2.toNat

lemma roofTop (l:j ≤ (i)) (x:Word):
    (roof j x).card=(roof j (x.erase i)).card+(bit i x).toNat:= by
  by_cases t:i∈x
  · have e:roof j x=insert i (roof j (x.erase i)):= by ext k;simp [roof];grind
    rw [e,card_insert_of_notMem (by simp [roof])]
    simp [bit,t]
  simp [bit,t]

lemma lossStep (top:i∈I) (l:∀ j∈I, j ≤ (i)) (h:loss I (r+1) x y z):
    loss (I.erase i) (r+wt (bit i x,bit i y,bit i z)) (x.erase i) (y.erase i) (z.erase i):= by
  obtain ⟨j,t,u⟩:= h.resolve_left (by omega)
  obtain ⟨v,m⟩:= mem_sdiff.mp t
  have a:= l j v
  rw [roofTop a x,roofTop a y,roofTop a z,roofTop a I] at u
  by_cases b:j=i
  · subst j
    have e:roof i (I.erase i)=∅:= by
      exact eq_empty_iff_forall_notMem.mpr fun k h => by
        obtain ⟨s,p⟩:= mem_filter.mp h
        obtain ⟨n,q⟩:= mem_erase.mp s
        exact n (le_antisymm (l _ q) p)
    left
    rw [e,card_empty] at u
    rw [show bit i I=true by simp [bit,v],Bool.toNat_true] at u
    unfold wt
    dsimp
    omega
  right
  refine ⟨j,mem_sdiff.mpr ⟨mem_erase.mpr ⟨b,v⟩,?_⟩,?_⟩
  · simp [b] at *
    exact m
  simp only [wt]
  rw [show bit i I=true by simp [bit,top],Bool.toNat_true] at u
  omega

def restore (i:ℕ) (b:Bool) (x:Word):= if b then insert i x else x
def unpack (i:ℕ) (b:Bits) (t:Triple):Triple:=
  (restore i b.1 t.1,restore i b.2.1 t.2.1,restore i b.2.2 t.2.2)
lemma restoreB (i:ℕ) (x:Word):restore i (bit i x) (x.erase i)=x:= by
  by_cases e:i∈x <;> simp [bit,restore,e,erase_eq_of_notMem]

lemma countLoss (h:i∈I) (m:∀ j∈I, j ≤ (i)) (r:ℕ):
    (bad I (r+1)).card ≤ ∑ b:Bits, (bad (I.erase i) (r+wt b)).card:= by
  let S:= fun b:Bits => bad (I.erase i) (r+wt b)
  have u:bad I (r+1)⊆univ.biUnion (fun b => (S b).image (unpack i b)):= by
    rintro ⟨x,y,z⟩ t
    obtain ⟨a,e⟩:= mem_filter.mp t
    simp only [mem_product,mem_powerset] at a
    refine mem_biUnion.mpr ⟨bits i (x,y,z),mem_univ _,mem_image.mpr
      ⟨(x.erase i,y.erase i,z.erase i),mem_filter.mpr ⟨?_,lossStep h m e⟩,?_⟩⟩
    · simp only [mem_product,mem_powerset]
      exact ⟨erase_subset_erase _ a.1,erase_subset_erase _ a.2.1,erase_subset_erase _ a.2.2⟩
    simp only [unpack,bits,restoreB]
  exact ((card_le_card u).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

noncomputable def rate:= Real.sqrt 5-2
lemma ratePos:0 < rate:= by
  unfold rate
  nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
lemma rateEq:(1+rate)^3=8*rate:= by
  unfold rate
  linear_combination (Real.sqrt 5-3)*(Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5))

lemma bitSum (c:ℝ) (r:ℕ):
    (∑ b:Bits, c*rate^(r+wt b)) = 8*c*rate^(r+1):= by
  simp only [Bits,Fintype.sum_prod_type,Fintype.sum_bool,wt,Bool.toNat_true,Bool.toNat_false,pow_add,
    pow_zero,pow_one]
  linear_combination c*rate^r*rateEq

lemma lossBound (I:Word) (r:ℕ):
    ((bad I r).card:ℝ) ≤ 8^I.card*rate^r ∧
    (0 < r → ((bad I r).card:ℝ) < 8^I.card*rate^r):= by
  induction I using Finset.strongInductionOn generalizing r with
  | _ I ih =>
    rcases r with _|r
    · have e:bad I 0=I.powerset ×ˢ I.powerset ×ˢ I.powerset:= by simp [bad,loss]
      rw [e,card_product,card_product,card_powerset,pow_zero,mul_one]
      push_cast
      rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,mul_comm 3,pow_mul]
      exact ⟨le_of_eq (by ring),fun p => p.elim⟩
    have b:((bad I (r+1)).card:ℝ) < 8^I.card*rate^(r+1):= by
      rcases I.eq_empty_or_nonempty with rfl|u
      · have z:bad ∅ (r+1)=∅:= by simp [bad,loss]
        rw [z,card_empty,Nat.cast_zero,card_empty,pow_zero,one_mul]
        exact pow_pos ratePos _
      let i:= I.max' u
      have m:= max'_mem I u
      have l:= (Nat.cast_le (α:=ℝ)).mpr (countLoss m (fun _ t => le_max' _ _ t) r)
      rw [Nat.cast_sum] at l
      have f (b:Bits):= ih _ (erase_ssubset m) (r+wt b)
      apply lt_of_le_of_lt l
      have sz:I.card=(I.erase i).card+1:= by rw [card_erase_of_mem m];have:= card_pos.mpr u;omega
      rw [sz,pow_succ,mul_comm (8^_),←bitSum]
      exact sum_lt_sum (fun b _ => (f b).1)
        ⟨(true,true,true),mem_univ _,(f _).2 (by simp [wt])⟩
    exact ⟨b.le,fun _ => b⟩

def gaps (I x y z:Word):= I \ (x∪y∪z)

lemma swapRoof {k:ℕ} (p:i∈x) (q:k∉x) (l:j ≤ (i) ↔ j ≤ k):
    (roof j (insert k (x.erase i))).card=(roof j x).card:= by
  by_cases c:j ≤ (i)
  · have d:= l.mp c
    have w:roof j (insert k (x.erase i))=insert k (roof j (x.erase i)):= by
      ext n;simp [roof];grind
    rw [w,card_insert_of_notMem (by simp [roof,q]),roofTop c x]
    simp [bit,p]
  have t:¬j ≤ k:= mt l.mpr c
  congr 1
  ext n
  simp [roof];grind

lemma fill (s:smd I A) (a:x∈A) (u:¬loss I r x y z)
    (p:i∈x) (q:i∈y∪z) (h:j∈gaps I x y z) (l:j < i):
    ∃ t∈A, ¬loss I r t y z ∧ (gaps I t y z).card < (gaps I x y z).card:= by
  let V:= (gaps I x y z).filter (· < i)
  have ne:V.Nonempty:= ⟨j,mem_filter.mpr ⟨h,l⟩⟩
  let k:= V.max' ne
  obtain ⟨m,b⟩:= mem_filter.mp (show k∈V from max'_mem V ne)
  have n:k∉x:= fun a => (mem_sdiff.mp m).2 (mem_union_left _ (mem_union_left _ a))
  let t:= insert k (x.erase i)
  have e:gaps I t y z=(gaps I x y z).erase k:= by
    ext w
    simp only [gaps,t,mem_sdiff,mem_union,mem_erase,mem_insert] at *
    grind
  refine ⟨t,s.2 _ a i p k (mem_sdiff.mp m).1 b n,fun v => u ?_,by rw [e];exact card_lt_card (erase_ssubset m)⟩
  rcases v with v|⟨w,g,d⟩
  · exact Or.inl v
  change w∈gaps I t y z at g
  rw [e] at g
  obtain ⟨_,a⟩:= mem_erase.mp g
  have hi:w ≠ i:= fun e => (mem_sdiff.mp a).2 (mem_union_left _ (mem_union_left _ (e.symm ▸ p)))
  have c:w ≤ (i) ↔ w ≤ k:=
    ⟨fun z => le_max' V w (mem_filter.mpr ⟨a,lt_of_le_of_ne z hi⟩),fun v => v.trans b.le⟩
  unfold t at d
  rw [swapRoof p n c] at d
  exact Or.inr ⟨w,a,d⟩

lemma noMove (s:smd I A) (p:x∈A) (u:¬loss I r x y z)
    (m:∀ a∈A, ¬loss I r a y z → (gaps I x y z).card ≤ (gaps I a y z).card)
    (w:j∈gaps I x y z):
    Disjoint (roof j x) (roof j y∪roof j z):= by
  refine disjoint_left.mpr fun i h t => ?_
  obtain ⟨a,l⟩:= mem_filter.mp h
  have b:i∈y∪z:= (mem_union.mp t).elim
    (fun k => mem_union_left _ (mem_filter.mp k).1)
    (fun k => mem_union_right _ (mem_filter.mp k).1)
  have k:= lt_of_le_of_ne l fun e => (mem_sdiff.mp w).2
    (mem_union_left _ (mem_union_left _ (e.symm ▸ a)))
  obtain ⟨v,o,n,d⟩:= fill s p u a b w k
  exact not_lt.mpr (m v o n) d

lemma bigU {C:Fam} (a:A⊆I.powerset) (b:B⊆I.powerset) (c:C⊆I.powerset)
    (l:smd I A) (k:smd I B) (p:x∈A) (q:y∈B) (t:z∈C) (v:¬loss I r x y z)
    (m:∀ a∈A, ∀ b∈B, ¬loss I r a b z →
      (gaps I x y z).card ≤ (gaps I a b z).card):
    I.card < (x∪y∪z).card+r:= by
  have sub:= union_subset (union_subset (mem_powerset.mp (a p)) (mem_powerset.mp (b q)))
    (mem_powerset.mp (c t))
  have eq:(gaps I x y z).card=I.card-(x∪y∪z).card:= card_sdiff_of_subset sub
  by_contra! h
  have hr:r ≠ 0:= fun e => v (Or.inl e)
  have ne:(gaps I x y z).Nonempty:= card_pos.mp (by omega)
  let j:= (gaps I x y z).min' ne
  have w:j∈gaps I x y z:= min'_mem _ ne
  have d:= noMove l p v (fun _ g => m _ g _ q) w
  have exch (x y:Word):loss I r x y z ↔ loss I r y x z:= by
    unfold loss
    simp only [union_comm x y]
    constructor <;> rintro (h|⟨e,g,f⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,g,by omega⟩
    · exact Or.inl h
    exact Or.inr ⟨e,g,by omega⟩
  have dy:Disjoint (roof j y) (roof j z):= by
    have hy:¬loss I r y x z:= mt (exch _ _).mp v
    have my (a) (h:a∈B) (r':¬loss I r a x z):
        (gaps I y x z).card ≤ (gaps I a x z).card:= by
      unfold gaps
      rw [union_comm y x,union_comm a x]
      exact m _ p _ h (mt (exch _ _).mp r')
    exact (noMove k q hy my (by simpa only [gaps,union_comm y x] using w)).mono_right subset_union_right
  let U:= roof j x∪(roof j y∪roof j z)
  have d':Disjoint (gaps I x y z) U:= by
    unfold gaps U roof
    apply disjoint_left.mpr
    intro i
    simp only [mem_union,mem_filter,mem_sdiff]
    tauto
  have e:gaps I x y z∪U⊆roof j I:= by
    intro i g
    rcases mem_union.mp g with g|g
    · exact mem_filter.mpr ⟨(mem_sdiff.mp g).1,min'_le _ _ g⟩
    unfold U roof at g
    apply mem_filter.mpr
    have a:= mem_powerset.mp (a p)
    have b:= mem_powerset.mp (b q)
    have c:= mem_powerset.mp (c t)
    simp only [mem_filter,mem_union] at g
    grind
  have f:= card_le_card e
  unfold U at f
  rw [card_union_of_disjoint d',card_union_of_disjoint d,card_union_of_disjoint dy] at f
  exact v (Or.inr ⟨j,w,by omega⟩)

lemma spread (x:Word) (j:J⊆I) (d:J.card ≤ 2) (u:A⊆I.powerset)
    (m:x∈comp I J A):∃ y∈A, x.card ≤ y.card:= by
  by_contra! h
  have p:= card_pos.mpr (show (comp I J A).Nonempty from ⟨x,m⟩)
  rw [compSz u j] at p
  obtain ⟨z,b⟩:= card_pos.mp p
  have sub:A⊆ball I (x.card-1):=
    fun _ t => mem_filter.mpr ⟨u t,Nat.le_sub_one_of_lt (h _ t)⟩
  have l:= (compMono I J sub).trans_eq (ball2 _ _ _ j d)
  have:= (mem_filter.mp (l m)).2
  have:= h z b
  omega

lemma posRad {C:Fam} (a:A⊆I.powerset) (b:B⊆I.powerset)
    (c:C⊆I.powerset) (p:0 < r)
    (h:8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card):
    ∃ x∈plus (plus A B) C, I.card < x.card+r:= by
  refine reduce3 a b c
    (fun A B C => 8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card →
      ∃ x∈plus (plus A B) C, I.card < x.card+r) ?_ ?_ h
  · intro A B C s t u J j l ih hn
    rw [compSz s j,compSz t j,compSz u j] at ih
    obtain ⟨y,m,q⟩:= ih hn
    obtain ⟨x,v,g⟩:= spread y j l (sumIn (sumIn s t) u) (sum3C j s t u m)
    exact ⟨x,v,by omega⟩
  intro A B C s t u d e f h
  have l:(bad I r).card < (A ×ˢ B ×ˢ C).card:= by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [card_product,card_product]
    push_cast
    rw [←mul_assoc]
    exact ((lossBound I r).2 p).trans_le h
  obtain ⟨⟨x,y,z⟩,m,n⟩:= exists_mem_notMem_of_card_lt_card l
  simp only [mem_product] at m
  let L:= (A ×ˢ B).filter fun q => ¬loss I r q.1 q.2 z
  have ne:L.Nonempty:= ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨m.1,m.2.1⟩,
    fun g => n (mem_filter.mpr ⟨mem_product.mpr
      ⟨s m.1,mem_product.mpr ⟨t m.2.1,u m.2.2⟩⟩,g⟩)⟩⟩
  obtain ⟨⟨i,j⟩,v,q⟩:= exists_min_image L (fun b => (gaps I b.1 b.2 z).card) ne
  simp only [L,mem_filter,mem_product] at v
  have high:= bigU s t u d e v.1.1 v.1.2 m.2.2 v.2
    (fun _ l _ k w => q (_,_) (mem_filter.mpr ⟨mem_product.mpr ⟨l,k⟩,w⟩))
  have a:i∪j∈plus A B:= by
    rw [asJoin _ _ d.1 e.1]
    exact mem_image.mpr ⟨(i,j),mem_product.mpr v.1,rfl⟩

  have o:= down1 (sumIn s t) (sumP s t (pack1 s d.1) (pack1 t e.1))
  rw [asJoin _ _ o f.1]
  exact ⟨_,mem_image.mpr ⟨(i∪j,z),mem_product.mpr ⟨a,m.2.2⟩,rfl⟩,high⟩

lemma weakRad {C:Fam} (a:A⊆I.powerset) (b:B⊆I.powerset)
    (c:C⊆I.powerset)
    (h:(2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^r*A.card*B.card*C.card):
    ∃ x∈plus (plus A B) C, I.card ≤ x.card+r ∧ (0 < r → I.card < x.card+r):= by
  have hp:= ratePos
  have q:rate ≤ 1:= by unfold rate;nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5)]
  have m:rate*(2+Real.sqrt 5)=1:= by unfold rate;nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5)]
  have e:8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card:= by
    have k:= mul_le_mul_of_nonneg_left h (pow_pos hp r).le
    rw [pow_mul,show (2:ℝ)^3=8 by norm_num,mul_comm _ ((8:ℝ)^I.card),←mul_assoc,←mul_assoc,
      ←mul_assoc,←mul_pow,m,one_pow,one_mul] at k
    exact k
  rcases r with _|r
  · obtain ⟨x,u,l⟩:= posRad a b c (Nat.succ_pos 0) (le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le q (Nat.le_succ 0)) (by positivity)) e)
    exact ⟨x,u,by omega,by omega⟩
  obtain ⟨x,u,l⟩:= posRad a b c (Nat.succ_pos r) e
  exact ⟨x,u,l.le,fun _ => l⟩

theorem prove_claim_2 : claim_2 := by
  intro I r hr A a B b C c h
  have p:(1:ℝ) ≤ 2+Real.sqrt 5:= by linarith [Real.sqrt_nonneg 5]
  have w:= Real.rpow_le_rpow_of_exponent_le p (Nat.le_ceil r)
  rw [Real.rpow_natCast] at w
  have e:= h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (by positivity)) (by positivity)) (by positivity))
  obtain ⟨x,u,l,t⟩:= weakRad a b c e
  refine ⟨x,u,?_⟩
  rcases hr.eq_or_lt with z|z
  · subst r
    simp at l
    simp only [add_zero,lt_self_iff_false,false_implies, and_true]
    exact_mod_cast l
  have k:= t (Nat.ceil_pos.mpr z)
  have rlt:= Nat.ceil_lt_add_one hr
  have k':(I.card:ℝ)+1 ≤ x.card+(⌈r⌉₊:ℝ):= by exact_mod_cast k
  exact ⟨by linarith,fun _ => by linarith⟩

def mark (p:Word × Word) (i:ℕ):Fin 3:=
  if i∈p.1 then if i∈p.2 then 2 else 1 else 0
lemma decode {p q:Word × Word} (e:p.1∪p.2=z) (f:q.1∪q.2=z)
    (m:∀ i∈z, mark p i=mark q i):p=q:= by
  have eq (i):(i∈p.1 ↔ i∈q.1) ∧ (i∈p.2 ↔ i∈q.2):= by
    have x:i∈p.1 ∨ i∈p.2 ↔ i∈z:= by rw [←mem_union,e]
    have y:i∈q.1 ∨ i∈q.2 ↔ i∈z:= by rw [←mem_union,f]
    have t:= m i
    unfold mark at t
    split_ifs at t <;> simp_all only [Fin.reduceEq] <;> tauto
  exact Prod.ext (Finset.ext fun i => (eq i).1) (Finset.ext fun i => (eq i).2)

lemma countPairs (A B:Fam) (z:Word):
    ((A ×ˢ B).filter fun p => p.1∪p.2=z).card ≤ 3^z.card:= by
  let m:= fun p:Word × Word => fun i:z => mark p i.val
  have card:(univ:Finset (z → Fin 3)).card=3^z.card:= by simp
  rw [←card]
  exact card_le_card_of_injOn m (fun _ _ => mem_univ _)
    (fun _ p _ q e => decode (mem_filter.mp p).2 (mem_filter.mp q).2
      (fun i t => congrFun e ⟨i,t⟩))

def four (A:Fam):= plus (plus (plus A A) A) A
def base (A:Fam) (j:ℕ):= A∩(range j).powerset
def tailF (A:Fam) (j:ℕ):= A.filter (fun x => ∀ i∈x, j ≤ (i))

-- 通过指示函数应用 Plünnecke–Ruzsa 界。
def vec (x:Word):ℕ → ZMod 2:= fun k => if k∈x then 1 else 0

lemma vecInj:Function.Injective vec:= by
  intro x y e
  ext k
  have u:= congrFun e k
  by_cases h:k∈x <;> by_cases t:k∈y <;> simp [vec,h,t] at *

open scoped Pointwise in
lemma vecAdd (A B:Fam):
    (plus A B).image vec=A.image vec+B.image vec:= by
  have add (x y:Word):vec (x ∆ y)=vec x+vec y:= by
    ext k
    by_cases h:k∈x <;> by_cases t:k∈y <;> simp [mem_symmDiff,vec,h,t]
    decide
  ext z
  constructor
  · intro u
    obtain ⟨x,p,rfl⟩:= mem_image.mp u
    obtain ⟨a,l,b,m,rfl⟩:= sumM.mp p
    exact mem_add.mpr ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ m,(add a b).symm⟩
  intro u
  obtain ⟨_,p,_,q,rfl⟩:= mem_add.mp u
  obtain ⟨x,l,rfl⟩:= mem_image.mp p
  obtain ⟨y,m,rfl⟩:= mem_image.mp q
  exact mem_image.mpr ⟨_,sumM.mpr ⟨_,l,_,m,rfl⟩,add x y⟩

open scoped Pointwise in
lemma fiveBound {K:ℝ} (a:A.Nonempty) (h:doubling A ≤ K):
    ((plus (four A) A).card:ℝ) ≤ K^5*A.card:= by
  let U:= A.image vec
  have p:= pluennecke_ruzsa_inequality_nsmul_add (a.image vec) U 5
  have q:= (NNRat.cast_le (K:=ℝ)).mpr p
  have e:5 • U=(plus (four A) A).image vec:= by
    rw [show 5=(1+1+1+1+1:ℕ) by rfl,succ_nsmul,succ_nsmul,succ_nsmul,succ_nsmul,one_nsmul]
    simp only [four,vecAdd,U]
  rw [e] at q
  unfold U at q
  rw [←vecAdd,card_image_of_injective _ vecInj,card_image_of_injective _ vecInj,
    card_image_of_injective _ vecInj] at q
  push_cast at q
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold doubling; positivity) h _) (by positivity))

variable {n k:ℕ} {K:ℝ}

lemma baseLast (s:down A) (j:ℕ):
    A.card ≤ (base A j).card*(tailF A j).card:= by
  rw [←card_product]
  apply card_le_card_of_injOn (fun x => (x∩range j,x \ range j))
  · intro x u
    exact mem_product.mpr
      ⟨mem_inter.mpr ⟨s x u _ inter_subset_left,mem_powerset.mpr inter_subset_right⟩,
        mem_filter.mpr ⟨s x u _ sdiff_subset,fun _ p => not_lt.mp (fun z => (mem_sdiff.mp p).2 (mem_range.mpr z))⟩⟩
  intro x _ y _ e
  simp only [Prod.mk.injEq] at e
  ext i
  by_cases t:i∈range j
  · simpa [t] using (show i∈x∩range j ↔ i∈y∩range j by rw [e.1])
  simpa [t] using (show i∈x \ range j ↔ i∈y \ range j by rw [e.2])

lemma prod5 (u:(range j).powerset⊆four A):
    2^j*(tailF A j).card ≤ (plus (four A) A).card:= by
  have h:(range j).powerset.card=2^j:= by simp
  rw [←h,←card_product]
  apply card_le_card_of_injOn (fun p => p.1∪p.2)
  · rintro ⟨x,y⟩ t
    obtain ⟨a,b⟩:= mem_product.mp t
    obtain ⟨m,l⟩:= mem_filter.mp b
    exact sumM.mpr ⟨_,u a,_,m,symmDiff_eq_union (disjoint_left.mpr
      (fun _ p q => not_lt.mpr (l _ q) (mem_range.mp (mem_powerset.mp a p))))⟩
  have inv (x y:Word) (t:(x,y)∈(range j).powerset ×ˢ tailF A j):
      ((x∪y)∩range j,(x∪y) \ range j)=(x,y):= by
    obtain ⟨a,b⟩:= mem_product.mp t
    have p:= mem_powerset.mp a
    have q:= (mem_filter.mp b).2
    apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_union,mem_range]
    · have xh:i∈x → i < j:= fun h => mem_range.mp (p h)
      have yh:i∈y → j ≤ (i):= q i
      grind
    have xh:i∈x → i < j:= fun h => mem_range.mp (p h)
    have yh:i∈y → j ≤ (i):= q i
    grind
  rintro ⟨x,y⟩ a ⟨z,w⟩ b e
  exact (inv x y a).symm.trans ((congrArg (fun p => (p∩range j,p \ range j)) e).trans (inv z w b))

lemma plusDown (a:down A) (b:down B):down (plus A B):= by
  rw [asJoin A B a b]
  intro x u y v
  obtain ⟨⟨z,w⟩,p,rfl⟩:= mem_image.mp u
  obtain ⟨l,k⟩:= mem_product.mp p
  refine mem_image.mpr ⟨(y∩z,y∩w),mem_product.mpr
    ⟨a z l _ inter_subset_right,b w k _ inter_subset_right⟩,?_⟩
  ext i
  have m:i∈y → i∈z ∨ i∈w:= fun q => mem_union.mp (v q)
  simp only [mem_union,mem_inter]
  tauto
-- 将尾部的1左移，已移动的位置记为 z。
lemma moveL (s:smd (range n) A) (jn:j ≤ n)
    (t:z∪x∈A) (hz:z⊆range j) (hx:∀ i∈x, j ≤ (i))
    (hy:y⊆range j) (h:y.card ≤ x.card) (d:Disjoint y z):z∪y∈A:= by
  induction y using Finset.induction_on generalizing x z with
  | empty => simpa using s.1 _ t z subset_union_left
  | @insert i y iy ih =>
    rw [card_insert_of_notMem iy] at h
    obtain ⟨k,p⟩:= card_pos.mp (show 0 < x.card by omega)
    have hi:= mem_range.mp (hy (mem_insert_self _ _))
    have lk:= hx k p
    have q:= s.2 _ t k (mem_union_right _ p) i (mem_range.mpr (hi.trans_le jn)) (by omega)
      (fun u => (mem_union.mp u).elim (disjoint_left.mp d (mem_insert_self _ _))
        (fun r => not_lt.mpr (hx _ r) hi))
    have kz:k∉z:= fun u => not_lt.mpr lk (mem_range.mp (hz u))
    have e:insert i ((z∪x).erase k)=insert i z∪x.erase k:= by
      ext w
      simp only [mem_insert,mem_erase,mem_union]
      grind
    rw [e] at q
    have dh:Disjoint y (insert i z):= by
      refine disjoint_left.mpr fun w a b => ?_
      rcases mem_insert.mp b with rfl|b
      · exact iy a
      exact disjoint_left.mp d (mem_insert_of_mem a) b
    have r:= ih q (insert_subset (mem_range.mpr hi) hz) (fun _ m => hx _ (mem_of_mem_erase m))
      ((subset_insert _ _).trans hy) (by rw [card_erase_of_mem p];omega) dh
    simpa only [insert_union,union_insert] using r

lemma full (s:smd (range n) A) (jn:j ≤ n)
    (p:x∈tailF A j) (a:B⊆(range j).powerset) (b:B⊆A)
    (h:(2:ℝ)^(3*j) ≤ (2+Real.sqrt 5)^x.card*B.card*B.card*B.card):
    range j∈four A:= by
  rw [←card_range j] at h
  obtain ⟨y,q,v,_⟩:= weakRad a a a h
  rw [card_range] at v
  have yj:= mem_powerset.mp (sumIn (sumIn a a) a q)
  obtain ⟨t,r⟩:= mem_filter.mp p
  have m:range j \ y∈A:= by
    simpa using moveL (z:=∅) (x:=x) (y:=range j \ y) s jn (by simpa using t)
      (empty_subset _) r sdiff_subset (by rw [card_sdiff_of_subset yj,card_range];omega) (by simp)
  have q':y∈plus (plus A A) A:= by
    obtain ⟨u,g,w,l,rfl⟩:= sumM.mp q
    obtain ⟨i,d,k,e,rfl⟩:= sumM.mp g
    exact sumM.mpr ⟨_,sumM.mpr ⟨_,b d,_,b e,rfl⟩,_,b l,rfl⟩
  refine sumM.mpr ⟨_,q',_,m,?_⟩
  rw [symmDiff_eq_union (disjoint_left.mpr fun _ u w => (mem_sdiff.mp w).2 u),
    union_sdiff_of_subset yj]

-- 取四重和集中最大的前缀空间。
lemma boundary (a:A.Nonempty) (s:down A) (n:ℕ):
    ∃ j ≤ n, (range j).powerset⊆four A ∧ (j < n → range (j+1)∉four A):= by
  obtain ⟨x,t⟩:= a
  have u:= s _ t _ (empty_subset x)
  have e:(∅:Word)∈four A:=
    sumM.mpr ⟨_,sumM.mpr ⟨_,sumM.mpr ⟨_,u,_,u,rfl⟩,_,u,rfl⟩,_,u,by simp⟩
  let V:= (range (n+1)).filter (fun j => range j∈four A)
  have ne:V.Nonempty:= ⟨0,mem_filter.mpr ⟨by simp,by simpa using e⟩⟩
  let j:= V.max' ne
  obtain ⟨m,q⟩:= mem_filter.mp (show j∈V from max'_mem V ne)
  have p:= mem_range.mp m
  refine ⟨j,by omega,fun _ t => (plusDown (plusDown (plusDown s s) s) s) _ q _ (mem_powerset.mp t),?_⟩
  intro l r
  have g:j+1 ≤ j:= le_max' _ _ (show j+1∈V from
    mem_filter.mpr ⟨mem_range.mpr (by omega),r⟩)
  omega

lemma density (s:down A) (a:A.Nonempty) (hk:1 ≤ K) (hd:doubling A ≤ K)
    (p:(range j).powerset⊆four A):
    (2:ℝ)^j ≤ K^5*(base A j).card:= by
  have h:= fiveBound a hd
  have t:(2:ℝ)^j*(tailF A j).card ≤ (plus (four A) A).card:= by
    exact_mod_cast prod5 p
  have g:(A.card:ℝ) ≤ (base A j).card*(tailF A j).card:= by exact_mod_cast baseLast s j
  have k:0 ≤ K:= by linarith
  obtain ⟨x,u⟩:= a
  have z:(tailF A j).Nonempty:= ⟨∅,mem_filter.mpr ⟨s _ u _ (empty_subset x),by simp⟩⟩
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (tailF A j).card by exact_mod_cast card_pos.mpr z)).mp
  rw [mul_assoc (K^5)]
  exact (t.trans h).trans (mul_le_mul_of_nonneg_left g (by positivity))

lemma wtRate (hk:1 ≤ K) (s:smd (range n) A) (a:A⊆(range n).powerset)
    (q:j < n → range (j+1)∉four A) (h:(2:ℝ)^j ≤ K^5*(base A j).card)
    (t:x∈tailF A j):
    (2+Real.sqrt 5)^x.card ≤ 40*K^15:= by
  have pk:1 ≤ K^15:= one_le_pow₀ hk
  by_cases v:x=∅
  · rw [v,card_empty,pow_zero]
    linarith
  obtain ⟨m,l⟩:= mem_filter.mp t
  obtain ⟨i,c⟩:= nonempty_iff_ne_empty.mpr v
  have jn:= lt_of_le_of_lt (l i c) (mem_range.mp (mem_powerset.mp (a m) c))
  have b:base A j⊆(range (j+1)).powerset:= by
    intro y u
    exact mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp u).2).trans
      (range_mono (Nat.le_succ j)))
  have w:x.erase j∈tailF A (j+1):= by
    refine mem_filter.mpr ⟨s.1 _ m _ (erase_subset _ _),fun i p => ?_⟩
    obtain ⟨k,r⟩:= mem_erase.mp p
    exact lt_of_le_of_ne (l i r) k.symm
  have g:= lt_of_not_ge (fun y => q jn
    (full s jn w b (fun _ u => (mem_inter.mp u).1) y))
  have g':(2+Real.sqrt 5)^(x.erase j).card < 8*K^15:= by
    have bp:0 < (base A j).card:= card_pos.mpr
      ⟨∅,mem_inter.mpr ⟨s.1 _ m _ (empty_subset x),by simp⟩⟩
    apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < ((base A j).card:ℝ)^3 by positivity)).mp
    have v:= pow_le_pow_left₀ (by positivity) h 3
    rw [mul_comm 3,pow_mul,pow_succ] at g
    convert g.trans_le (show ((2:ℝ)^j*2)^3 ≤ 8*K^15*((base A j).card:ℝ)^3 by
      linear_combination 8*v) using 1
    ring
  have r:2+Real.sqrt 5 ≤ 5:= by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5)]
  have u:x.card ≤ (x.erase j).card+1:= by
    by_cases e:j∈x
    · rw [card_erase_of_mem e];omega
    simp [e]
  calc
    _ ≤ (2+Real.sqrt 5)^((x.erase j).card+1):= pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg 5]) u
    _ ≤ 8*K^15*5:= by rw [pow_succ];exact mul_le_mul g'.le r (by positivity) (by positivity)
    _ = _:= by ring

lemma wt9 (hk:1 ≤ K) (h:(2+Real.sqrt 5)^r ≤ 40*K^15):
    (9:ℝ)^r ≤ 1600*K^23:= by
  have l:(423:ℝ)/100 ≤ 2+Real.sqrt 5:= by
    nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have m:(9:ℝ)^15 ≤ (2+Real.sqrt 5)^23:=
    (show (9:ℝ)^15 ≤ (423/100:ℝ)^23 by norm_num).trans (pow_le_pow_left₀ (by norm_num) l _)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:15 ≠ 0)).mp
  calc
    _ = ((9:ℝ)^15)^r:= by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ ((2+Real.sqrt 5)^23)^r:= pow_le_pow_left₀ (by positivity) m _
    _ = ((2+Real.sqrt 5)^r)^23:= by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (40*K^15)^23:= pow_le_pow_left₀ (by positivity) h _
    _ ≤ (1600*K^23)^15:= by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm 15 23]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

-- 给定并集，尾部每个占用坐标有三种来源。
lemma tailIn (s:down A) (a:x∈A) (j:ℕ):x \ range j∈tailF A j:=
  mem_filter.mpr ⟨s x a _ sdiff_subset,fun _ p => not_lt.mp
    (fun t => (mem_sdiff.mp p).2 (mem_range.mpr t))⟩

lemma tailCount (s:down A) (z:Word) (j:ℕ):
    ((A ×ˢ tailF A j).filter fun p => p.1∪p.2=z).card ≤ 3^(z \ range j).card:= by
  apply le_trans _ (countPairs (tailF A j) (tailF A j) (z \ range j))
  apply card_le_card_of_injOn (fun p => (p.1 \ range j,p.2))
  · rintro ⟨x,y⟩ e
    obtain ⟨u,rfl⟩:= mem_filter.mp e
    obtain ⟨a,b⟩:= mem_product.mp u
    refine mem_filter.mpr ⟨mem_product.mpr ⟨tailIn s a _,b⟩,?_⟩
    ext i
    have q:i∈y → j ≤ (i):= (mem_filter.mp b).2 i
    simp only [mem_union,mem_sdiff,mem_range]
    grind
  rintro ⟨x,y⟩ a ⟨v,w⟩ b e
  obtain ⟨a,m⟩:= mem_filter.mp a
  obtain ⟨b,l⟩:= mem_filter.mp b
  simp only [Prod.mk.injEq] at e
  refine Prod.ext ?_ e.2
  ext i
  by_cases p:i∈range j
  · have h:= mem_range.mp p
    have f:i∉y:= fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp a).2).2 i u) h
    have g:i∉w:= fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp b).2).2 i u) h
    simpa [f,g] using (show i∈x∪y ↔ i∈v∪w by rw [m,l])
  simpa [p] using (show i∈x \ range j ↔ i∈v \ range j by rw [e.1])

lemma budget (s:down A) (w:∀ x∈tailF A j, x.card ≤ r):
    A.card*(tailF A j).card ≤ (plus A A).card*9^r:= by
  let T:= tailF A j
  have eq:A.card*T.card=∑ z∈joins A T, ((A ×ˢ T).filter fun p => p.1∪p.2=z).card:= by
    simpa using (sum_fiberwise_of_maps_to (g:=fun p:Word × Word => p.1∪p.2)
      (s:=A ×ˢ T) (t:=joins A T) (fun _ m => mem_image_of_mem _ m) (fun _ => 1:Word × Word → ℕ)).symm
  have u:joins A T⊆plus A A:= by
    rw [asJoin _ _ s s]
    intro z h
    obtain ⟨⟨x,y⟩,k,rfl⟩:= mem_image.mp h
    obtain ⟨p,q⟩:= mem_product.mp k
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨p,(mem_filter.mp q).1⟩,rfl⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card u))
  rw [eq,show (joins A T).card*9^r=∑ _∈joins A T, (9:ℕ)^r by simp]
  refine sum_le_sum fun z h => (tailCount s z j).trans ?_
  obtain ⟨⟨x,y⟩,k,rfl⟩:= mem_image.mp h
  obtain ⟨p,q⟩:= mem_product.mp k
  have e:(x∪y) \ range j⊆(x \ range j)∪y:= by
    intro i
    simp only [mem_sdiff,mem_union]
    tauto
  have l:= ((card_le_card e).trans (card_union_le _ _)).trans
    (Nat.add_le_add (w _ (tailIn s p _)) (w _ q))
  rw [show 9^r=3^(r+r) by rw [←two_mul,pow_mul];rfl]
  exact Nat.pow_le_pow_right (by decide) l

lemma tailSmall (hk:1 ≤ K) (s:smd (range n) A) (a:A⊆(range n).powerset)
    (ne:A.Nonempty) (hd:doubling A ≤ K)
    (q:j < n → range (j+1)∉four A) (h:(2:ℝ)^j ≤ K^5*(base A j).card):
    ((tailF A j).card:ℝ) ≤ 1600*K^24:= by
  have e:(tailF A j).Nonempty:= by
    obtain ⟨x,t⟩:= ne
    exact ⟨_,tailIn s.1 t _⟩
  obtain ⟨x,t,w⟩:= exists_max_image _ card e
  have b:= wt9 hk (wtRate hk s a q h t)
  have ap:(0:ℝ) < A.card:= by exact_mod_cast card_pos.mpr ne
  have l:= (div_le_iff₀ ap).mp hd
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ ((plus A A).card:ℝ)*9^x.card:= by exact_mod_cast budget s.1 w
    _ ≤ K*A.card*(1600*K^23):= mul_le_mul l b (by positivity) (by positivity)
    _ = _:= by ring

lemma baseDown (s:down A) (j:ℕ):down (base A j):= by
  intro x t y u
  obtain ⟨a,b⟩:= mem_inter.mp t
  exact mem_inter.mpr ⟨s _ a _ u,mem_powerset.mpr (u.trans (mem_powerset.mp b))⟩

lemma shrink (s:down A) (j m:ℕ):
    (base A j).card ≤ (base A m).card*2^(j-m):= by
  apply (baseLast (baseDown s j) m).trans
  apply Nat.mul_le_mul
  · exact card_le_card fun _ t => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp t).1).1,(mem_inter.mp t).2⟩
  have h:tailF (base A j) m⊆(range j \ range m).powerset:= by
    intro x u
    obtain ⟨t,l⟩:= mem_filter.mp u
    exact mem_powerset.mpr fun i p => mem_sdiff.mpr
      ⟨mem_powerset.mp (mem_inter.mp t).2 p,fun q => not_lt.mpr (l i p) (mem_range.mp q)⟩
  apply (card_le_card h).trans
  rw [card_powerset]
  rcases le_total m j with l|l
  · rw [card_sdiff_of_subset (range_mono l),card_range,card_range]
  rw [sdiff_eq_empty_iff_subset.mpr (range_mono l),card_empty,Nat.sub_eq_zero_of_le l]

lemma prefixSize (hk:1 ≤ K) (h:(2:ℝ)^j ≤ K^5*(base A j).card):
    (2:ℝ)^(j-Nat.log 2 A.card) ≤ 2*K^5:= by
  let m:= Nat.log 2 A.card
  rcases le_total j m with l|l
  · rw [Nat.sub_eq_zero_of_le l,pow_zero]
    linarith [one_le_pow₀ (n:=5) hk]
  have u:(base A j).card ≤ 2^(m+1):=
    (card_le_card inter_subset_left).trans (Nat.lt_pow_succ_log_self (by decide) A.card).le
  have b:((base A j).card:ℝ) ≤ 2^(m+1):= by exact_mod_cast u
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^m by positivity)).mp
  rw [←pow_add,Nat.sub_add_cancel l]
  exact h.trans ((mul_le_mul_of_nonneg_left b (by positivity:0 ≤ K^5)).trans_eq (by ring))

theorem prove_claim_3 : claim_3 := by
  refine ⟨1/3200,by norm_num,?_⟩
  intro K n A a ne s hd
  have hk:1 ≤ K:= by
    obtain ⟨x,hx⟩:= id ne
    have z:(∅:Word)∈A:= s.1 x hx _ (empty_subset x)
    have sub:A⊆plus A A:= fun _ p => sumM.mpr ⟨_,p,_,z,by simp⟩
    apply le_trans _ hd
    have ap:(0:ℝ) < A.card:= by exact_mod_cast card_pos.mpr ne
    rw [doubling,le_div_iff₀ ap,one_mul]
    exact_mod_cast card_le_card sub
  obtain ⟨j,_,p,q⟩:= boundary ne s.1 n
  have h:= density s.1 ne hk hd p
  have t:= tailSmall hk s a ne hd q h
  let m:= Nat.log 2 A.card
  have b:((base A j).card:ℝ) ≤ (base A m).card*2^(j-m):= by exact_mod_cast shrink s.1 j m
  have v:= b.trans (mul_le_mul_of_nonneg_left (prefixSize hk h) (by positivity))
  have w:(A.card:ℝ) ≤ (base A j).card*(tailF A j).card:= by exact_mod_cast baseLast s.1 j
  have u:= mul_le_mul_of_nonneg_left (w.trans (mul_le_mul v t (by positivity) (by positivity)))
    (by norm_num:(0:ℝ) ≤ 1/3200)
  refine u.trans_eq ?_
  change _ = K^29*((base A m).card:ℝ)
  ring

end Audit.A10339
