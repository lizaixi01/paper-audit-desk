import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8428

open Finset Filter
open scoped Classical Topology symmDiff
abbrev Mat (α : Type) := α → α → ℝ
abbrev Vec (α : Type) := α → ℝ
variable {α β : Type} [Fintype α] [Fintype β] {A B : Mat α} {x : Vec α} {p : ℝ}

def nonneg (A : Mat α) := ∀ i j, 0 ≤ A i j
def irreducible (A : Mat α) := ∀ S : Finset α, S.Nonempty → S ≠ univ →
  ∃ i ∉ S, ∃ j ∈ S, 0 < A i j
noncomputable def act (A : Mat α) (x : Vec α) (i : α) := ∑ j, A i j*x j
def box (α : Type) : Set (Vec α) := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i=1}
def lower (A : Mat α) (p : ℝ) (x : Vec α) := ∀ i, p*x i ≤ act A x i
-- Collatz-Wielandt characterization for nonnegative matrices.
def admissible (A : Mat α) (p : ℝ) := 0 ≤ p ∧ ∃ x ∈ box α, lower A p x
noncomputable def rho (A : Mat α) := sSup {p : ℝ | admissible A p}
def eigen (A : Mat α) (p : ℝ) (x : Vec α) := ∀ i, act A x i=p*x i

def claim_2 : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (A B : Mat α),
  nonneg A → nonneg B → irreducible A → B < A → rho B < rho A
def claim_3 : Prop := ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (A : Mat α), nonneg A → ∀ f : β ↪ α,
    let B : Mat β := fun i j => A (f i) (f j)
    rho B ≤ rho A ∧ (irreducible A → ¬ Function.Surjective f → rho B < rho A)

variable {n r m : ℕ}
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
noncomputable def adjM (G : Graph n) : Mat (Fin n) :=
  fun i j => if G.Adj i j then 1 else 0
noncomputable def rad (G : Graph n) := rho (adjM G)
def claim_4 : Prop := ∀ n m, 0 < n → 0 < m → ∀ (G : Graph n) (H : Graph m), G.Connected →
    ∀ f : Fin m ↪ Fin n, (∀ i j, H.Adj i j → G.Adj (f i) (f j)) →
    (¬Function.Surjective f ∨ ∃ i j, G.Adj (f i) (f j) ∧ ¬H.Adj i j) → rad H < rad G

abbrev ClassSizes (r : ℕ) := Fin r → ℕ
abbrev Vertex (s : ClassSizes r) := Σ i, Fin (s i)
noncomputable def multi (s : ClassSizes r) : Mat (Vertex s) :=
  fun x y => if x.1=y.1 then 0 else 1
def claim_8 : Prop := ∀ r (s : ClassSizes r), (∀ i, 0 < s i) → Antitone s →
    ∀ i j, s j+2 ≤ s i →
      let t := fun k => if k=i then s i-1 else if k=j then s j+1 else s k
      rho (multi s) < rho (multi t)
def claim_9 : Prop := ∀ (α : Type) (p : ℕ), 0 < p → ∀ A : Fin p → Finset α,
    ∑ i, (A i).card ≤ ((univ.biUnion A).filter (fun x => ∀ i, x ∈ A i)).card +
      (p-1)*(univ.biUnion A).card

noncomputable def cap (A : Mat α) : ℝ := ∑ i, ∑ j, A i j
theorem actLe (a : nonneg A) (u : x ∈ box α) (i : α) : act A x i ≤ cap A := by
  apply le_trans _ (single_le_sum (f:=fun i => ∑ j, A i j)
    (fun i _ => sum_nonneg fun j _ => a i j) (mem_univ i))
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (a i j) (u.1 j).2
theorem bounded (a : nonneg A) (w : admissible A p) : p ≤ cap A := by
  obtain ⟨_,x,u,d⟩ := w
  obtain ⟨i,e⟩ := u.2
  simpa [e] using (d i).trans (actLe a u i)
theorem compactBox : IsCompact (box α) := by
  have e : box α=Set.Icc (0:Vec α) 1 ∩ ⋃ i : α, {v : Vec α | v i=1} := by
    ext v
    simp [box,Set.mem_Icc,Pi.le_def,forall_and]
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite
    (fun i => isClosed_eq (continuous_apply i) continuous_const))

theorem boxSet (a : nonneg A) [Nonempty α] :
    ∃ x ∈ box α, lower A (rho A) x ∧ 0 ≤ rho A := by
  let K := Set.Icc 0 (cap A) ×ˢ box α
  let L := {q : ℝ × Vec α | ∀ i, q.1*q.2 i ≤ act A q.2 i}
  have closed : IsClosed L := by
    unfold L
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by unfold act;fun_prop)
  have cp : IsCompact (K ∩ L) := (isCompact_Icc.prod compactBox).inter_right closed
  have v : (0,1) ∈ K ∩ L := by
    refine ⟨⟨⟨le_rfl,sum_nonneg fun i _ => sum_nonneg fun j _ => a i j⟩,
      fun _ => ⟨zero_le_one,le_rfl⟩,Classical.arbitrary α,rfl⟩,?_⟩
    intro i
    simp only [act,Pi.one_apply,mul_one]
    exact sum_nonneg fun j _ => a i j
  obtain ⟨⟨p,x⟩,w,m⟩ := cp.exists_isMaxOn (show (K ∩ L).Nonempty from ⟨_,v⟩)
    (continuous_fst.continuousOn)
  have best : IsGreatest {p | admissible A p} p := by
    refine ⟨⟨w.1.1.1,x,w.1.2,w.2⟩,?_⟩
    intro q h
    have b := bounded a h
    obtain ⟨n,y,u,d⟩ := h
    exact m (show (q,y) ∈ K ∩ L from ⟨⟨⟨n,b⟩,u⟩,d⟩)
  rw [rho,best.csSup_eq]
  exact ⟨x,w.1.2,w.2,w.1.1.1⟩
theorem rhoNonneg (a : nonneg A) [Nonempty α] : 0 ≤ rho A := by
  obtain ⟨_,_,_,p⟩ := boxSet a
  exact p
theorem lowerLe (a : nonneg A) (q : admissible A p) : p ≤ rho A :=
  le_csSup ⟨cap A,fun _ h => bounded a h⟩ q

theorem fromTest (a : nonneg A) (t : 0 ≤ p) (u : ∀ i, 0 ≤ x i) (v : ∃ i, 0 < x i)
    (h : lower A p x) : p ≤ rho A := by
  obtain ⟨i,l⟩ := v
  obtain ⟨j,_,m⟩ := exists_max_image univ x ⟨i,mem_univ i⟩
  have g : 0 < x j := l.trans_le (m i (mem_univ _))
  apply lowerLe a
  refine ⟨t,(fun i => x i/x j),⟨fun i => ⟨div_nonneg (u i) g.le,
    (div_le_one g).mpr (m i (mem_univ _))⟩,j,div_self g.ne'⟩,fun i => ?_⟩
  simp only [act,←mul_div_assoc,←sum_div]
  exact div_le_div_of_nonneg_right (h i) g.le

theorem notStrict (a : nonneg A) (u : ∀ i, 0 ≤ x i) (v : ∃ i, 0 < x i)
    (h : ∀ i, rho A*x i < act A x i) : False := by
  obtain ⟨i,l⟩ := v
  let : Nonempty α := ⟨i⟩
  let S := univ.filter fun j => 0 < x j
  let f := fun j => act A x j / x j
  obtain ⟨j,m,s⟩ := exists_min_image S f ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩
  have b : rho A < f j := (lt_div_iff₀ (mem_filter.mp m).2).mpr (h j)
  refine not_le.mpr b (fromTest a ((rhoNonneg a).trans b.le) u ⟨i,l⟩ ?_)
  intro k
  rcases (u k).eq_or_lt with e|p
  · rw [←e,mul_zero];exact sum_nonneg fun _ _ => mul_nonneg (a _ _) (u _)
  exact (le_div_iff₀ p).mp (s k (mem_filter.mpr ⟨mem_univ _,p⟩))

noncomputable def slack (A : Mat α) (x : Vec α) := univ.filter fun i => rho A*x i < act A x i
theorem slackMem {i : α} : i ∈ slack A x ↔ rho A*x i < act A x i := by simp [slack]

theorem bump (A : Mat α) (x : Vec α) (j : α) (t : ℝ) (i : α) :
    act A (fun k => x k + if k=j then t else 0) i=act A x i+A i j*t := by
  simp [act,mul_add,sum_add_distrib,mul_ite]

theorem expandSlack (a : nonneg A) (c : irreducible A) (u : ∀ i, 0 ≤ x i)
    (v : ∃ i, 0 < x i) (b : lower A (rho A) x) (ne : (slack A x).Nonempty) :
    ∃ y : Vec α, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      lower A (rho A) y ∧ slack A x ⊂ slack A y := by
  have n : slack A x ≠ univ := fun e => notStrict a u v (fun i =>
    slackMem.mp (show i ∈ slack A x by rw [e];simp))
  obtain ⟨i,r,j,t,p⟩ := c _ ne n
  have ij : i ≠ j := fun h => r (h.symm ▸ t)
  have pos := slackMem.mp t
  let : Nonempty α := ⟨i⟩
  let d := (act A x j-rho A*x j)/(rho A+1)
  have h := rhoNonneg a
  have w : 0 < d := div_pos (sub_pos.mpr pos) (by linarith)
  have z : d*(rho A+1)=act A x j-rho A*x j := div_mul_cancel₀ _ (by linarith)
  let y : Vec α := fun k => x k + if k=j then d else 0
  have yx (k) (m : k ≠ j) : y k=x k := by simp [y,m]
  have more (k) : act A x k ≤ act A y k := by
    unfold y;rw [bump];exact le_add_of_nonneg_right (mul_nonneg (a _ _) w.le)
  have special : rho A*y j < act A y j := by
    apply lt_of_lt_of_le _ (more j)
    simp only [y,ite_true]
    nlinarith
  refine ⟨y,fun k => add_nonneg (u k) (by split <;> linarith),⟨j,by simp [y];linarith [u j]⟩,?_,?_,?_⟩
  · intro k
    by_cases e : k=j
    · subst k;exact special.le
    rw [yx k e]
    exact (b k).trans (more k)
  · intro k s
    apply slackMem.mpr
    by_cases e : k=j
    · subst k;exact special
    rw [yx k e]
    exact (slackMem.mp s).trans_le (more k)
  intro sub
  apply r
  apply sub
  apply slackMem.mpr
  rw [yx i ij]
  exact lt_of_le_of_lt (b i) (by unfold y;rw [bump];exact lt_add_of_pos_right _ (mul_pos p w))

theorem perronStrict (a : nonneg A) (c : irreducible A) (u : ∀ i, 0 ≤ x i)
    (v : ∃ i, 0 < x i) (b : lower A (rho A) x) :
    eigen A (rho A) x ∧ ∀ i, 0 < x i := by
  let W := {y : Vec α | (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧ lower A (rho A) y}
  have zero (r : ℕ) : ∀ y ∈ W, Fintype.card α-(slack A y).card ≤ r → (slack A y).Nonempty → False := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro y h l m
      obtain ⟨z,d,e,g,p⟩ := expandSlack a c h.1 h.2.1 h.2.2 m
      have f := card_lt_card p
      have := card_le_univ (slack A z)
      exact ih _ (by omega : Fintype.card α-(slack A z).card < r) z ⟨d,e,g⟩ le_rfl (m.mono p.1)
  have eq : eigen A (rho A) x := by
    intro i
    exact le_antisymm (le_of_not_gt (fun h => zero _ x ⟨u,v,b⟩ le_rfl ⟨i,slackMem.mpr h⟩)) (b i)
  refine ⟨eq,?_⟩
  let S := univ.filter (fun i => 0 < x i)
  obtain ⟨k,w⟩ := v
  have f : S=univ := by
    by_contra n
    obtain ⟨i,m,j,t,p⟩ := c S ⟨k,mem_filter.mpr ⟨mem_univ _,w⟩⟩ n
    have e : x i=0 := le_antisymm (le_of_not_gt fun y => m (mem_filter.mpr ⟨mem_univ _,y⟩)) (u i)
    have h : 0 < act A x i := sum_pos' (fun _ _ => mul_nonneg (a _ _) (u _))
      ⟨j,mem_univ _,mul_pos p (mem_filter.mp t).2⟩
    rw [eq i,e,mul_zero] at h
    exact lt_irrefl _ h
  exact fun i => (mem_filter.mp (show i ∈ S by rw [f];simp)).2

theorem actMono (h : B ≤ A) (u : ∀ i, 0 ≤ x i) (i : α) : act B x i ≤ act A x i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (u j)

theorem monoRad [Nonempty α] (a : nonneg A) (b : nonneg B) (h : B ≤ A) : rho B ≤ rho A := by
  obtain ⟨x,u,g,p⟩ := boxSet b
  exact lowerLe a ⟨p,x,u,fun i => (g i).trans (actMono h (fun j => (u.1 j).1) i)⟩

theorem prove_claim_2 : claim_2 := by
  intro α _ _ A B a b c h
  obtain ⟨x,u,g,p⟩ := boxSet b
  obtain ⟨k,e⟩ := u.2
  have n : ∀ i, 0 ≤ x i := fun i => (u.1 i).1
  by_contra! s
  have l : lower A (rho A) x := fun i => (mul_le_mul_of_nonneg_right s (n i)).trans
    ((g i).trans (actMono h.le n i))
  obtain ⟨y,d⟩ := perronStrict a c n ⟨k,by rw [e];exact one_pos⟩ l
  have q : A ≤ B := by
    intro i j
    by_contra! t
    have z : act B x i < act A x i := sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (h.le i j) (n j))
      ⟨j,mem_univ _,mul_lt_mul_of_pos_right t (d j)⟩
    rw [y i] at z
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_right s (n i)).trans (g i))) z
  exact (not_le_of_gt h) q

noncomputable def extend (f : β ↪ α) (v : Vec β) (i : α) :=
  if t : ∃ j, f j=i then v t.choose else 0

omit [Fintype α] in
theorem extendHere (f : β ↪ α) (v : Vec β) (i : β) : extend f v (f i)=v i := by
  have t : ∃ j, f j=f i := ⟨i,rfl⟩
  rw [extend,dite_eq_left t,f.injective t.choose_spec]

omit [Fintype α] in
theorem extendAway (f : β ↪ α) (v : Vec β) (i : α) (t : i ∉ Set.range f) :
    extend f v i=0 := by rw [extend,dite_eq_right (show ¬∃ j, f j=i from t)]

theorem extendAct (f : β ↪ α) (v : Vec β) (i : β) :
    act A (extend f v) (f i)=act (fun j k => A (f j) (f k)) v i := by
  rw [act,←sum_subset (subset_univ (univ.image f)),sum_image f.injective.injOn]
  · simp [extendHere,act]
  intro k _ t
  have e : k ∉ Set.range f := by simpa [Set.mem_range] using t
  rw [extendAway f v k e,mul_zero]

theorem prove_claim_3 : claim_3 := by
  intro α β _ _ _ _ A a f B
  have b : nonneg B := fun i j => a _ _
  obtain ⟨x,u,g,p⟩ := boxSet b
  obtain ⟨i,e⟩ := u.2
  let y := extend f x
  have h : y ∈ box α := by
    refine ⟨?_,f i,(extendHere _ _ _).trans e⟩
    intro k
    by_cases s : k ∈ Set.range f
    · obtain ⟨k,rfl⟩ := s
      simpa [y,extendHere] using u.1 k
    rw [show y k=0 from extendAway f x k s]
    simp
  have l : lower A (rho B) y := by
    intro k
    by_cases v : k ∈ Set.range f
    · obtain ⟨k,rfl⟩ := v
      unfold y
      rw [extendHere,extendAct]
      exact g k
    rw [show y k=0 from extendAway f x k v,mul_zero]
    exact sum_nonneg fun j _ => mul_nonneg (a _ _) (h.1 j).1
  refine ⟨lowerLe a ⟨p,_,h,l⟩,?_⟩
  intro c d
  by_contra! s
  have m : lower A (rho A) y :=
    fun j => (mul_le_mul_of_nonneg_right s (h.1 j).1).trans (l j)
  have t := (perronStrict a c (fun j => (h.1 j).1)
    ⟨f i,by rw [show y (f i)=_ from extendHere _ _ _,e];exact one_pos⟩ m).2
  apply d
  intro k
  by_contra n
  exact (t k).ne (extendAway f x k n).symm

variable {G : Graph n}

theorem graphNN (G : Graph n) : nonneg (adjM G) := by
  intro i j
  unfold adjM
  split <;> norm_num

theorem graphIrred (g : G.Connected) : irreducible (adjM G) := by
  intro S m b
  by_contra! h
  obtain ⟨j,q⟩ := m
  apply b
  apply eq_univ_of_forall
  intro i
  obtain ⟨p⟩ := g.preconnected i j
  induction p with
  | nil => exact q
  | @cons i v w a p ih =>
    by_contra n
    have k := h i n v (ih q)
    norm_num [adjM,a] at k

theorem prove_claim_4 : claim_4 := by
  intro n m n0 m0 G H c f mapp smaller
  let : Nonempty (Fin n) := ⟨⟨0,n0⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,m0⟩⟩
  let B : Mat (Fin m) := fun i j => adjM G (f i) (f j)
  have le : adjM H ≤ B := by
    intro i j
    by_cases a : H.Adj i j
    · simp [B,adjM,a,mapp _ _ a]
    simp [B,adjM,a];split <;> norm_num
  have r := prove_claim_3 _ _ _ (graphNN G) f
  by_cases sur : Function.Surjective f
  · obtain ⟨i,j,a,t⟩ := smaller.resolve_left (not_not.mpr sur)
    have lt : adjM H < B := lt_of_le_not_ge le (fun s => by
      have k := s i j
      norm_num [B,adjM,a,t] at k)
    have ir : irreducible B := by
      intro S p q
      have b : S.image f ≠ univ := by
        intro e
        exact q (eq_univ_of_forall fun i => by
          obtain ⟨j,u,b⟩ := mem_image.mp (show f i ∈ S.image f by rw [e];simp)
          exact (f.injective b) ▸ u)
      obtain ⟨x,o,y,k,d⟩ := graphIrred c _ (p.image f) b
      obtain ⟨i,rfl⟩ := sur x
      obtain ⟨j,z,rfl⟩ := mem_image.mp k
      exact ⟨i,fun u => o (mem_image_of_mem f u),j,z,d⟩
    exact (prove_claim_2 _ _ _ (fun _ _ => graphNN G _ _) (graphNN H) ir lt).trans_le r.1
  exact (monoRad (A:=B) (fun _ _ => graphNN G _ _) (graphNN H) le).trans_lt (r.2 (graphIrred c) sur)

noncomputable def thicken (A : Mat α) (d : ℝ) : Mat α := fun i j => A i j + d

omit [Fintype α] in
theorem thickNN (a : nonneg A) {d : ℝ} (p : 0 ≤ d) : nonneg (thicken A d) :=
  fun _ _ => add_nonneg (a _ _) p

theorem thickIrred (a : nonneg A) {d : ℝ} (p : 0 < d) : irreducible (thicken A d) := by
  intro S s t
  obtain ⟨j,v⟩ := s
  have h : ∃ i, i ∉ S := by_contra fun n => t (eq_univ_of_forall fun i => by_contra fun u => n ⟨i,u⟩)
  obtain ⟨i,u⟩ := h
  exact ⟨i,u,j,v,add_pos_of_nonneg_of_pos (a i j) p⟩

theorem perturb [Nonempty α] (a : nonneg A) {bnd : ℝ} (b0 : 0 ≤ bnd)
    (le : ∀ d : ℝ, 0 < d → bnd ≤ rho (thicken A d)) :
    bnd ≤ rho A ∧ ∃ p ≥ bnd, ∃ x ∈ box α, eigen A p x := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc bnd (cap (thicken A 1)) ×ˢ box α)
  let F := {z : ℝ × ℝ × Vec α | ∀ i, act (thicken A z.1) z.2.2 i=z.2.1*z.2.2 i}
  have cl : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by unfold act thicken;fun_prop) (by fun_prop)
  have cp : IsCompact (K ∩ F) :=
    (isCompact_Icc.prod (isCompact_Icc.prod compactBox)).inter_right cl
  have sub : Set.Ioc 0 (1:ℝ) ⊆ Prod.fst '' (K ∩ F) := by
    rintro d ⟨p,h⟩
    have b := thickNN a p.le
    obtain ⟨x,u,m,t⟩ := boxSet b
    obtain ⟨i,e⟩ := u.2
    have v := (perronStrict b (thickIrred a p) (fun j => (u.1 j).1) ⟨i,by rw [e];norm_num⟩ m).1
    have l := le d p
    have z : rho (thicken A d) ≤ cap (thicken A 1) := by
      apply (bounded b ⟨t,x,u,m⟩).trans
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => add_le_add_right h _
    exact ⟨(d,rho (thicken A d),x),⟨⟨⟨p.le,h⟩,⟨l,z⟩,u⟩,v⟩,rfl⟩
  have w := closure_minimal sub (cp.image continuous_fst).isClosed
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at w
  obtain ⟨⟨d,p,x⟩,⟨⟨_,⟨l,_⟩,u⟩,f⟩,e⟩ := w (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  change d=0 at e
  subst d
  change bnd ≤ p at l
  have k : eigen A p x := by
    change eigen (thicken A 0) p x at f
    simpa [show thicken A 0=A by funext i j;simp [thicken]] using f
  exact ⟨l.trans (lowerLe a ⟨b0.trans l,x,u,fun i => (k i).ge⟩),p,l,x,u,k⟩

theorem principal [Nonempty α] (a : nonneg A) : ∃ x ∈ box α, eigen A (rho A) x := by
  obtain ⟨_,p,l,x,u,k⟩ := perturb a (rhoNonneg a)
    (fun d h => monoRad (thickNN a h.le) a fun _ _ => le_add_of_nonneg_right h.le)
  have eq := le_antisymm (lowerLe a ⟨(rhoNonneg a).trans l,x,u,fun i => (k i).ge⟩) l
  exact ⟨x,u,eq ▸ k⟩

def roots (A : Mat α) : Set ℝ :=
  {r | ∃ (z : ℂ) (v : α → ℂ), ‖z‖=r ∧ (∃ i, v i ≠ 0) ∧
    ∀ i, ∑ j, (A i j:ℂ)*v j=z*v i}

theorem spectralMeaning [Nonempty α] (a : nonneg A) : IsGreatest (roots A) (rho A) := by
  constructor
  · obtain ⟨x,u,e⟩ := principal a
    obtain ⟨i,t⟩ := u.2
    refine ⟨(rho A:ℂ),fun i => x i,by rw [Complex.norm_real,Real.norm_of_nonneg (rhoNonneg a)],
      ⟨i,by simp [t]⟩,?_⟩
    intro j
    simpa only [act,Complex.ofReal_sum,Complex.ofReal_mul] using congrArg Complex.ofReal (e j)
  rintro r ⟨z,v,rfl,⟨i,k⟩,h⟩
  apply fromTest (x:=fun j => ‖v j‖) a (norm_nonneg _) (fun _ => norm_nonneg _) ⟨i,norm_pos_iff.mpr k⟩
  intro j
  rw [←norm_mul,←h]
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (a j k)]

theorem prove_claim_9 : claim_9 := by
  intro α p t A
  let V := univ.biUnion A
  let f := fun i x => if x ∈ A i then 1 else 0
  have z (i) : (A i).card=∑ x ∈ V, f i x := by
    have e : V.filter (fun x => x ∈ A i)=A i := filter_mem_eq_inter.trans
      (inter_eq_right.mpr (fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,m⟩))
    simp only [f,←sum_filter,e,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have h (x) : ∑ i, f i x ≤ (if ∀ i, x ∈ A i then 1 else 0)+(p-1) := by
    have u : ∑ i, f i x=(univ.filter fun i => x ∈ A i).card := by
      simp [f]
    rw [u]
    split
    · rename_i k;simp [k];omega
    rename_i k
    have d : (univ.filter fun i => x ∈ A i) ⊂ univ := by
      refine ⟨subset_univ _,fun e => k ?_⟩
      exact fun i => (mem_filter.mp (e (mem_univ i))).2
    have := card_lt_card d
    rw [card_univ,Fintype.card_fin] at this
    omega
  simp_rw [z]
  rw [sum_comm]
  have u := sum_le_sum (s:=V) fun x _ => h x
  simpa [sum_add_distrib,mul_comm,V] using u

theorem multiNN (s : ClassSizes r) : nonneg (multi s) := by
  intro i j
  unfold multi
  split <;> norm_num

noncomputable def total (s : ClassSizes r) (v : Vec (Fin r)) :=
  ∑ i, (s i:ℝ)*v i

theorem actMulti (s : ClassSizes r) (v : Vec (Fin r)) (x : Vertex s) :
    act (multi s) (fun i => v i.1) x=total s v-(s x.1:ℝ)*v x.1 := by
  simp only [act,multi,Fintype.sum_sigma,ite_mul,zero_mul,one_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_ite,mul_zero]
  have e : ∀ j, (if x.1=j then 0 else (s j:ℝ)*v j) =
      (s j:ℝ)*v j - (if x.1=j then (s j:ℝ)*v j else 0) := by intro j;split <;> simp
  simp only [e,sum_sub_distrib,total,sum_ite_eq,mem_univ,ite_true]

theorem multiPos {s : ClassSizes r} (h : ∀ i, 0 < s i) {i j : Fin r} (a : i ≠ j) :
    1 ≤ rho (multi s) := by
  let v := fun k => (⟨k,0,h k⟩ : Vertex s)
  apply fromTest (x:=fun _ => 1) (multiNN _) zero_le_one (fun _ => zero_le_one)
    ⟨v i,one_pos⟩
  intro k
  choose z n using fun w : Fin r => show ∃ t, w ≠ t by
    by_cases q : w=i
    · exact ⟨j,q.symm ▸ a⟩
    exact ⟨i,q⟩
  have b := single_le_sum (f:=fun t => multi s k t*1)
    (fun t _ => mul_nonneg (multiNN s k t) zero_le_one) (mem_univ (v (z k.1)))
  exact le_trans (le_of_eq (by simp [multi,v,n])) b

noncomputable def ratio (p : ℝ) (a : ℕ) := (a:ℝ)/(p+a)
theorem multiRoot {s : ClassSizes r} (h : ∀ i, 0 < s i) (p : 0 < rho (multi s))
    [Nonempty (Vertex s)] : ∑ i, ratio (rho (multi s)) (s i)=1 := by
  obtain ⟨x,u,e⟩ := principal (multiNN s)
  let v : Vec (Fin r) := fun i => x ⟨i,0,h i⟩
  have ex : x=(fun i => v i.1) := by
    funext i
    apply mul_left_cancel₀ p.ne'
    change _=rho (multi s)*x ⟨i.1,0,h i.1⟩
    rw [←e,←e]
    rfl
  rw [ex] at e
  have eq (i) : total s v=(rho (multi s)+(s i:ℝ))*v i := by
    have w := e ⟨i,0,h i⟩
    rw [actMulti] at w
    dsimp at w
    linarith
  obtain ⟨k,w⟩ := u.2
  have t : 0 < total s v := by
    rw [eq k.1]
    have q : v k.1=1 := by rw [ex] at w;exact w
    rw [q];positivity
  apply mul_right_cancel₀ t.ne'
  rw [one_mul,sum_mul]
  change _=∑ i, (s i:ℝ)*v i
  refine sum_congr rfl fun i _ => ?_
  rw [ratio,eq i]
  field_simp

theorem ratioGain (g : 0 < p) {a b : ℕ} (l : b+2 ≤ a) :
    ratio p a+ratio p b < ratio p (a-1)+ratio p (b+1) := by
  have e (k : ℕ) : ratio p (k+1)-ratio p k=p/((p+k)*(p+k+1)) := by
    unfold ratio
    push_cast
    rw [←add_assoc]
    field_simp
    ring
  have t : (b:ℝ) < ((a-1:ℕ):ℝ) := by exact_mod_cast (show b < a-1 by omega)
  have q : p/((p+((a-1:ℕ):ℝ))*(p+((a-1:ℕ):ℝ)+1)) < p/((p+b)*(p+b+1)) := by
    apply div_lt_div_of_pos_left g (by positivity)
    gcongr
  rw [←e,←e,show a-1+1=a by omega] at q
  linarith

theorem raiseSum (s : ClassSizes r) (q : 0 < p) (i j : Fin r) (l : s j+2 ≤ s i)
    (z : (∑ k, ratio p (s k))=1) :
    let t := fun k => if k=i then s i-1 else if k=j then s j+1 else s k
    1 < ∑ k, ratio p (t k) := by
  intro t
  have ij : i ≠ j := by intro h;rw [h] at l;omega
  let f := fun k => ratio p (t k)-ratio p (s k)
  have eq : ∑ k, f k=f i+f j := by
    have rwf (k) : f k=(if k=i then f i else 0)+(if k=j then f j else 0) := by
      by_cases u : k=i
      · subst k;simp [ij]
      by_cases v : k=j
      · subst k;simp [ij.symm]
      simp [f,t,u,v]
    rw [sum_congr rfl (fun k (_ : k ∈ univ) => rwf k)]
    simp [sum_add_distrib]
  have h := ratioGain q l
  unfold f at eq
  rw [sum_sub_distrib,z,show t i=s i-1 by simp [t],show t j=s j+1 by simp [t,ij.symm]] at eq
  linarith only [h,eq]

theorem aboveRoot (t : ClassSizes r) (q : 0 < p) (i : Fin r) (y : 0 < t i)
    (sum : 1 < ∑ k, ratio p (t k)) : p < rho (multi t) := by
  let v : Vec (Fin r) := fun k => 1/(p+t k)
  have totalV : 1 < total t v := by
    simpa [total,v,ratio,div_eq_mul_inv] using sum
  have vp (k) : 0 < v k := by unfold v;exact one_div_pos.mpr (add_pos_of_pos_of_nonneg q (by positivity))
  by_contra! n
  apply notStrict (x:=fun x => v x.1) (multiNN t) (fun _ => (vp _).le)
    ⟨⟨i,0,y⟩,vp i⟩
  intro k
  rw [actMulti]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right n (vp _).le)
  have h : (p+(t k.1:ℝ))*v k.1=1 := mul_one_div_cancel (ne_of_gt (add_pos_of_pos_of_nonneg q (by positivity)))
  change p*v k.1 < _
  rw [lt_sub_iff_add_lt,← add_mul,h]
  exact totalV


theorem prove_claim_8 : claim_8 := by
  intro r s a _ i j l t
  have ij : i ≠ j := by intro h;rw [h] at l;omega
  have q : 0 < rho (multi s) := zero_lt_one.trans_le (multiPos a ij)
  let : Nonempty (Vertex s) := ⟨⟨i,0,a i⟩⟩
  have y : 0 < t i := by simp [t];omega
  exact aboveRoot t q i y (raiseSum s q i j l (multiRoot a q))

-- Turán graphs up to relabelling; distances count a changed edge once.
open SimpleGraph
variable {h : ℕ}
noncomputable def edges (G : Graph n) := G.edgeFinset.card
def turan (r : ℕ) (G : Graph n) := Nonempty (G ≃g turanGraph n r)
def closeTo (G : Graph n) (r : ℕ) (eps : ℝ) :=
  ∃ T : Graph n, turan r T ∧ ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) ≤ eps*n^2
def chrom (F : Graph h) (r : ℕ) := F.Colorable (r+1) ∧ ¬F.Colorable r
def maxEdge (F : Graph h) (G : Graph n) :=
  F.Free G ∧ ∀ H : Graph n, F.Free H → edges H ≤ edges G
def maxRad (F : Graph h) (G : Graph n) :=
  F.Free G ∧ ∀ H : Graph n, F.Free H → rad H ≤ rad G
def added (F : Graph h) (r n a : ℕ) :=
  (∃ H : Graph n, maxEdge F H) ∧ ∀ H : Graph n, maxEdge F H →
    ∃ T : Graph n, turan r T ∧ T ≤ H ∧ edges H=edges T+a
def regime (F : Graph h) (r C : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∃ a ≤ C, added F r n a

def claim_1 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ h (F : Graph h) C, regime F r C →
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, maxRad F G → maxEdge F G

def claim_5 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ eps : ℝ, 0 < eps → ∀ h (F : Graph h), chrom F r →
    ∃ d : ℝ, 0 < d ∧ ∀ n, 0 < n → ∀ G : Graph n, F.Free G →
      (1-1/(r:ℝ)-d)*n^2/2 < edges G → closeTo G r eps

def largePiece (G : Graph n) (r b c : ℕ) :=
  ∃ V : Fin (r+1) → Finset (Fin n), Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ i, (V i).card=if i.val=r then c else b) ∧
    ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, G.Adj x y

def claim_6 : Prop := ∀ n r : ℕ, 1 < n → 2 ≤ r → ∀ c eps : ℝ,
  1/Real.log n < c → c < ((r:ℝ)^(8*(r+21)*(r+1)))⁻¹ →
  0 < eps → eps < ((2:ℝ)^36)⁻¹*((r:ℝ)^24)⁻¹ →
  ∀ G : Graph n, (1-1/(r:ℝ)-eps)*n < rad G →
    largePiece G r ⌊c*Real.log n⌋₊ ⌈(n:ℝ)^(1-Real.sqrt c)⌉₊ ∨
    ∃ T : Graph n, turan r T ∧ ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) <
      (eps^((1:ℝ)/4)+c^((1:ℝ)/(8*r+8)))*n^2

def claim_7 : Prop := ∀ r : ℕ, 1 ≤ r → ∀ h (F : Graph h), chrom F r →
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, F.Free G →
      (1-1/(r:ℝ)-d)*n ≤ rad G → closeTo G r eps

abbrev Division (n r : ℕ) := Fin n → Fin r
def groupAt (f : Division n r) (i : Fin r) := univ.filter fun v => f v=i
def skeleton (f : Division n r) : Graph n where
  Adj x y := f x ≠ f y
  symm := by constructor;intro x y a;exact a.symm
  loopless := by constructor;intro x h;exact h rfl
noncomputable def crossing (G : Graph n) (f : Division n r) := edges (G ⊓ skeleton f)
def bestCut (G : Graph n) (f : Division n r) :=
  Function.Surjective f ∧ ∀ g : Division n r, Function.Surjective g → crossing G g ≤ crossing G f
noncomputable def inside (G : Graph n) (S : Finset (Fin n)) :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card
noncomputable def nearEq (G : Graph n) (f : Division n r) (eps : ℝ) :=
  bestCut G f ∧ ((edges G-crossing G f:ℕ):ℝ) ≤ eps*n^2 ∧
  ∀ i, |((groupAt f i).card:ℝ)-(n:ℝ)/r| < 3*Real.sqrt eps*n
noncomputable def innerDeg (G : Graph n) (f : Division n r) (x : Fin n) :=
  (G.neighborFinset x ∩ groupAt f (f x)).card
noncomputable def poor (G : Graph n) (r : ℕ) (eps : ℝ) :=
  univ.filter fun v => (G.degree v:ℝ) ≤ (1-1/(r:ℝ)-3*r*eps^((1:ℝ)/3))*n
noncomputable def heavy (G : Graph n) (f : Division n r) (theta : ℝ) :=
  univ.filter fun v => 2*theta*n ≤ (innerDeg G f v:ℝ)
noncomputable def marked (G : Graph n) (f : Division n r) (i : Fin r) :=
  (groupAt f i).filter fun v => 1 ≤ innerDeg G f v
def independent (G : Graph n) (S : Finset (Fin n)) := ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

-- Common standing hypotheses of Section 3. The added edge count may depend on n.
def extremalCase (P : ∀ n : ℕ, ℕ → ℕ → Graph n → Prop) : Prop :=
  ∀ (r h : ℕ), 2 ≤ r → ∀ (F : Graph h) C, regime F r C → chrom F r →
    ∀ᶠ n : ℕ in atTop, ∀ a ≤ C, added F r n a → ∀ G : Graph n, maxRad F G → P n r a G

def claim_10 : Prop := extremalCase fun _ _ _ G => G.Connected
def claim_11 : Prop := extremalCase fun n r a G =>
  (1-1/(r:ℝ))*n-r/(4*(n:ℝ))+2*(a:ℝ)/n ≤ rad G
def claim_12 : Prop := ∀ eps : ℝ, 0 < eps → extremalCase fun n r _ G =>
  (edges (turanGraph n r):ℝ)-eps*n^2 ≤ edges G ∧ ∃ f : Division n r, nearEq G f eps

def cutCase (P : ∀ n r : ℕ, ℕ → Graph n → Division n r → ℝ → ℝ → Prop) : Prop :=
  ∀ (r h : ℕ), 2 ≤ r → ∀ (F : Graph h) C, regime F r C → chrom F r →
    ∀ᶠ l : ℕ in atTop, max C h < l →
    ∀ᶠ theta : ℝ in 𝓝[>] (0:ℝ), theta < 1/(100*(r:ℝ)^5*l) →
    ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ), 2*eps < theta^3 →
    ∀ᶠ n : ℕ in atTop, ∀ a ≤ C, added F r n a → ∀ G : Graph n, maxRad F G →
      ∀ f : Division n r, nearEq G f eps → P n r a G f theta eps

def claim_13 : Prop := cutCase fun n r _ G f theta eps =>
  ((poor G r eps).card:ℝ) ≤ eps^((1:ℝ)/3)*n ∧ heavy G f theta ⊆ poor G r eps
def claim_14 : Prop := cutCase fun n r a G f _ eps => ∀ i,
  let S := groupAt f i \ poor G r eps
  inside G S ≤ a ∧ ∃ I ⊆ S, independent G I ∧
    ((groupAt f i).card:ℝ)-eps^((1:ℝ)/3)*n-a ≤ I.card
def claim_15 : Prop := cutCase fun _ r a G f _ eps =>
  poor G r eps=∅ ∧ ∀ i, inside G (groupAt f i) ≤ a
def claim_16 : Prop := cutCase fun _ _ a G f _ _ => ∀ i,
  (marked G f i).card ≤ 2*a ∧
    ∀ u ∈ groupAt f i \ marked G f i, ∀ v ∉ groupAt f i, G.Adj u v
def claim_17 : Prop := extremalCase fun n r a G =>
  ∀ x ∈ box (Fin n), (∀ i, 0 < x i) → eigen (adjM G) (rad G) x →
    ∀ u, 1-20*(a:ℝ)^2*r^2/n ≤ x u
def claim_18 : Prop := cutCase fun _ _ a G f _ _ =>
  (G.edgeFinset \ (skeleton f).edgeFinset).card ≤
    a+((skeleton f).edgeFinset \ G.edgeFinset).card
def claim_19 : Prop := cutCase fun _ _ _ _ f _ _ =>
  ∀ i j, (groupAt f i).card ≤ (groupAt f j).card+1

theorem edgeCount (G : Graph n) [u : Fintype G.edgeSet] :
    edges G=G.edgeFinset.card := by
  unfold edges
  congr 2
  exact Subsingleton.elim _ _

theorem rigid (G : Graph n) {eps : ℝ} (e : eps*n^2 < 1) (w : closeTo G r eps) :
    turan r G := by
  obtain ⟨T,u,w⟩ := w
  have z : (G.edgeFinset ∆ T.edgeFinset).card < 1 := by exact_mod_cast w.trans_lt e
  have eq : G=T := edgeFinset_inj.mp (Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (by omega)))
  exact eq.symm ▸ u

-- Lemma 2.4 as printed lacks an eventual lower bound on n.
theorem refute_claim_5 : ¬claim_5 := by
  intro h
  have c : chrom (turanGraph 4 3) 2 := by
    constructor
    · exact ⟨Coloring.mk (fun i : Fin 4 => (⟨i.val%3,Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (fun a e => a (congrArg Fin.val e))⟩
    intro v
    have l := v.card_le_of_pairwise_adj (Fin.castSucc : Fin 3 → Fin 4) (by
      intro i j ne
      rw [turanGraph_adj,Fin.val_castSucc,Fin.val_castSucc,
        Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
      exact fun a => ne (Fin.ext a))
    simp at l
  obtain ⟨d,p,g⟩ := h 2 le_rfl (1/20) (by norm_num) 4 _ c
  have free : (turanGraph 4 3).Free (⊤ : Graph 3) := by
    rintro ⟨f⟩
    have l := Fintype.card_le_of_injective _ f.injective'
    simp at l
  have e : edges (⊤ : Graph 3)=3 := by
    rw [edgeCount _,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    rfl
  obtain ⟨f⟩ := rigid _ (by norm_num) (g 3 (by decide) ⊤ free (by rw [e];push_cast;linarith))
  have a : (turanGraph 3 2).Adj 0 2 := f.symm.map_rel_iff.mp
    (f.symm.injective.ne (by decide : (0:Fin 3) ≠ 2))
  exact (by decide : ¬(turanGraph 3 2).Adj 0 2) a

noncomputable def mass (x : Vec α) := ∑ i, x i^2
noncomputable def energy (A : Mat α) (x : Vec α) := ∑ i, x i*act A x i
theorem energyLe (a : nonneg A) (s : ∀ i j, A i j=A j i) {v : Vec α}
    (w : ∀ i, 0 < v i) (f : eigen A p v) (x : Vec α) : energy A x ≤ p * mass x := by
  let b := fun i j => (x i^2/v i)*(A i j*v j)
  have tot : ∑ i, ∑ j, b i j=p * mass x := by
    unfold mass b
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_sum]
    change x i^2/v i*act A v i=_
    rw [f i]
    have h := w i
    field_simp
  have rev : ∑ i, ∑ j, b j i=p * mass x := by rw [sum_comm,tot]
  have q : 2*energy A x ≤ p*mass x+p*mass x := by
    unfold energy act
    rw [← tot]
    conv_rhs => rhs; rw [tot,← rev]
    rw [←sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [←sum_add_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold b
    rw [s j i]
    have u := w i
    have t := w j
    have m : 2*x i*x j ≤ x i^2/v i*v j+x j^2/v j*v i := by
      field_simp
      nlinarith [sq_nonneg (x i*v j - x j*v i)]
    convert mul_le_mul_of_nonneg_left m (a i j) using 1 <;> ring
  linarith

theorem rayleigh [Nonempty α] (a : nonneg A) (s : ∀ i j, A i j=A j i)
    (u : ∀ i, 0 ≤ x i) (w : 0 < mass x) : energy A x ≤ rho A * mass x := by
  apply (div_le_iff₀ w).mp
  have en : 0 ≤ energy A x := sum_nonneg fun i _ =>
    mul_nonneg (u i) (sum_nonneg fun j _ => mul_nonneg (a i j) (u j))
  apply (perturb a (div_nonneg en w.le) ?_).1
  intro d h
  have b := thickNN a h.le
  obtain ⟨v,z,m,_⟩ := boxSet b
  obtain ⟨i,e⟩ := z.2
  obtain ⟨f,k⟩ := perronStrict b (thickIrred a h) (fun j => (z.1 j).1) ⟨i,by rw [e];norm_num⟩ m
  apply (div_le_iff₀ w).mpr
  refine le_trans ?_ (energyLe b (fun i j => by unfold thicken;rw [s i j]) k f x)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (actMono (A:=thicken A d) (B:=A) (fun _ _ => le_add_of_nonneg_right h.le) u i) (u i)

theorem graphSym (G : Graph n) (i j) : adjM G i j=adjM G j i := by
  simp only [adjM,G.adj_comm i j]

theorem degRow (G : Graph n) (i : Fin n) : ∑ j, adjM G i j=(G.degree i:ℝ) := by
  have h : (univ.filter fun j => G.Adj i j)=G.neighborFinset i := by ext;simp
  simp [adjM,h]

theorem handshake (G : Graph n) : ∑ i, (G.degree i:ℝ)=2*edges G := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem avgBound (G : Graph n) (k : 0 < n) : 2*(edges G:ℝ) ≤ rad G*n := by
  let : Nonempty (Fin n) := ⟨⟨0,k⟩⟩
  have h : mass (fun _ : Fin n => (1:ℝ))=(n:ℝ) := by simp [mass]
  have v := rayleigh (graphNN G) (graphSym G) (x:=fun _ => 1) (fun _ => zero_le_one)
    (h.symm ▸ (by positivity : (0:ℝ) < n))
  simpa only [rad,h,energy,one_mul,act,mul_one,degRow,handshake] using v

theorem chooseTwo (n : ℕ) : 2*((n.choose 2:ℕ):ℝ)=(n:ℝ)^2-n := by
  have e : 2*n.choose 2=n*(n-1) := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _|n
  · norm_num
  rw [←Nat.cast_ofNat (n:=2),←Nat.cast_mul,e,Nat.succ_sub_one]
  push_cast
  ring

theorem countTuran (hr : 2 ≤ r) (n : ℕ) :
    (1-1/(r:ℝ))*n^2-r/4 ≤ 2*(turanNumber n r:ℝ) := by
  have h : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases k : n < r
    · have t : turanNumber n r=n.choose 2 := by
        unfold turanNumber
        have e := turanGraph_eq_top.mpr (Or.inr k.le)
        rw [← edgeCount,e,edgeCount _,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
      rw [t,chooseTwo]
      field_simp
      nlinarith [sq_nonneg ((r:ℝ)-2*n)]
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt k)
    rw [add_comm] at e
    subst n
    have a := ih m (by omega)
    rw [turanNumber_add]
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    have t := chooseTwo r
    field_simp at a ⊢
    nlinarith [congrArg (fun x : ℝ => (r:ℝ)*x) t]

variable {F : Graph h} {a : ℕ}

theorem edgeTuran {T : Graph n} (u : turan r T) : edges T=turanNumber n r := by
  obtain ⟨f⟩ := u
  exact f.card_edgeFinset_eq

theorem lowerBound (hr : 2 ≤ r) (hn : 0 < n) (b : added F r n a) (m : maxRad F G) :
    (1-1/(r:ℝ))*n-r/(4*(n:ℝ))+2*(a:ℝ)/n ≤ rad G := by
  obtain ⟨H,k⟩ := b.1
  obtain ⟨T,z,_,e⟩ := b.2 H k
  rw [edgeTuran z] at e
  have R := (avgBound H hn).trans (mul_le_mul_of_nonneg_right (m.2 H k.1) (by positivity))
  rw [e,Nat.cast_add] at R
  have np : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ np
  rw [add_mul,sub_mul,div_mul_cancel₀ _ np.ne',
      show (r:ℝ)/(4*n)*n=r/4 by field_simp]
  nlinarith only [countTuran hr n,R]

theorem prove_claim_11 : claim_11 := by
  intro r h hr F C _ _
  filter_upwards [eventually_gt_atTop 0] with n k a _ b G m
  exact lowerBound hr k b m

theorem largeRad (hr : 2 ≤ r) (hn : 4*(r+h+1) ≤ n) (b : added F r n a) (m : maxRad F G) :
    (h:ℝ)+1 ≤ rad G := by
  have u : (2:ℝ) ≤ r := by exact_mod_cast hr
  have v : (4:ℝ)*(r+h+1) ≤ n := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have q : 1/(r:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) u
  have t : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have z : 0 ≤ 2*(a:ℝ)/n := by positivity
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right q pn.le]) (lowerBound hr (by omega) b m)

-- A zero coordinate with a positive incoming sum rules out equality.
theorem zeroImprove [Nonempty α] (a : nonneg A) (s : ∀ i j, A i j=A j i)
    (u : ∀ i, 0 ≤ x i) (l : lower A p x)
    (w : α) (zero : x w=0) (hit : 1 ≤ act A x w) : p < rho A := by
  by_contra! no
  have h := (rhoNonneg a).trans no
  let d : ℝ := 1/(p+1)
  have dp : 0 < d := by unfold d;positivity
  have small : p*d < 1 := by
    rw [show d=1/(p+1) from rfl,mul_one_div,div_lt_one (by positivity)]
    linarith
  let y := fun i => x i + if i=w then d else 0
  have e : y w=d := by simp [y,zero]
  have g (i) : x i ≤ y i := by unfold y;split <;> linarith
  have z (i) := (u i).trans (g i)
  have b : 0 < mass y := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨w,mem_univ _,by rw [e];positivity⟩
  have v (i) : act A x i ≤ act A y i :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (g j) (a i j)
  apply not_lt_of_ge ((rayleigh a s z b).trans (mul_le_mul_of_nonneg_right no b.le))
  unfold mass energy
  rw [mul_sum]
  have st : p*y w^2 < y w*act A y w := by
    rw [e,sq,←mul_assoc,mul_comm d]
    exact mul_lt_mul_of_pos_right (small.trans_le (hit.trans (v w))) dp
  refine sum_lt_sum ?_ ⟨w,mem_univ _,st⟩
  intro i _
  by_cases t : i=w
  · exact t.symm ▸ st.le
  rw [show y i=x i by simp [y,t],sq,←mul_assoc,mul_comm (x i)]
  exact mul_le_mul_of_nonneg_right ((l i).trans (v i)) (u i)

variable {w z : Fin n}
def pendant (G : Graph n) (w z : Fin n) (ne : w ≠ z) : Graph n where
  Adj i j := (G.Adj i j ∧ i ≠ w ∧ j ≠ w) ∨ (i=w ∧ j=z) ∨ (i=z ∧ j=w)
  symm := by
    constructor
    rintro i j (⟨a,b,c⟩|⟨a,b⟩|⟨a,b⟩)
    · exact .inl ⟨a.symm,c,b⟩
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inr (.inl ⟨b,a⟩)
  loopless := by
    constructor
    rintro i (⟨a,_,_⟩|⟨a,b⟩|⟨a,b⟩)
    · exact a.ne rfl
    · exact ne (a.symm.trans b)
    · exact ne (b.symm.trans a)

theorem pendantFree (m : F.Free G) (ne : w ≠ z) (big : h < G.degree z) :
    F.Free (pendant G w z ne) := by
  rintro ⟨f⟩
  have k : (univ.image f).card < (G.neighborFinset z).card := by
    apply card_image_le.trans_lt
    simpa using big
  obtain ⟨t,a,b⟩ := exists_mem_notMem_of_card_lt_card k
  have no (i) : f i ≠ t := fun e => b (mem_image.mpr ⟨i,mem_univ _,e⟩)
  let g (i) := if f i=w then t else f i
  have inj : Function.Injective g := by
    intro i j e
    apply f.injective'
    change f i=f j
    unfold g at e
    split at e <;> split at e <;> grind
  have edge (i j) (s : F.Adj i j) : G.Adj (g i) (g j) := by
    have adj := (G.mem_neighborFinset z t).mp a
    rcases f.toHom.map_rel s with ⟨e,v,u⟩|⟨v,u⟩|⟨v,u⟩
    · change f i ≠ w at v
      change f j ≠ w at u
      simpa [g,v,u] using (show G.Adj (f i) (f j) from e)
    · change f i=w at v
      change f j=z at u
      simp [g,v,u,ne.symm,adj.symm]
    · change f i=z at v
      change f j=w at u
      simp [g,v,u,ne.symm,adj]
  exact m ⟨⟨⟨g,fun {i j} => edge i j⟩,inj⟩⟩

theorem peakDegree (x : Vec (Fin n)) (u : x ∈ box (Fin n))
    (e : eigen (adjM G) (rad G) x) (x1 : x z=1) : rad G ≤ G.degree z := by
  have d : act (adjM G) x z ≤ ∑ j, adjM G z j :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (graphNN G _ _) (u.1 j).2
  rwa [e z,x1,mul_one,degRow] at d

theorem pendantBetter (x : Vec (Fin n)) (u : x ∈ box (Fin n))
    (e : eigen (adjM G) (rad G) x) (x1 : x z=1) (sep : ¬G.Reachable z w) (ne : w ≠ z) :
    rad G < rad (pendant G w z ne) := by
  let : Nonempty (Fin n) := ⟨z⟩
  let H := pendant G w z ne
  let y := fun i => if G.Reachable z i then x i else 0
  have yn (i) : 0 ≤ y i := by unfold y;split;exact (u.1 i).1;exact le_rfl
  have ny {i} (h : G.Reachable z i) : i ≠ w := by rintro rfl;exact sep h
  apply zeroImprove (x:=y) (graphNN H) (graphSym H) yn _ w (by simp [y,sep])
  · have a : H.Adj w z := .inr (.inl ⟨rfl,rfl⟩)
    refine le_trans ?_ (single_le_sum (f:=fun j => adjM H w j*y j)
      (fun j _ => mul_nonneg (graphNN H w j) (yn j)) (mem_univ z))
    simp [adjM,a,y,x1]
  intro i
  by_cases v : G.Reachable z i
  · rw [show y i=x i by simp [y,v],← e i]
    refine sum_le_sum fun j _ => ?_
    by_cases t : G.Adj i j
    · have d := v.trans t.reachable
      have a : H.Adj i j := .inl ⟨t,ny v,ny d⟩
      simp [adjM,a,t,y,d]
    rw [show adjM G i j=0 by simp [adjM,t],zero_mul]
    exact mul_nonneg (graphNN H i j) (yn j)
  rw [show y i=0 by simp [y,v],mul_zero]
  exact sum_nonneg fun j _ => mul_nonneg (graphNN H i j) (yn j)

theorem prove_claim_10 : claim_10 := by
  intro r h hr F C _ _
  filter_upwards [eventually_ge_atTop (4*(r+h+1))] with n k a _ b G m
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,u,e⟩ := principal (graphNN G)
  obtain ⟨z,one⟩ := u.2
  rw [connected_iff_exists_forall_reachable]
  refine ⟨z,fun w => ?_⟩
  by_contra sep
  have ne : w ≠ z := by rintro rfl;exact sep .rfl
  have l := (largeRad hr k b m).trans (peakDegree x u e one)
  have s : h < G.degree z := by exact_mod_cast (show (h:ℝ) < G.degree z by linarith)
  exact not_lt_of_ge (m.2 _ (pendantFree m.1 ne s)) (pendantBetter x u e one sep ne)

abbrev triangle : Graph 3 := ⊤
theorem triChrom : chrom triangle 2 := by
  constructor
  · exact ⟨Coloring.mk id (fun a => a)⟩
  intro c
  have h := c.card_le_of_pairwise_adj (id : Fin 3 → Fin 3) (fun _ _ ne => ne)
  simp at h

theorem triMax (G : Graph n) [DecidableRel G.Adj] :
    maxEdge triangle G ↔ G.IsTuranMaximal 2 := by
  have x : maxEdge triangle G ↔ G.IsExtremal triangle.Free := by
    constructor
    · intro u
      refine ⟨u.1,?_⟩
      intro H d k
      rw [←edgeCount H,←edgeCount G]
      exact u.2 H k
    intro u
    refine ⟨u.1,fun H k => ?_⟩
    rw [edgeCount H,edgeCount G]
    exact u.2 k
  rw [x,isExtremal_top_free_iff_isTuranMaximal,Fintype.card_fin]

theorem triBase (n : ℕ) : maxEdge triangle (turanGraph n 2) :=
  (triMax _).mpr (isTuranMaximal_turanGraph (by decide))

theorem triAdded (n : ℕ) : added triangle 2 n 0 := by
  refine ⟨⟨_,triBase n⟩,fun G m => ⟨G,?_,le_rfl,rfl⟩⟩
  have e := ((triMax G).mp m).nonempty_iso_turanGraph
  rw [Fintype.card_fin] at e
  exact e

theorem triRegime : regime triangle 2 0 := Eventually.of_forall fun n =>
  ⟨0,le_rfl,triAdded n⟩

theorem existsMax (n : ℕ) : ∃ G : Graph n, maxRad triangle G := by
  let S := univ.filter fun G : Graph n => triangle.Free G
  have u : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,(triBase n).1⟩⟩
  obtain ⟨G,h,e⟩ := exists_max_image S rad u
  exact ⟨G,(mem_filter.mp h).2,fun H v => e H (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

-- For odd n, a triangle-free spectral maximizer cannot be regular.
theorem notFlat (m : maxRad triangle G) (odd : Odd n) (hn : 2 ≤ n)
    (reg : ∀ i, (G.degree i:ℝ)=rad G) : False := by
  have pn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have avg := handshake G
  simp only [reg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at avg
  have top := (triBase n).2 G m.1
  rw [edgeCount (turanGraph n 2)] at top
  have le : 4*(edges G:ℝ) ≤ (n:ℝ)^2 := by
    have t : 4*edges G ≤ n^2 := by
      apply (Nat.mul_le_mul_left 4 top).trans
      simpa using (mul_turanNumber_le (n:=n) (r:=2))
    exact_mod_cast t
  let i : Fin n := ⟨0,by omega⟩
  have u : 2*G.degree i ≤ n := by
    have b : (2:ℝ)*G.degree i ≤ n := by
      apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < n)
      rw [reg i]
      nlinarith
    exact_mod_cast b
  have k : 2*G.degree i+1 ≤ n := by obtain ⟨j,e⟩ := odd;omega
  have l : 2*rad G+1 ≤ (n:ℝ) := by rw [← reg i];exact_mod_cast k
  have b := lowerBound le_rfl (by omega) (triAdded n) m
  norm_num at b
  have pos : 0 < (n:ℝ) := by linarith
  field_simp at b
  nlinarith

theorem refute_claim_17 : ¬claim_17 := by
  intro q
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((prove_claim_10 2 3 le_rfl triangle 0 triRegime triChrom).and
     (q 2 3 le_rfl triangle 0 triRegime triChrom))
  let n := 2*(k+1)+1
  let : Nonempty (Fin n) := ⟨⟨0,by unfold n;omega⟩⟩
  obtain ⟨G,m⟩ := existsMax n
  obtain ⟨c,b⟩ := hk n (by unfold n;omega)
  obtain ⟨x,u,e⟩ := principal (graphNN G)
  obtain ⟨i,v⟩ := u.2
  have t := (perronStrict (graphNN G) (graphIrred (c 0 le_rfl (triAdded n) G m))
    (fun j => (u.1 j).1) ⟨i,by rw [v];norm_num⟩ (fun j => (e j).ge)).2
  have a := b 0 le_rfl (triAdded n) G m x u t e
  have z (j) : x j=1 := le_antisymm (u.1 j).2 (by simpa using a j)
  apply notFlat m ⟨k+1,rfl⟩ (by unfold n;omega)
  intro j
  simpa only [act,z,mul_one,degRow,rad] using e j

theorem triSum (f : triangle.Free G) (i : Fin n) :
    ∑ j ∈ G.neighborFinset i, G.degree j ≤ edges G := by
  have c : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr f
  have a := G.isIndepSet_neighborSet_of_triangleFree c i
  have d : Set.PairwiseDisjoint (G.neighborFinset i : Set (Fin n)) (fun v => G.incidenceFinset v) := by
    intro x hx y hy ne
    have na : ¬ G.Adj x y := a ((G.mem_neighborFinset i x).mp hx) ((G.mem_neighborFinset i y).mp hy) ne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨s,t⟩ u v
    simp only [mem_incidenceFinset,mk'_mem_incidenceSet_iff] at u v
    grind [adj_comm]
  simp_rw [←card_incidenceFinset_eq_degree]
  rw [←card_biUnion d]
  exact card_le_card (biUnion_subset.mpr fun j _ => G.incidenceFinset_subset j)

theorem nosal (f : triangle.Free G) (hn : 0 < n) : (rad G)^2 ≤ edges G := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,u,k⟩ := principal (graphNN G)
  obtain ⟨z,e⟩ := u.2
  have q (i) : act (adjM G) x i=∑ j ∈ G.neighborFinset i, x j := by
    simp [act,adjM,ite_mul,←sum_filter,neighborFinset_eq_filter]
  have t (i) : rad G*x i ≤ (G.degree i:ℝ) := by
    unfold rad
    rw [←k i,q,←card_neighborFinset_eq_degree]
    simpa using (sum_le_sum (s:=G.neighborFinset i) (f:=x) (g:=fun _ => (1:ℝ)) (fun j _ => (u.1 j).2))
  have b : rad G=∑ j ∈ G.neighborFinset z, x j := by rw [←q,k z,e,mul_one];rfl
  rw [sq]
  nth_rw 2 [b]
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => t i) ?_
  exact_mod_cast triSum f z

theorem triangleMain (m : maxRad triangle G) (hn : 0 < n) : maxEdge triangle G := by
  have b := lowerBound (r:=2) le_rfl hn (triAdded n) m
  have d := nosal m.1 hn
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : 0 < (n:ℝ) := by linarith
  norm_num at b
  field_simp at b
  have k : 4*(edges G:ℝ)+4 > (n:ℝ)^2 := by
    by_contra! no
    have a : (2*rad G*n)^2 ≤ ((n:ℝ)^2-4)*n^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 4*(rad G)^2 ≤ (n:ℝ)^2-4 by linarith)
        (sq_nonneg (n:ℝ))]
    nlinarith [sq_le_sq₀ (by nlinarith : (0:ℝ) ≤ (n:ℝ)^2-1)
      (by nlinarith : 0 ≤ 2*rad G*n) |>.mpr (by linarith)]
  have l : n^2 < 4*edges G+4 := by exact_mod_cast k
  have u : edges (turanGraph n 2) ≤ edges G := by
    rw [edgeCount _]
    change turanNumber n 2 ≤ _
    rw [turanNumber_two]
    omega
  exact ⟨m.1,fun H f => ((triBase n).2 H f).trans u⟩

-- A quantitative bound that still works when F is a triangle and a is zero.
theorem triangleEstimate (m : maxRad triangle G) (hn : 2 ≤ n)
    {y : Vec (Fin n)} (u : y ∈ box (Fin n)) (e : eigen (adjM G) (rad G) y)
    (i : Fin n) : 1-1/(n:ℝ) ≤ y i := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have b := lowerBound le_rfl (by omega) (triAdded n) m
  norm_num at b
  field_simp at b
  have rp : 0 < rad G := by
    by_contra! no
    nlinarith [mul_nonpos_of_nonpos_of_nonneg no np.le]
  have t := (triMax G).mp (triangleMain m (by omega))
  have same {v w} (h : ¬G.Adj v w) : y v=y w := by
    apply mul_left_cancel₀ rp.ne'
    rw [←e,←e]
    apply sum_congr rfl
    intro j _
    have a : G.Adj v j ↔ G.Adj w j := by
      apply not_iff_not.mp
      exact ⟨t.not_adj_trans (fun m => h m.symm),t.not_adj_trans h⟩
    simp only [adjM,a]
  obtain ⟨z,yz⟩ := u.2
  by_cases adj : G.Adj z i
  · have lim : 2*G.degree z ≤ n+1 := by
      have a := t.isEquipartition.average_le_card_part
        (show t.finpartition.part z ∈ t.finpartition.parts from
          (t.finpartition.part_mem).mpr (mem_univ _))
      rw [t.card_parts,Fintype.card_fin,card_univ,Fintype.card_fin,min_eq_right hn] at a
      rw [t.degree_eq_card_sub_part_card,Fintype.card_fin]
      omega
    have q : rad G=(G.degree z:ℝ)*y i := by
      have c : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr m.1
      have a := G.isIndepSet_neighborSet_of_triangleFree c z
      rw [←degRow,sum_mul,←mul_one (rad G),←yz,←e z]
      refine sum_congr rfl fun j _ => ?_
      by_cases k : G.Adj z j
      · by_cases ne : j=i
        · rw [ne]
        exact congrArg _ (same (a k adj ne))
      simp [adjM,k]
    have l : 2*(G.degree z:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast lim
    have r := mul_le_mul_of_nonneg_right l (u.1 i).1
    rw [mul_assoc,←q] at r
    field_simp
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right r np.le]
  rw [←same adj,yz]
  exact sub_le_self _ (by positivity)

end Audit.A8428
