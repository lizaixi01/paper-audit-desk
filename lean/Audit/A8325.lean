import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8325

open Finset
open scoped Classical
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Parts (n : ℕ) := Finset (Block n)
abbrev Pack (n k : ℕ) := Fin k → Block n
variable {n h k r : ℕ}

-- Count ordinary (not necessarily induced) copies. The vertex set
-- records any isolated vertices. Automorphic relabellings count once.
abbrev CopyData (n : ℕ) := Block n × Finset (Sym2 (Fin n))
def embeds (H : Graph h) (G : Graph n) (u : Fin h → Fin n) :=
  Function.Injective u ∧ ∀ x y, H.Adj x y → G.Adj (u x) (u y)
noncomputable def copies (H : Graph h) (G : Graph n) : Finset (CopyData n) :=
  (univ.filter (embeds H G)).image (fun u => (univ.image u,H.edgeFinset.image (Sym2.map u)))
def tower : ℕ → ℕ
  | 0 => 1
  | m+1 => 2^tower m

def claim_1 : Prop :=
  ∀ h, 0 < h → ∀ H : Graph h, ∀ ε : ℝ, 0 < ε → ε < 1 →
    let δ := ((tower ⌈5*(h:ℝ)^4 * Real.log ε⁻¹⌉₊ : ℝ))⁻¹
    ∀ n, 0 < n → ∀ G : Graph n, ((copies H G).card:ℝ) ≤ δ*n^h →
      ∃ R ⊆ G.edgeFinset, (R.card:ℝ) ≤ ε*n^2 ∧ H.Free (G.deleteEdges ↑R)

def uniformH (k : ℕ) (E : Parts n) := ∀ e ∈ E, e.card=k
noncomputable def hit (E : Parts n) (x : Fin k → Fin n) : ℝ := if univ.image x ∈ E then 1 else 0
def box (A : Pack n k) := Fintype.piFinset A
noncomputable def edgesH (E : Parts n) (A : Pack n k) := ∑ x ∈ box A, hit E x
noncomputable def vol (A : Pack n k) : ℝ := ∏ i, ((A i).card : ℝ)
noncomputable def den (E : Parts n) (A : Pack n k) := edgesH E A / vol A
def commonSize (A : Pack n k) (N : ℕ) := ∀ i, (A i).card=N
def regular (E : Parts n) (A : Pack n k) (a b : ℝ) :=
  ∀ B : Pack n k, B ≤ A → (∀ i, a*(A i).card ≤ ((B i).card:ℝ)) → b ≤ den E B
def separate (A : Pack n k) := Pairwise (fun i j => Disjoint (A i) (A j))
def params (a b : ℝ) := 0 < a ∧ a < 1/4 ∧ 0 < b ∧ b < 1/4
noncomputable def factor (k : ℕ) (a b : ℝ) := a ^ (3*(a^k)⁻¹*Real.log b⁻¹)

def claim_2 : Prop :=
  ∀ n k, 0 < k → ∀ E : Parts n, uniformH k E → ∀ (A : Pack n k) (r : Fin k → ℕ),
    (∀ i, 1 ≤ r i ∧ r i ≤ (A i).card) →
    ∃ B C : Pack n k, B ≤ A ∧ C ≤ A ∧ (∀ i, (B i).card=r i ∧ (C i).card=r i) ∧
      den E A ≤ den E B ∧ den E C ≤ den E A
def claim_3 : Prop :=
  ∀ n k, 0 < k → ∀ E : Parts n, uniformH k E → ∀ (A : Pack n k) N, 0 < N →
    commonSize A N → ∀ a b, params a b → 2*b ≤ den E A → ¬regular E A a b →
    ∃ B : Pack n k, B ≤ A ∧ (∃ m, commonSize B m ∧ a*N ≤ (m:ℝ)) ∧
      (1+a^k/2)*den E A ≤ den E B
def claim_4 : Prop :=
  ∀ n k, 0 < k → ∀ E : Parts n, uniformH k E → ∀ (A : Pack n k) N, 0 < N →
    commonSize A N → separate A → ∀ a b, params a b → 2*b ≤ den E A →
    ∃ B : Pack n k, B ≤ A ∧ (∃ m, commonSize B m ∧ factor k a b*N ≤ (m:ℝ)) ∧ regular E B a b

-- Part 0 is allowed to be empty; the r main pieces are positive.
def matching (E : Parts n) (A : Pack n k) (N : ℕ) (a b c : ℝ) :=
  ∃ r : ℕ, 0 < r ∧ ∃ (R : Pack n k) (M : Fin r → Pack n k),
    (∀ i, ((R i).card:ℝ) < c*N ∧
      Pairwise (fun j l => Disjoint (M j i) (M l i)) ∧
      Disjoint (R i) (univ.biUnion fun j => M j i) ∧
      A i = R i ∪ (univ.biUnion fun j => M j i)) ∧
    ∀ j, (∃ m, commonSize (M j) m ∧ factor k a b*c*N ≤ (m:ℝ)) ∧ regular E (M j) a b

def claim_5 : Prop :=
  ∀ n k, 0 < k → ∀ E : Parts n, uniformH k E → ∀ (A : Pack n k) N, 0 < N →
    commonSize A N → separate A → ∀ a b c d, params a b → 0 < c → 0 < d → 2*b ≤ d →
      regular E A c d → matching E A N a b c

def partitionOf (A : Block n) (P : Parts n) :=
  (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Block n)).PairwiseDisjoint id ∧ P.biUnion id=A
def finer (Q P : Parts n) := ∀ X ∈ Q, ∃ Y ∈ P, X ⊆ Y
noncomputable def pairs (G : Graph n) (A B : Block n) : ℝ :=
  ((A ×ˢ B).filter fun e => G.Adj e.1 e.2).card
noncomputable def area (A B : Block n) : ℝ := (A.card:ℝ)*B.card
noncomputable def density (G : Graph n) (A B : Block n) := pairs G A B / area A B
def shattered (G : Graph n) (a c t : ℝ) (A B : Block n) (P Q : Parts n) :=
  partitionOf A P ∧ partitionOf B Q ∧ (P.card:ℝ) ≤ t ∧ (Q.card:ℝ) ≤ t ∧
    c*area A B ≤ ∑ X ∈ P, ∑ Y ∈ Q, if density G X Y < a then area X Y else 0
noncomputable def deltaH (h : ℕ) (a : ℝ) := ((2:ℝ)^((2/a)^(h^2)))⁻¹

def claim_6 : Prop :=
  ∀ h, 0 < h → ∀ H : Graph h, ∀ a : ℝ, 0 < a → a < 1/4 →
    ∀ n (G : Graph n) (A : Pack n h) N, 0 < N → commonSize A N → separate A →
    (((box A).filter (embeds H G)).card:ℝ) ≤ deltaH h a * N^h →
      ∃ i j, H.Adj i j ∧ ∃ P Q, shattered G a ((h:ℝ)^2)⁻¹ ((2:ℝ)^(deltaH h a)⁻¹) (A i) (A j) P Q

def weights (w x : Fin k → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, w i=1
noncomputable def ent (x : ℝ) := x * Real.log x

def claim_7 : Prop :=
  ∀ k (w x : Fin k → ℝ), weights w x → ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) f →
    ∀ I : Finset (Fin k), let c := ∑ i ∈ I, w i
    0 < c → c < 1 →
    c*f ((∑ i ∈ I, w i*x i)/c) + (1-c)*f ((∑ i ∈ Iᶜ, w i*x i)/(1-c)) ≤
      ∑ i, w i*f (x i)

def claim_8 : Prop :=
  ∀ k (w x : Fin k → ℝ), weights w x → ∀ β : ℝ, 0 ≤ β → β < 1 →
    ∀ I : Finset (Fin k), let a := ∑ i, w i*x i
    (∀ i ∈ I, x i ≤ β*a) →
    ent a + (1-β+ent β)*(∑ i ∈ I, w i)*a ≤ ∑ i, w i*ent (x i)

noncomputable def pairValue (G : Graph n) (f : ℝ → ℝ) (A B : Block n) :=
  area A B / (n:ℝ)^2 * f (density G A B)
noncomputable def value (G : Graph n) (f : ℝ → ℝ) (P Q : Parts n) :=
  ∑ A ∈ P, ∑ B ∈ Q, pairValue G f A B

def claim_9 : Prop :=
  ∀ n, 0 < n → ∀ (G : Graph n) (f : ℝ → ℝ), ConvexOn ℝ (Set.Ici 0) f →
    (∀ A B P Q, partitionOf A P → partitionOf B Q →
      pairValue G f A B ≤ value G f P Q) ∧
    (∀ P, partitionOf univ P → f (density G univ univ) ≤ value G f P P) ∧
    (∀ P Q, partitionOf univ P → partitionOf univ Q → finer Q P →
      value G f P P ≤ value G f Q Q) ∧
    (∀ A B P Q a c t, 10*a ≤ density G A B →
      shattered G a c t A B P Q →
      pairValue G ent A B + c/2*(pairs G A B / (n:ℝ)^2) ≤ value G ent P Q)

def balanced (n : ℕ) (P : Parts n) (r : ℕ) (v : ℝ) :=
  (∀ X ∈ P, X.card ≤ r) ∧
  ((∑ X ∈ P.filter (fun X => X.card ≠ r), X.card : ℕ) : ℝ) ≤ v*n

def claim_10 : Prop :=
  ∀ n k (Q : Parts n), partitionOf univ Q → Q.card ≤ k → ∀ v : ℝ, 0 < v →
    ∃ R, partitionOf univ R ∧ finer R Q ∧ (R.card:ℝ) ≤ (2*v⁻¹+1)*k ∧ ∃ r, balanced n R r v

def coversBy (H : Graph h) (G : Graph n) (e : ℝ) :=
  ∃ C ⊆ copies H G, (C.card:ℝ)=e*n^2 ∧
    (C : Set (CopyData n)).PairwiseDisjoint Prod.snd ∧ C.biUnion Prod.snd=G.edgeFinset

def claim_11 : Prop :=
  ∀ h, 0 < h → ∀ H : Graph h, ∀ n, 0 < n → ∀ G : Graph n, ∀ e : ℝ,
    0 < e → coversBy H G e → ∀ m T : ℕ, 0 < m → (m:ℝ) ≤ e/4*n → ∀ P,
      partitionOf univ P → P.card ≤ T → balanced n P m (e/8) →
      ((copies H G).card:ℝ) ≤ ((2:ℝ)^((40/e)^(h^2)))⁻¹ * ((T:ℝ)^h)⁻¹ * n^h →
      ∃ Q, partitionOf univ Q ∧ finer Q P ∧
        (Q.card:ℝ) ≤ ((2:ℝ)^((2:ℝ)^((50/e)^(h^2))))^T ∧
        value G ent P P + e/(4*h^2) ≤ value G ent Q Q ∧ ∃ r, balanced n Q r (e/8)

variable {a b c d : ℝ} {E : Parts n} {A : Pack n k} {N : ℕ}

theorem scaledJensen {ι : Type} (I : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ)
    (cv : ConvexOn ℝ (Set.Ici 0) f) (hw : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    (sum : ∑ i ∈ I, w i=c) (p : 0 < c) :
    c*f ((∑ i ∈ I, w i*x i)/c) ≤ ∑ i ∈ I, w i*f (x i) := by
  have norm : ∑ i ∈ I, w i / c = 1 := by rw [←sum_div,sum,div_self p.ne']
  have h := cv.map_sum_le (p:=x) (fun i hi => div_nonneg (hw i hi) p.le)
    norm (fun i h => hx i h)
  simp only [smul_eq_mul,div_mul_eq_mul_div,←sum_div] at h
  rw [mul_comm]
  exact (le_div_iff₀ p).mp h

theorem prove_claim_7 : claim_7 := by
  rintro k w x ⟨hw,hx,one⟩ f cv I
  dsimp only
  intro pos lt
  have q : (∑ i ∈ Iᶜ, w i)=1-∑ i ∈ I, w i :=
    eq_sub_of_add_eq ((add_comm _ _).trans ((sum_add_sum_compl I w).trans one))
  rw [← sum_add_sum_compl I (fun i => w i*f (x i))]
  exact add_le_add (scaledJensen _ w x f cv (fun i _ => hw i) (fun i _ => hx i) rfl pos)
    (scaledJensen _ w x f cv (fun i _ => hw i) (fun i _ => hx i) q (sub_pos.mpr lt))

theorem tangent {x : ℝ} (pa : 0 < a) (nx : 0 ≤ x) :
    x*Real.log a+x-a ≤ ent x := by
  rcases nx.eq_or_lt with h|h
  · subst x;simp [ent,pa.le]
  have r := Real.log_le_sub_one_of_pos (div_pos pa h)
  rw [Real.log_div pa.ne' h.ne'] at r
  have l := mul_le_mul_of_nonneg_right r h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at l
  unfold ent;linarith

theorem tangentSmall {x : ℝ} (pa : 0 < a) (nx : 0 ≤ x) (nb : 0 ≤ b) (lt : b ≤ 1)
    (small : x ≤ b*a) : x*Real.log a+x-a + (1-b+ent b)*a ≤ ent x := by
  rcases nb.eq_or_lt with rfl|p
  · have : x=0 := le_antisymm (by simpa using small) nx
    simp [this,ent]
  have z := tangent (mul_pos p pa) nx
  rw [Real.log_mul p.ne' pa.ne'] at z
  have l := mul_le_mul_of_nonpos_right small (Real.log_nonpos p.le lt)
  unfold ent at *
  linarith

-- Ungrouped form, also used on rectangles in Lemma 8.
theorem defect {ι : Type} (J : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (hx : ∀ i ∈ J, 0 ≤ x i)
    (nw : ∑ i ∈ J, w i=1) (mean : ∑ i ∈ J, w i*x i=a)
    (nb : 0 ≤ b) (lt : b ≤ 1) (I : Finset ι) (sub : I ⊆ J)
    (small : ∀ i ∈ I, x i ≤ b*a) :
    ent a + (1-b+ent b)*(∑ i ∈ I, w i)*a ≤ ∑ i ∈ J, w i*ent (x i) := by
  have nn : 0 ≤ a := mean ▸ sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  by_cases z : a=0
  · rw [z] at mean ⊢
    have h := scaledJensen J w x ent Real.convexOn_mul_log hw hx nw one_pos
    simpa [mean] using h
  have p := nn.lt_of_ne (Ne.symm z)
  classical
  have step (i) (hi : i ∈ J) :
      w i*x i*Real.log a+w i*x i-w i*a+
        (if i ∈ I then (1-b+ent b)*w i*a else 0) ≤ w i * ent (x i) := by
    split_ifs with h
    · linarith [mul_le_mul_of_nonneg_left (tangentSmall p (hx i hi) nb lt (small i h)) (hw i hi)]
    linarith [mul_le_mul_of_nonneg_left (tangent p (hx i hi)) (hw i hi)]
  have h := sum_le_sum step
  have inter : J.filter (· ∈ I)=I := by ext i;simp;exact fun hi => sub hi
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,mean,nw,
    ←sum_filter,inter,←sum_mul,←mul_sum] at h
  unfold ent at *
  linarith

theorem prove_claim_8 : claim_8 := by
  rintro k w x ⟨hw,hx,o⟩ b nb lt I
  exact defect univ w x (fun i _ => hw i) (fun i _ => hx i) o rfl nb lt.le I (subset_univ _)

-- Lemma 4 only states c>0. For c>1 the premise has no test tuple.
-- The example is not a counterexample to the use with c=1−1/h.
theorem refute_claim_5 : ¬claim_5 := by
  intro h
  let A : Pack 2 2 := fun i => {i}
  have sep : separate A := by
    intro i j ne
    exact disjoint_singleton.mpr ne
  have no : regular ∅ A 2 (1/4) := by
    intro B sub bd
    have le : (B 0).card ≤ 1 := (card_le_card (sub 0)).trans_eq (card_singleton _)
    have t := bd 0
    simp [A] at t
    have : 2 ≤ (B 0).card := by exact_mod_cast t
    omega
  obtain ⟨r,pos,_,M,_,ok⟩ := h 2 2 (by decide) ∅ (by simp [uniformH]) A 1
    (by decide) (fun _ => card_singleton _) sep (1/8) (1/8) 2 (1/4)
    (by norm_num [params]) (by norm_num) (by norm_num) (by norm_num) no
  let j : Fin r := ⟨0,pos⟩
  have absurd := (ok j).2 (M j) le_rfl (fun i => by
    have nn := Nat.cast_nonneg (α:=ℝ) (M j i).card
    linarith)
  norm_num [den,edgesH,hit] at absurd

def samples (B : Pack n k) (r : Fin k → ℕ) :=
  Fintype.piFinset fun i => (B i).powersetCard (r i)
theorem inBox {x : Fin k → Fin n} : x ∈ box A ↔ ∀ i, x i ∈ A i := Fintype.mem_piFinset
theorem inSamples {r : Fin k → ℕ} {B : Pack n k} :
    B ∈ samples A r ↔ ∀ i, B i ⊆ A i ∧ (B i).card=r i := by
  simp only [samples,Fintype.mem_piFinset,mem_powersetCard]
theorem boxSize (A : Pack n k) : ((box A).card : ℝ)=vol A := by
  simp [box,vol,Fintype.card_piFinset]
theorem volPositive (h : ∀ i, 0 < (A i).card) : 0 < vol A :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (h _)

theorem numberThrough (U : Block n) (a : Fin n) (ha : a ∈ U) {m : ℕ} (l : 1 ≤ m) :
    ((U.powersetCard m).filter (fun V => a ∈ V)).card=(U.card-1).choose (m-1) := by
  rw [←card_erase_of_mem ha,←card_powersetCard]
  refine card_bij' (fun V _ => V.erase a) (fun V _ => insert a V) ?_ ?_ ?_ ?_
  · intro V h
    obtain ⟨v,t⟩ := mem_filter.mp h
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp v
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub,by rw [card_erase_of_mem t,eq]⟩
  · intro V h
    obtain ⟨v,w⟩ := mem_powersetCard.mp h
    have na : a ∉ V := fun e => notMem_erase a U (v e)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (v.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem na,w];omega⟩,mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  intro V h
  exact erase_insert (fun e => notMem_erase a U ((mem_powersetCard.mp h).1 e))

theorem passing (A : Pack n k) (r : Fin k → ℕ) (hr : ∀ i, 1 ≤ r i)
    (x : Fin k → Fin n) (hx : x ∈ box A) :
    ((samples A r).filter (fun B => x ∈ box B)).card =
      ∏ i, ((A i).card-1).choose (r i-1) := by
  have eq : (samples A r).filter (fun B => x ∈ box B) =
      Fintype.piFinset (fun i => ((A i).powersetCard (r i)).filter (fun V => x i ∈ V)) := by
    ext B
    simp only [samples,Fintype.mem_piFinset,mem_filter,inBox,forall_and]
  rw [eq,Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => numberThrough _ _ (inBox.mp hx i) (hr i)

theorem expectedCount (E : Parts n) (A : Pack n k) (r : Fin k → ℕ) (hr : ∀ i, 1 ≤ r i) :
    (∑ B ∈ samples A r, edgesH E B) =
      (∏ i, ((((A i).card-1).choose (r i-1)):ℝ))*edgesH E A := by
  have eq (B) (hb : B ∈ samples A r) :
      edgesH E B=∑ x ∈ box A, if x ∈ box B then hit E x else 0 := by
    rw [←sum_filter]
    have sub : box B ⊆ box A :=
      fun _ h => inBox.mpr fun i => (inSamples.mp hb i).1 (inBox.mp h i)
    have e : (box A).filter (· ∈ box B)=box B := by ext x; simp;exact fun h => sub h
    rw [e];rfl
  rw [sum_congr rfl eq,sum_comm,edgesH,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,passing _ _ hr _ hx,Nat.cast_prod]

theorem avgCount (E : Parts n) (A : Pack n k) (r : Fin k → ℕ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (A i).card) :
    (∑ B ∈ samples A r, den E B)=∑ _B ∈ samples A r, den E A := by
  have pos (i) := (hr i).1.trans (hr i).2
  let C : ℝ := ∏ i, (r i:ℝ)
  let u : ℝ := ∏ i, ((((A i).card-1).choose (r i-1)):ℝ)
  have mul : vol A*u = ((samples A r).card:ℝ)*C := by
    unfold C u samples vol
    rw [Fintype.card_piFinset,Nat.cast_prod,←prod_mul_distrib,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [card_powersetCard]
    have e := Nat.add_one_mul_choose_eq ((A i).card-1) (r i-1)
    rw [Nat.sub_add_cancel (pos i),Nat.sub_add_cancel (hr i).1] at e
    exact_mod_cast e
  have d (B) (h : B ∈ samples A r) : den E B=edgesH E B / C := by
    have e : vol B=C := prod_congr rfl fun i _ => congrArg Nat.cast (inSamples.mp h i).2
    rw [den,e]
  have p : 0 < C := prod_pos fun _ _ => Nat.cast_pos.mpr (hr _).1
  have q := volPositive (A:=A) pos
  rw [sum_congr rfl d,←sum_div,expectedCount E A r (fun i => (hr i).1),sum_const,nsmul_eq_mul,
    den,←mul_div_assoc,div_eq_div_iff p.ne' q.ne']
  change u*edgesH E A*vol A=_
  linear_combination edgesH E A * mul

theorem pickSize (E : Parts n) (A : Pack n k) (r : Fin k → ℕ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (A i).card) :
    ∃ B C : Pack n k, B ≤ A ∧ C ≤ A ∧ (∀ i, (B i).card=r i ∧ (C i).card=r i) ∧
      den E A ≤ den E B ∧ den E C ≤ den E A := by
  have ne : (samples A r).Nonempty := by
    choose b m using fun i => powersetCard_nonempty.mpr (hr i).2
    exact ⟨b,Fintype.mem_piFinset.mpr m⟩
  have e := avgCount E A r hr
  have hi : ∃ B ∈ samples A r, den E A ≤ den E B := by
    by_contra! bad
    exact e.not_lt (sum_lt_sum_of_nonempty ne bad)
  have low : ∃ C ∈ samples A r, den E C ≤ den E A := by
    by_contra! bad
    exact e.symm.not_lt (sum_lt_sum_of_nonempty ne bad)
  obtain ⟨B,b,u⟩ := hi
  obtain ⟨C,c,v⟩ := low
  exact ⟨B,C,fun i => (inSamples.mp b i).1,fun i => (inSamples.mp c i).1,
    fun i => ⟨(inSamples.mp b i).2,(inSamples.mp c i).2⟩,u,v⟩

theorem prove_claim_2 : claim_2 := by
  intro n k _ E _ A r h
  exact pickSize E A r h

-- Partition the whole product by the bit string recording the side
-- of each coordinate. This is valid even for overlapping vertex sets.
variable {U : Pack n k}
def slab (A U : Pack n k) (p : Fin k → Bool) : Pack n k :=
  fun i => if p i then U i else A i \ U i

theorem divide (f : (Fin k → Fin n) → ℝ) (sub : U ≤ A) :
    (∑ p : Fin k → Bool, ∑ x ∈ box (slab A U p), f x) = ∑ x ∈ box A, f x := by
  let side := fun x : Fin k → Fin n => fun i => decide (x i ∈ U i)
  have eq (p) : box (slab A U p) = (box A).filter fun x => side x=p := by
    ext x
    rw [inBox,mem_filter,inBox,funext_iff,←forall_and]
    apply forall_congr'
    intro i
    have g : x i ∈ U i → x i ∈ A i := fun e => sub i e
    simp only [slab,side]
    cases p i <;> simp;tauto
  simp_rw [eq]
  exact sum_fiberwise _ _ _

theorem sumVolumes (sub : U ≤ A) : (∑ p, vol (slab A U p))=vol A := by
  simpa [boxSize] using divide (fun _ => 1) sub

theorem den01 (E : Parts n) (A : Pack n k) : 0 ≤ den E A ∧ den E A ≤ 1 := by
  have p : 0 ≤ vol A := by unfold vol;positivity
  have q : 0 ≤ edgesH E A := sum_nonneg (fun i _ => by unfold hit;split <;> simp)
  refine ⟨div_nonneg q p,?_⟩
  by_cases z : vol A=0
  · rw [den,z,div_zero];norm_num
  have l : edgesH E A ≤ ∑ _ ∈ box A, (1:ℝ) :=
    sum_le_sum fun i _ => by unfold hit;split <;> simp
  exact (div_le_one (p.lt_of_ne (Ne.symm z))).mpr
    (show edgesH E A ≤ vol A by simpa [boxSize] using l)

theorem weakPiece (E : Parts n) (sz : commonSize A N) (pn : 0 < N) (q : params a b)
    (hi : 2*b ≤ den E A) (bad : ¬regular E A a b) :
    ∃ U ≤ A, commonSize U ⌈a*N⌉₊ ∧ 2*⌈a*N⌉₊ ≤ N ∧ den E U < b := by
  unfold regular at bad
  push Not at bad
  obtain ⟨W,l,s,d⟩ := bad
  have pos : 0 < a*N := mul_pos q.1 (Nat.cast_pos.mpr pn)
  have pos' := Nat.ceil_pos.mpr pos
  have c (i) : ⌈a*N⌉₊ ≤ (W i).card := by
    apply Nat.ceil_le.mpr
    simpa [sz i] using s i
  obtain ⟨_,U,_,sub,e,_,lo⟩ := pickSize E W (fun _ => ⌈a*N⌉₊) (fun i => ⟨pos',c i⟩)
  have lt := lo.trans_lt d
  have half : 2*⌈a*N⌉₊ ≤ N := by
    by_cases small : N=1
    · have eq : U=A := funext fun i => eq_of_subset_of_card_le ((sub.trans l) i)
        (by rw [sz i,(e i).2];omega)
      rw [eq] at lt
      linarith [q.2.2.1]
    suffices ⌈a*N⌉₊ ≤ N/2 by omega
    apply Nat.ceil_le.mpr
    have x : (N:ℝ) ≤ 4*((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 4*(N/2) by omega)
    nlinarith [mul_lt_mul_of_pos_right q.2.1 (Nat.cast_pos.mpr pn : 0 < (N:ℝ))]
  exact ⟨U,sub.trans l,fun i => (e i).2,half,lt⟩

theorem boost (E : Parts n) (sz : commonSize A N) (pn : 0 < N) (q : params a b)
    (hi : 2*b ≤ den E A) (bad : ¬regular E A a b) :
    ∃ B : Pack n k, B ≤ A ∧ commonSize B ⌈a*N⌉₊ ∧ (1+a^k/2)*den E A ≤ den E B := by
  obtain ⟨U,sub,shape,half,low⟩ := weakPiece E sz pn q hi bad
  let m := ⌈a*N⌉₊
  have pa := q.1
  have pm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  let T := slab A U
  have sizes (p) (i) : m ≤ (T p i).card := by
    unfold T slab
    split
    · exact (shape i).ge
    rw [card_sdiff_of_subset (sub i),sz i,shape i]
    unfold m
    omega
  have le (p) : T p ≤ A := by
    intro i
    unfold T slab
    split
    · exact sub i
    exact sdiff_subset
  let d := den E A
  let g := (1+a^k/2)*d
  have dp : 0 < d := lt_of_lt_of_le (by linarith [q.2.2.1]) hi
  have pos (p) := volPositive (A:=T p) (fun i => pm.trans_le (sizes p i))
  have ex : ∃ p, g ≤ den E (T p) := by
    by_contra! no
    let t := fun _ : Fin k => true
    have tu : T t=U := by simp [T,t,slab,funext_iff]
    have gap (p) : edgesH E (T p) < g*vol (T p) -
        (if p=t then d/2*vol U else 0) := by
      by_cases eq : p=t
      · subst p
        have small : den E U < d/2 := by unfold d;linarith
        have v : 0 < vol U := tu ▸ pos t
        have w := (div_lt_iff₀ v).mp small
        have up : d ≤ g := by unfold g;nlinarith [mul_nonneg (pow_nonneg pa.le k) dp.le]
        rw [ite_eq_left rfl,tu]
        linarith [mul_le_mul_of_nonneg_right up v.le]
      rw [ite_eq_right eq,sub_zero]
      exact (div_lt_iff₀ (pos p)).mp (no p)
    have bound := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => gap i)
    rw [sum_sub_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)] at bound
    have first : (∑ p, edgesH E (T p))=edgesH E A := divide (hit E) sub
    have second : (∑ p, vol (T p))=vol A := sumVolumes sub
    rw [first,second] at bound
    have vl : vol U ≥ a^k*vol A := by
      unfold commonSize at shape sz
      simp only [vol,shape,sz,prod_const,card_univ,Fintype.card_fin]
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k
    have full : edgesH E A=d*vol A :=
      (div_mul_cancel₀ _ (volPositive (A:=A) (fun i => by rw [sz i];exact pn)).ne').symm
    unfold g at bound
    linarith [mul_le_mul_of_nonneg_left vl dp.le]
  obtain ⟨p,large⟩ := ex
  obtain ⟨B,_,small,_,w,gg,_⟩ := pickSize E (T p) (fun _ => m) (fun i => ⟨pm,sizes p i⟩)
  exact ⟨B,small.trans (le p),fun i => (w i).1,large.trans gg⟩

theorem prove_claim_3 : claim_3 := by
  intro n k _ E _ A N pn sz a b q hi bad
  obtain ⟨B,t,s,u⟩ := boost E sz pn q hi bad
  exact ⟨B,t,⟨_,s,Nat.le_ceil _⟩,u⟩

theorem logGain (t : ℝ) (p : 0 < t) (l : t ≤ 1) : t/3 ≤ Real.log (1+t/2) := by
  let y := 1+t/2
  have py : 0 < y := by unfold y;linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr py)
  rw [Real.log_inv] at h
  have r := mul_le_mul_of_nonneg_right h py.le
  rw [sub_mul,inv_mul_cancel₀ py.ne'] at r
  apply le_of_mul_le_mul_right _ py
  change t/3*y ≤ Real.log y*y
  have z : t/3*y ≤ y-1 := by unfold y;nlinarith
  linarith

theorem budget (q : params a b) {m : ℕ} (le : (1+a^k/2)^m*b ≤ 1) :
    (m:ℝ) ≤ 3*(a^k)⁻¹*Real.log b⁻¹ := by
  have pa := q.1
  have pb := q.2.2.1
  have p := pow_pos pa k
  have t := Real.log_le_log (by positivity) le
  rw [Real.log_mul (by positivity) pb.ne',Real.log_one,Real.log_pow] at t
  have l := logGain (a^k) p (pow_le_one₀ pa.le (by linarith [q.2.1]))
  rw [Real.log_inv]
  field_simp
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) m)]

theorem prove_claim_4 : claim_4 := by
  intro n k _ E _ A N pn sz _ a b q hi
  have pa := q.1
  have pb := q.2.2.1
  let y := 1+a^k/2
  have yy : 1 ≤ y := by unfold y;exact le_add_of_nonneg_right (by positivity)
  by_contra fail
  have run (i : ℕ) : ∃ (B : Pack n k) (m : ℕ), B ≤ A ∧ commonSize B m ∧
      a^i*N ≤ (m:ℝ) ∧ y^i*(2*b) ≤ den E B := by
    induction i with
    | zero => exact ⟨A,N,le_rfl,sz,by simp,by simpa using hi⟩
    | succ i ih =>
      obtain ⟨B,m,sub,bm,sz',dense⟩ := ih
      have pos : 0 < m := by
        exact_mod_cast (show 0 < (m:ℝ) from lt_of_lt_of_le (by positivity) sz')
      have de : 2*b ≤ den E B :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ yy)).trans dense
      have enough : factor k a b ≤ a^i := by
        have p : 0 < y := zero_lt_one.trans_le yy
        have le : y^i*b ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : b ≤ 2*b)
          (pow_nonneg p.le _)).trans (dense.trans (den01 E B).2)
        simpa only [Real.rpow_natCast,factor] using
          Real.rpow_le_rpow_of_exponent_ge pa (by linarith [q.2.1]) (budget q le)
      have notReg : ¬regular E B a b := fun r => fail
        ⟨B,sub,⟨m,bm,(mul_le_mul_of_nonneg_right enough (by positivity)).trans sz'⟩,r⟩
      obtain ⟨W,h,s,r⟩ := boost E bm pos q de notReg
      refine ⟨W,_,h.trans sub,s,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left sz' pa.le).trans (Nat.le_ceil _)
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left dense (zero_le_one.trans yy)).trans r
  obtain ⟨i,g⟩ := exists_nat_gt (3*(a^k)⁻¹*Real.log b⁻¹)
  obtain ⟨B,_,_,_,_,l⟩ := run i
  exact g.not_ge (budget q ((mul_le_mul_of_nonneg_left (by linarith : b ≤ 2*b)
    (pow_nonneg (zero_le_one.trans yy) i)).trans (l.trans (den01 E B).2)))

-- For comparison with the printed Lemma 4, prove the corrected
-- result in its full range of use: 0 < c ≤ 1.
def decomposition (B R : Pack n k) (M : Fin r → Pack n k) :=
  ∀ i, Pairwise (fun j l => Disjoint (M j i) (M l i)) ∧
    Disjoint (R i) (univ.biUnion fun j => M j i) ∧
    B i=R i ∪ (univ.biUnion fun j => M j i)

theorem attachPiece {B R V : Pack n k} {M : Fin r → Pack n k}
    (h : decomposition (B \ V) R M) (sub : V ≤ B) :
    decomposition B R (Fin.cons V M) := by
  intro i
  obtain ⟨pw,dis,eq⟩ := h i
  change B i \ V i=_ at eq
  let W := univ.biUnion fun j => M j i
  have u : (univ.biUnion fun j => (Fin.cons V M : Fin (r+1) → Pack n k) j i)=V i ∪ W := by
    ext z
    simp [mem_biUnion,Fin.exists_fin_succ,W]
  have d : Disjoint (V i) (R i ∪ W) := by
    change Disjoint _ (R i ∪ (univ.biUnion fun j => M j i))
    rw [←eq]
    exact disjoint_left.mpr fun _ v b => (mem_sdiff.mp b).2 v
  have p (j) : Disjoint (V i) (M j i) := by
    exact d.mono_right (fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩))
  refine ⟨?_,?_,?_⟩
  · intro x y ne
    cases x using Fin.cases <;> cases y using Fin.cases
    · contradiction
    · simpa using p _
    · simpa using (p _).symm
    simp only [Fin.cons_succ]
    exact pw (fun h => ne (congrArg Fin.succ h))
  · rw [u,disjoint_union_right]
    exact ⟨(d.mono_right subset_union_left).symm,dis⟩
  rw [u,←union_assoc,union_comm _ (V i),union_assoc]
  change B i = V i ∪ (R i ∪ (univ.biUnion fun j => M j i))
  rw [←eq,union_sdiff_of_subset (sub i)]

theorem matchingForFraction (hk : 0 < k) (uni : uniformH k E)
    (pn : 0 < N) (sz : commonSize A N) (dis : separate A) (q : params a b)
    (pc : 0 < c) (lc : c ≤ 1) (bd : 2*b ≤ d) (reg : regular E A c d) :
    matching E A N a b c := by
  let ok (V : Pack n k) :=
    (∃ m, commonSize V m ∧ factor k a b*c*N ≤ (m:ℝ)) ∧ regular E V a b
  have splitParts (m : ℕ) (B : Pack n k) (l : B ≤ A) (s : commonSize B m) :
      ∃ r : ℕ, (c*N ≤ (m:ℝ) → 0 < r) ∧ ∃ (R : Pack n k) (M : Fin r → Pack n k),
        decomposition B R M ∧ (∀ i, ((R i).card:ℝ) < c*N) ∧ ∀ j, ok (M j) := by
    induction m using Nat.strong_induction_on generalizing B with
    | ind m ih =>
      by_cases g : c*N ≤ (m:ℝ)
      · have pm : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) from lt_of_lt_of_le (by positivity) g)
        have denB := reg B l (by intro i;rw [sz i,s i];exact g)
        have ds : separate B := fun i j ne => (dis ne).mono (l i) (l j)
        obtain ⟨V,hV,⟨z,u,v⟩,hr⟩ := prove_claim_4 n k hk E uni B m pm s ds a b q (bd.trans denB)
        have pp : 0 < factor k a b := Real.rpow_pos_of_pos q.1 _
        have big : factor k a b*c*N ≤ (z:ℝ) := by rw [mul_assoc];exact (mul_le_mul_of_nonneg_left g pp.le).trans v
        have pz : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) from lt_of_lt_of_le (by positivity) v)
        have dec : commonSize (B \ V) (m-z) := by
          intro i
          change (B i \ V i).card=_
          rw [card_sdiff_of_subset (hV i),s i,u i]
        obtain ⟨r,_,R,M,dec',small,t⟩ := ih (m-z) (by omega) (B \ V)
          (fun i => (sdiff_subset (s:=B i) (t:=V i)).trans (l i)) dec
        refine ⟨r+1,fun _ => Nat.succ_pos _,R,Fin.cons V M,attachPiece dec' hV,small,?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact ⟨⟨z,u,big⟩,hr⟩
        | succ i => simpa using t i
      refine ⟨0,fun e => (g e).elim,B,Fin.elim0,?_,?_,fun i => Fin.elim0 i⟩
      · simp [decomposition,Pairwise]
      intro i
      rw [s i]
      exact lt_of_not_ge g
  obtain ⟨r,h,R,M,de,sm,t⟩ := splitParts N A le_rfl sz
  exact ⟨r,h (mul_le_of_le_one_left (by positivity) lc),R,M,fun i => ⟨sm i,de i⟩,t⟩

variable {P Q : Parts n} {X Y : Block n} {G : Graph n}

theorem partSum {ι : Type} [DecidableEq ι] {s : Finset ι}
    {p : Finset (Finset ι)} (cover : p.biUnion id=s)
    (dis : (p : Set (Finset ι)).PairwiseDisjoint id) (f : ι → ℝ) :
    (∑ x ∈ p, ∑ i ∈ x, f i) = ∑ i ∈ s, f i := by
  rw [←cover,sum_biUnion dis]
  rfl

theorem gridSum (p : partitionOf X P) (q : partitionOf Y Q) (f : Fin n → Fin n → ℝ) :
    (∑ A ∈ P, ∑ B ∈ Q, ∑ i ∈ A, ∑ j ∈ B, f i j) =
    ∑ i ∈ X, ∑ j ∈ Y, f i j := by
  rw [←partSum p.2.2 p.2.1]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => partSum q.2.2 q.2.1 (f i)

theorem totalArea (p : partitionOf X P) (q : partitionOf Y Q) :
    (∑ z ∈ P ×ˢ Q, area z.1 z.2)=area X Y := by
  rw [sum_product]
  simpa [area] using gridSum p q (fun _ _ => 1)

theorem areaNonneg (X Y : Block n) : 0 ≤ area X Y := by unfold area;positivity
theorem pairNonneg (G : Graph n) (X Y : Block n) : 0 ≤ pairs G X Y := by unfold pairs;positivity

theorem recoverCount (G : Graph n) (X Y : Block n) :
    area X Y * density G X Y=pairs G X Y := by
  by_cases z : X=∅ ∨ Y=∅
  · rcases z with rfl|rfl <;> simp [area,pairs,density]
  have p : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => z (Or.inl e)))
  have q : 0 < Y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => z (Or.inr e)))
  exact mul_div_cancel₀ _ (by unfold area;positivity)

theorem totalDensity (G : Graph n) (p : partitionOf X P) (q : partitionOf Y Q) :
    (∑ z ∈ P ×ˢ Q, area z.1 z.2*density G z.1 z.2)=pairs G X Y := by
  have count (A B : Block n) :
      pairs G A B=∑ i ∈ A, ∑ j ∈ B, if G.Adj i j then (1:ℝ) else 0 := by
    have e := sum_product A B (fun z => if G.Adj z.1 z.2 then (1:ℝ) else 0)
    rw [←e,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [recoverCount,sum_product,count]
  exact gridSum p q _

theorem rawValue (G : Graph n) (f : ℝ → ℝ) (P Q : Parts n) :
    value G f P Q =
      (∑ z ∈ P ×ˢ Q, area z.1 z.2*f (density G z.1 z.2))/(n:ℝ)^2 := by
  simp only [value,pairValue,sum_product,div_mul_eq_mul_div,←sum_div]

theorem areaGain (p : partitionOf X P) (q : partitionOf Y Q)
    (G : Graph n) (f : ℝ → ℝ) (cv : ConvexOn ℝ (Set.Ici 0) f) :
    pairValue G f X Y ≤ value G f P Q := by
  rw [rawValue,pairValue,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rcases P.eq_empty_or_nonempty with rfl|hP
  · have e : X=∅ := by simpa using p.2.2.symm
    simp [e,area]
  rcases Q.eq_empty_or_nonempty with rfl|hQ
  · have e : Y=∅ := by simpa using q.2.2.symm
    simp [e,area]
  have nn {V : Block n} {T : Parts n} (s : partitionOf V T) (ne : T.Nonempty) : 0 < V.card := by
    obtain ⟨A,a⟩ := ne
    obtain ⟨i,u⟩ := s.1 _ a
    rw [←s.2.2]
    exact card_pos.mpr ⟨i,mem_biUnion.mpr ⟨A,a,u⟩⟩
  have pos : 0 < area X Y := mul_pos (Nat.cast_pos.mpr (nn p hP)) (Nat.cast_pos.mpr (nn q hQ))
  have w := scaledJensen (P ×ˢ Q) (fun z => area z.1 z.2)
    (fun z => density G z.1 z.2) f cv (fun _ _ => areaNonneg _ _)
    (fun _ _ => div_nonneg (pairNonneg _ _ _) (areaNonneg _ _)) (totalArea p q) pos
  rw [totalDensity G p q] at w
  exact w

def inside (Q : Parts n) (X : Block n) := Q.filter fun A => A ⊆ X

theorem nest (p : partitionOf univ P) (q : partitionOf univ Q) (r : finer Q P)
    (hx : X ∈ P) : partitionOf X (inside Q X) := by
  refine ⟨fun _ m => q.1 _ (mem_filter.mp m).1,
    fun _ u _ v d => q.2.1 (mem_filter.mp u).1 (mem_filter.mp v).1 d,?_⟩
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨A,h,m⟩
    exact (mem_filter.mp h).2 m
  intro m
  obtain ⟨A,hA,xA⟩ := mem_biUnion.mp (show x ∈ Q.biUnion id by rw [q.2.2];simp)
  obtain ⟨Y,hY,sub⟩ := r A hA
  have eq : X=Y := by
    by_contra ne
    exact disjoint_left.mp (p.2.1 hx hY ne) m (sub xA)
  exact ⟨A,mem_filter.mpr ⟨hA,eq.symm ▸ sub⟩,xA⟩

theorem sumNest (p : partitionOf univ P) (q : partitionOf univ Q) (r : finer Q P)
    (w : Block n → ℝ) :
    (∑ X ∈ P, ∑ U ∈ inside Q X, w U) = ∑ U ∈ Q, w U := by
  have dis : (P : Set (Block n)).PairwiseDisjoint (inside Q) := by
    intro X hX Y hY ne
    apply disjoint_left.mpr
    intro U m t
    obtain ⟨x,h⟩ := q.1 U (mem_filter.mp m).1
    exact disjoint_left.mp (p.2.1 hX hY ne) ((mem_filter.mp m).2 h) ((mem_filter.mp t).2 h)
  have eq : P.biUnion (inside Q) = Q := by
    ext U
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,m⟩ => (mem_filter.mp m).1,fun m =>
      by obtain ⟨Y,s,e⟩ := r U m;exact ⟨Y,s,mem_filter.mpr ⟨m,e⟩⟩⟩
  rw [←sum_biUnion dis,eq]

theorem moreGain (p : partitionOf univ P) (q : partitionOf univ Q) (r : finer Q P)
    (G : Graph n) (f : ℝ → ℝ) (cv : ConvexOn ℝ (Set.Ici 0) f) :
    value G f P P ≤ value G f Q Q := by
  unfold value
  rw [←sumNest p q r]
  refine sum_le_sum fun X hx => ?_
  simp_rw [←sumNest p q r (w:=pairValue G f _)]
  rw [sum_comm (s:=inside Q X)]
  exact sum_le_sum fun Y hy => areaGain (nest p q r hx) (nest p q r hy) G f cv

theorem tenth : (1/2:ℝ) ≤ 1-1/10+ent (1/10) := by
  have l := Real.log_le_log (show (0:ℝ)<10 by norm_num) (show (10:ℝ) ≤ 2^4 by norm_num)
  rw [Real.log_pow] at l
  norm_num [ent,Real.log_div] at l ⊢
  linarith [Real.log_two_lt_d9]

theorem gainDense (_hn : 0 < n) (low : 10*a ≤ density G X Y)
    (s : shattered G a c d X Y P Q) :
    pairValue G ent X Y + c/2*(pairs G X Y / (n:ℝ)^2) ≤ value G ent P Q := by
  obtain ⟨p,q,_,_,h⟩ := s
  have easy := areaGain p q G ent Real.convexOn_mul_log
  have nn : 0 ≤ pairs G X Y / (n:ℝ)^2 := div_nonneg (pairNonneg _ _ _) (sq_nonneg _)
  by_cases cp : c ≤ 0
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) nn)).trans easy
  by_cases non : area X Y=0
  · have u := recoverCount G X Y
    rw [non,zero_mul] at u
    simpa [←u] using easy
  have pos := (areaNonneg X Y).lt_of_ne (Ne.symm non)
  let J := P ×ˢ Q
  let x := fun z : Block n × Block n => density G z.1 z.2
  let w := fun z : Block n × Block n => area z.1 z.2 / area X Y
  let I := J.filter fun z => x z < a
  have nw : ∑ z ∈ J, w z=1 := by
    unfold w J
    rw [←sum_div,totalArea p q,div_self non]
  have mean : ∑ z ∈ J, w z*x z=density G X Y := by
    simp only [w,x,J,div_mul_eq_mul_div,←sum_div,totalDensity G p q]
    rfl
  have small (z) (m : z ∈ I) : x z ≤ 1/10*density G X Y := by
    have lt : x z < a := (mem_filter.mp m).2
    linarith
  have dx : 0 ≤ density G X Y := div_nonneg (pairNonneg _ _ _) pos.le
  have cw : c ≤ ∑ z ∈ I, w z := by
    unfold I J w x
    rw [←sum_div,le_div_iff₀ pos, sum_filter,sum_product]
    exact h
  have f := defect J w x
    (fun _ _ => div_nonneg (areaNonneg _ _) pos.le)
    (fun _ _ => div_nonneg (pairNonneg _ _ _) (areaNonneg _ _)) nw mean
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) I (filter_subset _ _) small
  have cost : c/2 ≤ (1-1/10+ent (1/10))*∑ z ∈ I, w z := by
    rw [div_eq_inv_mul,←one_div]
    exact mul_le_mul tenth cw (by linarith) (by linarith [tenth])
  have ok := (add_le_add_right (mul_le_mul_of_nonneg_right cost dx) (ent (density G X Y))).trans f
  simp only [w,x,div_mul_eq_mul_div,←sum_div] at ok
  have le := (le_div_iff₀ pos).mp ok
  rw [add_mul,←div_mul_eq_mul_div c 2 (density G X Y),mul_assoc (c/2),mul_comm (density G X Y),recoverCount,mul_comm (ent _)] at le
  rw [rawValue,pairValue,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right le (sq_nonneg _)

theorem prove_claim_9 : claim_9 := by
  intro n hn G f cv
  refine ⟨fun _ _ _ _ a b => areaGain a b G f cv,?_,
    fun _ _ a b r => moreGain a b r G f cv,fun _ _ _ _ _ _ _ a b => gainDense hn a b⟩
  intro P p
  have eq : area (univ : Block n) univ=(n:ℝ)^2 := by simp [area,pow_two]
  simpa only [pairValue,eq,div_self (by positivity : (n:ℝ)^2 ≠ 0),one_mul] using areaGain p p G f cv

theorem childSubset (p : partitionOf X P) (h : Y ∈ P) : Y ⊆ X := by
  intro i m
  rw [←p.2.2]
  exact mem_biUnion.mpr ⟨Y,h,m⟩

def short (r : ℕ) (X : Block n) := if X.card=r then 0 else X.card

theorem chunks (hr : 0 < r) (X : Block n) :
    ∃ Z : Parts n, partitionOf X Z ∧ (∀ U ∈ Z, U.card ≤ r) ∧
      r * Z.card ≤ X.card+r ∧ ∑ U ∈ Z, short r U < r := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : X.card < r
    · rcases X.eq_empty_or_nonempty with rfl|ne
      · exact ⟨∅,by simp [partitionOf,hr]⟩
      refine ⟨{X},?_,by simp [small.le],by simp,by simp [short,small.ne,small]⟩
      exact ⟨by simpa,by simp,by simp⟩
    obtain ⟨A,sub,eq⟩ := exists_subset_card_eq (le_of_not_gt small)
    have ne := card_pos.mp (eq.symm ▸ hr : 0 < A.card)
    have rest := card_sdiff_of_subset sub
    have less : X \ A ⊂ X := ⟨sdiff_subset,fun h => by have := card_le_card h;omega⟩
    obtain ⟨Z,p,b,c,s⟩ := ih _ less
    have d (U) (m : U ∈ Z) : Disjoint A U :=
      disjoint_left.mpr fun _ a u => (mem_sdiff.mp (childSubset p m u)).2 a
    have fresh : A ∉ Z := by
      obtain ⟨i,m⟩ := ne
      exact fun t => disjoint_left.mp (d A t) m m
    refine ⟨insert A Z,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · simpa using And.intro ne p.1
    · intro U u V v diff
      rcases mem_insert.mp u with rfl|u1 <;> rcases mem_insert.mp v with rfl|v1
      · exact (diff rfl).elim
      · exact d V v1
      · exact (d U u1).symm
      · exact p.2.1 u1 v1 diff
    · rw [biUnion_insert,p.2.2,id,union_sdiff_of_subset sub]
    · simpa [eq] using b
    · rw [card_insert_of_notMem fresh,mul_add,mul_one]
      omega
    · rw [sum_insert fresh,short,ite_eq_left eq,zero_add]
      exact s

theorem glue (q : partitionOf univ Q) (hr : 0 < r) :
    ∃ R : Parts n, partitionOf univ R ∧ finer R Q ∧ (∀ U ∈ R, U.card ≤ r) ∧
      r * R.card ≤ n + Q.card * r ∧ ∑ U ∈ R, short r U ≤ Q.card*r := by
  choose Z z using fun X : Block n => chunks hr X
  have sep {X Y : Block n} (x : X ∈ Q) (y : Y ∈ Q) (ne : X ≠ Y)
      {A B} (a : A ∈ Z X) (b : B ∈ Z Y) : Disjoint A B :=
    (q.2.1 x y ne).mono (childSubset (z X).1 a) (childSubset (z Y).1 b)
  have dis : (Q : Set (Block n)).PairwiseDisjoint Z := by
    intro X x Y y ne
    refine disjoint_left.mpr fun U a b => ?_
    obtain ⟨i,h⟩ := (z X).1.1 U a
    exact disjoint_left.mp (sep x y ne a b) h h
  refine ⟨Q.biUnion Z,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro U u
    obtain ⟨X,_,a⟩ := mem_biUnion.mp u
    exact (z X).1.1 U a
  · intro A a B b diff
    obtain ⟨X,x,m⟩ := mem_biUnion.mp a
    obtain ⟨Y,y,t⟩ := mem_biUnion.mp b
    by_cases e : X=Y
    · subst Y
      exact (z X).1.2.1 m t diff
    exact sep x y e m t
  · rw [biUnion_biUnion]
    have u : (fun X => (Z X).biUnion id)=id := funext fun X => (z X).1.2.2
    rw [u,q.2.2]
  · intro U u
    obtain ⟨X,x,a⟩ := mem_biUnion.mp u
    exact ⟨X,x,childSubset (z X).1 a⟩
  · intro U u
    obtain ⟨X,_,a⟩ := mem_biUnion.mp u
    exact (z X).2.1 U a
  · have e : ∑ X ∈ Q, X.card=n := by
      simpa [q.2.2] using (card_biUnion q.2.1).symm
    rw [card_biUnion dis,mul_sum]
    convert sum_le_sum (s:=Q) (fun X _ => (z X).2.2.1) using 1
    simp [sum_add_distrib,e]
  · rw [sum_biUnion dis]
    simpa using sum_le_sum (s:=Q) (fun X _ => (z X).2.2.2.le)

theorem prove_claim_10 : claim_10 := by
  intro n k Q q u v hv
  by_cases zero : k=0
  · subst k
    have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero u)
    subst Q
    exact ⟨∅,q,by simp [finer],by simp,0,by simp [balanced,mul_nonneg hv.le]⟩
  have kp : (0:ℝ) < k := by positivity
  let t := v*n/k
  let r := max 1 ⌊t⌋₊
  have hr : 1 ≤ r := le_max_left _ _
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have tr : t ≤ 2*r := by
    have u : (⌊t⌋₊:ℝ) ≤ r := by exact_mod_cast (le_max_right 1 ⌊t⌋₊)
    linarith [Nat.lt_floor_add_one t]
  obtain ⟨R,p,f,b,c,s⟩ := glue q hr
  refine ⟨R,p,f,?_,r,b,?_⟩
  · have big : (r:ℝ)*R.card ≤ (n:ℝ)+k*r := by
      exact_mod_cast c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ u) _)
    have ub : (n:ℝ) ≤ 2*v⁻¹*k*r := by
      apply le_of_mul_le_mul_left _ hv
      calc
        _ ≤ 2*(r:ℝ)*k := (div_le_iff₀ kp).mp tr
        _ = v*(2*v⁻¹*k*r) := by field_simp
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<r by linarith)
    nlinarith
  rw [sum_filter]
  by_cases one : r=1
  · have z (U) (m : U ∈ R) : U.card=r := by
      have := b U m
      have := card_pos.mpr (p.1 U m)
      omega
    rw [sum_eq_zero (fun U m => by simp [z U m]),Nat.cast_zero]
    positivity
  have eq : r=⌊t⌋₊ := max_eq_right (by unfold r at one;omega)
  have rt : (r:ℝ) ≤ v*n/k := eq.symm ▸ (Nat.floor_le (by unfold t;positivity) : (⌊t⌋₊:ℝ) ≤ t)
  apply le_trans _ ((le_div_iff₀ kp).mp rt)
  have s' := s.trans (Nat.mul_le_mul_right r u)
  rw [mul_comm]
  simp only [short] at s'
  simp only [ne_eq,ite_not]
  exact_mod_cast s'

-- At height exactly one, an edgeless pattern is a boundary case.
-- We bound even the number of labelled injections by h!.
theorem labelLimit (H G : Graph h) :
    (univ.filter (embeds H G)).card ≤ h.factorial := by
  let J := univ.image (fun f : Equiv.Perm (Fin h) => (f : Fin h → Fin h))
  have sub : univ.filter (embeds H G) ⊆ J := by
    intro u m
    have b := Finite.injective_iff_bijective.mp (mem_filter.mp m).2.1
    exact mem_image.mpr ⟨Equiv.ofBijective u b,mem_univ _,rfl⟩
  apply (card_le_card sub).trans
  refine card_image_le.trans ?_
  simp [Fintype.card_perm]

theorem refute_claim_1 : ¬claim_1 := by
  intro t
  let ε := Real.exp (-1/405)
  have height : 5*(↑(3:ℕ):ℝ)^4 * Real.log ε⁻¹=1 := by
    norm_num [ε,Real.log_inv]
  let G : Graph 3 := ⊥
  have le : (copies G G).card ≤ 6 := card_image_le.trans (labelLimit G G)
  have bound := t 3 (by decide) G ε (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by norm_num)) 3 (by decide) G
  rw [height,Nat.ceil_one] at bound
  obtain ⟨R,_,_,no⟩ := bound (by
    have h : ((copies G G).card:ℝ) ≤ 6 := by exact_mod_cast le
    norm_num [tower]
    linarith)
  exact no (SimpleGraph.IsContained.of_le bot_le)

-- This obstruction cannot occur for patterns with an edge at ε ≥ 1/2.
theorem largeTolerance {H : Graph h} (ne : H ≠ ⊥) (G : Graph n)
    {ε : ℝ} (e : 1/2 ≤ ε) :
    ∃ R ⊆ G.edgeFinset, (R.card:ℝ) ≤ ε*n^2 ∧ H.Free (G.deleteEdges ↑R) := by
  refine ⟨G.edgeFinset,le_rfl,?_,?_⟩
  · have b := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin,Nat.choose_two_right] at b
    have c : G.edgeFinset.card*2 ≤ n*n :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp b |>.trans
        (Nat.mul_le_mul_left n (Nat.sub_le _ _))
    have h : (G.edgeFinset.card:ℝ)*2 ≤ (n:ℝ)*n := by exact_mod_cast c
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  rw [SimpleGraph.coe_edgeFinset,SimpleGraph.deleteEdges_edgeSet,sdiff_self]
  exact SimpleGraph.free_bot ne

theorem coverByImages (G : Graph n) (l : h ≤ n) :
    n^h ≤ (copies (⊥ : Graph h) G).card * h^h := by
  let C := copies (⊥ : Graph h) G
  let M := fun z : CopyData n => box fun _ : Fin h => z.1
  have cover : (univ : Finset (Fin h → Fin n)) ⊆ C.biUnion M := by
    intro x _
    have le : (univ.image x).card ≤ h := card_image_le.trans (by simp)
    obtain ⟨T,t,r⟩ := exists_superset_card_eq le (by simpa using l)
    let e : T ≃ Fin h := Fintype.equivFinOfCardEq (by simpa using r)
    let u : Fin h → Fin n := fun i => e.symm i
    have good : embeds (⊥ : Graph h) G u :=
      ⟨Subtype.val_injective.comp e.symm.injective,by simp⟩
    apply mem_biUnion.mpr
    refine ⟨(univ.image u,_),mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,good⟩,rfl⟩,?_⟩
    apply inBox.mpr
    intro i
    let v : T := ⟨x i,t (mem_image_of_mem _ (mem_univ _))⟩
    exact mem_image.mpr ⟨e v,mem_univ _,by simp [u,v]⟩
  have sizes : ∑ z ∈ C, (M z).card = C.card*h^h := by
    rw [←smul_eq_mul,←sum_const]
    refine sum_congr rfl (fun z hz => ?_)
    obtain ⟨u,m,rfl⟩ := mem_image.mp hz
    have j := (mem_filter.mp m).2.1
    simp [M,box,Fintype.card_piFinset,card_image_of_injective _ j]
  simpa [Fintype.card_fun] using (card_le_card cover).trans (card_biUnion_le.trans_eq sizes)

theorem towerEstimate (m : ℕ) : 2^m ≤ tower m := by
  induction m with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower]
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self.trans_le ih)

theorem smallTolerance {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1/2)
    (G : Graph n) (hh : 0 < h)
    (b : ((copies (⊥ : Graph h) G).card:ℝ) ≤
      ((tower ⌈5*(h:ℝ)^4 * Real.log ε⁻¹⌉₊:ℝ))⁻¹ * n^h) :
    (⊥ : Graph h).Free G := by
  intro bad
  have l : h ≤ n := by simpa using SimpleGraph.bot_isContained_iff_card_le.mp bad
  let m := ⌈5*(h:ℝ)^4 * Real.log ε⁻¹⌉₊
  have lm : h*h ≤ m := by
    have ge := Real.log_le_log (by norm_num : (0:ℝ)<2)
      ((le_inv_comm₀ (by norm_num) pos).mpr (by linarith))
    have a : (h:ℝ)^2 ≤ (h:ℝ)^4 :=
      pow_le_pow_right₀ (by exact_mod_cast hh) (by decide)
    have v : (1:ℝ) ≤ 5*Real.log ε⁻¹ := by linarith [Real.log_two_gt_d9]
    have u : (h:ℝ)*(h:ℝ) ≤ (m:ℝ) := calc
      _ ≤ (h:ℝ)^4 := by simpa [sq] using a
      _ ≤ 5*(h:ℝ)^4 * Real.log ε⁻¹ := by
        nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ (h:ℝ)^4 by positivity)]
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast u
  have lim : h^h < tower m := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left Nat.lt_two_pow_self hh.ne')
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) lm).trans (towerEstimate m)
  have p := (show 0 < h^h by positivity).trans lim
  have g := (le_inv_mul_iff₀ (Nat.cast_pos.mpr p : (0:ℝ) < tower m)).mp b
  let N := (copies (⊥ : Graph h) G).card
  have t : tower m*N ≤ n^h := by exact_mod_cast g
  have z : n^h ≤ N*h^h := coverByImages G l
  have ne : 0 < N := Nat.pos_of_mul_pos_right ((pow_pos (hh.trans_le l) h).trans_le z)
  rw [mul_comm] at t
  exact (not_lt.mpr (t.trans z)) (Nat.mul_lt_mul_of_pos_left lim ne)

end Audit.A8325
