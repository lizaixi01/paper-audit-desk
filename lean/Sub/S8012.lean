import Mathlib
import Audit.A3514

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8012

open Audit.A3514 Finset Real
open scoped Classical
variable {m : ℕ}

-- Graph events. A triangle is represented by its set of three vertices.
abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev G (m : ℕ) := Edge m → Bool
abbrev V (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (V m)
def verts (e : Edge m) : V m := {e.val.1,e.val.2}
def edges (A : V m) := univ.filter fun e => verts e ⊆ A
def allT (m : ℕ) := (univ : V m).powersetCard 3

theorem vertsCard (e : Edge m) : (verts e).card = 2 := card_pair e.property.ne

theorem vertsInj : Function.Injective (verts (m:=m)) := by
  rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ h
  change a<b at ab
  change c<d at cd
  change ({a,b} : V m)={c,d} at h
  have ac : a∈({c,d}:V m) := h ▸ (show a∈({a,b}:V m) by simp)
  have bd : b∈({c,d}:V m) := h ▸ (show b∈({a,b}:V m) by simp)
  simp at ac bd
  have x : a=c := by omega
  have y : b=d := by omega
  subst a b
  rfl

theorem edgeMem {e : Edge m} {T : V m} : e∈edges T ↔ verts e ⊆ T := by
  simp [edges]

theorem edgeCard (T : V m) : (edges T).card = T.card.choose 2 := by
  rw [←card_powersetCard]
  apply card_bij (fun e _ => verts e)
  · exact fun e h => mem_powersetCard.mpr ⟨edgeMem.mp h,vertsCard _⟩
  · exact fun _ _ _ _ h => vertsInj h
  · intro A hA
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp card
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨⟨(a,b),h⟩,edgeMem.mpr sub,rfl⟩
    · have e : verts (⟨(b,a),h⟩ : Edge m) = {a,b} := by simp [verts,pair_comm]
      exact ⟨⟨(b,a),h⟩,edgeMem.mpr (by rw [e];exact sub),e⟩

theorem allMem {T : V m} : T∈allT m ↔ T.card = 3 := by simp [allT]

theorem triangle {T : V m} {ω : G m} : T ∈ triSet ω ↔
    T.card = 3 ∧ ∀ e∈edges T, ω e=true := by
  rw [triSet,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨_,h⟩,a⟩
    refine ⟨h,?_⟩
    rintro ⟨⟨i,j⟩,ij⟩ mem
    have b := edgeMem.mp mem
    have good := a i (b (by simp [verts])) j (b (by simp [verts])) ij
    change i<j at ij
    simpa [epresent,ij] using good
  · rintro ⟨h,a⟩
    refine ⟨⟨subset_univ _,h⟩,?_⟩
    intro i hi j hj ij
    rw [epresent,dite_eq_left ij]
    apply a
    rw [edgeMem]
    simp [verts,Finset.insert_subset_iff,hi,hj]

variable {p : ℝ}
noncomputable def prob (p : ℝ) (E : G m → Prop) : ℝ :=
  ∑ ω, if E ω then gWeight p ω else 0

theorem positiveWeight (ω : G m) (hp : 0<p) (h1 : p≤1) : 0 ≤ gWeight p ω := by
  apply prod_nonneg
  intro i _
  split
  · exact hp.le
  · exact sub_nonneg.mpr h1

theorem probLe (hp : 0<p) (h1 : p≤1) {E F : G m → Prop} (h : ∀ ω, E ω → F ω) :
    prob p E ≤ prob p F := by
  refine sum_le_sum (fun ω _ => ?_)
  by_cases e : E ω
  · simp [e,h ω e]
  · by_cases f : F ω <;> simp [e,f,positiveWeight ω hp h1]

theorem probEdges (p : ℝ) (A : Finset (Edge m)) :
    prob p (fun ω => ∀ e∈A, ω e=true) = p^A.card := by
  let f := fun (e : Edge m) (b : Bool) =>
    if b then p else if e∈A then 0 else 1-p
  have one (e) : (∑ b : Bool, f e b) = if e∈A then p else 1 := by
    by_cases h : e∈A <;> simp [f,h]
  have eq (ω : G m) : (if ∀ e∈A, ω e=true then gWeight p ω else 0) =
      ∏ e, f e (ω e) := by
    split
    next h =>
      refine prod_congr rfl (fun e _ => ?_)
      by_cases a : e∈A
      · simp [f,h e a]
      · simp [f,a]
    next h =>
      push Not at h
      obtain ⟨e,he,b⟩ := h
      exact (prod_eq_zero (mem_univ e) (by simp [f,he,b])).symm
  unfold prob
  refine Eq.trans (b := ∑ ω, ∏ e, f e (ω e)) (sum_congr rfl fun ω _ => ?_) ?_
  · convert eq ω using 1;congr 1
  rw [←Fintype.prod_sum f]
  simp_rw [one]
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem swapProb {I : Type} (S : Finset I) (p : ℝ) (h : G m → Prop)
    (f : G m → I → Prop) :
    (∑ i∈S, prob p (fun ω => h ω ∧ f ω i)) =
      ∑ ω, if h ω then ((S.filter (f ω)).card:ℝ)*gWeight p ω else 0 := by
  unfold prob
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases e : h ω
  · simp_rw [e,true_and,ite_true]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  · simp [e]

structure Packed (P : Family m) : Prop where
  three : ∀ T∈P, T.card=3
  pair : ∀ A∈P, ∀ B∈P, A≠B → Disjoint A B

def planted (P : Family m) : Finset (Edge m) := P.biUnion edges

variable {P : Family m}

theorem plantCard (h : Packed P) : (planted P).card=3*P.card := by
  have dis : (P : Set (V m)).PairwiseDisjoint edges := by
    intro A ha B hb ne
    refine disjoint_left.mpr ?_
    intro e u v
    have i : e.val.1 ∈ verts e := by simp [verts]
    exact disjoint_left.mp (h.pair A ha B hb ne) (edgeMem.mp u i) (edgeMem.mp v i)
  unfold planted
  rw [card_biUnion dis]
  have sz (A) (ha : A∈P) : (edges A).card=3 := by rw [edgeCard,h.three A ha];decide
  rw [sum_congr rfl sz,sum_const,smul_eq_mul,mul_comm]

theorem plantProb (p : ℝ) (h : ∀ T∈P, T.card=3) :
    prob p (fun ω => P ⊆ triSet ω) = p^(planted P).card := by
  rw [←probEdges p (planted P)]
  congr 1
  ext ω
  constructor
  · intro sub e he
    obtain ⟨T,hT,mem⟩ := mem_biUnion.mp he
    exact (triangle.mp (sub hT)).2 e mem
  · intro all T hT
    exact triangle.mpr ⟨h T hT,fun e mem => all e (mem_biUnion.mpr ⟨T,hT,mem⟩)⟩

-- Outside the planted packing any new triangle shares at most one
-- edge with it. There are at most 3 |P| m candidates sharing an edge.
theorem overlap {T : V m} (h : Packed P) (hT : T.card=3) (ne : T∉P) :
    ((edges T) ∩ planted P).card ≤ 1 := by
  rw [card_le_one]
  intro e he f hf
  obtain ⟨ein,ep⟩ := mem_inter.mp he
  obtain ⟨fin,fp⟩ := mem_inter.mp hf
  obtain ⟨A,ha,a⟩ := mem_biUnion.mp ep
  obtain ⟨B,hb,b⟩ := mem_biUnion.mp fp
  have sub : verts e ∪ verts f ⊆ T := union_subset (edgeMem.mp ein) (edgeMem.mp fin)
  have lim := card_le_card sub
  by_cases same : A=B
  · subst B
    have not3 : (verts e ∪ verts f).card < 3 := by
      by_contra! bad
      have u := eq_of_subset_of_card_le sub (by omega)
      have v := eq_of_subset_of_card_le (union_subset (edgeMem.mp a) (edgeMem.mp b))
        ((h.three A ha).trans_le bad)
      exact ne ((u.symm.trans v).symm ▸ ha)
    have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=verts e) (s₂:=verts f))
      (by have := vertsCard e;omega)
    have sub' : verts f ⊆ verts e := eq.symm ▸ (subset_union_right (s₁:=verts e) (s₂:=verts f))
    exact vertsInj (eq_of_subset_of_card_le sub' (by rw [vertsCard,vertsCard])).symm
  · have dis := Disjoint.mono (edgeMem.mp a) (edgeMem.mp b) (h.pair _ ha _ hb same)
    rw [card_union_of_disjoint dis,vertsCard,vertsCard] at lim
    omega

def near (P : Family m) : Family m :=
  (planted P).biUnion fun e => univ.image fun i => insert i (verts e)

theorem nearCard (h : Packed P) : (near P).card ≤ 3*P.card*m := by
  unfold near
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (g:=fun _ => m) ?_)
  · rw [sum_const,plantCard h,smul_eq_mul]
  · intro e _
    exact card_image_le.trans (by simp)

theorem far {T : V m} (hT : T.card=3) (notNear : T ∉ near P) :
    Disjoint (edges T) (planted P) := by
  refine disjoint_left.mpr ?_
  intro e mem hp
  have sub := edgeMem.mp mem
  have sz := card_sdiff_add_card_eq_card sub
  rw [vertsCard,hT] at sz
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ verts e).card=1 by omega)
  apply notNear
  refine mem_biUnion.mpr ⟨e,hp,mem_image.mpr ⟨x,mem_univ x,?_⟩⟩
  rw [←singleton_union,←hx,sdiff_union_of_subset sub]

theorem oneTriangle (hp : 0<p) (h1 : p≤1) (h : Packed P)
    {T : V m} (hT : T∈allT m) :
    prob p (fun ω => P ⊆ triSet ω ∧ T∈triSet ω) ≤
      p^(3*P.card) * (p^3+(if T∈near P then p^2 else 0)+(if T∈P then 1 else 0)) := by
  have three := allMem.mp hT
  by_cases a : T∈P
  · have le : prob p (fun ω => P ⊆ triSet ω ∧ T∈triSet ω) ≤
        prob p (fun ω => P ⊆ triSet ω) := probLe hp h1 (fun _ h => h.1)
    rw [plantProb _ h.three,plantCard h] at le
    refine le.trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [ite_eq_left a]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have eq : (fun ω => P ⊆ triSet ω ∧ T∈triSet ω) = (fun ω => insert T P ⊆ triSet ω) := by
    ext ω
    simp [insert_subset_iff,and_comm]
  have triple : ∀ B∈insert T P, B.card=3 := by
    intro B hB
    rcases mem_insert.mp hB with rfl|mem
    · exact three
    · exact h.three _ mem
  rw [eq,plantProb _ triple,ite_eq_right a,add_zero,planted,biUnion_insert]
  have num : (edges T).card=3 := by rw [edgeCard,three];decide
  rw [←planted]
  split
  next b =>
    have lim := card_union_add_card_inter (edges T) (planted P)
    rw [num,plantCard h] at lim
    have ub : 3*P.card+2 ≤ (edges T ∪ planted P).card := by
      have small := overlap h three a
      omega
    refine le_trans (pow_le_pow_of_le_one hp.le h1 ub) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  next b =>
    rw [card_union_of_disjoint (far three b),num,plantCard h,add_comm 3,pow_add,add_zero]

theorem avgBound (hp : 0<p) (h1 : p≤1) (h : Packed P)
    (bound : ((m:ℝ)*p)^3 ≤ P.card) (sparse : m*p^2 ≤ 1) :
    (∑ ω : G m, if P ⊆ triSet ω then (triCount ω:ℝ)*gWeight p ω else 0) ≤
      p^(3*P.card) * (5*P.card) := by
  have full (ω : G m) [d : DecidablePred (fun T => T∈triSet ω)] : ((allT m).filter (fun T => T∈triSet ω)) = triSet ω := by
    ext T
    exact mem_filter.trans ⟨fun h => h.2,fun ht => ⟨allMem.mpr (triangle.mp ht).1,ht⟩⟩
  have e := swapProb (allT m) p (fun ω => P ⊆ triSet ω) (fun ω T => T∈triSet ω)
  simp_rw [full] at e
  unfold triCount
  rw [←e]
  refine (sum_le_sum (fun T ht => oneTriangle hp h1 h ht)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have total : ((allT m).card:ℝ) ≤ (m:ℝ)^3 := by
    simp only [allT,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow m 3
  have few : (((allT m).filter (fun T => T∈near P)).card:ℝ) ≤ 3*P.card*(m:ℝ) := by
    rw [filter_mem_eq_inter]
    exact_mod_cast (card_le_card inter_subset_right).trans (nearCard h)
  have old : (((allT m).filter (fun T => T∈P)).card:ℝ) ≤ P.card := by
    rw [filter_mem_eq_inter]
    exact_mod_cast card_le_card inter_subset_right
  linarith [mul_le_mul_of_nonneg_right total (show 0 ≤ p^3 by positivity),
    mul_le_mul_of_nonneg_right few (sq_nonneg p),
    mul_le_mul_of_nonneg_right sparse (Nat.cast_nonneg P.card)]

-- A packing witnessed on a graph with no more than ten times as many
-- total triangles. The extra count bound controls multiplicity as we
-- extend the packing one triangle at a time.
variable {k : ℕ}
def valid (k : ℕ) (ω : G m) :=
  triCount ω ≤ 10*k ∧ ∃ S : Family m, Packed S ∧ S ⊆ triSet ω ∧ S.card=k

def win (k : ℕ) (P : Family m) (ω : G m) := P ⊆ triSet ω ∧ valid k ω

theorem baseWin (hp : 0<p) (h1 : p≤1) (h : Packed P) (size : P.card=k)
    (pk : 0<k) (bound : ((m:ℝ)*p)^3 ≤ k) (sparse : m*p^2 ≤ 1) :
    p^(3*P.card)/2 ≤ prob p (win k P) := by
  subst k
  let a := 10*(P.card:ℝ)
  let E := fun ω : G m => P ⊆ triSet ω
  have tail (ω : G m) : a*(if E ω then gWeight p ω else 0) ≤
      a*(if win P.card P ω then gWeight p ω else 0) +
      (if E ω then (triCount ω:ℝ)*gWeight p ω else 0) := by
    have pw := positiveWeight ω hp h1
    by_cases e : E ω
    · rw [ite_eq_left e,ite_eq_left e]
      by_cases t : triCount ω ≤ 10*P.card
      · rw [ite_eq_left (show win P.card P ω from ⟨e,t,⟨P,h,e,rfl⟩⟩)]
        exact le_add_of_nonneg_right (by positivity)
      · have ub : a ≤ (triCount ω:ℝ) := by
          unfold a
          exact_mod_cast (not_le.mp t).le
        have bad : ¬ win P.card P ω := fun w => t w.2.1
        rw [ite_eq_right bad,mul_zero,zero_add]
        exact mul_le_mul_of_nonneg_right ub pw
    · have bad : ¬ win P.card P ω := fun w => e w.1
      simp [e,bad]
  have le := sum_le_sum (s:=univ) (fun ω _ => tail ω)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at le
  have eq : (∑ ω : G m, if E ω then gWeight p ω else 0)=p^(3*P.card) := by
    rw [←plantCard h,←plantProb p h.three]
    apply sum_congr rfl
    intro ω _
    unfold E
    congr 1
  rw [eq] at le
  apply le_of_mul_le_mul_left _ (show 0<a by unfold a;positivity)
  unfold prob a E at *
  linarith [avgBound hp h1 h bound sparse]

def freeV (P : Family m) : V m := (P.biUnion id)ᶜ
def extra (P : Family m) := (freeV P).powersetCard 3

theorem packedAdd (h : Packed P) {T : V m} (ht : T∈extra P) :
    Packed (insert T P) ∧ T∉P := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  have dis (A) (ha : A∈P) : Disjoint T A := by
    refine disjoint_left.mpr (fun i hi hi' => ?_)
    exact mem_compl.mp (sub hi) (mem_biUnion.mpr ⟨A,ha,hi'⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl|mem
    · exact card
    · exact h.three _ mem
  · intro A ha B hb ne
    rcases mem_insert.mp ha with rfl|i
    · exact dis _ ((mem_insert.mp hb).resolve_left ne.symm)
    rcases mem_insert.mp hb with rfl|j
    · exact (dis _ i).symm
    · exact h.pair _ i _ j ne
  · intro mem
    have bad := disjoint_self.mp (dis T mem)
    simp [bad] at card

theorem chooseLo {v : ℕ} (hv : 2≤v) :
    ((v:ℝ)-2)^3 ≤ 6*v.choose 3 := by
  have eq : 6*v.choose 3 = (v-2)*((v-1)*v) := by
    rw [show 6=(3:ℕ).factorial by decide,←Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
  have lo : (v-2)^3 ≤ 6*v.choose 3 := by
    rw [eq,show (v-2)^3=(v-2)*((v-2)*(v-2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have le : ((v-2:ℕ):ℝ)^3 ≤ 6*v.choose 3 := by exact_mod_cast lo
  rwa [Nat.cast_sub hv,Nat.cast_ofNat] at le

theorem extraCount (h : Packed P) (big : 12 ≤ m) (part : 6*P.card ≤ m) :
    (m:ℝ)^3 ≤ 384*(extra P).card := by
  have used : (P.biUnion id).card ≤ 3*P.card := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (show ∀ A∈P, (id A).card=3 from h.three),
      sum_const,smul_eq_mul,mul_comm]
  have count : (freeV P).card=m-(P.biUnion id).card := by
    rw [freeV,card_compl,Fintype.card_fin]
  have lo : 2 ≤ (freeV P).card := by omega
  have le : (m:ℝ) ≤ 4*(freeV P).card-8 := by
    rw [le_sub_iff_add_le];exact_mod_cast (by omega : m+8 ≤ 4*(freeV P).card)
  rw [extra,card_powersetCard]
  linarith [chooseLo lo,pow_le_pow_left₀ (Nat.cast_nonneg m) le 3]

theorem extension (hp : 0<p) (h1 : p≤1) (P : Family m) (k : ℕ) :
    (∑ T∈extra P, prob p (win k (insert T P))) ≤ 10*k*prob p (win k P) := by
  have eq (T) : win k (insert T P) = fun ω => win k P ω ∧ T∈triSet ω := by
    ext ω
    simp only [win,insert_subset_iff]
    tauto
  simp_rw [eq]
  rw [swapProb]
  unfold prob
  rw [mul_sum]
  refine sum_le_sum (fun ω _ => ?_)
  split
  next h =>
    apply mul_le_mul_of_nonneg_right _ (positiveWeight ω hp h1)
    norm_cast
    apply le_trans _ h.2.1
    have sub [d : DecidablePred (fun T => T∈triSet ω)] :
        ((extra P).filter (fun T => T∈triSet ω)) ⊆ triSet ω :=
      fun _ hi => (mem_filter.mp hi).2
    exact card_le_card (@sub (fun _ => Classical.propDecidable _))
  next => simp

theorem winBound (hp : 0<p) (h1 : p≤1) (pk : 0<k)
    (bound : ((m:ℝ)*p)^3 ≤ k) (sparse : m*p^2 ≤ 1) (big : 12 ≤ m)
    (lim : 6*k ≤ m) (low : (k:ℝ) ≤ 2*((m:ℝ)*p)^3) (r : ℕ)
    (h : Packed P) (size : P.card+r=k) :
    (1/7680)^r*(p^(3*P.card)/2) ≤ prob p (win k P) := by
  induction r generalizing P with
  | zero => simpa using baseWin hp h1 h (by omega : P.card=k) pk bound sparse
  | succ r ih =>
    have point (T) (ht : T∈extra P) :
        (1/7680)^r*(p^(3*(P.card+1))/2) ≤ prob p (win k (insert T P)) := by
      obtain ⟨g,ne⟩ := packedAdd h ht
      rw [←card_insert_of_notMem ne]
      exact ih g (by rw [card_insert_of_notMem ne];omega)
    have le := (sum_le_sum point).trans (extension hp h1 P k)
    rw [sum_const,nsmul_eq_mul] at le
    have count := extraCount h big (by omega)
    have small : 10*(k:ℝ)*(1/7680) ≤ (extra P).card*p^3 := by
      linarith [mul_le_mul_of_nonneg_right count (show 0≤p^3 by positivity)]
    apply le_of_mul_le_mul_left _ (show 0<10*(k:ℝ) by positivity)
    apply le_trans _ le
    rw [pow_succ,show 3*(P.card+1)=3*P.card+3 by omega,pow_add]
    linarith [mul_le_mul_of_nonneg_right small
      (show 0≤(1/7680:ℝ)^r*p^(3*P.card) by positivity)]

theorem sparseBound (pm : 0<(m:ℝ)) (pp : (m:ℝ)⁻¹<p) (h1 : p≤1)
    (s : 12*((m:ℝ)*p)^3 ≤ m) :
    ∃ k : ℕ, 2*(m.choose 3:ℝ)*p^3 < k ∧
      exp (-20000*(m:ℝ)^3*p^3) < prob p (valid k (m:=m)) := by
  have hp := (inv_pos.mpr pm).trans pp
  have u : 1<(m:ℝ)*p := by
    rw [←one_div] at pp
    linarith [(div_lt_iff₀ pm).mp pp]
  let L := ((m:ℝ)*p)^3
  let k := ⌊L⌋₊+1
  have hL : 1 ≤ L := one_le_pow₀ u.le
  have pk : 0<k := Nat.succ_pos _
  have bd : L < k := by unfold k;push_cast;exact Nat.lt_floor_add_one _
  have low : (k:ℝ) ≤ 2*L := by
    unfold k
    push_cast
    linarith [Nat.floor_le (show 0≤L by linarith)]
  have big : 12 ≤ m := by
    exact_mod_cast (show (12:ℝ) ≤ m by unfold L at *;linarith)
  have lim : 6*k ≤ m := by
    exact_mod_cast (show 6*(k:ℝ) ≤ m by unfold L at *;linarith)
  have sp : (m:ℝ)*p^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ pm
    have a : ((m:ℝ)*p)^2 ≤ ((m:ℝ)*p)^3 := pow_le_pow_right₀ u.le (by norm_num)
    unfold L at *
    linarith
  have pack : Packed (∅ : Family m) := ⟨by simp,by simp⟩
  have est := winBound hp h1 pk bd.le sp big lim low k pack (by simp)
  have eq : win k (∅ : Family m) = valid k (m:=m) := by ext ω;simp [win]
  rw [eq] at est
  refine ⟨k,lt_of_le_of_lt ?_ bd,lt_of_lt_of_le ?_ est⟩
  · have co := Nat.choose_le_pow_div (α:=ℝ) 3 m
    norm_num [Nat.factorial] at co
    unfold L
    linarith [mul_le_mul_of_nonneg_right co (show 0 ≤ p^3 by positivity),
      show 0 ≤ (m:ℝ)^3*p^3 by positivity]
  · rw [card_empty,mul_zero,pow_zero,one_div,inv_pow,
      ←exp_log (by positivity : (0:ℝ)<7680),←exp_nat_mul,←exp_neg,
      ←exp_log (by positivity : (0:ℝ)<2),one_div,←exp_neg,←exp_add,exp_lt_exp]
    unfold L at *
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : (0:ℝ)<7680))
      (Nat.cast_nonneg k),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem prove_claim_8 : Audit.A3514.claim_8 := by
  refine ⟨20000,by norm_num,?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := exists_nat_gt (144*c^6)
  refine ⟨N,?_⟩
  intro m hn p low hi
  have large := hN.trans_le (Nat.cast_le.mpr hn)
  have pm : 0<(m:ℝ) := lt_trans (by positivity) large
  have hp := (inv_pos.mpr pm).trans low
  have p6 := pow_le_pow_left₀ hp.le hi.le 6
  rw [mul_pow,←rpow_mul_natCast pm.le,
    show (-5:ℝ)/6*(6:ℕ) = -((5:ℕ):ℝ) by norm_num,rpow_neg pm.le,rpow_natCast] at p6
  have sp : 12*((m:ℝ)*p)^3 ≤ m := by
    apply le_of_sq_le_sq _ pm.le
    apply le_trans (b:=144*c^6*(m:ℝ))
    · calc
        _ = 144*(m:ℝ)^6*p^6 := by ring
        _ ≤ 144*(m:ℝ)^6*(c^6*((m:ℝ)^5)⁻¹) :=
          mul_le_mul_of_nonneg_left p6 (by positivity)
        _ = _ := by field_simp
    · linarith [mul_le_mul_of_nonneg_right large.le pm.le]
  have h1 : p≤1 := by
    by_contra! h
    have one : 1 ≤ (m:ℝ) := by exact_mod_cast (Nat.cast_pos.mp pm)
    have u := le_mul_of_one_le_right pm.le h.le
    have r := pow_le_pow_right₀ (one.trans u) (show 1≤3 by decide)
    rw [pow_one] at r
    linarith
  obtain ⟨k,hk,bound⟩ := sparseBound pm low h1 sp
  refine bound.trans_le ?_
  unfold disjointProb
  refine probLe hp h1 (fun ω v => ?_)
  obtain ⟨S,packed,sub,card⟩ := v.2
  exact ⟨S,sub,packed.pair,by rw [card];exact hk.le⟩

theorem cliqueSize (pm : 0<(m:ℝ)) (pp : (m:ℝ)⁻¹<p)
    (nontriv : ¬ ((m.choose 3:ℝ) ≤ 2*m.choose 3*p^3)) :
    ∃ k : ℕ, k ≤ m ∧ (k:ℝ) ≤ 5*(m:ℝ)*p ∧
      2*(m.choose 3:ℝ)*p^3 < (k.choose 3:ℝ) := by
  have hp := (inv_pos.mpr pm).trans pp
  have x : 1<(m:ℝ)*p := by
    rw [←one_div] at pp
    linarith [(div_lt_iff₀ pm).mp pp]
  let k := ⌈4*(m:ℝ)*p⌉₊
  have lo : 4*(m:ℝ)*p ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) ≤ 5*(m:ℝ)*p := by
    have a : (k:ℝ) < 4*(m:ℝ)*p+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rcases le_total m k with h|h
  · exact ⟨m,le_rfl,(Nat.cast_le.mpr h).trans hi,lt_of_not_ge nontriv⟩
  refine ⟨k,h,hi,?_⟩
  have l : 2≤k := by exact_mod_cast (show (2:ℝ)≤k by linarith)
  have co := Nat.choose_le_pow_div (α:=ℝ) 3 m
  norm_num [Nat.factorial] at co
  have est := pow_le_pow_left₀ (by positivity : 0≤2*(m:ℝ)*p)
    (show 2*(m:ℝ)*p ≤ (k:ℝ)-2 by linarith) 3
  linarith [chooseLo l,mul_le_mul_of_nonneg_right co (show 0≤p^3 by positivity),
    show 0<(m:ℝ)^3*p^3 by positivity]

theorem cliqueBound (pm : 0<(m:ℝ)) (pp : (m:ℝ)⁻¹<p) (h1 : p≤1)
    (dense : (m:ℝ)<12*((m:ℝ)*p)^3) (hk : (k:ℝ) ≤ 5*(m:ℝ)*p) :
    exp (-20000*(m:ℝ)^3*p^3) < p^(k.choose 2) := by
  have hp := (inv_pos.mpr pm).trans pp
  have lp : -log p ≤ 36*(m:ℝ)*p := by
    have u := log_lt_log (inv_pos.mpr pm) pp
    rw [log_inv] at u
    have v : log m ≤ log ((12*(m:ℝ)*p)^3) := log_le_log pm (by
      linarith [show 0 < (m:ℝ)^3*p^3 by positivity])
    rw [log_pow] at v
    push_cast at v
    linarith [log_le_sub_one_of_pos (show 0 < 12*(m:ℝ)*p by positivity)]
  have c : (k.choose 2:ℝ) ≤ (5*(m:ℝ)*p)^2 :=
    le_trans (by exact_mod_cast Nat.choose_le_pow k 2 : (k.choose 2:ℝ) ≤ (k:ℝ)^2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _)
  rw [←exp_log hp,←exp_nat_mul (log p) (k.choose 2),exp_log hp,exp_lt_exp]
  linarith [mul_le_mul c lp (neg_nonneg.mpr (log_nonpos hp.le h1)) (sq_nonneg _),
    show 0<(m:ℝ)^3*p^3 by positivity]

theorem prove_claim_2 : Audit.A3514.claim_2 := by
  refine ⟨20000,by norm_num,?_⟩
  intro m hm p hp h1 pp nontriv
  have pm : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have repr (t : ℝ) : triProbGT m p t = prob p (fun ω : G m => t < (triCount ω:ℝ)) := by
    apply sum_congr rfl
    intro ω _
    congr 1
  rw [repr]
  rcases le_or_gt (12*((m:ℝ)*p)^3) (m:ℝ) with sp|dense
  · obtain ⟨k,hk,bd⟩ := sparseBound pm pp h1 sp
    refine bd.trans_le (probLe hp h1 ?_)
    intro ω v
    obtain ⟨S,_,sub,card⟩ := v.2
    refine hk.trans_le (Nat.cast_le.mpr ?_)
    rw [←card]
    exact card_le_card sub
  obtain ⟨k,km,small,count⟩ := cliqueSize pm pp nontriv
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show k ≤ (univ : V m).card by simpa using km)
  have bound := cliqueBound pm pp h1 dense small
  rw [←ha,←edgeCard,←probEdges p (edges A)] at bound
  refine bound.trans_le (probLe hp h1 ?_)
  intro ω all
  have sub : A.powersetCard 3 ⊆ triSet ω := by
    intro T ht
    obtain ⟨inc,three⟩ := mem_powersetCard.mp ht
    exact triangle.mpr ⟨three,fun e mem => all e (edgeMem.mpr ((edgeMem.mp mem).trans inc))⟩
  refine count.trans_le (Nat.cast_le.mpr ?_)
  rw [←ha,←card_powersetCard]
  exact card_le_card sub

end Sub.S8012
