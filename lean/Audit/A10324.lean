import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10324

open Finset Filter
open scoped Classical Topology
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

noncomputable def links (G : Graph n) (i : Fin n) := univ.filter (G.Adj i)
noncomputable def deg (G : Graph n) (i : Fin n) : ℝ := (links G i).card
noncomputable def total (G : Graph n) : ℝ := ∑ i, deg G i
noncomputable def average (G : Graph n) : ℝ := total G / n

-- Rayleigh characterization of the top adjacency eigenvalue.
-- A nonnegative symmetric adjacency matrix allows nonnegative vectors,
-- scaled to maximum coordinate one.
noncomputable def act (G : Graph n) (v : Vec n) (i : Fin n) := ∑ j ∈ links G i, v j
noncomputable def mass (v : Vec n) : ℝ := ∑ i, v i ^ 2
noncomputable def formA (G : Graph n) (v : Vec n) : ℝ := ∑ i, v i * act G v i
noncomputable def rq (G : Graph n) (v : Vec n) : ℝ := formA G v / mass v
def unitBox (n : ℕ) : Set (Vec n) := {v | (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ ∃ i, v i = 1}
noncomputable def radius (G : Graph n) : ℝ := sSup (rq G '' unitBox n)

structure Principal (G : Graph n) (v : Vec n) (x : Fin n) : Prop where
  pos : ∀ i, 0 < v i
  le : ∀ i, v i ≤ 1
  peak : v x=1
  eqn : ∀ i, act G v i = radius G * v i

noncomputable def score (G : Graph n) := radius G - average G
def irregular (G : Graph n) :=
  G.Connected ∧ ∀ H : Graph n, H.Connected → score H ≤ score G

-- Make z a universal vertex and induce a complete graph on S.
def sampleGraph (S : Finset (Fin n)) (z : Fin n) : Graph n where
  Adj x y := x≠y ∧ (x=z ∨ y=z ∨ x ∈ S ∧ y ∈ S)
  symm := by constructor;intros;grind
  loopless := by constructor;simp

-- Stanley's equality includes a complete component of size one
-- when there are no edges.

-- Finite simple graph forbidden-minor characterizations. Branch
-- sets are disjoint, connected and nonempty. Extra edges are allowed.
def modelOf {V : Type} (H : SimpleGraph V) (G : Graph n) :=
  ∃ U : V → Set (Fin n), Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ i, (G.induce (U i)).Connected) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ U i, ∃ y ∈ U j, G.Adj x y

def planar (G : Graph n) :=
  ¬modelOf (⊤ : Graph 5) G ∧ ¬modelOf (completeBipartiteGraph (Fin 3) (Fin 3)) G
def bestIn (P : Graph n → Prop) (G : Graph n) :=
  P G ∧ ∀ H, P H → radius H ≤ radius G

noncomputable def big (v : Vec n) (ε : ℝ) := univ.filter fun i => ε < v i
noncomputable def little (v : Vec n) (ε : ℝ) := univ \ big v ε

-- [REPAIR] TYPO_FIX: L418 partitions vertices, not real numbers;
-- L420 takes the complement in V(G) and L442 sums over vertices z.
-- The positive tolerance is fixed first (L415), with no upper bound.
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x →
      (∑ i ∈ big v ε, v i) ≤ ε*Real.sqrt (2*(n:ℝ)-4)+18/ε ∧
      (∑ i ∈ little v ε, v i) ≤ (1+3*ε)*Real.sqrt (2*(n:ℝ)-4)

-- [REPAIR] TYPO_FIX: the parentheses missing from L765 are supplied
-- by the proof itself at L776 and L784. The entire difference is summed.
def claim_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∀ v x, Principal G v x →
      (∑ y ∈ links G x, (deg G y-radius G*v y)) / deg G x ∈ Set.Icc 0 (C*Real.sqrt n)

variable {G : Graph n} {v : Vec n} {x i j : Fin n}

theorem linkedIff : j ∈ links G i ↔ G.Adj i j := by simp [links]

theorem massPositive (h : v ∈ unitBox n) : 0 < mass v := by
  obtain ⟨i,hi⟩ := h.2
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,by rw [hi];norm_num⟩

theorem radiusPeak (G : Graph n) (n0 : 0 < n) :
    ∃ v ∈ unitBox n, rq G v = radius G ∧ ∀ w ∈ unitBox n, rq G w ≤ radius G := by
  have cp : IsCompact (unitBox n) := by
    have e : unitBox n = Set.Icc (0:Vec n) 1 ∩ ⋃ i : Fin n, {v : Vec n | v i=1} := by
      ext v
      simp [unitBox,Set.mem_Icc,Pi.le_def,forall_and]
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite
      (fun i => isClosed_eq (continuous_apply i) continuous_const))
  have cv : ContinuousOn (rq G) (unitBox n) := by
    have num : Continuous (formA G) := continuous_finsetSum univ
      (f:=fun i (w : Vec n) => w i * act G w i) (fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum (links G i)
          (f:=fun j (w : Vec n) => w j) (fun j _ => continuous_apply j)))
    have den : Continuous (mass (n:=n)) := continuous_finsetSum univ
      (f:=fun i (w : Vec n) => w i ^ 2) (fun i _ => (continuous_apply i).pow 2)
    exact num.continuousOn.div den.continuousOn (fun _ h => (massPositive h).ne')
  have ne : (unitBox n).Nonempty := by
    exact ⟨fun _ => 1,fun _ => ⟨zero_le_one,le_rfl⟩,⟨0,n0⟩,rfl⟩
  obtain ⟨v,b,max⟩ := cp.exists_isMaxOn ne cv
  have best : IsGreatest (rq G '' unitBox n) (rq G v) :=
    ⟨⟨v,b,rfl⟩,by rintro _ ⟨w,m,rfl⟩;exact max m⟩
  exact ⟨v,b,best.csSup_eq.symm,fun w m => (max m).trans_eq best.csSup_eq.symm⟩

theorem radiusNonneg (G : Graph n) (n0 : 0 < n) : 0 ≤ radius G := by
  obtain ⟨v,b,e,_⟩ := radiusPeak G n0
  rw [←e]
  exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg (b.1 i).1
    (sum_nonneg (fun j _ => (b.1 j).1)))) (massPositive b).le

theorem testVector (G : Graph n) (v : Vec n) : formA G v ≤ radius G * mass v := by
  by_cases zero : ∀ i, v i=0
  · simp [formA,mass,zero]
  push Not at zero
  obtain ⟨z,hz⟩ := zero
  obtain ⟨x,_,peak⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => |v i|)
    ⟨z,mem_univ z⟩
  let c := |v x|
  have pos : 0 < c := (abs_pos.mpr hz).trans_le (peak z (mem_univ _))
  let w := fun i => |v i| / c
  have box : w ∈ unitBox n := by
    refine ⟨fun i => ⟨div_nonneg (abs_nonneg _) pos.le,(div_le_one pos).mpr
      (peak i (mem_univ _))⟩,x,div_self pos.ne'⟩
  obtain ⟨_,_,_,best⟩ := radiusPeak G (Nat.pos_of_ne_zero (by intro h;have := z.isLt;omega))
  have b := (div_le_iff₀ (massPositive box)).mp (best w box)
  have massEq : mass w = mass v / c^2 := by simp [mass,w,div_pow,sum_div]
  have le : formA G v / c^2 ≤ formA G w := by
    unfold formA act
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,mul_sum,sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [show w i*w j = |v i*v j|/c^2 by rw [abs_mul];unfold w;ring]
    exact div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg c)
  rw [massEq,← mul_div_assoc] at b
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < c^2)).mp (le.trans b)

def vary (v : Vec n) (i : Fin n) (t : ℝ) : Vec n :=
  fun j => v j + if j=i then t else 0

theorem varyMass (v : Vec n) (i : Fin n) (t : ℝ) :
    mass (vary v i t) = mass v + (2*t*v i+t^2) := by
  have e (j : Fin n) : (vary v i t j)^2 =
      v j ^ 2 + if j=i then 2*t*v i+t^2 else 0 := by
    by_cases eq : j=i
    · subst j;simp [vary];ring
    simp [vary,eq]
  simp [mass,e,sum_add_distrib]

theorem varyAct (G : Graph n) (v : Vec n) (i j : Fin n) (t : ℝ) :
    act G (vary v i t) j=act G v j+if G.Adj i j then t else 0 := by
  simp [act,vary,sum_add_distrib,linkedIff,SimpleGraph.adj_comm]

theorem varyForm (G : Graph n) (v : Vec n) (i : Fin n) (t : ℝ) :
    formA G (vary v i t)=formA G v+2*t*act G v i := by
  have e (j : Fin n) :
      vary v i t j * act G (vary v i t) j =
      v j * act G v j + (if j=i then t*act G v i else 0) +
      (if G.Adj i j then t*v j else 0) := by
    rw [varyAct,vary]
    by_cases eq : j=i
    · subst j;simp [add_mul]
    by_cases h : G.Adj i j <;> simp [eq,h];ring
  have s : (∑ j, if G.Adj i j then t*v j else 0) = t*act G v i := by
    rw [←sum_filter,act,mul_sum]
    rfl
  simp only [formA,e,sum_add_distrib,s,sum_ite_eq',mem_univ,ite_true]
  ring

-- Restrict the quadratic inequality to an arbitrary coordinate line
-- through a maximizer. The linear term must vanish.
theorem perronEquation (h : v ∈ unitBox n) (max : rq G v=radius G) (i : Fin n) :
    act G v i = radius G * v i := by
  have pos := radiusNonneg G (show 0 < n by have := i.isLt;omega)
  have eq := (div_eq_iff (massPositive h).ne').mp max
  have step (t : ℝ) : 2*t*(act G v i - radius G * v i) ≤ radius G*t^2 := by
    have z := testVector G (vary v i t)
    rw [varyMass,varyForm,eq] at z
    linarith
  let d := act G v i - radius G * v i
  have z : 2*(d/(radius G+1))*d ≤ radius G*(d/(radius G+1))^2 := step _
  have p : 0 < radius G + 1 := by linarith
  field_simp at z
  by_contra ne
  have h₀ : 0 < d^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  nlinarith [mul_nonneg pos h₀.le]

theorem peakExists (G : Graph n) (n0 : 0 < n) :
    ∃ v ∈ unitBox n, ∀ i, act G v i = radius G*v i := by
  obtain ⟨v,h,e,_⟩ := radiusPeak G n0
  exact ⟨v,h,perronEquation h e⟩

theorem principalExists (c : G.Connected) : ∃ v x, Principal G v x := by
  have n0 : 0 < n := Fin.pos_iff_nonempty.mpr c.nonempty
  obtain ⟨v,h,e⟩ := peakExists G n0
  obtain ⟨x,hx⟩ := h.2
  refine ⟨v,x,?_,fun _ => (h.1 _).2,hx,e⟩
  intro i
  obtain ⟨w⟩ := c.preconnected i x
  clear c
  induction w with
  | nil => rw [hx];exact one_pos
  | @cons i j k adj w ih =>
    have pos : 0 < act G v i :=
      sum_pos' (fun u _ => (h.1 u).1) ⟨j,linkedIff.mpr adj,ih hx⟩
    rw [e] at pos
    exact pos_of_mul_pos_right pos (radiusNonneg G n0)

theorem sumAct (G : Graph n) (v : Vec n) :
    (∑ i, act G v i)=∑ i, deg G i * v i := by
  unfold act
  simp only [links,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [deg,links,←nsmul_eq_mul,←sum_const,sum_filter]
  exact sum_congr rfl fun i _ => by rw [G.adj_comm]

theorem actBound (G : Graph n) (l : ∀ i, v i ≤ 1) (i : Fin n) : act G v i ≤ deg G i := by
  calc
    _ ≤ ∑ _ ∈ links G i, (1:ℝ) := sum_le_sum fun j _ => l j
    _ = _ := by simp [deg]

theorem twoSteps {G : Graph n} {v : Vec n} {x : Fin n}
    (e : ∀ i, act G v i = radius G * v i) (p : v x=1) :
    (∑ i ∈ links G x, act G v i) = radius G^2 := by
  simp only [e,←mul_sum]
  rw [←show act G v x=∑ i ∈ links G x, v i from rfl,e,p,mul_one,pow_two]

theorem squareBound (G : Graph n) (v : Vec n) (x : Fin n)
    (p : v x=1) (e : ∀ i, act G v i = radius G * v i) (h : ∀ i, 0 ≤ v i) :
    radius G^2 ≤ ∑ i, deg G i * v i := by
  rw [←twoSteps e p,←sumAct]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    sum_nonneg fun _ _ => h _

-- A uniform lower bound on the coordinates forces a stronger
-- upper bound on the irregularity than its extremal value.
theorem noSmallEntry (h : Principal G v x) (lower : ∀ i, 1/4 ≤ v i) :
    score G ≤ 3*(n:ℝ)/16 := by
  have n0 : 0 < n := by have := x.isLt;omega
  have r := radiusNonneg G n0
  have bound (i : Fin n) :
      radius G * (1-v i) ≤ 4*(deg G i-deg G i*v i) := by
    have l : radius G ≤ 4*deg G i := by
      have u := actBound G h.le i
      rw [h.eqn] at u
      nlinarith [mul_le_mul_of_nonneg_left (lower i) r]
    nlinarith [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (h.le i))]
  have w := sum_le_sum (s:=univ) (fun i _ => bound i)
  have tv : radius G * (∑ i, v i) = ∑ i, deg G i * v i := by
    rw [←sumAct,mul_sum]
    exact sum_congr rfl fun i _ => (h.eqn i).symm
  rw [←mul_sum,←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,tv] at w
  have sq := squareBound G v x h.peak h.eqn (fun _ => (h.pos _).le)
  rw [score,average,sub_le_comm]
  apply (le_div_iff₀ (Nat.cast_pos.mpr n0)).mpr
  unfold total
  nlinarith [sq_nonneg (2*radius G - n)]

theorem lightEdge (h : Principal G v x) (c : G.Connected) (hn : 2 ≤ n)
    (large : 3*(n:ℝ)/16 < score G) : ∃ i j, G.Adj i j ∧ v i*v j < 1/4 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  by_contra! no
  apply large.not_ge
  apply noSmallEntry h
  intro i
  obtain ⟨j,hj⟩ := c.preconnected.exists_adj_of_nontrivial i
  exact (no i j hj).trans (mul_le_of_le_one_right (h.pos i).le (h.le j))

-- A test vector on a k-clique gives a radius of at least k-1.
noncomputable def flagV (S : Finset (Fin n)) : Vec n := fun i => if i ∈ S then 1 else 0

theorem cliqueBound (G : Graph n) (S : Finset (Fin n))
    (ne : S.Nonempty) (cl : ∀ i ∈ S, ∀ j ∈ S, i≠j → G.Adj i j) :
    (S.card:ℝ)-1 ≤ radius G := by
  have e (i) (hi : i ∈ S) : act G (flagV S) i = (S.card:ℝ)-1 := by
    have p : (links G i).filter (· ∈ S) = S.erase i := by
      ext j
      rw [mem_filter,mem_erase,linkedIff]
      exact ⟨fun w => ⟨w.1.ne.symm,w.2⟩,fun w => ⟨cl i hi j w.2 w.1.symm,w.2⟩⟩
    rw [act]
    simp only [flagV,←sum_filter,p,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ne),Nat.cast_one]
  have massS : mass (flagV S) = S.card := by
    simp [mass,flagV,ite_pow]
  have form : formA G (flagV S) = (S.card:ℝ)*(S.card-1:ℝ) := by
    unfold formA
    rw [show (∑ i, flagV S i * act G (flagV S) i)=∑ i ∈ S, act G (flagV S) i by
      simp only [flagV,ite_mul,one_mul,zero_mul,← sum_filter]
      simp]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  have le := testVector G (flagV S)
  rw [form,massS,mul_comm] at le
  exact le_of_mul_le_mul_right le (by exact_mod_cast card_pos.mpr ne)

theorem sampleConnected (S : Finset (Fin n)) (z : Fin n) :
    (sampleGraph S z).Connected := by
  have link (i : Fin n) : (sampleGraph S z).Reachable i z := by
    by_cases e : i=z
    · rw [e]
    exact SimpleGraph.Adj.reachable (G:=sampleGraph S z) ⟨e,Or.inr (Or.inl rfl)⟩
  have : Nonempty (Fin n) := ⟨z⟩
  exact ⟨fun i j => (link i).trans (link j).symm⟩

-- Change the neighbourhood of one vertex, keeping all other edges.
def modifyG (G : Graph n) (z : Fin n) (S : Finset (Fin n)) : Graph n where
  Adj i j := i≠j ∧ (if i=z then j ∈ S else if j=z then i ∈ S else G.Adj i j)
  symm := by
    constructor
    rintro x y ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    split_ifs at h ⊢ <;> first | assumption | exact SimpleGraph.Adj.symm h | grind
  loopless := by constructor;simp

theorem pivotLinks (G : Graph n) {S : Finset (Fin n)} (h : x ∉ S) :
    links (modifyG G x S) x=S := by
  ext i
  rw [linkedIff]
  simp [modifyG]
  exact fun y e => h (e.symm ▸ y)

theorem rowEdit (G : Graph n) (S : Finset (Fin n)) (v : Vec n) (ne : i≠x) :
    act (modifyG G x S) v i = act G v i +
      (if i ∈ S then v x else 0) - (if i ∈ links G x then v x else 0) := by
  let B := modifyG G x S
  have e (j : Fin n) :
      (if B.Adj i j then v j else 0) = (if G.Adj i j then v j else 0) +
      (if j=x then (if i ∈ S then v x else 0) - (if i ∈ links G x then v x else 0) else 0) := by
    by_cases a : j=x
    · subst j
      simp only [B,modifyG,ite_true,ite_eq_right ne,and_iff_right ne,linkedIff,G.adj_comm i x]
      ring
    have eq : B.Adj i j ↔ G.Adj i j := by
      simp only [B,modifyG,ne,a,ite_false]
      exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
    simp [eq,a]
  simp only [act,links,sum_filter]
  have R := sum_congr (s₁:=univ) rfl (fun j _ => e j)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),←add_sub_assoc] at R
  exact R

theorem formEdit {S : Finset (Fin n)} (h : x ∉ S) (G : Graph n) (v : Vec n) :
    formA (modifyG G x S) v = formA G v + 2*v x*((∑ i ∈ S, v i) - act G v x) := by
  let Δ := (∑ i ∈ S, v i) - act G v x
  have e (i : Fin n) : v i * act (modifyG G x S) v i = v i * act G v i +
      (if i=x then v x*Δ else 0) +
      ((if i ∈ S then v x*v i else 0) - (if i ∈ links G x then v x*v i else 0)) := by
    by_cases eq : i=x
    · subst i
      rw [show act (modifyG G x S) v x=∑ i ∈ S, v i by rw [act,pivotLinks G h]]
      simp [h,Δ,linkedIff]
      ring
    rw [rowEdit G S v eq,ite_eq_right eq]
    split_ifs <;> ring
  have s (W : Finset (Fin n)) : (∑ i, if i ∈ W then v x*v i else 0) = v x * ∑ i ∈ W, v i := by
    rw [←sum_filter,mul_sum]
    simp
  unfold formA
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,sum_add_distrib,sum_sub_distrib,s,s,
    sum_ite_eq',ite_eq_left (mem_univ _)]
  unfold Δ act
  ring

theorem totalEdit {S : Finset (Fin n)} (h : x ∉ S) (G : Graph n) :
    total (modifyG G x S) = total G + 2*((S.card:ℝ)-deg G x) := by
  simpa [total,formA,act,deg] using formEdit h G (fun _ => 1)

theorem eigenForm (G : Graph n) (v : Vec n) (e : ∀ i, act G v i=radius G*v i) :
    formA G v=radius G*mass v := by
  rw [formA,mass,mul_sum]
  exact sum_congr rfl fun i _ => by rw [e];ring

theorem proBox (p : Principal G v x) : v ∈ unitBox n :=
  ⟨fun i => ⟨(p.pos i).le,p.le i⟩,x,p.peak⟩

theorem optimum (m : irregular G) {H : Graph n} (conn : H.Connected) (w : Vec n) :
    formA H w ≤ (radius G+(total H-total G)/n)*mass w := by
  have b := m.2 H conn
  unfold score average at b
  apply (testVector H w).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [sub_div]
  linarith

theorem connectedByLinks (c : G.Connected) (H : Graph n)
    (h : ∀ {u v}, G.Adj u v → H.Reachable u v) : H.Connected := by
  have := c.nonempty
  constructor
  intro u v
  obtain ⟨w⟩ := c.preconnected u v
  induction w with
  | nil => exact .rfl
  | cons e _ ih => exact (h e).trans ih

-- Pick the last departure from i on a walk to x. Replacing
-- that edge by ix keeps the graph connected.
theorem nearHub (c : G.Connected) (ne : i ≠ x) :
    ∃ j, G.Adj i j ∧ (modifyG G i ∅).Reachable j x := by
  let F := modifyG G i ∅
  by_contra! no
  have cut (u : Fin n) (w : G.Walk u x) : u≠i ∧ F.Reachable u x := by
    induction w with
    | nil => exact ⟨ne.symm,.rfl⟩
    | @cons a b d e w ih =>
      obtain ⟨k,h⟩ := ih ne no
      have z : a≠i := by intro eq;subst a;exact no b e h
      have link : F.Adj a b := ⟨e.ne,by simp [z,k,e]⟩
      exact ⟨z,link.reachable.trans h⟩
  exact (cut i (c.preconnected i x).some).1 rfl

theorem switchConn (c : G.Connected) (ne : i ≠ x) (_ij : G.Adj i j)
    (safe : (modifyG G i ∅).Reachable j x) :
    (modifyG G i (insert x ((links G i).erase j))).Connected := by
  let H := modifyG G i (insert x ((links G i).erase j))
  have sub : modifyG G i ∅ ≤ H := by
    intro a b h
    simp only [H,modifyG,notMem_empty,mem_insert,mem_erase] at h ⊢
    split_ifs at * <;> grind
  have ix : H.Adj i x := ⟨ne,by simp⟩
  have around (z) (e : G.Adj i z) : H.Reachable i z := by
    by_cases eq : z=j
    · subst z
      exact ix.reachable.trans (safe.mono sub).symm
    have a : H.Adj i z := ⟨e.ne,by simp [eq,linkedIff,e]⟩
    exact a.reachable
  apply connectedByLinks c
  intro a b e
  by_cases l : a=i
  · subst a;exact around _ e
  by_cases r : b=i
  · subst b;exact (around _ e.symm).symm
  have q : H.Adj a b := ⟨e.ne,by simp [l,r,e]⟩
  exact q.reachable

theorem universal (m : irregular G) (p : Principal G v x) (ne : i≠x) : G.Adj i x := by
  by_contra no
  obtain ⟨j,hj,safe⟩ := nearHub m.1 ne
  let S := insert x ((links G i).erase j)
  let H := modifyG G i S
  have conn : H.Connected := switchConn m.1 ne hj safe
  have n : x ∉ links G i := mt linkedIff.mp no
  have fresh : i ∉ S := by simp [S,ne,linkedIff]
  have hmem := linkedIff.mpr hj
  have hx : x ∉ (links G i).erase j := fun h => n (mem_of_mem_erase h)
  have card : S.card=(links G i).card := by
    rw [show S=insert x ((links G i).erase j) from rfl,card_insert_of_notMem hx,
      card_erase_add_one hmem]
  have same : total H=total G := by
    rw [totalEdit fresh G,card,deg,sub_self,mul_zero,add_zero]
  have add : formA G v ≤ formA H v := by
    rw [formEdit fresh G v]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by have := p.pos i;positivity)
    unfold S act
    rw [sum_insert hx,←add_sum_erase _ v hmem,p.peak]
    linarith [p.le j]
  have hi : radius H ≤ radius G := by
    have u := m.2 H conn
    rwa [score,score,average,average,same,sub_le_sub_iff_right] at u
  have lo : radius G ≤ rq H v := by
    rw [rq,le_div_iff₀ (massPositive (proBox p)),←eigenForm _ _ p.eqn]
    exact add
  have eq := le_antisymm hi ((le_div_iff₀ (massPositive (proBox p))).mp lo |>.trans
    (testVector H v) |> fun z => le_of_mul_le_mul_right z (massPositive (proBox p)))
  have best : rq H v = radius H := le_antisymm
    ((div_le_iff₀ (massPositive (proBox p))).mpr (testVector H v)) (eq.le.trans lo)
  have step := perronEquation (proBox p) best x
  have sub : x ∈ S := mem_insert_self _ _
  rw [eq,rowEdit G S v ne.symm,ite_eq_left sub,ite_eq_right n,p.eqn] at step
  linarith [p.pos i]

theorem allBut (m : irregular G) (p : Principal G v x) :
    links G x=univ.erase x := by
  ext j
  rw [linkedIff,mem_erase]
  exact ⟨fun e => ⟨e.ne.symm,mem_univ _⟩,fun h => (universal m p h.1).symm⟩

theorem hubDegree (m : irregular G) (p : Principal G v x) :
    deg G x=(n:ℝ)-1 := by
  rw [deg,allBut m p,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by have := x.isLt;omega),Nat.cast_one]

theorem sharpCost (S : Finset (Fin n)) (z : Fin n) (hz : z ∈ S) :
    total (sampleGraph S z) ≤ (S.card:ℝ)^2 - 3*S.card + 2*n := by
  let H := sampleGraph S z
  have bd (i : Fin n) : deg H i ≤ ((if i=z then (n:ℝ)-S.card else 0)
      + (if i ∈ S then (S.card:ℝ)-2 else 0))+1 := by
    have eq : (univ : Finset (Fin n)).card=n := card_univ.trans (Fintype.card_fin _)
    by_cases hub : i=z
    · subst i
      have hi : links H z ⊆ univ.erase z :=
        fun j g => mem_erase.mpr ⟨(linkedIff.mp g).ne.symm,mem_univ _⟩
      have u := card_le_card hi
      rw [card_erase_of_mem (mem_univ _),eq] at u
      rw [ite_eq_left rfl,ite_eq_left hz]
      change ((links H z).card:ℝ) ≤ _
      have : ((links H z).card:ℝ)+1 ≤ n := by exact_mod_cast
        (show (links H z).card+1 ≤ n by have := z.isLt;omega)
      linarith
    rw [ite_eq_right hub,zero_add]
    by_cases hn : i ∈ S
    · have hi : links H i ⊆ S.erase i := by
        intro j g
        have a := linkedIff.mp g
        refine mem_erase.mpr ⟨a.ne.symm,?_⟩
        rcases a.2 with e|e|e
        · contradiction
        · rwa [e]
        exact e.2
      have u := card_le_card hi
      rw [card_erase_of_mem hn] at u
      have e := card_pos.mpr (show S.Nonempty from ⟨i,hn⟩)
      have : deg H i + 1 ≤ S.card := by
        unfold deg
        exact_mod_cast (show (links H i).card+1 ≤ S.card by omega)
      rw [ite_eq_left hn];linarith
    have hi : links H i ⊆ {z} := by
      intro j g
      rcases (linkedIff.mp g).2 with e|e|e
      · contradiction
      · exact mem_singleton.mpr e
      exact (hn e.1).elim
    rw [ite_eq_right hn,zero_add,deg]
    exact_mod_cast (card_le_card hi).trans_eq (card_singleton _)
  apply (sum_le_sum (s:=univ) fun i _ => bd i).trans
  simp [sum_add_distrib]
  linarith [sq (S.card:ℝ)]

theorem sharpScore (hn : 2 ≤ n) (m : irregular G) :
    (n:ℝ)/4-3/2 ≤ score G := by
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n)))
    (show n/2+1 ≤ univ.card by rw [card_univ,Fintype.card_fin];omega)
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := ne
  have lo := cliqueBound (sampleGraph S z) S ⟨z,hz⟩
    (fun _ i _ j e => ⟨e,Or.inr (Or.inr ⟨i,j⟩)⟩)
  have cost := sharpCost S z hz
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have l : 2*(S.card:ℝ) ≤ n+2 := by exact_mod_cast (show 2*S.card ≤ n+2 by omega)
  have r : (n:ℝ)+1 ≤ 2*(S.card:ℝ) := by exact_mod_cast (show n+1 ≤ 2*S.card by omega)
  apply le_trans _ (m.2 _ (sampleConnected S z))
  rw [score,average,le_sub_comm,div_le_iff₀ p]
  nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_right lo p.le]

theorem tightBounds (hn : 2 ≤ n) (m : irregular G) (p : Principal G v x) :
    (radius G-(n:ℝ)/2)^2 ≤ (n:ℝ)/2+1 ∧
    (n:ℝ)-1 ≤ total G - radius G^2 ∧ total G - radius G^2 ≤ 3*n/2 := by
  have low : radius G^2 ≤ total G - deg G x := by
    rw [←twoSteps p.eqn p.peak,allBut m p,le_sub_iff_add_le,total]
    exact (add_le_add_left (sum_le_sum (s:=univ.erase x) fun i _ => actBound G p.le i) _).trans_eq
      (sum_erase_add _ _ (mem_univ _))
  rw [hubDegree m p] at low
  have hi := sharpScore hn m
  rw [score,average,le_sub_comm,div_le_iff₀ (by positivity : 0 < (n:ℝ))] at hi
  refine ⟨?_,by linarith,?_⟩ <;> nlinarith [sq_nonneg (radius G-(n:ℝ)/2)]


theorem prove_claim_2 : claim_2 := by
  refine ⟨3,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro G m v x p
  have n0 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have sl : 1 ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  have ub := (tightBounds hn m p).2.2
  have dx := hubDegree m p
  have pd : 0 < deg G x := by linarith
  constructor
  · apply div_nonneg (sum_nonneg ?_) pd.le
    intro i _
    rw [←p.eqn]
    exact sub_nonneg.mpr (actBound G p.le i)
  rw [div_le_iff₀ pd,sum_sub_distrib]
  have eq : (∑ y ∈ links G x, radius G*v y)=radius G^2 := by
    simp_rw [←p.eqn]
    exact twoSteps p.eqn p.peak
  rw [eq,allBut m p]
  have e := sum_erase_add univ (deg G) (mem_univ x)
  unfold total at ub
  nlinarith [mul_le_mul_of_nonneg_right sl pd.le]

end Audit.A10324
