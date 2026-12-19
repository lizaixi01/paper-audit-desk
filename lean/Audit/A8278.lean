import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8278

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
def cliqueIsolates (G : Graph n) :=
  ∃ C : Finset (Fin n), ∀ i j, G.Adj i j ↔ i ≠ j ∧ i ∈ C ∧ j ∈ C

def claim_1 : Prop :=
  ∀ n (G : Graph n), G.CliqueFree 3 →
    G.edgeFinset.card ≤ n^2/4 ∧
    (G.edgeFinset.card=n^2/4 ↔ Nonempty (G ≃g SimpleGraph.turanGraph n 2))
def claim_2 : Prop :=
  ∀ n (G : Graph n),
    let u := (-1+Real.sqrt (1+8*(G.edgeFinset.card:ℝ)))/2
    radius G ≤ u ∧ (radius G = u ↔ cliqueIsolates G)

-- Finite simple graph forbidden-minor characterizations. Branch
-- sets are disjoint, connected and nonempty. Extra edges are allowed.
def modelOf {V : Type} (H : SimpleGraph V) (G : Graph n) :=
  ∃ U : V → Set (Fin n), Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ i, (G.induce (U i)).Connected) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ U i, ∃ y ∈ U j, G.Adj x y
def outer (G : Graph n) :=
  ¬modelOf (⊤ : Graph 4) G ∧ ¬modelOf (completeBipartiteGraph (Fin 2) (Fin 3)) G
def planar (G : Graph n) :=
  ¬modelOf (⊤ : Graph 5) G ∧ ¬modelOf (completeBipartiteGraph (Fin 3) (Fin 3)) G
def bestIn (P : Graph n → Prop) (G : Graph n) :=
  P G ∧ ∀ H, P H → radius H ≤ radius G
-- Number the k clique vertices first and the remaining path in order.
def fanJoin (k : ℕ) (G : Graph n) :=
  k ≤ n ∧ ∃ f : Equiv.Perm (Fin n), ∀ i j,
    G.Adj (f i) (f j) ↔ i≠j ∧ (i.val < k ∨ j.val < k ∨
      i.val+1=j.val ∨ j.val+1=i.val)

def claim_3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn outer G → Real.sqrt ((n:ℝ)-1) < radius G
def claim_4 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn outer G → ∀ v x, Principal G v x →
    ∀ i, v i * n - 11*Real.sqrt n < deg G i
def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn outer G →
    ∀ v x, Principal G v x → (n:ℝ)-11*Real.sqrt n < deg G x ∧
      ∀ i, i ≠ x → v i < C/Real.sqrt n
def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn outer G →
    ∀ v x, Principal G v x → (∑ i ∈ univ \ insert x (links G x), v i) < C/Real.sqrt n
def claim_7 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn outer G → fanJoin 1 G

noncomputable def big (v : Vec n) (ε : ℝ) := univ.filter fun i => ε < v i
noncomputable def little (v : Vec n) (ε : ℝ) := univ \ big v ε
def partner (G : Graph n) (v : Vec n) (ε : ℝ) (x w : Fin n) :=
  w ∈ big v ε ∧ w≠x ∧ 1-24*ε < v w ∧
    (((little v ε \ links G w).card):ℝ) ≤ 94*ε*n

def claim_8 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    radius G < Real.sqrt (6*n) ∧ Real.sqrt (2*(n:ℝ)-4) < radius G
def claim_9 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x →
      (∑ i ∈ big v ε, v i) ≤ ε*Real.sqrt (2*(n:ℝ)-4)+18/ε ∧
      (∑ i ∈ little v ε, v i) ≤ (1+3*ε)*Real.sqrt (2*(n:ℝ)-4)
def claim_10 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x → ∀ z, 1/Real.sqrt (6*n) < v z
def claim_11 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x → ∃ w, partner G v ε x w
def claim_12 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x → ∀ w, partner G v ε x w → ∀ y, y≠x → y≠w → v y < 1/10
def claim_13 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x → ∀ w, partner G v ε x w → G.Adj x w
def claim_14 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G →
    ∀ v x, Principal G v x → ∀ w, partner G v ε x w →
      univ \ insert x (insert w (links G x ∩ links G w)) = ∅
def claim_15 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, bestIn planar G ↔ fanJoin 2 G

def claim_16 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∃ c d : ℝ, |c| < 1 ∧ |d| < 1 ∧ radius G=(n:ℝ)/2+c*Real.sqrt n ∧
      average G=(n:ℝ)/4+d*Real.sqrt n
def claim_17 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∀ v x, Principal G v x →
      (∑ y ∈ links G x, (deg G y-radius G*v y)) / deg G x ∈ Set.Icc 0 (C*Real.sqrt n)
def claim_18 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∀ v x, Principal G v x → ∃ u, u≠x ∧ 1-2*ε < v u ∧
      |deg G u - radius G*v u| ≤ C*Real.sqrt n ∧ (1/2-2*ε)*n ≤ deg G u

def pieces (G : Graph n) (v : Vec n) (ε : ℝ) (U V W : Finset (Fin n)) :=
  U ∪ V ∪ W=univ ∧ Disjoint U V ∧ Disjoint V W ∧ Disjoint U W ∧
  (∀ i ∈ V, v i < (2+ε)/n ∧ deg G i=1) ∧
  (∀ i ∈ U, ∀ j ∈ U, i≠j → G.Adj i j) ∧ (∀ i ∈ U, 1-20*ε < v i) ∧
  (1/2-3*ε)*n ≤ (U.card:ℝ) ∧ (U.card:ℝ) ≤ (1/2+ε)*n ∧
  ∀ i ∈ W, v i ∈ Set.Icc (1/2-4*ε) (1/2+21*ε) ∧ links G i ⊆ U
-- The order of quantifiers uses small fixed ε, then large n.
-- As printed, the low-product conclusion is for every pair of
-- distinct vertices. No non-bridge assumption occurs in Lemma 19.
def claim_19 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∀ v x, Principal G v x → ∀ i j, i≠j →
      ((1:ℝ)/2 + (Real.sqrt n)⁻¹ + 5/(n:ℝ) < v i*v j → G.Adj i j) ∧
      (v i*v j < 1/2-3*ε → ¬G.Adj i j)

def claim_20 : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G →
    ∀ v x, Principal G v x → ∃ U V W, pieces G v ε U V W

def pineapple (G : Graph n) :=
  ∃ (z : Fin n) (U : Finset (Fin n)), z ∈ U ∧ G=sampleGraph U z
def claim_21 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, irregular G → pineapple G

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

theorem irregularExists (hn : 0 < n) : ∃ G : Graph n, irregular G := by
  let t := (univ : Finset (Graph n)).filter SimpleGraph.Connected
  have ne : t.Nonempty := ⟨sampleGraph ∅ ⟨0,hn⟩,
    mem_filter.mpr ⟨mem_univ _,sampleConnected _ _⟩⟩
  obtain ⟨G,mem,high⟩ := exists_max_image t score ne
  exact ⟨G,(mem_filter.mp mem).2,fun H h => high H (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem scoreLarge (hn : 64 ≤ n) (M : irregular G) : 3*(n:ℝ)/16 < score G := by
  have a : (64:ℝ) ≤ n := by exact_mod_cast hn
  linarith [sharpScore (by omega) M]

-- Every connected maximizer, for every n≥64, has a low-product
-- EDGE. This does not test the variant in which the edge must
-- be deletable while keeping the graph connected.
theorem obstruction (hn : 64 ≤ n) (M : irregular G) (p : Principal G v x) :
    ∃ i j, G.Adj i j ∧ v i * v j < 1/4 :=
  lightEdge p M.1 (by omega) (scoreLarge hn M)

theorem refute_claim_19 : ¬claim_19 := by
  intro h
  have small : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1/12 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12) : ∀ᶠ e : ℝ in 𝓝 0, e < 1/12).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨e,w,r⟩ := (h.and small).exists
  obtain ⟨m,all,b⟩ := (w.and (eventually_ge_atTop 64)).exists
  obtain ⟨G,extrem⟩ := irregularExists (show 0 < m by omega)
  obtain ⟨v,x,p⟩ := principalExists extrem.1
  obtain ⟨i,j,edge,bad⟩ := obstruction b extrem p
  exact (all G extrem v x p i j edge.ne).2 (by linarith) edge

theorem aroundHalf (hn : 100 ≤ n) (m : irregular G) :
    |radius G - (n:ℝ)/2| < 3/4*Real.sqrt n ∧ |average G - (n:ℝ)/4| < Real.sqrt n := by
  obtain ⟨_,_,p⟩ := principalExists m.1
  obtain ⟨b,l,u⟩ := tightBounds (by omega) m p
  have n0 : (100:ℝ) ≤ n := by exact_mod_cast hn
  have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have r : 10 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have a : |radius G - (n:ℝ)/2| < 3/4*Real.sqrt n := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    nlinarith
  refine ⟨a,?_⟩
  rw [abs_lt] at a ⊢
  have lo : radius G - (n:ℝ)/4 ≤ average G := by
    rw [average,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    nlinarith [sq_nonneg (radius G - (n:ℝ)/2)]
  have hi := sharpScore (by omega) m
  unfold score at hi
  constructor <;> linarith

theorem prove_claim_16 : claim_16 := by
  filter_upwards [eventually_ge_atTop 100] with n hn
  intro G m
  obtain ⟨h,g⟩ := aroundHalf hn m
  have p : 0 < Real.sqrt n := by positivity
  refine ⟨(radius G - (n:ℝ)/2)/Real.sqrt n,(average G-(n:ℝ)/4)/Real.sqrt n,?_,?_,?_,?_⟩
  · rw [abs_div,abs_of_pos p,div_lt_one p]
    linarith
  · rwa [abs_div,abs_of_pos p,div_lt_one p]
  · rw [div_mul_cancel₀ _ p.ne'];ring
  rw [div_mul_cancel₀ _ p.ne'];ring

theorem prove_claim_17 : claim_17 := by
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

theorem vectorSum (m : irregular G) (p : Principal G v x) :
    (∑ i, v i)=radius G+1 := by
  have e := p.eqn x
  rw [p.peak,mul_one,act,allBut m p] at e
  rw [←sum_erase_add univ v (mem_univ x),e,p.peak]

theorem massLimits (hn : 10000 ≤ n) (m : irregular G) (p : Principal G v x) :
    48/100*(n:ℝ) ≤ radius G ∧ radius G ≤ 52/100*(n:ℝ) ∧
    46/100*(n:ℝ) ≤ mass v - 1 ∧ mass v ≤ 53/100*(n:ℝ) := by
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have around := abs_lt.mp (aroundHalf (by omega) m).1
  have sq : Real.sqrt n ≤ (n:ℝ)/100 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  have hi : radius G ≤ 52/100*(n:ℝ) := by linarith
  have lo : 48/100*(n:ℝ) ≤ radius G := by linarith
  have sum := vectorSum m p
  have one : mass v ≤ ∑ i, v i := sum_le_sum fun i _ => by
    nlinarith [p.pos i,p.le i]
  refine ⟨lo,hi,?_,by linarith⟩
  have gap (i) : radius G*(v i-(v i)^2) ≤ deg G i-deg G i*v i := by
    have h := actBound G p.le i
    rw [p.eqn] at h
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (p.le i))]
  have le := sum_le_sum (s:=univ) fun i _ => gap i
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,←sumAct] at le
  simp_rw [p.eqn] at le
  rw [←mul_sum,sum] at le
  change radius G * (radius G+1-mass v) ≤ total G-radius G*(radius G+1) at le
  have b := (tightBounds (by omega) m p).2.2
  have ll : radius G+1-mass v ≤ 4 := by
    by_contra! gt
    nlinarith [mul_lt_mul_of_pos_left gt (show 0 < radius G by linarith)]
  linarith

theorem hubKept {S : Finset (Fin n)} (m : irregular G) (p : Principal G v x)
    (a : i ≠ x) (hx : x ∈ S) : (modifyG G i S).Connected := by
  have : Nonempty (Fin n) := ⟨x⟩
  have link (j) : (modifyG G i S).Reachable j x := by
    by_cases hx' : j=x
    · rw [hx']
    have e : (modifyG G i S).Adj j x :=
      ⟨hx',by split_ifs;exact hx;exact (a.symm (by assumption)).elim;exact universal m p hx'⟩
    exact e.reachable
  exact ⟨fun u w => (link u).trans (link w).symm⟩

theorem missingEdge (m : irregular G) (p : Principal G v x) (ne : i≠j)
    (no : ¬G.Adj i j) : (n:ℝ)*v i*v j ≤ mass v := by
  have a : i≠x := fun e => no (by subst i;exact (universal m p ne.symm).symm)
  let S := insert j (links G i)
  have h : i ∉ S := by simp [S,ne,linkedIff]
  have hx : x ∈ S := mem_insert_of_mem (linkedIff.mpr (universal m p a))
  have hi := optimum m (hubKept m p a hx) v
  have nj : j ∉ links G i := mt linkedIff.mp no
  have diff : (S.card:ℝ)-deg G i=1 := by
    simp [S,card_insert_of_notMem nj,deg]
  rw [formEdit h,totalEdit h,diff,eigenForm G v p.eqn] at hi
  unfold S at hi
  rw [sum_insert nj,←show act G v i=∑ j ∈ links G i, v j from rfl] at hi
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := x.isLt;omega)
  field_simp at hi
  nlinarith

-- Reset i to just one neighbour (the hub), and use the old vector
-- with coordinate i set to zero. This move always preserves connectivity.
theorem trimBound (m : irregular G) (p : Principal G v x) (a : i≠x) :
    2*(deg G i-1)*(mass v-v i^2) ≤ (n:ℝ)*radius G*v i^2 := by
  have h : i ∉ ({x} : Finset (Fin n)) := by simp [a]
  have le := optimum m (hubKept m p a (mem_singleton_self x)) (vary v i (-v i))
  have e : vary v i (-v i) i=0 := by simp [vary]
  rw [formEdit h,e,mul_zero,zero_mul,add_zero,totalEdit h,card_singleton,Nat.cast_one,
    varyMass,varyForm,p.eqn,eigenForm G v p.eqn] at le
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := x.isLt;omega)
  field_simp at le
  nlinarith

noncomputable def coreV (v : Vec n) := univ.filter fun i => 4/5 < v i
theorem coreIff : i ∈ coreV v ↔ 4/5 < v i := by simp [coreV]

theorem highVertex (hn : 10000 ≤ n) (m : irregular G) (p : Principal G v x)
    (a : i ≠ x) (d : 2 ≤ deg G i) : 4/5 < v i := by
  obtain ⟨lr,_,massL,_⟩ := massLimits hn m p
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have r : 0 < radius G := by linarith
  have pos := p.pos i
  have upper := actBound G p.le i
  rw [p.eqn] at upper
  have m' : 46/100*(n:ℝ) ≤ mass v - v i ^2 := by nlinarith [p.le i]
  have cut := (mul_le_mul_of_nonneg_left m' (by linarith : 0 ≤ 2*(deg G i-1))).trans
    (trimBound m p a)
  have key : 92/100*(deg G i-1) ≤ radius G*v i^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by linarith)
    linarith
  have small : 46/100 ≤ v i := by
    apply le_of_mul_le_mul_left _ (mul_pos r pos)
    linarith
  have big : 100 ≤ deg G i := by
    nlinarith [mul_le_mul_of_nonneg_left small r.le]
  by_contra! low
  have le := mul_le_mul_of_nonneg_left low (mul_pos r pos).le
  linarith

theorem adjacentCore (hn : 10000 ≤ n) (m : irregular G) (p : Principal G v x)
    (a : i ∈ coreV v) (b : j ∈ coreV v) (ne : i≠j) : G.Adj i j := by
  by_contra no
  have le := (missingEdge m p ne no).trans (massLimits hn m p).2.2.2
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have high : (4/5:ℝ)*(4/5) < v i*v j :=
    mul_lt_mul (coreIff.mp a) (coreIff.mp b).le (by norm_num) (p.pos i).le
  linarith [mul_lt_mul_of_pos_left high (show 0 < (n:ℝ) by linarith)]

theorem coreEnds (hn : 10000 ≤ n) (m : irregular G) (p : Principal G v x)
    (e : G.Adj i j) (a : i≠x) (b : j≠x) : i ∈ coreV v := by
  have sub : {j,x} ⊆ links G i :=
    insert_subset (linkedIff.mpr e) (singleton_subset_iff.mpr (linkedIff.mpr (universal m p a)))
  apply coreIff.mpr (highVertex hn m p a ?_)
  have le := card_le_card sub
  rw [card_pair b] at le
  unfold deg
  exact_mod_cast le

theorem shapeG (hn : 10000 ≤ n) (m : irregular G) (p : Principal G v x) :
    G=sampleGraph (coreV v) x := by
  ext i j
  constructor
  · intro e
    refine ⟨e.ne,?_⟩
    by_cases a : i=x
    · exact Or.inl a
    by_cases b : j=x
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨coreEnds hn m p e a b,coreEnds hn m p e.symm b a⟩)
  rintro ⟨ne,rfl|rfl|⟨u,w⟩⟩
  · exact (universal m p ne.symm).symm
  · exact universal m p ne
  exact adjacentCore hn m p u w ne

theorem prove_claim_21 : claim_21 := by
  filter_upwards [eventually_ge_atTop 10000] with n hn
  intro G m
  obtain ⟨v,x,p⟩ := principalExists m.1
  exact ⟨x,coreV v,coreIff.mpr (by rw [p.peak];norm_num),shapeG hn m p⟩

theorem inCore (p : Principal G v x) : x ∈ coreV v :=
  coreIff.mpr (by rw [p.peak];norm_num)

theorem leafLinks (p : Principal G v x) (m : irregular G) (hn : 10000 ≤ n)
    (low : i ∉ coreV v) : links G i={x} := by
  have ne : i≠x := fun h => low (h.symm ▸ inCore p)
  ext j
  rw [linkedIff,mem_singleton]
  exact ⟨fun e => Classical.byContradiction fun b => low (coreEnds hn m p e ne b),
    fun h => h.symm ▸ universal m p ne⟩

theorem innerLinks (p : Principal G v x) (m : irregular G) (hn : 10000 ≤ n)
    (hi : i ∈ coreV v) (ne : i≠x) : links G i=(coreV v).erase i := by
  ext j
  rw [linkedIff,mem_erase]
  constructor
  · intro e
    refine ⟨e.ne.symm,?_⟩
    by_cases eq : j=x
    · rw [eq];exact inCore p
    exact coreEnds hn m p e.symm eq ne
  exact fun h => adjacentCore hn m p hi h.2 h.1.symm

theorem smallLoss (p : Principal G v x) (m : irregular G) (hn : 10000 ≤ n) :
    (∑ i ∈ coreV v, (1-v i)) ≤ 9 ∧
      (∀ i ∈ coreV v, radius G-3 ≤ radius G*v i) ∧
      radius G-2 ≤ ((coreV v).card:ℝ) ∧ ((coreV v).card:ℝ) ≤ radius G+10 := by
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have lr := (massLimits hn m p).1
  have r : 0 < radius G := by linarith
  have small : (∑ j ∈ univ \ coreV v, v j) ≤ 3 := by
    apply le_of_mul_le_mul_left _ r
    rw [mul_sum]
    have bound (i) (hi : i ∈ univ \ coreV v) : radius G*v i=1 := by
      rw [←p.eqn,act,leafLinks p m hn (mem_sdiff.mp hi).2,sum_singleton,p.peak]
    rw [sum_congr rfl bound,sum_const,nsmul_eq_mul,mul_one]
    have cap : ((univ \ coreV v).card:ℝ) ≤ n := by
      exact_mod_cast (card_le_card (subset_univ _)).trans_eq (card_univ.trans (Fintype.card_fin n))
    linarith
  have sum := sum_sdiff (f:=v) (subset_univ (coreV v))
  rw [vectorSum m p] at sum
  have top : (∑ j ∈ coreV v, v j) ≤ radius G+1 := by
    rw [←vectorSum m p]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (p.pos i).le)
  have high : ∀ i ∈ coreV v, radius G-3 ≤ radius G*v i := by
    intro i hi
    by_cases ne : i=x
    · rw [ne,p.peak];linarith
    have h := p.eqn i
    rw [act,innerLinks p m hn hi ne] at h
    have rem := sum_erase_add (coreV v) v hi
    linarith [p.le i]
  have cap : ((coreV v).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_card (subset_univ (coreV v))).trans_eq (card_univ.trans (Fintype.card_fin n))
  have loss : (∑ i ∈ coreV v, (1-v i)) ≤ 9 := by
    apply le_of_mul_le_mul_left _ r
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ coreV v, (3:ℝ) := sum_le_sum fun i hi => by linarith [high i hi]
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];linarith
  refine ⟨loss,high,?_,?_⟩
  · have le := sum_le_sum (s:=coreV v) fun i _ => p.le i
    rw [sum_const,nsmul_eq_mul,mul_one] at le
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at loss
  linarith

theorem threshold {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 10000 ≤ n ∧ 10*(Real.sqrt n+10) ≤ ε*n := by
  have cv : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000,cv.eventually (eventually_ge_atTop (20/ε))]
    with n hn h
  have sn := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have r : 10 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have le := (div_le_iff₀ he).mp (show 20/ε ≤ Real.sqrt n from h)
  refine ⟨hn,?_⟩
  have b := mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (n:ℝ))
  rw [mul_right_comm,←sq,sn] at b
  linarith

theorem prove_claim_18 : claim_18 := by
  intro ε he
  refine ⟨10,by norm_num,?_⟩
  filter_upwards [threshold he] with n hn
  intro G m v x p
  obtain ⟨loss,high,l,_⟩ := smallLoss p m hn.1
  have around := abs_lt.mp (aroundHalf (by have := hn.1;omega) m).1
  have t := hn.2
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn.1
  have lr := (massLimits hn.1 m p).1
  have z := inCore p
  have sz : 1 < (coreV v).card := by exact_mod_cast (show (1:ℝ) < (coreV v).card by linarith)
  have ne := card_pos.mp (show 0 < ((coreV v).erase x).card by rw [card_erase_of_mem z];omega)
  obtain ⟨u,hu⟩ := ne
  obtain ⟨a,b⟩ := mem_erase.mp hu
  have gap := high u b
  have lo := actBound G p.le u
  rw [p.eqn] at lo
  have gt : 1-2*ε < v u := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ radius G by linarith)
    linarith [mul_le_mul_of_nonneg_left lr he.le,Real.sqrt_nonneg (n:ℝ)]
  refine ⟨u,a,gt,?_,by linarith [Real.sqrt_nonneg (n:ℝ)]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr lo),←p.eqn,deg,act,innerLinks p m hn.1 b a]
  have small := sum_le_sum_of_subset_of_nonneg (f:=fun i => 1-v i)
    (erase_subset u (coreV v)) (fun i _ _ => sub_nonneg.mpr (p.le i))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at small
  have s : 1 ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  linarith

theorem prove_claim_20 : claim_20 := by
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  filter_upwards [threshold he] with n hn
  intro G m v x p
  obtain ⟨_,high,l,r⟩ := smallLoss p m hn.1
  have around := abs_lt.mp (aroundHalf (by have := hn.1;omega) m).1
  have t := hn.2
  have n0 : (10000:ℝ) ≤ n := by exact_mod_cast hn.1
  have lr := (massLimits hn.1 m p).1
  have pos : 0 < radius G := by linarith
  have slack := mul_le_mul_of_nonneg_left lr he.le
  have sn := Real.sqrt_nonneg (n:ℝ)
  refine ⟨coreV v,univ \ coreV v,∅,?_,?_,by simp,by simp,?_,?_,?_,
    by linarith,by linarith,by simp⟩
  · ext i;simp
  · exact disjoint_left.mpr fun _ b a => (mem_sdiff.mp a).2 b
  · intro i hi
    have e := leafLinks p m hn.1 (mem_sdiff.mp hi).2
    have f := p.eqn i
    rw [act,e,sum_singleton,p.peak] at f
    refine ⟨?_,by simp [deg,e]⟩
    rw [lt_div_iff₀ (show 0 < (n:ℝ) by linarith)]
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [←mul_assoc,←f]
    linarith
  · exact fun _ u _ w ne => adjacentCore hn.1 m p u w ne
  intro i hi
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith [high i hi]

theorem prove_claim_1 : claim_1 := by
  intro n G cf
  have h := SimpleGraph.isTuranMaximal_turanGraph (n:=n) (show 0 < 2 by decide)
  have le : G.edgeFinset.card ≤ SimpleGraph.turanNumber n 2 := h.2 cf
  rw [←SimpleGraph.turanNumber_two]
  refine ⟨le,?_⟩
  have max := SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (G:=G) (show 0 < 2 by decide)
  rw [Fintype.card_fin] at max
  rw [←max]
  constructor
  · intro e
    exact ⟨cf,fun _ _ f => (h.2 f).trans_eq e.symm⟩
  intro m
  exact le_antisymm le (m.2 h.1)

theorem twiceEdges (G : Graph n) : total G = 2*G.edgeFinset.card := by
  have each (i) : deg G i=(G.degree i:ℝ) := by
    have e : links G i=G.neighborFinset i := by ext;simp [linkedIff]
    rw [deg,e,G.card_neighborFinset_eq_degree]
  simp only [total,each,←Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

theorem basicStanley (G : Graph n) (hn : 0 < n) :
    radius G^2+radius G ≤ total G ∧
    (radius G^2+radius G=total G → cliqueIsolates G) := by
  obtain ⟨v,h,e⟩ := peakExists G hn
  obtain ⟨x,p⟩ := h.2
  let L := links G x
  let S := insert x L
  have out : x ∉ L := by simp [L,linkedIff]
  have sl : L ⊆ S := subset_insert _ _
  have ax : act G v x=radius G := by rw [e,p,mul_one]
  have le (i) := actBound G (v:=v) (fun i => (h.1 i).2) i
  have sq : (∑ i ∈ L, act G v i) = radius G^2 := twoSteps e p
  have first := sum_le_sum (s:=L) (fun i _ => le i)
  have ds : (∑ i ∈ S, deg G i)=deg G x + ∑ i ∈ L, deg G i := sum_insert out
  have all : (∑ i ∈ S, deg G i) ≤ total G :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  refine ⟨by linarith [le x],?_⟩
  intro eq
  have peak : deg G x=radius G := by linarith [le x]
  have full : ∀ y ∈ L, v y=1 := by
    apply (sum_eq_sum_iff_of_le (s:=L) (fun i _ => (h.1 i).2)).mp
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact ax.trans peak.symm
  have inside : ∀ i ∈ S, deg G i=deg G x := by
    intro i hi
    rcases mem_insert.mp hi with rfl|l
    · rfl
    have d := (sum_eq_sum_iff_of_le (s:=L) (fun i _ => le i)).mp
      (show (∑ i ∈ L, act G v i) = ∑ i ∈ L, deg G i by linarith) i l
    rw [←d,e,full _ l,mul_one,peak]
  have covered (i j) (a : G.Adj i j) : i ∈ S := by
    by_contra ne
    have z := sum_sdiff (f:=deg G) (subset_univ S)
    have void : ∑ i ∈ univ \ S, deg G i = 0 := by unfold total at *;linarith
    have q := (sum_eq_zero_iff_of_nonneg (s:=univ \ S) (f:=deg G)
      (fun _ _ => Nat.cast_nonneg _)).mp void i (mem_sdiff.mpr ⟨mem_univ _,ne⟩)
    exact (show 0 < deg G i by unfold deg;exact_mod_cast
      (card_pos.mpr (show (links G i).Nonempty from ⟨j,linkedIff.mpr a⟩))).ne q.symm
  have edge (i) (m : i ∈ S) : links G i=S.erase i := by
    apply eq_of_subset_of_card_le
    · exact fun j h => mem_erase.mpr ⟨(linkedIff.mp h).ne.symm,covered _ _ (linkedIff.mp h).symm⟩
    rw [card_erase_of_mem m,show S.card=L.card+1 from card_insert_of_notMem out,
      Nat.add_sub_cancel]
    exact (show L.card=(links G i).card by have u := (inside i m).symm;unfold deg at u;exact_mod_cast u).le
  refine ⟨S,fun i j => ⟨fun a => ⟨a.ne,covered _ _ a,covered _ _ a.symm⟩,?_⟩⟩
  rintro ⟨ne,u,w⟩
  rw [←linkedIff,edge i u]
  exact mem_erase.mpr ⟨ne.symm,w⟩

theorem cliqueLower (h : cliqueIsolates G) (r : 0 ≤ radius G) :
    total G ≤ radius G^2+radius G := by
  obtain ⟨S,h⟩ := h
  have l : (S.card:ℝ)-1 ≤ radius G := by
    rcases S.eq_empty_or_nonempty with e|ne
    · rw [e,card_empty,Nat.cast_zero];linarith
    exact cliqueBound G S ne (fun _ i _ j q => (h _ _).mpr ⟨q,i,j⟩)
  have d (i) : deg G i=if i ∈ S then (S.card:ℝ)-1 else 0 := by
    unfold deg
    split_ifs with u
    · have e : links G i=S.erase i := by ext j;simp [linkedIff,h,ne_comm,u]
      rw [e,card_erase_of_mem u,Nat.cast_sub (card_pos.mpr ⟨i,u⟩),Nat.cast_one]
    have e : links G i=∅ := by ext;simp [linkedIff,h,u]
    simp [e]
  simp [total,d]
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ radius G+1 by linarith) r]

theorem prove_claim_2 : claim_2 := by
  intro n G
  by_cases zero : n=0
  · subst n
    have e : unitBox 0=∅ := by ext;simp [unitBox]
    have c : G.edgeFinset.card=0 := by
      have := twiceEdges G
      simp [total] at this
      simpa using this
    have cl : cliqueIsolates G := ⟨∅,fun i => Fin.elim0 i⟩
    simp [radius,e,c,Real.sSup_empty,cl]
  have hn := Nat.pos_of_ne_zero zero
  have r := radiusNonneg G hn
  obtain ⟨a,b⟩ := basicStanley G hn
  let t := 1+8*(G.edgeFinset.card:ℝ)
  have p : 0 ≤ t := by unfold t;positivity
  have z := Real.sq_sqrt p
  have totalEq := twiceEdges G
  unfold t at z
  have le : 2*radius G+1 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) p]
    unfold t
    linarith
  change radius G ≤ (-1+Real.sqrt t)/2 ∧ (radius G=(-1+Real.sqrt t)/2 ↔ _)
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro eq
    apply b
    have e : Real.sqrt t=2*radius G+1 := by linarith
    change Real.sqrt t ^ 2 = _ at z
    rw [e] at z
    linarith
  intro h
  have hi := cliqueLower h r
  have q : Real.sqrt t=2*radius G+1 :=
    (Real.sqrt_eq_iff_mul_self_eq p (by positivity)).mpr (by unfold t;linarith)
  linarith

-- Removing the hub leaves just one edge. Each of the two
-- forbidden minors would still need a two-edge path.
theorem noForkMinor {V : Type} [Nonempty V] {H : SimpleGraph V}
    (fork : ∀ t, ∃ a b c, a≠t ∧ b≠t ∧ c≠t ∧ b≠c ∧ H.Adj a b ∧ H.Adj a c)
    (x u w : Fin n) : ¬modelOf H (sampleGraph {u,w} x) := by
  rintro ⟨B,dis,_,join⟩
  have avoid : ∃ t, ∀ i, i≠t → x ∉ B i := by
    by_cases h : ∃ t, x ∈ B t
    · obtain ⟨t,a⟩ := h
      exact ⟨t,fun _ ne b => Set.disjoint_left.mp (dis ne) b a⟩
    push Not at h
    exact ⟨Classical.arbitrary _,fun i _ => h i⟩
  obtain ⟨t,s⟩ := avoid
  obtain ⟨a,b,c,ha,hb,hc,ne,e,d⟩ := fork t
  have two (i j) (p : i≠t) (q : j≠t) (l : H.Adj i j) :
      (u ∈ B i ∧ w ∈ B j) ∨ (w ∈ B i ∧ u ∈ B j) := by
    obtain ⟨r,hr,v,hv,h⟩ := join i j l
    have nr : r≠x := fun y => s i p (y ▸ hr)
    have nv : v≠x := fun y => s j q (y ▸ hv)
    obtain ⟨l,k⟩ := (h.2.resolve_left nr).resolve_left nv
    simp only [mem_insert,mem_singleton] at l k
    have := h.ne
    grind
  have z := two a b ha hb e
  have y := two a c ha hc d
  have ab := Set.disjoint_left.mp (dis e.ne)
  have bc := Set.disjoint_left.mp (dis ne)
  rcases z with ⟨z,v⟩|⟨z,v⟩ <;> rcases y with ⟨r,j⟩|⟨r,j⟩ <;>
    first | exact bc v j | exact ab r v

theorem testOuter (x u w : Fin n) : outer (sampleGraph {u,w} x) := by
  constructor
  · apply noForkMinor
    change ∀ t : Fin 4, ∃ a b c, a≠t ∧ b≠t ∧ c≠t ∧ b≠c ∧ a≠b ∧ a≠c
    decide
  apply noForkMinor
  simp only [completeBipartiteGraph_adj]
  decide

theorem prove_claim_3 : claim_3 := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  intro G m
  let x : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨1,by omega⟩
  let w : Fin n := ⟨2,by omega⟩
  let F := sampleGraph {u,w} x
  let a := Real.sqrt ((n:ℝ)-1)
  let v := fun i : Fin n => if i=x then a else (1:ℝ)
  have pn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have sqr : a^2=(n:ℝ)-1 := Real.sq_sqrt (by linarith)
  have pos (i) : 0 < v i := by unfold v;split <;> linarith
  have cx (i) (h : i≠x) : x ∈ links F i := linkedIff.mpr ⟨h,Or.inr (Or.inl rfl)⟩
  have vx : v x=a := by simp [v]
  have ge (i) : a*v i ≤ act F v i := by
    by_cases h : i=x
    · subst i
      have e : links F x=univ.erase x := by
        ext i
        rw [linkedIff,mem_erase]
        exact ⟨fun l => ⟨l.ne.symm,mem_univ _⟩,fun l => ⟨l.1.symm,Or.inl rfl⟩⟩
      rw [vx,←sq a,sqr,act,e]
      have r (j) (m : j ∈ univ.erase x) : v j=1 := ite_eq_right (mem_erase.mp m).1
      rw [sum_congr rfl r,sum_const,card_erase_of_mem (mem_univ _),card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),Nat.cast_one]
    rw [show v i=1 from ite_eq_right h,mul_one,←vx]
    exact single_le_sum (f:=v) (fun j _ => (pos j).le) (cx i h)
  have lt : a*v u < act F v u := by
    have d : u≠x := by simp [u,x,Fin.ext_iff]
    have r : w ∈ links F u := linkedIff.mpr
      ⟨by simp [u,w,Fin.ext_iff],Or.inr (Or.inr ⟨by simp,by simp⟩)⟩
    rw [show v u=1 from ite_eq_right d,mul_one,←vx,act,←add_sum_erase _ v (cx u d)]
    exact lt_add_of_pos_right _ (sum_pos' (fun j _ => (pos j).le)
      ⟨w,mem_erase.mpr ⟨by simp [w,x,Fin.ext_iff],r⟩,pos w⟩)
  have large : a * mass v < formA F v := by
    rw [mass,mul_sum,formA]
    simp_rw [show ∀ i, a*v i^2 = v i*(a*v i) from fun i => by ring]
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ge _) (pos i).le)
      ⟨u,mem_univ _,mul_lt_mul_of_pos_left lt (pos u)⟩
  apply lt_of_lt_of_le _ (m.2 F (testOuter x u w))
  exact lt_of_mul_lt_mul_right (large.trans_le (testVector F v))
    (sum_nonneg fun _ _ => sq_nonneg _)

end Audit.A8278
