import Mathlib
import Audit.A3636
import Audit.A3636s54

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s54

open Audit.A3636 Audit.A3636s54 Finset Matrix

-- One product edge uses precisely the coordinates where its endpoints differ.
-- Carry its nonzero signs in ℝ, retaining the size of its support.
private def edgeLaw54 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (s : I → ℝ),
    (∀ i, rdPM (s i)) →
    (∏ i, -s i) = (-1:ℝ) ^ Fintype.card I * ∏ i, s i

private theorem extract54 (H : Audit.A3636.claim_54) : edgeLaw54 := by
  classical
  intro I _ _ s h
  let P := fun i => (Matrix.of (fun u v : Bool => if u = v then (0 : ℝ) else s i))
  have g (i) : rdGraph (P i) := by
    refine ⟨fun x => by simp [P],fun x y => by simp [P,eq_comm],?_⟩
    intro x y e
    by_cases b : x = y
    · simp [b,P] at e
    · simpa [b,P] using h i
  let t : I → Bool := fun _ => true
  have basis : rdBasis ({t} : Finset (I → Bool)) := by
    refine ⟨fun i => ⟨t,mem_singleton_self _,rfl⟩,?_⟩
    intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨Classical.arbitrary I,rfl⟩
  have eq := (H I (fun _ => Bool) P {t} g basis).1 (Fintype.card I) Fintype.card_pos
    (by simp [t,rdWeight])
  let x : I → Bool := fun _ => false
  have a := congrArg (fun M : Matrix (I → Bool) (I → Bool) ℝ => M x t) eq
  have b : rdDiff x t = t := by funext i; simp [x,t,rdDiff]
  simp only [Matrix.smul_apply,smul_eq_mul,rdNE,Matrix.of_apply,b,mem_singleton,if_true] at a
  simpa [P,t,x] using a

private theorem over54 (h : edgeLaw54) {I : Type} [Fintype I] (t : Finset I)
    (p : ℕ) (hp : 1 ≤ p) (n : t.card = p) (s : I → ℝ)
    (hs : ∀ i ∈ t, s i ≠ 0 → rdPM (s i)) :
    (∏ i ∈ t, -s i) = (-1:ℝ)^p * ∏ i ∈ t, s i := by
  classical
  by_cases z : ∃ i ∈ t, s i = 0
  · obtain ⟨i,hi,e⟩ := z
    rw [prod_eq_zero hi (show -s i = 0 by simp [e]),prod_eq_zero hi e,mul_zero]
  · haveI : Nonempty ↥t := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,n];exact hp)
    have a := h ↥t (fun i => s i) (fun i => hs _ i.property (fun q => z ⟨_,i.property,q⟩))
    rw [Fintype.card_coe,n] at a
    rw [← t.prod_attach (fun i => -s i),← t.prod_attach s]
    exact a

private theorem matrix54 (h : edgeLaw54) : Audit.A3636.claim_54 := by
  intro I _ _ _ X _ _ _ P B g hb
  have all (C : Finset (I → Bool)) (p : ℕ) (hp : 1 ≤ p)
      (w : ∀ b ∈ C, rdWeight b = p) :
      rdNE (fun i => -P i) C = ((-1:ℝ)^p) • rdNE P C := by
    ext u v
    rw [Matrix.smul_apply,smul_eq_mul,rdNE,rdNE,Matrix.of_apply,Matrix.of_apply]
    by_cases hd : rdDiff u v ∈ C
    · rw [if_pos hd,if_pos hd]
      simp only [Matrix.neg_apply,← Finset.prod_filter]
      exact over54 h _ p hp (w _ hd) (fun i => P i (u i) (v i)) (fun i _ => (g i).sign _ _)
    · rw [if_neg hd,if_neg hd,mul_zero]
  refine ⟨all B,?_⟩
  have w : ∀ b ∈ rdCart I, rdWeight b = 1 := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have a : univ.filter (fun j => rdUnit i j) = {i} := by ext j; simp [rdUnit]
    rw [rdWeight,a,card_singleton]
  simpa using all (rdCart I) 1 le_rfl w


-- The two-element additive group describes the same signs as {1,-1}.
private def sign54 (x : ZMod 2) : ℝ := if x = 0 then 1 else -1
private theorem cases54 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem inj54 : Function.Injective sign54 := by
  intro x y
  rcases cases54 x with rfl|rfl <;> rcases cases54 y with rfl|rfl <;> norm_num [sign54]

private theorem add54 (x y : ZMod 2) : sign54 (x+y) = sign54 x * sign54 y := by
  have q : (1:ZMod 2)+1 = 0 := by decide
  rcases cases54 x with rfl|rfl <;> rcases cases54 y with rfl|rfl <;> try rw [q]
  all_goals norm_num [sign54]

private theorem pow54 (p : ℕ) : sign54 (negFactor p) = (-1:ℝ)^p := by
  induction p with
  | zero => simp [negFactor,sign54]
  | succ p ih =>
    rw [show negFactor (p+1) = negFactor p + 1 by simp [negFactor,negativeSign],add54,ih,pow_succ]
    simp [sign54]

private theorem sum54 {I : Type} (s : Finset I) (f : I → ZMod 2) :
    sign54 (∑ i ∈ s, f i) = ∏ i ∈ s, sign54 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign54]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,add54,ih]

variable {ν : ℕ} {V : Fin ν → Type}

private theorem unique54 (S : ∀ i, SignedGraph (V i)) (g : ∀ i, IsSignedGraph (S i))
    {u v : ∀ i, V i} {b c : Fin ν → Bool} (e : betaEdge S b u v) (f : betaEdge S c u v) :
    b = c := by
  funext i
  have a := e i
  have d := f i
  cases hb : b i <;> cases hc : c i <;> try rfl
  · rw [if_neg (by simp [hb])] at a
    rw [if_pos hc,a] at d
    exact ((g i).2.1 _ d).elim
  · rw [if_neg (by simp [hc])] at d
    rw [if_pos hb,d] at a
    exact ((g i).2.1 _ a).elim

private theorem edge54 (S : ∀ i, SignedGraph (V i)) (g : ∀ i, IsSignedGraph (S i))
    (B : Finset (Fin ν → Bool)) {u v : ∀ i, V i} {b : Fin ν → Bool}
    (hb : b ∈ B) (e : betaEdge S b u v) :
    (neps S B).2 u v = betaSign S b u v := by
  have h : ∃ c ∈ B, betaEdge S c u v := ⟨b,hb,e⟩
  change nepsSign S B u v = _
  rw [nepsSign,valueIf,dif_pos h,unique54 _ g (Classical.choose_spec h).2 e]

private theorem neg54 (S : ∀ i, SignedGraph (V i)) (g : ∀ i, IsSignedGraph (S i)) :
    ∀ i, IsSignedGraph (negateGraph (S i)) := by
  intro i
  refine ⟨(g i).1,(g i).2.1,(g i).2.2.1,?_⟩
  intro u v e
  exact congrArg (· + negativeSign) ((g i).2.2.2 u v e)

private theorem signChange54 (h : edgeLaw54) (p : ℕ) (hp : 1 ≤ p)
    (b : Fin ν → Bool) (w : betaWeight b = p) (s : Fin ν → ZMod 2) :
    (∑ i, if b i then s i + negativeSign else 0) =
    (∑ i, if b i then s i else 0) + negFactor p := by
  let t := univ.filter fun i => b i
  have n : t.card = p := by
    simpa [betaWeight,← Finset.sum_filter,t] using w
  have u (i : Fin ν) : sign54 (s i + negativeSign) = -sign54 (s i) := by
    rw [add54]
    simp [negativeSign,sign54]
  apply inj54
  rw [← Finset.sum_filter,← Finset.sum_filter,add54,sum54,sum54,pow54,mul_comm _ ((-1:ℝ)^p)]
  simp_rw [u]
  apply over54 h t p hp n (fun i => sign54 (s i))
  intro i _ _
  unfold sign54
  split <;> simp [rdPM]

private theorem signed54 (h : edgeLaw54) (S : ∀ i, SignedGraph (V i))
    (g : ∀ i, IsSignedGraph (S i)) (p : ℕ) (B : Finset (Fin ν → Bool)) (hp : 1 ≤ p)
    (sub : B ⊆ Bp ν p) :
    SameSignedGraph (neps (fun i => negateGraph (S i)) B)
      (negPowGraph p (neps S B)) := by
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  rintro u v ⟨b,hb,e⟩
  have e' : betaEdge S b u v := e
  change (neps (fun i => negateGraph (S i)) B).2 u v = (neps S B).2 u v + negFactor p
  rw [edge54 _ (neg54 S g) B hb e,edge54 S g B hb e']
  exact signChange54 h p hp b (mem_filter.mp (sub hb)).2 (fun i => (S i).2 (u i) (v i))

private theorem forward54 (H : Audit.A3636.claim_54) : Audit.A3636s54.claim_1 := by
  have h := extract54 H
  constructor
  · intro ν V _ S g p B hp _ sub _
    exact signed54 h S g p B hp sub
  · intro ν V _ S g
    have e : negFactor 1 = negativeSign := by simp [negFactor]
    simpa only [cartesianProduct,negPowGraph,negateGraph,e] using
      signed54 h S g 1 (Bp ν 1) le_rfl (fun _ a => a)


-- The second version asks p ≤ card B. For any nonempty support I,
-- take I disjoint copies of that support, one block for each k : I.
-- All |I| masks are of weight |I| and cover all coordinates. Restrict
-- the endpoints to differ on a single block, which preserves its signs.
private theorem block54 (T : Audit.A3636s54.claim_1) {I : Type} [Fintype I] [Nonempty I]
    (s : I → ZMod 2) :
    (∑ i, (s i + negativeSign)) = (∑ i, s i) + negFactor (Fintype.card I) := by
  classical
  let d := Fintype.card (I × I)
  let e : Fin d ≃ (I × I) := (Fintype.equivFin _).symm
  let b := fun k : I => fun j : Fin d => decide ((e j).2 = k)
  let B := univ.image b
  let k := Classical.arbitrary I
  have inj : Function.Injective b := by
    intro a c h
    have t := congrFun h (e.symm (k,a))
    simpa [b] using t.symm
  have cnt : B.card = Fintype.card I := by rw [show B = univ.image b from rfl,card_image_of_injective _ inj,card_univ]
  have cov : HasSupport B := by
    intro j
    exact ⟨b (e j).2,mem_image_of_mem _ (mem_univ _),by simp [b]⟩
  have sub : B ⊆ Bp d (Fintype.card I) := by
    intro a ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have eq := e.sum_comp (fun z => if z.2 = l then (1:ℕ) else 0)
    rw [Fintype.sum_prod_type] at eq
    simpa [betaWeight,b] using eq
  let S : Fin d → SignedGraph Bool := fun j => ((fun a c : Bool => a ≠ c), fun _ _ => s (e j).1)
  have gs (j) : IsSignedGraph (S j) :=
    ⟨inferInstance,fun _ h => h rfl,fun _ _ h => Ne.symm h,fun _ _ _ => rfl⟩
  have q := T.1 d (fun _ => Bool) Fintype.card_pos S gs (Fintype.card I) B
    Fintype.card_pos cnt.ge sub cov
  let u := fun _ : Fin d => false
  let v := b k
  have hb : b k ∈ B := mem_image_of_mem b (mem_univ _)
  have edge : betaEdge S (b k) u v := by
    intro j
    change if b k j then false ≠ b k j else false = b k j
    cases b k j <;> simp
  let N := fun i => negateGraph (S i)
  have e' : betaEdge N (b k) u v := edge
  have z : (neps N B).2 u v = (neps S B).2 u v + negFactor (Fintype.card I) :=
    q.2 u v ⟨b k,hb,e'⟩
  rw [edge54 N (neg54 S gs) B hb e',edge54 S gs B hb edge] at z
  have aux (a : I → ZMod 2) :
      (∑ j, if b k j then a (e j).1 else 0) = ∑ i, a i := by
    have eq := e.sum_comp (fun z => if z.2 = k then a z.1 else 0)
    rw [Fintype.sum_prod_type] at eq
    simpa [b] using eq
  rw [← aux (fun i => s i + negativeSign),← aux s]
  exact z

private theorem back54 (T : Audit.A3636s54.claim_1) : Audit.A3636.claim_54 := by
  apply matrix54
  intro I _ _ s h
  have reps (i) : ∃ t, sign54 t = s i := by
    rcases h i with u|u
    · exact ⟨0,by simp [sign54,u]⟩
    · exact ⟨1,by simp [sign54,u]⟩
  choose a ha using reps
  have t := congrArg sign54 (block54 T a)
  rw [add54,sum54,sum54,pow54,mul_comm _ ((-1:ℝ)^_)] at t
  have f (i) : sign54 (a i + negativeSign) = -s i := by
    rw [add54,ha]
    simp [sign54,negativeSign]
  simp only [f,ha] at t
  exact t

theorem solution : Audit.A3636.claim_54 ↔ Audit.A3636s54.claim_1 := by
  exact ⟨forward54,back54⟩

end Sub.S3636s54
