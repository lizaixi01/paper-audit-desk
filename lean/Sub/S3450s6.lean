import Mathlib
import Audit.A3450
import Audit.A3450s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s6

open Audit.A3450 Audit.A3450s6 Finset
variable {X : Type} [Fintype X] [DecidableEq X] {k m : ℕ}

private theorem av6 {Y : Type} [Fintype Y] (p : Y → ℝ) :
    cavg p = avg univ p := by
  by_cases h : Fintype.card Y = 0
  · simp [avg,cavg,h]
  · simp [avg,cavg,h,div_eq_mul_inv,mul_comm]

private theorem l6 (f : X → ℝ) : cl1 f = L1Norm f := by
  rw [cl1,av6,avg,card_univ];rfl

private theorem p6 (f g : X → ℝ) : cip f g = innerProd f g := by
  rw [cip,av6,avg,card_univ];rfl

private theorem slice6 (S : Finset (Fin k → X)) (j : Fin k) (x : X) :
    cslice S j x = S_j S j x := by
  ext v
  simp [cslice,S_j]

private theorem hom6 (S : Finset (Fin k → X)) :
    chom S ↔ IsHomogeneous S := by simp only [chom,IsHomogeneous,slice6]

private theorem cv6 (S : Finset (Fin k → X)) (j : Fin k) (h : Fin k → X → ℝ) :
    cstar S j h = conv S j h := by
  funext x
  unfold cstar cavgSlice
  rw [slice6]
  by_cases e : (S_j S j x).card = 0
  · simp [conv,avg,e]
  · simp [conv,avg,e,div_eq_mul_inv,mul_comm]

private theorem cap6 (S : Finset (Fin k → X)) (j : Fin k) (h : Fin k → X → ℝ) :
    ccap S j h = cappedConv S j h := by funext x; simp only [ccap,cappedConv,cv6]

private theorem omit6 (S : Finset (Fin k → X)) (j : Fin k) {h l : Fin k → X → ℝ}
    (e : ∀ i, i ≠ j → h i = l i) : conv S j h = conv S j l := by
  funext x
  rw [conv,conv,avg,avg]
  congr 1
  apply sum_congr rfl
  intro a _
  apply prod_congr rfl
  intro i hi
  rw [e i (mem_erase.mp hi).1]

private theorem size6 (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (hm : 2 * (k : ℝ)^3 / η ≤ (m : ℝ)) : 0 < m := by
  have q : 0 < 2 * (k : ℝ)^3 / η := by positivity
  exact_mod_cast lt_of_lt_of_le q hm

-- Average over unrestricted index tuples by splitting the tuple into its
-- tail and all ignored coordinates. Every tail has the same multiplicity.
private theorem forget6 (j : Fin k) (hm : 0 < m)
    (p : (Fin k → Fin m) → ℝ) (q : ({i : Fin k // j < i} → Fin m) → ℝ)
    (h : ∀ i, p i = q (fun a => i a.val)) :
    avg univ p = cavg q := by
  classical
  let U := {i : Fin k // j < i} → Fin m
  let W := {i : Fin k // ¬j < i} → Fin m
  let e : (Fin k → Fin m) ≃ U × W :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin k => j < i) (fun _ => Fin m)
  have z : (∑ i, p i) = ∑ y : U × W, q y.1 :=
    Fintype.sum_equiv e _ _ (fun i => (h i).trans (congrArg q (congrArg Prod.fst (Equiv.piEquivPiSubtypeProd_apply (fun k => j < k) (fun _ => Fin m) i)).symm))
  letI : Nonempty W := ⟨fun _ => ⟨0,hm⟩⟩
  have t : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [av6,avg,avg,card_univ,card_univ,z,Fintype.card_congr e,
    Fintype.card_prod,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_mul]
  change ((Fintype.card U : ℝ) * Fintype.card W)⁻¹ * ((Fintype.card W : ℝ) * ∑ i, q i) =
    (Fintype.card U : ℝ)⁻¹ * ∑ i, q i
  rw [mul_inv, mul_assoc,inv_mul_cancel_left₀ t]

private def apart6 (j : Fin k) (i : Fin k → Fin m) : Prop :=
  ∀ a b, j < a → j < b → a ≠ b → i a ≠ i b

private theorem first6 (hk : 0 < k) (a : Fin k) :
    a ≠ ⟨0,hk⟩ ↔ (⟨0,hk⟩ : Fin k) < a :=
  ⟨fun t => lt_of_le_of_ne (show (⟨0,hk⟩ : Fin k) ≤ a from Nat.zero_le _) (Ne.symm t),fun h => h.ne'⟩

private theorem test6 (hk : 0 < k) (hm : 0 < m) (S : Finset (Fin k → X))
    (μ : Fin m → X → ℝ) (η : ℝ) :
    (∀ idx, apart6 ⟨0,hk⟩ idx →
      L1Norm (conv S ⟨0,hk⟩ (fun a => μ (idx a)) - cappedConv S ⟨0,hk⟩ (fun a => μ (idx a))) ≤ η) ↔
    (∀ v : {q : Fin k // q ≠ ⟨0,hk⟩} → Fin m, Function.Injective v →
      let h : Fin k → X → ℝ := fun q y => if hq : q = ⟨0,hk⟩ then 0 else μ (v ⟨q,hq⟩) y
      cl1 (fun x => cstar S ⟨0,hk⟩ h x - ccap S ⟨0,hk⟩ h x) ≤ η) := by
  let t : Fin k := ⟨0,hk⟩
  let L (i : Fin k → Fin m) :=
    L1Norm (conv S t (fun a => μ (i a)) - cappedConv S t (fun a => μ (i a)))
  let R (v : {q // q ≠ t} → Fin m) :=
    let h : Fin k → X → ℝ := fun q y => if hq : q = t then 0 else μ (v ⟨q,hq⟩) y
    cl1 (fun x => cstar S t h x - ccap S t h x)
  have eq (i : Fin k → Fin m) (v : {q // q ≠ t} → Fin m)
      (hv : ∀ q (h : q ≠ t), i q = v ⟨q,h⟩) : L i = R v := by
    let f : Fin k → X → ℝ := fun q y => if hq : q = t then 0 else μ (v ⟨q,hq⟩) y
    have hc : conv S t (fun a => μ (i a)) = conv S t f := by
      apply omit6
      intro a ha
      funext x
      simp [f,ha,hv a ha]
    change L1Norm (conv S t _ - cappedConv S t (fun a => μ (i a))) =
       cl1 (fun x => cstar S t f x - ccap S t f x)
    simp only [l6,cv6,cap6,hc,cappedConv,Pi.sub_def]
  change (∀ i, apart6 t i → L i ≤ η) ↔ ∀ v, Function.Injective v → R v ≤ η
  constructor
  · intro h v inj
    let i := fun q => if a : q = t then (⟨0,hm⟩ : Fin m) else v ⟨q,a⟩
    have r (q) (a : q ≠ t) : i q = v ⟨q,a⟩ := dif_neg a
    rw [← eq i v r]
    apply h i
    intro a b ha hb hn
    rw [r a ha.ne',r b hb.ne']
    exact fun e => hn (congrArg Subtype.val (inj e))
  · intro h i hi
    let v := fun q : {a // a ≠ t} => i q.val
    rw [eq i v (fun _ _ => rfl)]
    apply h v
    intro a b u
    exact Subtype.ext (by
      by_contra n
      exact hi a b ((first6 hk _).mp a.property) ((first6 hk _).mp b.property) n u)

private theorem tail6 (hk : 0 < k) (hm : 0 < m) (S : Finset (Fin k → X))
    (μ : Fin m → X → ℝ) :
    (∀ j : Fin k, ⟨0,hk⟩ < j → ∀ i : Fin k → Fin m, apart6 j i →
      ∀ x, conv S j (fun a => if a < j then (fun _ => 1) else μ (i a)) x ≤ 2) ↔
    (∀ j : Fin k, j ≠ ⟨0,hk⟩ → ∀ v : {q : Fin k // j < q} → Fin m,
      Function.Injective v →
      let h : Fin k → X → ℝ := fun q y => if q < j then 1 else if a : j < q then μ (v ⟨q,a⟩) y else 0
      ∀ x, cstar S j h x ≤ 2) := by
  apply forall_congr'
  intro j
  rw [first6]
  apply forall_congr'
  intro hj
  have eq (i : Fin k → Fin m) (v : {q // j < q} → Fin m)
      (hv : ∀ q (a : j < q), i q = v ⟨q,a⟩) :
      conv S j (fun q => if q < j then (fun _ => 1) else μ (i q)) =
        cstar S j (fun q y => if q < j then 1 else if a : j < q then μ (v ⟨q,a⟩) y else 0) := by
    rw [cv6]
    apply omit6
    intro q h
    funext y
    rcases lt_or_gt_of_ne h with t|t
    · simp [t]
    · simp [t,not_lt.mpr t.le,hv q t]
  constructor
  · intro h v inj
    let i := fun q => if a : j < q then v ⟨q,a⟩ else ⟨0,hm⟩
    have r (q) (a : j < q) : i q = v ⟨q,a⟩ := dif_pos a
    intro x
    rw [← eq i v r]
    apply h i
    intro a b ha hb hn
    rw [r a ha,r b hb]
    exact fun e => hn (congrArg Subtype.val (inj e))
  · intro h i hi x
    let v := fun q : {a // j < a} => i q.val
    rw [eq i v (fun _ _ => rfl)]
    apply h v
    intro a b e
    exact Subtype.ext (by by_contra n; exact hi a b a.property b.property n e)

private theorem average6 (hm : 0 < m) (S : Finset (Fin k → X)) (j : Fin k)
    (f : Fin m → X → ℝ) (g : X → ℝ) (x : X) :
    avg univ (fun i : Fin k → Fin m => cappedConv S j (fun a => if a < j then g else f (i a)) x) =
      cavg (fun v : {q : Fin k // j < q} → Fin m =>
        ccap S j (fun q y => if q < j then g y else if a : j < q then f (v ⟨q,a⟩) y else 0) x) := by
  apply forget6 j hm
  intro i
  rw [cap6,cappedConv,cappedConv]
  have eq : conv S j (fun a => if a < j then g else f (i a)) =
      conv S j (fun q y => if q < j then g y else if _ : j < q then f (i q) y else 0) := by
    apply omit6
    intro q h
    funext y
    rcases lt_or_gt_of_ne h with t|t
    · simp [t]
    · simp [t,not_lt.mpr t.le]
  rw [eq]

private theorem goal6 (hk : 0 < k) (hm : 0 < m) (S : Finset (Fin k → X))
    (f : Fin m → X → ℝ) (g : X → ℝ) (η : ℝ) :
    (|(avg univ (fun i : Fin k → Fin m =>
         innerProd (f (i ⟨0,hk⟩)) (cappedConv S ⟨0,hk⟩ (fun a => f (i a)))) -
         innerProd g (conv S ⟨0,hk⟩ (fun _ => g))) -
      ∑ j, innerProd ((fun x => avg univ (fun i => f i x)) - g)
        (fun x => avg univ (fun i : Fin k → Fin m =>
          cappedConv S j (fun a => if a < j then g else f (i a)) x))| ≤ 2 * η) ↔
    (|cavg (fun i : Fin k → Fin m =>
        cip (f (i ⟨0,hk⟩)) (ccap S ⟨0,hk⟩ (fun q y => f (i q) y))) -
      cip g (cstar S ⟨0,hk⟩ (fun _ => g)) -
      ∑ j, cip (fun x => cavg (fun i => f i x) - g x)
        (fun x => cavg (fun v : {q : Fin k // j < q} → Fin m =>
          ccap S j (fun q y => if q < j then g y else if a : j < q then f (v ⟨q,a⟩) y else 0) x))|
       ≤ 2 * η) := by
  simp only [average6 hm S _ f g,cap6,cv6,p6,av6,Pi.sub_def]

theorem solution : Audit.A3450.claim_6 ↔ Audit.A3450s6.claim_1 := by
  classical
  constructor
  · intro H X _ k hk S hS η hη m hm μ h₀ h₁ h₂ h₃ f hf g hg
    have h := size6 hk hη hm
    exact (goal6 hk h S f g η).mp
      (H X k hk S ((hom6 S).mp hS) η m hη hm μ h₀ (by simpa only [l6] using h₁)
        ((test6 hk h S μ η).mpr h₂) ((tail6 hk h S μ).mpr h₃) f hf g hg)
  · intro H X _ _ k hk S hS η m hη hm μ h₀ h₁ h₂ h₃ f hf g hg
    have h := size6 hk hη hm
    exact (goal6 hk h S f g η).mpr
      (H X k hk S ((hom6 S).mpr hS) η hη m hm μ h₀ (by simpa only [l6] using h₁)
        ((test6 hk h S μ η).mp h₂) ((tail6 hk h S μ).mp h₃) f hf g hg)

end Sub.S3450s6
