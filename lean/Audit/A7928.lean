import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7928

open Finset Filter
abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
abbrev TupleN (n k : ℕ) := Fin k ↪ Fin n
abbrev PairOfTuples (n k : ℕ) := TupleN n k × TupleN n k

def agrees {n : ℕ} (k : ℕ) (I : Finset (PermN n)) : Prop :=
  ∀ π ∈ I, ∀ τ ∈ I, k ≤ (univ.filter fun i => π i = τ i).card

def hitsTuple {n k : ℕ} (a : PairOfTuples n k) (π : PermN n) : Prop :=
  ∀ i, π (a.1 i) = a.2 i

def isCoset {n : ℕ} (k : ℕ) (I : Finset (PermN n)) : Prop :=
  ∃ a : PairOfTuples n k, ∀ π, π ∈ I ↔ hitsTuple a π

noncomputable def indFamily {n : ℕ} (I : Finset (PermN n)) (π : PermN n) : ℝ :=
  if π ∈ I then 1 else 0

noncomputable def indCoset {n k : ℕ} (a : PairOfTuples n k) (π : PermN n) : ℝ := by
  classical exact if hitsTuple a π then 1 else 0

noncomputable def Vk (n k : ℕ) :=
  Submodule.span ℝ (Set.range (indCoset (n:=n) (k:=k)))

def binaryValues {α : Type} (f : α → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

def claim_1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ I : Finset (PermN n), agrees k I →
    I.card ≤ (n-k).factorial ∧ (I.card = (n-k).factorial ↔ isCoset k I)

def claim_2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ I : Finset (PermN n), agrees k I →
    I.card ≤ (n-k).factorial ∧ (I.card = (n-k).factorial → indFamily I ∈ Vk n k)

def quoted27 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ f : PermN n → ℝ, f ∈ Vk n k → (∀ π, 0 ≤ f π) →
    (∃ b : PairOfTuples n k → ℝ, (∀ a, 0 ≤ b a) ∧
      ∀ π, f π = ∑ a, b a * indCoset a π) ∧
    (binaryValues f → ∃ A : Finset (PairOfTuples n k), ∀ π, f π = ∑ a ∈ A, indCoset a π)

-- Filmus gives a counterexample to this quoted statement.
def claim_3 : Prop := ¬quoted27

abbrev PairMatrix (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def doubly {n : ℕ} (rows cols : Finset (Fin n)) (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ A i j) ∧
  (∀ i ∈ rows, ∑ j ∈ cols, A i j = 1) ∧
  (∀ j ∈ cols, ∑ i ∈ rows, A i j = 1)

-- Each matrix entry is used only on ordered pairs of distinct indices.
def blocks {n : ℕ} (M : PairMatrix n) : Prop :=
  ∃ (R : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → Fin n → ℝ),
    doubly univ univ R ∧ ∀ i j, doubly (univ.erase i) (univ.erase j) (B i j) ∧
      ∀ u v, u ≠ i → v ≠ j → M i u j v = R i j * B i j u v

def swapPairs {n : ℕ} (M : PairMatrix n) : PairMatrix n := fun i u j v => M u i v j

def convexPerm {n : ℕ} (M : PairMatrix n) : Prop :=
  ∃ b : PermN n → ℝ, (∀ π, 0 ≤ b π) ∧ ∑ π, b π = 1 ∧
    ∀ i u j v, i ≠ u → j ≠ v →
      M i u j v = ∑ π, if π i = j ∧ π u = v then b π else 0

def quoted29 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : PairMatrix n, (blocks M ∧ blocks (swapPairs M)) ↔ convexPerm M

def claim_4 : Prop := ¬quoted29

abbrev SliceN (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

noncomputable def positiveMon {n k : ℕ} (A : Finset (Fin n)) (x : SliceN n k) : ℝ :=
  if A ⊆ x.val then 1 else 0

-- Square-free monomials span the restrictions of polynomials on the Boolean slice.
def atMostDeg {n k : ℕ} (f : SliceN n k → ℝ) (d : ℕ) : Prop :=
  f ∈ Submodule.span ℝ {h | ∃ A : Finset (Fin n), A.card ≤ d ∧ h = positiveMon A}

def exactDeg {n k : ℕ} (f : SliceN n k → ℝ) (d : ℕ) : Prop :=
  atMostDeg f d ∧ ∀ e < d, ¬atMostDeg f e

abbrev Literals (n d : ℕ) := Fin d → Fin n × Bool

def fires {n k d : ℕ} (L : Literals n d) (x : SliceN n k) : Prop :=
  ∀ i, (L i).1 ∈ x.val ↔ (L i).2 = true

noncomputable def mon {n k d : ℕ} (L : Literals n d) (x : SliceN n k) : ℝ := by
  classical exact if fires L x then 1 else 0

def quoted27J : Prop :=
  ∀ n k d : ℕ, k ≤ n → ∀ f : SliceN n k → ℝ, exactDeg f d → (∀ x, 0 ≤ f x) →
    (∃ b : Literals n d → ℝ, (∀ L, 0 ≤ b L) ∧ ∀ x, f x = ∑ L, b L * mon L x) ∧
    (binaryValues f → ∃ A : Finset (Literals n d), ∀ x, f x = ∑ L ∈ A, mon L x)

def claim_5 : Prop := ¬quoted27J

theorem obstruction {X T : Type} (f : X → ℝ) (w : T → X → ℝ)
    (pos : ∀ t x, 0 ≤ w t x) (x : X) (val : f x = 1)
    (miss : ∀ t, ∃ y, f y = 0 ∧ w t y = w t x) :
    ¬ ∃ A : Finset T, ∀ y, f y = ∑ t ∈ A, w t y := by
  rintro ⟨A,h⟩
  have nil (t) (ht : t ∈ A) : w t x = 0 := by
    obtain ⟨y,z,u⟩ := miss t
    exact le_antisymm (u ▸ (single_le_sum (f := fun i => w i y)
      (fun i _ => pos i y) ht).trans ((h y).symm.trans z).le) (pos t x)
  have bad := h x
  rw [sum_eq_zero nil,val] at bad
  exact one_ne_zero bad

def firstThree (i : Fin 6) : Bool := decide (i.val < 3)

noncomputable def equalThree (b : Fin 6 → Bool) : ℝ :=
  if b 0 = b 1 ∧ b 1 = b 2 then 1 else 0

theorem alwaysBinary (b : Fin 6 → Bool) : equalThree b = 0 ∨ equalThree b = 1 := by
  unfold equalThree
  split <;> simp

theorem crossing (u v : Fin 6) :
    ∃ π : PermN 6, π u = u ∧ π v = v ∧
      equalThree (fun i => firstThree (π i)) = 0 := by
  have finite : ∀ x y : Fin 6, ∃ a b : Fin 6,
      Equiv.swap a b x = x ∧ Equiv.swap a b y = y ∧
      ¬ (firstThree (Equiv.swap a b 0) = firstThree (Equiv.swap a b 1) ∧
        firstThree (Equiv.swap a b 1) = firstThree (Equiv.swap a b 2)) := by decide
  obtain ⟨a,b,h,j,t⟩ := finite u v
  exact ⟨Equiv.swap a b,h,j,ite_eq_right t⟩

theorem fixingTwo {d : ℕ} (hd : d ≤ 2) (idx : Fin d → Fin 6) :
    ∃ π : PermN 6, (∀ i, π (idx i) = idx i) ∧
      equalThree (fun i => firstThree (π i)) = 0 := by
  let atIndex (i : ℕ) := if h : i < d then idx ⟨i,h⟩ else 0
  obtain ⟨π,h,j,z⟩ := crossing (atIndex 0) (atIndex 1)
  refine ⟨π,fun i => ?_,z⟩
  have p : π (atIndex i.val) = atIndex i.val := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e|e
    · rwa [e]
    rwa [e]
  simpa [atIndex,i.isLt] using p

theorem pairProjection (a : TupleN 6 2) (w : TupleN 6 2 → ℝ) :
    (fun π : PermN 6 => w (a.trans π.toEmbedding)) ∈ Vk 6 2 := by
  classical
  have eq : (fun π : PermN 6 => w (a.trans π.toEmbedding)) =
      ∑ b, w b • indCoset (a,b) := by
    funext π
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [sum_eq_single (a.trans π.toEmbedding)]
    · have hit : hitsTuple (a,a.trans π.toEmbedding) π := fun _ => rfl
      simp [indCoset,hit]
    · intro b _ ne
      have no : ¬hitsTuple (a,b) π := by
        intro e
        exact ne (Function.Embedding.ext fun i => (e i).symm)
      simp [indCoset,no]
    simp
  rw [eq]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a,b),rfl⟩)

def tupleTwo (i j : Fin 6) (ne : i ≠ j) : TupleN 6 2 :=
  ⟨![i,j],by intro a b e;fin_cases a <;> fin_cases b <;> simp_all [Ne.symm ne]⟩

noncomputable def pairAgree (i j : Fin 6) (π : PermN 6) : ℝ :=
  if firstThree (π i) = firstThree (π j) then 1 else 0

theorem pairAgree_mem (i j : Fin 6) (ne : i ≠ j) : pairAgree i j ∈ Vk 6 2 :=
  pairProjection (tupleTwo i j ne)
    (fun b => if firstThree (b 0) = firstThree (b 1) then 1 else 0)

noncomputable def tripleTest (π : PermN 6) := equalThree (fun i => firstThree (π i))

theorem testInSpan : tripleTest ∈ Vk 6 2 := by
  let oneF : PermN 6 → ℝ := fun _ => 1
  have oneMem : oneF ∈ Vk 6 2 := pairProjection (tupleTwo 0 1 (by decide)) (fun _ => 1)
  have id : tripleTest =
      (1/2:ℝ) • (pairAgree 0 1 + pairAgree 1 2 + pairAgree 0 2 - oneF) := by
    funext π
    simp only [tripleTest,equalThree,oneF,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      smul_eq_mul,pairAgree]
    have formula (x y z : Bool) :
        (if x = y ∧ y = z then (1:ℝ) else 0) =
          1/2 * (((if x = y then 1 else 0)+(if y = z then 1 else 0)+
          (if x = z then 1 else 0))-1) := by
      cases x <;> cases y <;> cases z <;> norm_num
    exact formula _ _ _
  rw [id]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (pairAgree_mem 0 1 (by decide)) (pairAgree_mem 1 2 (by decide)))
    (pairAgree_mem 0 2 (by decide))) oneMem)

theorem prove_claim_3 : claim_3 := by
  intro all
  have bool : binaryValues tripleTest := fun _ => alwaysBinary _
  have pos (π) : 0 ≤ tripleTest π := by rcases bool π with h|h <;> simp [h]
  apply obstruction tripleTest (indCoset (k:=2)) _ (Equiv.refl _ : PermN 6) _ _
    ((all 6 2 (by decide) (by decide) tripleTest testInSpan pos).2 bool)
  · intro t x
    unfold indCoset
    split <;> norm_num
  · norm_num [tripleTest,equalThree,firstThree]
  intro t
  obtain ⟨π,h,z⟩ := fixingTwo (d:=2) le_rfl t.1
  refine ⟨π,z,?_⟩
  simp [indCoset,hitsTuple,h]

abbrev Four := Fin 4
abbrev Table := Four → Four → Four → Four → ℕ

-- Four times the displayed entries. The second ordering fixes the repeated row label.
def table : Table :=
  ![![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
  ![![0,0,1,0],![0,0,0,0],![0,0,0,1],![1,1,0,0]],
  ![![0,0,0,1],![0,0,0,0],![1,0,0,0],![0,1,1,0]],
  ![![0,1,0,0],![0,0,0,0],![0,1,0,0],![1,0,1,0]]],
  ![![![0,0,0,1],![1,0,0,0],![0,0,0,1],![0,0,1,0]],
  ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
  ![![0,0,1,0],![0,0,0,1],![0,1,0,0],![1,0,0,0]],
  ![![0,1,0,0],![0,0,1,0],![1,0,0,0],![0,1,0,0]]],
  ![![![0,0,0,1],![0,0,1,0],![0,0,0,1],![1,0,0,0]],
  ![![0,1,0,0],![0,0,0,1],![1,0,0,0],![0,0,1,0]],
  ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
  ![![0,0,1,0],![1,0,0,0],![0,1,0,0],![0,1,0,0]]],
  ![![![0,0,1,0],![0,0,0,2],![1,0,0,0],![0,0,0,0]],
  ![![0,0,0,1],![1,0,1,0],![0,1,0,0],![0,0,0,0]],
  ![![0,1,0,0],![1,0,1,0],![0,0,0,1],![0,0,0,0]],
  ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]]]

def coarse : Four → Four → ℕ :=
  ![![1,0,1,2],![1,1,1,1],![1,1,1,1],![1,2,1,0]]

def fine (W : Table) (i j u v : Four) : ℕ :=
  if coarse i j = 0 then 2 else (6 * W i u j v) / coarse i j

def reversedTable : Table := fun i u j v => table u i v j

theorem coarseCheck :
    (∀ i, ∑ j, coarse i j = 4) ∧ (∀ j, ∑ i, coarse i j = 4) := by decide +kernel

def checkStrips (W : Table) : Prop :=
  (∀ i j u : Four, u ≠ i → ∑ v ∈ univ.erase j, fine W i j u v = 6) ∧
  (∀ i j v : Four, v ≠ j → ∑ u ∈ univ.erase i, fine W i j u v = 6) ∧
  (∀ i j u v : Four, u ≠ i → v ≠ j → 6*W i u j v = coarse i j * fine W i j u v)

theorem tableCheck : checkStrips table := by unfold checkStrips; decide +kernel
theorem reversedCheck : checkStrips reversedTable := by unfold checkStrips; decide +kernel

noncomputable def realTable (W : Table) : PairMatrix 4 :=
  fun i u j v => (W i u j v : ℝ)/4

theorem asBlocks {W : Table} (check : checkStrips W) : blocks (realTable W) := by
  refine ⟨fun i j => (coarse i j : ℝ)/4,fun i j u v => (fine W i j u v : ℝ)/6,
    ⟨fun _ _ _ _ => by positivity,?_,?_⟩,?_⟩
  · intro i _
    rw [← sum_div,← Nat.cast_sum,coarseCheck.1]
    norm_num
  · intro j _
    rw [← sum_div,← Nat.cast_sum,coarseCheck.2]
    norm_num
  intro i j
  refine ⟨⟨fun _ _ _ _ => by positivity,?_,?_⟩,?_⟩
  · intro u hu
    rw [← sum_div,← Nat.cast_sum,check.1 i j u (mem_erase.mp hu).1]
    norm_num
  · intro v hv
    rw [← sum_div,← Nat.cast_sum,check.2.1 i j v (mem_erase.mp hv).1]
    norm_num
  intro u v ui vj
  have eq : 6*(W i u j v:ℝ) = (coarse i j:ℝ)*(fine W i j u v:ℝ) := by
    exact_mod_cast check.2.2 i j u v ui vj
  unfold realTable
  linarith

-- Simultaneously reversing both ordered pairs preserves every induced matrix.
theorem reversal {n : ℕ} {M : PairMatrix n} (h : convexPerm M)
    (i u j v : Fin n) (iu : i ≠ u) (jv : j ≠ v) : M i u j v = M u i v j := by
  obtain ⟨b,_,_,hb⟩ := h
  rw [hb _ _ _ _ iu jv,hb _ _ _ _ iu.symm jv.symm]
  exact sum_congr rfl fun π _ => by simp only [and_comm]

theorem prove_claim_4 : claim_4 := by
  intro h
  have f := (h 4 (by decide) (realTable table)).mp
    ⟨asBlocks tableCheck,asBlocks reversedCheck⟩
  have eq := reversal f 0 1 0 2 (by decide) (by decide)
  rw [realTable,realTable,show table 0 1 0 2 = 1 by decide,
    show table 1 0 2 0 = 0 by decide] at eq
  norm_num at eq

def bit (x : SliceN 6 3) (i : Fin 6) : Bool := decide (i ∈ x.val)
noncomputable def onSlice (x : SliceN 6 3) : ℝ := equalThree (bit x)

noncomputable def pairBit (i j : Fin 6) (x : SliceN 6 3) : ℝ :=
  if bit x i = bit x j then 1 else 0

noncomputable def space2 := Submodule.span ℝ
  {h : SliceN 6 3 → ℝ | ∃ A : Finset (Fin 6), A.card ≤ 2 ∧ h = positiveMon A}

theorem belongs2 (A : Finset (Fin 6)) (h : A.card ≤ 2) :
    positiveMon (k:=3) A ∈ space2 := Submodule.subset_span ⟨A,h,rfl⟩

theorem bitInSpace (i j : Fin 6) : pairBit i j ∈ space2 := by
  have deg : ({i,j} : Finset (Fin 6)).card ≤ 2 :=
    (card_insert_le i {j}).trans (by simp)
  have eq : pairBit i j =
      positiveMon ∅ - positiveMon {i} - positiveMon {j} + (2:ℝ) • positiveMon {i,j} := by
    funext x
    by_cases u : i ∈ x.val <;> by_cases v : j ∈ x.val <;>
      norm_num [pairBit,bit,positiveMon,u,v,Finset.insert_subset_iff]
  rw [eq]
  exact space2.add_mem (space2.sub_mem
    (space2.sub_mem (belongs2 _ (by simp)) (belongs2 _ (by simp))) (belongs2 _ (by simp)))
    (space2.smul_mem _ (belongs2 _ deg))

theorem sliceBound : atMostDeg onSlice 2 := by
  have id : onSlice = (1/2:ℝ) •
      (pairBit 0 1 + pairBit 1 2 + pairBit 0 2 - positiveMon ∅) := by
    funext x
    simp only [onSlice,equalThree,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      smul_eq_mul,pairBit,positiveMon,Finset.empty_subset,ite_true]
    have formula (a b c : Bool) :
        (if a = b ∧ b = c then (1:ℝ) else 0) =
          1/2 * (((if a = b then 1 else 0)+(if b = c then 1 else 0)+
          (if a = c then 1 else 0))-1) := by
      cases a <;> cases b <;> cases c <;> norm_num
    exact formula _ _ _
  rw [id]
  exact space2.smul_mem _ (space2.sub_mem (space2.add_mem
    (space2.add_mem (bitInSpace _ _) (bitInSpace _ _)) (bitInSpace _ _)) (belongs2 _ (by simp)))

def sampleSlice (π : PermN 6) : SliceN 6 3 :=
  ⟨({0,1,2} : Finset (Fin 6)).map π.symm.toEmbedding,by rw [card_map];decide⟩

theorem bit_sample (π : PermN 6) (i : Fin 6) : bit (sampleSlice π) i = firstThree (π i) := by
  have a : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ↔ x.val < 3 := by decide
  have e : i ∈ (sampleSlice π).val ↔ (π i).val < 3 := by
    rw [← a]
    change i ∈ ({0,1,2} : Finset (Fin 6)).map π.symm.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    intro hx
    exact ⟨π i,by simpa using hx,π.symm_apply_apply i⟩
  simp [bit,firstThree,e]

theorem prove_claim_5 : claim_5 := by
  classical
  intro all
  have existsDeg : ∃ d, atMostDeg onSlice d := ⟨2,sliceBound⟩
  let d := Nat.find existsDeg
  have le : d ≤ 2 := Nat.find_min' existsDeg sliceBound
  have deg : exactDeg onSlice d := ⟨Nat.find_spec existsDeg,fun _ h => Nat.find_min existsDeg h⟩
  have bool : binaryValues onSlice := fun _ => alwaysBinary _
  have pos (x) : 0 ≤ onSlice x := by rcases bool x with h|h <;> simp [h]
  apply obstruction onSlice (mon (d:=d)) _ (sampleSlice (Equiv.refl _)) _ _
    ((all 6 3 d (by decide) onSlice deg pos).2 bool)
  · intro t x
    unfold mon
    split <;> norm_num
  · norm_num [onSlice,equalThree,bit_sample,firstThree]
  intro L
  obtain ⟨π,h,z⟩ := fixingTwo le (fun i => (L i).1)
  refine ⟨sampleSlice π,?_,?_⟩
  · have eq : bit (sampleSlice π) = (fun i => firstThree (π i)) := funext (bit_sample π)
    rwa [onSlice,eq]
  have keep : fires L (sampleSlice π) ↔ fires L (sampleSlice (Equiv.refl _)) := by
    apply forall_congr'
    intro i
    have e : bit (sampleSlice π) (L i).1 = bit (sampleSlice (Equiv.refl _)) (L i).1 := by
      rw [bit_sample,bit_sample,h i];rfl
    have u : (L i).1 ∈ (sampleSlice π).val ↔ (L i).1 ∈ (sampleSlice (Equiv.refl _)).val := by
      exact (decide_eq_true_iff (p := _)).symm.trans
        ((congrArg (fun v => v = true) e).to_iff.trans decide_eq_true_iff)
    exact iff_congr u Iff.rfl
  simp [mon,keep]

end Audit.A7928
