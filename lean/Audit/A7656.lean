import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7656

open MeasureTheory
open scoped Classical

abbrev Ambient (n : ℕ) := Fin n → ℝ

-- Page 20 defines the two portions using strict inequalities.
def halfVolume {n : ℕ} (U : Set (Ambient n)) (f : Ambient n → ℝ) (c : ℝ) : Prop :=
  volume (U ∩ {x | f x < c}) = volume U / 2 ∧
  volume (U ∩ {x | c < f x}) = volume U / 2

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : Fin n → Set (Ambient n),
    (∀ i, IsOpen (U i)) → (∀ i, volume (U i) < ⊤) →
    ∃ (f : Ambient n →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ ∀ i, halfVolume (U i) f c

def claim_2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ d → ∀ U : Fin ((n+d).choose n - 1) → Set (Ambient n),
    (∀ i, IsOpen (U i)) → (∀ i, volume (U i) < ⊤) →
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
      ∀ i, halfVolume (U i) (fun x => MvPolynomial.eval x p) 0

open scoped Classical

-- A simplex is a list of vertices. Cochains have values modulo 2.
abbrev Bit2 := ZMod 2
abbrev Cochain (E : Type) := List E → Bit2
variable {E A : Type}

theorem twice_bit (x : Bit2) : x+x = 0 := by
  rw [← two_mul, show (2:Bit2) = 0 by decide,zero_mul]

def cob (F : Cochain E) : Cochain E
  | [] => 0
  | x :: s => F s + cob (fun t => F (x::t)) s

theorem cob_add (F G : Cochain E) (s : List E) :
    cob (fun t => F t + G t) s = cob F s + cob G s := by
  induction s generalizing F G with
  | nil => simp [cob]
  | cons x s ih =>
    simp only [cob]
    rw [ih (fun t => F (x::t)) (fun t => G (x::t))]
    abel

theorem cob_twice (F : Cochain E) (s : List E) : cob (cob F) s = 0 := by
  induction s generalizing F with
  | nil => rfl
  | cons x s ih =>
    rw [cob]
    have eq : (fun t => cob F (x::t)) = fun t => F t + cob (fun v => F (x::v)) t := rfl
    rw [eq,cob_add,ih,add_zero,twice_bit]

theorem cob_map (f : E → A) (F : Cochain A) (s : List E) :
    cob F (s.map f) = cob (fun t => F (t.map f)) s := by
  induction s generalizing F with
  | nil => rfl
  | cons x s ih =>
    simp only [List.map_cons,cob]
    rw [ih (fun t => F (f x::t))]

-- A face is obtained by omitting one vertex.
def FaceOf (t s : List E) := ∃ l r x, s = l ++ x::r ∧ t = l ++ r

theorem face_size {t s : List E} (h : FaceOf t s) : t.length+1 = s.length := by
  obtain ⟨l,r,x,rfl,rfl⟩ := h
  simp; omega

theorem face_mem {t s : List E} (h : FaceOf t s) {x} (hx : x ∈ t) : x ∈ s := by
  obtain ⟨l,r,y,rfl,rfl⟩ := h
  simp at hx ⊢
  tauto

theorem cob_congr {F G : Cochain E} {s : List E}
    (h : ∀ t, FaceOf t s → F t = G t) : cob F s = cob G s := by
  induction s generalizing F G with
  | nil => rfl
  | cons x s ih =>
    rw [cob,cob,h s ⟨[],s,x,rfl,rfl⟩]
    congr 1
    apply ih
    rintro t ⟨l,r,y,hs,ht⟩
    exact h _ ⟨x::l,r,y,by simp [hs],by simp [ht]⟩

theorem cob_zero (s : List E) : cob (fun _ => 0) s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simpa only [cob,zero_add] using ih

def SymmetricC (F : Cochain E) := ∀ s t : List E, s.Perm t → F s = F t

theorem cob_symmetric (F : Cochain E) (hf : SymmetricC F) : SymmetricC (cob F) := by
  intro s t perm
  induction perm generalizing F with
  | nil => rfl
  | cons x h ih =>
    simp only [cob]
    rw [hf _ _ h,ih (fun t => F (x::t)) (fun _ _ q => hf _ _ (q.cons _))]
  | swap x y s =>
    simp only [cob]
    have e : (fun u => F (y::x::u)) = (fun u => F (x::y::u)) :=
      funext fun u => hf _ _ (List.Perm.swap _ _ _)
    rw [e]
    abel
  | trans _ _ ih jh => exact (ih F hf).trans (jh F hf)

theorem perm_dup (s : List E) (h : ¬ s.Nodup) :
    ∃ x t, s.Perm (x::x::t) := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases ha : a ∈ s
    · exact ⟨a,_,(List.perm_cons_erase ha).cons a⟩
    obtain ⟨x,t,e⟩ := ih (by simpa [ha] using h)
    exact ⟨x,a::t,(e.cons a).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons x))⟩

theorem cob_dup {F : Cochain E} (hf : SymmetricC F) {s : List E} (h : ¬ s.Nodup)
    (deg : ∀ t : List E, t.length+1 = s.length → ¬t.Nodup → F t = 0) :
    cob F s = 0 := by
  obtain ⟨x,t,perm⟩ := perm_dup s h
  rw [cob_symmetric F hf _ _ perm,cob,cob,← add_assoc,twice_bit,zero_add]
  apply Eq.trans _ (cob_zero t)
  apply cob_congr
  intro v hv
  apply deg
  · have := face_size hv
    rw [perm.length_eq]
    simp; omega
  simp

abbrev Colour (d : ℕ) := Fin d × Bool
variable {d : ℕ}

def flipC (x : Colour d) : Colour d := (x.1,!x.2)

def positiveFlag (s : List (Colour d)) : Prop :=
  ∃ x ∈ s, x.2 = true ∧ ∀ y ∈ s, x.1 ≤ y.1

def coherent (s : List (Colour d)) : Prop := ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y

-- The choice of the sign of the least label is independent of permutations.
theorem flipFlag {s : List (Colour d)} (ne : s ≠ []) (good : coherent s) :
    positiveFlag (s.map flipC) ↔ ¬ positiveFlag s := by
  constructor
  · rintro ⟨v,hv,b,m⟩ ⟨w,hw,bb,m'⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have l : x.1 ≤ w.1 := m (flipC w) (List.mem_map_of_mem hw)
    have eq := good x hx w hw (le_antisymm l (m' x hx))
    subst x
    simp [flipC,bb] at b
  intro no
  have non : s.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s ne
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨x,hx,min⟩ := s.toFinset.exists_min_image Prod.fst non
  have h := List.mem_toFinset.mp hx
  have b : x.2 ≠ true := fun e => no ⟨x,h,e,fun y hy => min y (List.mem_toFinset.mpr hy)⟩
  refine ⟨flipC x,List.mem_map_of_mem h,by simp [flipC,b],?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact min z (List.mem_toFinset.mpr hz)

noncomputable def altC (d : ℕ) : ℕ → Cochain (Colour d)
  | 0 => fun _ => 1
  | n+1 => fun s => if positiveFlag s then cob (altC d n) s else 0

theorem alt_next (n : ℕ) (s : List (Colour d)) :
    altC d (n+1) s = if positiveFlag s then cob (altC d n) s else 0 := by
  simp only [altC]

theorem alt_sym (n) : SymmetricC (altC d n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro s t e
    have eq : positiveFlag s ↔ positiveFlag t := by
      simp only [positiveFlag,e.mem_iff]
    rw [alt_next,alt_next,cob_symmetric _ ih _ _ e]
    simp only [eq]

theorem alt_dup (n) (s : List (Colour d)) (l : s.length = n) (dup : ¬s.Nodup) : altC d n s = 0 := by
  induction n generalizing s with
  | zero => simp at l; simp [l] at dup
  | succ n ih =>
    have a := cob_dup (alt_sym (d:=d) n) dup (fun t e h => ih t (by omega) h)
    rw [alt_next,a]; simp

theorem bit_cancel {x y : Bit2} (h : x+y = 0) : x = y :=
  add_right_cancel (h.trans (twice_bit y).symm)

theorem fan_identity (n : ℕ) (s : List (Colour d)) (l : s.length = n+1) (good : coherent s) :
    altC d (n+1) s + altC d (n+1) (s.map flipC) = cob (altC d n) s := by
  induction n generalizing s with
  | zero =>
    have h : cob (altC d 0) (s.map flipC) = cob (altC d 0) s := by
      rw [cob_map]; rfl
    have ne : s ≠ [] := by intro e; simp [e] at l
    rw [alt_next,alt_next,h]
    by_cases flag : positiveFlag s <;> simp [flipFlag ne good,flag]
  | succ n ih =>
    have h : cob (altC d (n+1)) s = cob (altC d (n+1)) (s.map flipC) := by
      apply bit_cancel
      rw [cob_map,← cob_add]
      apply Eq.trans _ (cob_twice (altC d n) s)
      apply cob_congr
      intro t ht
      apply ih t (by have := face_size ht;omega)
      exact fun x hx y hy => good _ (face_mem ht hx) _ (face_mem ht hy)
    have ne : s ≠ [] := by intro e; simp [e] at l
    rw [alt_next (n+1),alt_next (n+1),← h]
    by_cases flag : positiveFlag s <;> simp only [flipFlag ne good,flag] <;> simp

theorem alt_top (s : List (Colour d)) (l : s.length = d+1) (good : coherent s) :
    altC d (d+1) s = 0 := by
  apply alt_dup _ _ l
  intro nd
  have nod : (s.map Prod.fst).Nodup := List.Nodup.map_on good nd
  have := nod.length_le_card
  simp [l] at this

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def middle (s : List E) := (s.length:ℝ)⁻¹ • s.sum
def opp (s : List E) := s.map Neg.neg
def symmetricSum (F : Cochain E) : Cochain E := fun s => F s + F (opp s)
def prepend (x : E) (F : Cochain E) : Cochain E := fun s => F (x::s)

theorem opp_twice (s : List E) : opp (opp s) = s := by simp [opp]
theorem mid_opp (s : List E) : middle (opp s) = -middle s := by
  have e : (s.map Neg.neg).sum = -s.sum := by
    induction s with
    | nil => simp
    | cons x s ih => simp [ih,add_comm]
  simp [middle,opp,e]

-- Evaluate a cochain on all flags of faces in a barycentric subdivision.
noncomputable def divide : ℕ → Cochain E → Cochain E
  | 0, F => F
  | n+1, F => fun s => cob (divide n (prepend (middle s) F)) s

theorem divide_step (n : ℕ) (F : Cochain E) (s) :
    divide (n+1) F s = cob (divide n (prepend (middle s) F)) s := rfl

theorem divide_add (n : ℕ) (F G : Cochain E) : divide n (F+G) = divide n F + divide n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    funext s
    simp only [Pi.add_apply,divide_step]
    rw [show prepend (middle s) (F+G) = prepend (middle s) F + prepend (middle s) G from rfl,ih]
    exact cob_add _ _ _

theorem prepend_boundary (x : E) (F : Cochain E) :
    prepend x (cob F) = F + cob (prepend x F) := rfl

theorem divide_boundary (n : ℕ) (F : Cochain E) : divide (n+1) (cob F) = cob (divide n F) := by
  induction n generalizing F with
  | zero =>
    funext s
    rw [divide_step,prepend_boundary]
    change cob (fun t => F t + cob (prepend (middle s) F) t) s = cob F s
    rw [cob_add,cob_twice,add_zero]
  | succ n ih =>
    funext s
    rw [divide_step,prepend_boundary,divide_add,ih]
    exact (cob_add _ _ _).trans (by rw [cob_twice,add_zero])

theorem divide_opp (n : ℕ) (F : Cochain E) :
    divide n (fun s => F (opp s)) = fun s => divide n F (opp s) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    funext s
    change divide (n+1) _ s = divide (n+1) F (opp s)
    rw [divide_step,divide_step,mid_opp]
    rw [show prepend (middle s) (fun t => F (opp t)) =
      (fun t => prepend (-middle s) F (opp t)) from rfl,ih]
    exact (cob_map Neg.neg _ s).symm

noncomputable def refineFlags (n : ℕ) : ℕ → Cochain E → Cochain E
  | 0, F => F
  | m+1, F => divide n (refineFlags n m F)

theorem flags_boundary (n m : ℕ) (F : Cochain E) :
    refineFlags (n+1) m (cob F) = cob (refineFlags n m F) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [refineFlags,ih,divide_boundary]; rfl

theorem flags_sym (n m : ℕ) (F : Cochain E) :
    refineFlags n m (symmetricSum F) = symmetricSum (refineFlags n m F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [refineFlags,ih]
    change divide n (refineFlags n m F + (fun t => refineFlags n m F (opp t))) = _
    rw [divide_add,divide_opp]
    rfl

def halfChain : List E → Cochain E → Bit2
  | [], F => F []
  | [x], F => F [x]
  | x::y::s, F => halfChain (y::s) (symmetricSum (prepend x F))

theorem half_add (s : List E) (F G : Cochain E) :
    halfChain s (F+G) = halfChain s F + halfChain s G := by
  induction s generalizing F G with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      have e : symmetricSum (prepend x (F+G)) =
          symmetricSum (prepend x F) + symmetricSum (prepend x G) := by
        funext t; simp only [symmetricSum,prepend,Pi.add_apply]; abel
      rw [halfChain,e,ih,halfChain,halfChain]

theorem half_zero (s : List E) : halfChain s (0 : Cochain E) = 0 := by
  have e := half_add s 0 0
  rw [add_zero,twice_bit] at e
  exact e

theorem twice_symmetric (F : Cochain E) : symmetricSum (symmetricSum F) = 0 := by
  funext s
  simp only [symmetricSum,opp_twice,Pi.zero_apply]
  rw [add_comm (F (opp s)) (F s),twice_bit]

theorem sym_cob (F : Cochain E) : symmetricSum (cob F) = cob (symmetricSum F) := by
  funext s
  unfold symmetricSum opp; rw [cob_map,cob_add]

theorem half_boundary (x : E) (s : List E) (F : Cochain E) (ne : s ≠ []) :
    halfChain (x::s) (cob F) = halfChain s (symmetricSum F) := by
  induction s generalizing F x with
  | nil => contradiction
  | cons y s ih =>
    have e : symmetricSum (prepend x (cob F)) =
        symmetricSum F + cob (symmetricSum (prepend x F)) := by
      rw [prepend_boundary,← sym_cob]
      funext t; simp only [symmetricSum,Pi.add_apply]; abel
    rw [halfChain,e,half_add]
    have z : halfChain (y::s) (cob (symmetricSum (prepend x F))) = 0 := by
      by_cases b : s = []
      · subst s
        simp [halfChain,cob,symmetricSum,opp,twice_bit]
      rw [ih _ _ b,twice_symmetric,half_zero]
    rw [z,add_zero]

theorem mid_rec (x : E) (s : List E) :
    middle (x::s) = (1/((s.length:ℝ)+1)) • x +
      ((s.length:ℝ)/((s.length:ℝ)+1)) • middle s := by
  by_cases e : s = []
  · simp [e,middle]
  have ne : (s.length:ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil e).ne'
  unfold middle
  rw [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,smul_add,one_div,smul_smul]
  congr 2
  field_simp

theorem middle_mem {s : List E} {U : Set E} (cv : Convex ℝ U)
    (ne : s ≠ []) (mem : ∀ v ∈ s, v ∈ U) : middle s ∈ U := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    have u := mem x (List.mem_cons_self ..)
    by_cases z : s = []
    · simpa [z,middle] using u
    rw [mid_rec]
    refine cv u (ih z (fun v h => mem _ (List.mem_cons_of_mem _ h))) (by positivity)
      (by positivity) ?_
    field_simp; ring

def meshLE (s : List E) (δ : ℝ) := ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ

theorem middle_close {s : List E} {δ : ℝ} {N : ℕ} (pos : 0 < N)
    (size : s.length ≤ N) (bound : meshLE s δ) (nn : 0 ≤ δ) (x : E) (hx : x ∈ s) :
    dist (middle s) x ≤ (((N:ℝ)-1)/N)*δ := by
  obtain ⟨l,r,e⟩ := List.append_of_mem hx
  let t := l ++ r
  have perm : s.Perm (x::t) := by
    rw [e]; exact (List.perm_cons_append_cons x (List.Perm.refl t)).symm
  have eq : middle s = middle (x::t) := by unfold middle; rw [perm.sum_eq,perm.length_eq]
  have nt : (t.length:ℝ)+1 ≤ N := by exact_mod_cast (perm.length_eq ▸ size : (x::t).length ≤ N)
  have np : (0:ℝ) < N := by positivity
  have one : (1:ℝ) ≤ N := by exact_mod_cast pos
  rw [eq]
  by_cases h : t = []
  · simp only [h,middle,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero,
      Nat.zero_add,Nat.cast_one,inv_one,one_smul,dist_self]
    exact mul_nonneg (div_nonneg (by linarith) np.le) nn
  have sub (v) (hv : v ∈ t) : v ∈ Metric.closedBall x δ :=
    bound _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ hv)) _ hx
  have ok : dist (middle t) x ≤ δ := middle_mem (convex_closedBall _ _) h sub
  let a := (t.length:ℝ)/((t.length:ℝ)+1)
  have ap : 0 ≤ a := by unfold a; positivity
  have le : a ≤ ((N:ℝ)-1)/N := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) np]
    linarith
  have fac : 1/((t.length:ℝ)+1) = 1-a := by unfold a; field_simp;ring
  have subeq : middle (x::t)-x = a • (middle t - x) := by
    rw [mid_rec,fac,sub_smul,one_smul,smul_sub]; abel
  rw [dist_eq_norm,subeq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ap,← dist_eq_norm]
  exact mul_le_mul le ok dist_nonneg (ap.trans le)

theorem divide_local {s : List E} {U : Set E} {δ : ℝ} {N n : ℕ} (pos : 0 < N)
    (size : s.length = n) (sm : n ≤ N) (cv : Convex ℝ U)
    (inside : ∀ v ∈ s, v ∈ U) (bound : meshLE s δ) (nn : 0 ≤ δ)
    {F G : Cochain E}
    (agree : ∀ t : List E, t.length = n → (∀ v ∈ t, v ∈ U) →
      meshLE t ((((N:ℝ)-1)/N)*δ) → F t = G t) :
    divide n F s = divide n G s := by
  induction n generalizing s U F G with
  | zero =>
    have eq := List.length_eq_zero_iff.mp size
    subst s
    exact agree [] rfl (by simp) (by simp [meshLE])
  | succ n ih =>
    have ne : s ≠ [] := by intro e; simp [e] at size
    let r := (((N:ℝ)-1)/N)*δ
    have nr : 0 ≤ r := mul_nonneg (div_nonneg
      (sub_nonneg.mpr (by exact_mod_cast pos)) (by positivity)) nn
    have mem := middle_mem cv ne inside
    rw [divide_step,divide_step]
    apply cob_congr
    intro t ht
    have l := face_size ht
    let V := U ∩ Metric.closedBall (middle s) r
    have iv (v) (hv : v ∈ t) : v ∈ V := by
      have hv' := face_mem ht hv
      exact ⟨inside _ hv',Metric.mem_closedBall.mpr (by rw [dist_comm]; exact middle_close pos (by omega) bound nn _ hv')⟩
    have bd : meshLE t δ := fun _ h _ k => bound _ (face_mem ht h) _ (face_mem ht k)
    refine ih (by omega) (by omega) (cv.inter (convex_closedBall (middle s) r))
      iv bd ?_
    intro u hu hv hmesh
    apply agree
    · simp [hu]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact mem
      exact (hv _ hx).1
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · rwa [dist_self]
    · rw [dist_comm];exact (hv _ hy).2
    · exact (hv _ hx).2
    exact hmesh _ hx _ hy

theorem flags_local {s : List E} {U : Set E} {δ : ℝ} {N : ℕ} (pos : 0 < N)
    (sm : s.length ≤ N) (cv : Convex ℝ U) (inside : ∀ v ∈ s, v ∈ U)
    (bound : meshLE s δ) (nn : 0 ≤ δ) (m : ℕ)
    {F G : Cochain E}
    (agree : ∀ t : List E, t.length = s.length → (∀ v ∈ t, v ∈ U) →
      meshLE t ((((N:ℝ)-1)/N)^m * δ) → F t = G t) :
    refineFlags s.length m F s = refineFlags s.length m G s := by
  induction m generalizing s δ with
  | zero => exact agree s rfl inside (by simpa using bound)
  | succ m ih =>
    have non : 0 ≤ ((N:ℝ)-1)/N := div_nonneg (sub_nonneg.mpr (by exact_mod_cast pos)) (by positivity)
    change divide s.length _ s = divide s.length _ s
    refine divide_local pos rfl sm cv inside bound nn ?_
    intro t l hi b
    rw [← l]
    refine ih (by omega) hi b (mul_nonneg non nn) ?_
    intro u hu hv h
    apply agree _ (hu.trans l) hv
    simpa only [pow_succ,mul_assoc] using h

theorem half_on_signs {ι : Type} (f : ι → E) (I : List ι) (nd : I.Nodup)
    {F G : Cochain E} (agree : ∀ g : ι → E, (∀ i, g i = f i ∨ g i = - f i) →
      F (I.map g) = G (I.map g)) :
    halfChain (I.map f) F = halfChain (I.map f) G := by
  induction I generalizing F G with
  | nil => exact agree f (by simp)
  | cons x t ih =>
    cases t with
    | nil => exact agree f (by simp)
    | cons y s =>
      have bind (g : ι → E) (h : ∀ i, g i = f i ∨ g i = - f i) :
          F (f x::(y::s).map g) = G (f x::(y::s).map g) := by
        let r := fun i => if i = x then f x else g i
        have m : (y::s).map r = (y::s).map g := by
          apply List.map_congr_left
          intro i hi
          have ne : i ≠ x := fun e => (List.nodup_cons.mp nd).1 (e ▸ hi)
          simp [r,ne]
        have hr (i) : r i = f i ∨ r i = - f i := by
          by_cases e : i = x
          · simp [e,r]
          simpa [r,e] using h i
        have eq := agree r hr
        rw [List.map_cons,m,show r x = f x by simp [r]] at eq
        exact eq
      rw [List.map_cons,List.map_cons,halfChain,halfChain]
      apply ih (List.nodup_cons.mp nd).2
      intro g hg
      have neg (i) : -g i = f i ∨ -g i = - f i := by
        rcases hg i with e | e <;> simp [e]
      simp only [symmetricSum,prepend,opp,List.map_map]
      rw [bind g hg]
      exact congrArg _ (bind (fun i => -g i) neg)

abbrev ShellSpace (d : ℕ) := Fin (d+1) → ℝ

def shell (d : ℕ) : Set (ShellSpace d) :=
  {x | ‖x‖ ≤ 1 ∧ 1 ≤ ∑ i, |x i|}

noncomputable def ray (i : Fin (d+1)) : ShellSpace d := Pi.single i 1

theorem ray_shell (i : Fin (d+1)) : ray i ∈ shell d := by
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr ?_,?_⟩
  · intro j
    by_cases e : j = i <;> simp [ray,Pi.single_apply,e]
  rw [Finset.sum_eq_single i]
  · simp [ray]
  · intro j _ h; simp [ray,Pi.single_apply,h]
  simp

theorem shell_compact (d) : IsCompact (shell d) := by
  have c : Continuous (fun v : ShellSpace d => ∑ i, |v i|) := by fun_prop
  have e : shell d = Metric.closedBall (0 : ShellSpace d) 1 ∩ {v | 1 ≤ ∑ i, |v i|} := by
    ext; simp [shell,Metric.mem_closedBall]
  rw [e]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const c)

theorem signs_convex (g : Fin (d+1) → ShellSpace d) (hg : ∀ i, g i = ray i ∨ g i = -ray i) :
    ∃ U : Set (ShellSpace d), Convex ℝ U ∧ U ⊆ shell d ∧ ∀ i, g i ∈ U := by
  let s := fun i => g i i
  let f : ShellSpace d →ₗ[ℝ] ℝ :=
    ∑ i, s i • (LinearMap.proj i : ShellSpace d →ₗ[ℝ] ℝ)
  have eval (w) : f w = ∑ i, s i * w i := by simp [f,LinearMap.sum_apply]
  have sp (i) : s i = 1 ∨ s i = -1 := by
    rcases hg i with e|e <;> simp [s,e,ray]
  let U := Metric.closedBall (0 : ShellSpace d) 1 ∩ {w | 1 ≤ f w}
  refine ⟨U,(convex_closedBall _ _).inter (convex_halfSpace_ge f.isLinear 1),?_,?_⟩
  · intro w hw
    have b : 1 ≤ f w := hw.2
    rw [eval] at b
    refine ⟨by simpa [Metric.mem_closedBall] using hw.1,b.trans (Finset.sum_le_sum ?_)⟩
    intro i _
    rcases sp i with e|e
    · simpa [e] using le_abs_self (w i)
    simpa [e] using neg_le_abs (w i)
  intro i
  constructor
  · rcases hg i with e|e <;> simpa [Metric.mem_closedBall,e] using (ray_shell i).1
  change 1 ≤ f (g i)
  rw [eval,Finset.sum_eq_single i]
  · change 1 ≤ s i*s i
    rcases sp i with e|e <;> norm_num [e]
  · intro j _ ne
    rcases hg i with e|e <;> simp [e,ray,Pi.single_apply,ne]
  simp

noncomputable def halfEval (I : List (Fin (d+1))) (m : ℕ)
    (F : Cochain (ShellSpace d)) : Bit2 :=
  halfChain (I.map ray) (refineFlags I.length m F)

noncomputable def scaleD (d : ℕ) : ℝ := (((d+1:ℕ):ℝ)-1)/((d+1:ℕ):ℝ)

theorem eval_local {I : List (Fin (d+1))} (nd : I.Nodup) (m : ℕ)
    {F G : Cochain (ShellSpace d)}
    (agree : ∀ t, t.length = I.length → (∀ v ∈ t, v ∈ shell d) →
      meshLE t (scaleD d ^ m * 2) → F t = G t) :
    halfEval I m F = halfEval I m G := by
  apply half_on_signs ray I nd
  intro g hg
  obtain ⟨U,cv,sub,h⟩ := signs_convex g hg
  have len : (I.map g).length = I.length := List.length_map _
  have bound : (I.map g).length ≤ d+1 := by simpa using nd.length_le_card
  have mem (x) (hx : x ∈ I.map g) : x ∈ U := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i
  have diam : meshLE (I.map g) 2 := by
    intro x hx y hy
    have a := (sub (mem _ hx)).1
    have b := (sub (mem _ hy)).1
    exact (dist_le_norm_add_norm x y).trans (by linarith)
  rw [← len]
  exact flags_local (by omega) bound cv mem diam (by norm_num) m
    (fun t ht ut dt => agree _ (ht.trans len) (fun v hv => sub (ut v hv)) dt)

theorem zero_flags (m : ℕ) (F : Cochain E) : refineFlags 0 m F = F := by
  induction m with
  | zero => rfl
  | succ m ih => rw [refineFlags,ih];rfl

theorem half_transfer (i : Fin (d+1)) (I : List (Fin (d+1))) (m : ℕ)
    (F : Cochain (ShellSpace d)) :
    halfEval (i::I) m (cob F) =
      if I = [] then F [] else halfEval I m (symmetricSum F) := by
  by_cases e : I = []
  · subst I
    simp only [halfEval,List.length_cons,List.length_nil,flags_boundary,zero_flags,
      List.map_cons,List.map_nil,halfChain,cob,add_zero,ite_true]
  rw [ite_eq_right e]
  unfold halfEval
  rw [List.map_cons,List.length_cons,flags_boundary,half_boundary _ _ _ (by simpa),
    flags_sym]

noncomputable def pulled (label : ShellSpace d → Colour d) (n : ℕ) : Cochain (ShellSpace d) :=
  fun s => altC d n (s.map label)

theorem pulled_opp {label : ShellSpace d → Colour d}
    (odd : ∀ x ∈ shell d, label (-x) = flipC (label x))
    {s} (mem : ∀ v ∈ s, v ∈ shell d) :
    (opp s).map label = (s.map label).map flipC := by
  simp only [opp,List.map_map]
  exact List.map_congr_left (fun _ hv => odd _ (mem _ hv))

theorem odd_parity {label : ShellSpace d → Colour d}
    (odd : ∀ x ∈ shell d, label (-x) = flipC (label x)) {m : ℕ}
    (good : ∀ s, (∀ v ∈ s, v ∈ shell d) → meshLE s (scaleD d ^ m * 2) → coherent (s.map label))
    (I : List (Fin (d+1))) (nd : I.Nodup) (ne : I ≠ []) :
    halfEval I m (symmetricSum (pulled label I.length)) = 1 := by
  induction I with
  | nil => contradiction
  | cons i I ih =>
    have e : halfEval (i::I) m (symmetricSum (pulled label (i::I).length)) =
        halfEval (i::I) m (cob (pulled label I.length)) := by
      apply eval_local nd
      intro s l h b
      unfold symmetricSum pulled
      rw [List.length_cons,pulled_opp odd h,fan_identity I.length _ (by simp [l]) (good _ h b),cob_map]
    rw [e,half_transfer]
    by_cases z : I = []
    · subst I; rfl
    rw [ite_eq_right z]
    exact ih (List.nodup_cons.mp nd).2 z

theorem impossible_labelling (label : ShellSpace d → Colour d)
    (odd : ∀ x ∈ shell d, label (-x) = flipC (label x))
    (ε : ℝ) (pos : 0 < ε)
    (consistent : ∀ x ∈ shell d, ∀ y ∈ shell d, dist x y < ε →
      (label x).1 = (label y).1 → label x = label y) : False := by
  have scale : scaleD d < 1 := by
    unfold scaleD
    rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) scale
  have good (s : List (ShellSpace d)) (mem : ∀ v ∈ s, v ∈ shell d)
      (b : meshLE s (scaleD d ^ m * 2)) : coherent (s.map label) := by
    intro i hi j hj eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact consistent _ (mem _ hx) _ (mem _ hy) ((b x hx y hy).trans_lt (by linarith)) eq
  let I := List.finRange (d+1)
  have nd : I.Nodup := List.nodup_finRange _
  have l : I.length = d+1 := List.length_finRange
  have one := odd_parity odd good I nd (by intro e; rw [e] at l; simp at l)
  have z : halfEval I m (symmetricSum (pulled label I.length)) =
      halfEval I m (0 : Cochain (ShellSpace d)) := by
    apply eval_local nd
    intro s len mem b
    have nn : ∀ v ∈ opp s, v ∈ shell d := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      simpa [shell] using mem w hw
    have bo : meshLE (opp s) (scaleD d ^ m * 2) := by
      intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
      rw [dist_neg_neg]; exact b _ hx _ hy
    unfold symmetricSum pulled
    rw [l,alt_top _ (by simp [len,l]) (good s mem b),alt_top _ (by simp [opp,len,l])
      (good _ nn bo)]
    exact zero_add _
  have empty : refineFlags I.length m (0 : Cochain (ShellSpace d)) = 0 := by
    have sub : ∀ k, refineFlags I.length k (0 : Cochain (ShellSpace d)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [refineFlags,ih]
        have t := divide_add I.length (0 : Cochain (ShellSpace d)) 0
        rw [add_zero] at t
        funext s
        exact (congrFun t s).trans (twice_bit _)
    exact sub m
  rw [z,halfEval,empty,half_zero] at one
  exact zero_ne_one one

theorem shell_neg {x : ShellSpace d} (h : x ∈ shell d) : -x ∈ shell d := by
  simpa [shell] using h

-- A cover by d pairs of opposite open sets, avoiding antipodal pairs
-- within each individual set, would give a forbidden labelling.
theorem shell_point (U : Fin d → Set (ShellSpace d)) (op : ∀ i, IsOpen (U i))
    (apart : ∀ i x, x ∈ U i → -x ∉ U i) :
    ∃ x ∈ shell d, ∀ i, x ∉ U i ∧ -x ∉ U i := by
  by_contra! bad
  let T : Colour d → Set (ShellSpace d) := fun z =>
    if z.2 then U z.1 else (fun x => -x) ⁻¹' (U z.1)
  have openT (z) : IsOpen (T z) := by
    unfold T
    split
    · exact op _
    exact (op _).preimage continuous_neg
  have cover : shell d ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨i,hi⟩ := bad x hx
    by_cases h : x ∈ U i
    · exact Set.mem_iUnion.mpr ⟨(i,true),h⟩
    exact Set.mem_iUnion.mpr ⟨(i,false),hi h⟩
  obtain ⟨ε,pos,all⟩ := lebesgue_number_lemma_of_metric (shell_compact d) openT cover
  let safe (x : ShellSpace d) (i : Fin d) := Metric.ball x ε ⊆ U i
  let cand (x : ShellSpace d) := Finset.univ.filter fun i => safe x i ∨ safe (-x) i
  have sym (x) : cand (-x) = cand x := by
    ext i
    simp [cand,or_comm]
  have has (x) (hx : x ∈ shell d) : (cand x).Nonempty := by
    obtain ⟨⟨i,b⟩,hi⟩ := all x hx
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    cases b
    · right
      intro y hy
      have q : -y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball,← dist_neg_neg,neg_neg]; exact hy
      have e : - -y ∈ U i := hi q
      rwa [neg_neg] at e
    exact Or.inl hi
  obtain ⟨i0,_⟩ := has _ (ray_shell (d:=d) 0)
  let idx := fun x => if h : (cand x).Nonempty then (cand x).min' h else i0
  have idx_mem (x) (hx : x ∈ shell d) : safe x (idx x) ∨ safe (-x) (idx x) := by
    unfold idx
    rw [dite_eq_left (has _ hx)]
    exact (Finset.mem_filter.mp (Finset.min'_mem (cand x) (has x hx))).2
  have fixed (x) : idx (-x) = idx x := by
    unfold idx
    simp only [sym]
  have dis (x) (i) (p : safe x i) : ¬safe (-x) i :=
    fun q => apart i x (p (Metric.mem_ball_self pos)) (q (Metric.mem_ball_self pos))
  let label := fun x => (idx x,decide (safe x (idx x)))
  have odd (x) (hx : x ∈ shell d) : label (-x) = flipC (label x) := by
    simp only [label,flipC,fixed]
    rcases idx_mem x hx with h|h
    · simp [h,dis x _ h]
    have hn : ¬safe x (idx x) := fun q => dis x _ q h
    simp [h,hn]
  apply impossible_labelling label odd ε pos
  intro x hx y hy near eq
  change idx x = idx y at eq
  have m := idx_mem x hx
  rw [eq] at m
  have v := idx_mem y hy
  simp only [label,eq]
  by_cases a : safe x (idx y)
  · have b : safe y (idx y) := by
      by_contra nb
      exact apart _ y (a (Metric.mem_ball.mpr (by rwa [dist_comm])))
        ((v.resolve_left nb) (Metric.mem_ball_self pos))
    simp [a,b]
  have b : ¬safe y (idx y) := by
    intro h
    exact apart _ x (h (Metric.mem_ball.mpr near)) ((m.resolve_left a) (Metric.mem_ball_self pos))
  simp [a,b]

open MvPolynomial
open Filter Topology

theorem monomial_count (n k : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ k) = (n+k).choose n := by
  let T (i : ℕ) := (Finset.univ : Finset (Fin n)).finsuppAntidiag i
  have mem (i : ℕ) (f : Fin n →₀ ℕ) :
      f ∈ T i ↔ (f.sum fun _ e => e) = i := by
    unfold T
    rw [Finset.mem_finsuppAntidiag']; simp only [Finset.subset_univ,and_true]
  have sub : {f : Fin n →₀ ℕ | (f.sum fun _ e => e) ≤ k} =
      (↑((Finset.range (k+1)).biUnion T) : Set _) := by
    ext f; simp [mem]
  have dis : (↑(Finset.range (k+1)) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun f h q => ne (((mem i f).mp h).symm.trans ((mem j f).mp q))
  unfold restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),sub]
  change Nat.card ↥((Finset.range (k+1)).biUnion T) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_biUnion dis]
  simp only [T,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,Fintype.card_fin]
  clear sub dis T mem
  induction k with
  | zero => simp
  | succ k h =>
    rw [Finset.sum_range_succ,h,show n+(k+1)-1 = n+k by omega]
    cases n with
    | zero => simp
    | succ n =>
      have hsym := Nat.choose_symm (show n ≤ n+1+k by omega)
      rw [show n+1+k-n = k+1 by omega] at hsym
      rw [hsym,add_comm,show n+1+(k+1) = n+1+k+1 by omega]
      exact (Nat.choose_succ_succ (n+1+k) n).symm

theorem shell_ne_zero {x : ShellSpace d} (hx : x ∈ shell d) : x ≠ 0 := by
  intro e
  have t := hx.2
  norm_num [e] at t

variable {n : ℕ}

-- Restricting to lines through one fixed nonzero value reduces the null
-- set assertion to finiteness of roots in one variable and Fubini.
theorem slice_poly (p : MvPolynomial (Fin n) ℝ) (z x : Ambient n) :
    ∃ q : Polynomial ℝ, ∀ t : ℝ, eval (z+t • x) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun t => by rw [map_add,Polynomial.eval_add,hf,hg]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨f*(Polynomial.C (z i)+Polynomial.X * Polynomial.C (x i)),?_⟩
    intro t
    simp [hf]
    exact Or.inl (mul_comm _ _)

theorem eval_null (p : MvPolynomial (Fin n) ℝ) (nz : p ≠ 0) :
    volume {x : Ambient n | eval x p = 0} = 0 := by
  obtain ⟨z,hnz⟩ : ∃ z, eval z p ≠ 0 := by
    by_contra! bad
    exact nz (MvPolynomial.funext fun x => by rw [map_zero,bad])
  have slices : ∀ᵐ x : Ambient n, ∀ᵐ t : ℝ, eval (z+t • x) p ≠ 0 := by
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨q,hq⟩ := slice_poly p z x
    have ne : q ≠ 0 := by
      intro e
      have l := hq 0
      simp [e] at l
      exact hnz l
    rw [ae_iff]
    simp only [not_not,hq]
    exact (Polynomial.finite_setOf_isRoot ne).measure_zero _
  have cont : Continuous (fun t : Ambient n × ℝ => eval (z+t.2 • t.1) p) :=
    (MvPolynomial.continuous_eval p).comp (continuous_const.add (continuous_snd.smul continuous_fst))
  have meas : MeasurableSet {t : Ambient n × ℝ | eval (z+t.2 • t.1) p ≠ 0} :=
    (isOpen_ne_fun cont continuous_const).measurableSet
  have reversed := (Measure.ae_ae_comm (p:=fun x (t : ℝ) => eval (z+t • x) p ≠ 0) meas).mp slices
  have n0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  obtain ⟨t,ht,hr⟩ := (n0.and reversed).exists
  rw [ae_iff] at hr
  simp only [not_not] at hr
  change volume ((fun x : Ambient n => t • x) ⁻¹'
    ((fun x => z + x) ⁻¹' {x | eval x p = 0})) = 0 at hr
  rw [Measure.addHaar_preimage_smul volume ht,measure_preimage_add] at hr
  exact (mul_eq_zero.mp hr).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr
    (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht))))

def plusCut (U : Set (Ambient n)) (p : MvPolynomial (Fin n) ℝ) :=
  U ∩ {x | 0 < eval x p}

theorem cut_open {U : Set (Ambient n)} (h : IsOpen U) (p : MvPolynomial (Fin n) ℝ) :
    IsOpen (plusCut U p) := h.inter (isOpen_lt continuous_const (MvPolynomial.continuous_eval p))

theorem cut_pair {U : Set (Ambient n)} (h : IsOpen U) (p : MvPolynomial (Fin n) ℝ) (ne : p ≠ 0) :
    volume (plusCut U p) + volume (plusCut U (-p)) = volume U := by
  have dis : Disjoint (plusCut U p) (plusCut U (-p)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_,a⟩ ⟨_,b⟩
    change 0 < eval x p at a
    change 0 < eval x (-p) at b
    rw [map_neg] at b
    linarith
  have e : plusCut U p ∪ plusCut U (-p) = U \ {x | eval x p = 0} := by
    ext x
    simp only [plusCut,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Set.mem_sdiff,map_neg,neg_pos]
    constructor
    · rintro (⟨u,a⟩|⟨u,a⟩)
      · exact ⟨u,a.ne'⟩
      exact ⟨u,a.ne⟩
    rintro ⟨u,a⟩
    rcases lt_or_gt_of_ne a with l|l
    · exact Or.inr ⟨u,l⟩
    exact Or.inl ⟨u,l⟩
  rw [← measure_union dis (cut_open h _).measurableSet,e,measure_diff_null (eval_null p ne)]

theorem joint_eval {m : ℕ} (F : ShellSpace m →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : ShellSpace m × Ambient n => eval x.2 (F x.1)) := by
  have part (v : ShellSpace m) : ∑ i, v i • ray i = v := by
    funext j
    simp [Finset.sum_apply,ray,Pi.single_apply]
  have eq : (fun x : ShellSpace m × Ambient n => eval x.2 (F x.1)) =
      fun x => ∑ i, x.1 i * eval x.2 (F (ray i)) := by
    funext x
    have e := congrArg (fun v => (MvPolynomial.aeval x.2).toLinearMap (F v)) (part x.1)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    exact e.symm
  rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((MvPolynomial.continuous_eval _).comp continuous_snd)

theorem majority_open {m : ℕ} (F : ShellSpace m →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    {U : Set (Ambient n)} (o : IsOpen U) :
    IsOpen {v | volume U / 2 < volume (plusCut U (F v))} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  obtain ⟨K,sub,cp,big⟩ := (cut_open o (F v)).exists_lt_isCompact
    (show volume U / 2 < volume (plusCut U (F v)) from hv)
  let W := {z : ShellSpace m × Ambient n | 0 < eval z.2 (F z.1)}
  have ow : IsOpen W := isOpen_lt continuous_const (joint_eval F)
  have s : ({v} : Set (ShellSpace m)) ×ˢ K ⊆ W := by
    rintro ⟨u,y⟩ ⟨e,hy⟩
    change u = v at e
    subst u
    exact (sub hy).2
  obtain ⟨A,B,oa,_,av,bk,ab⟩ := generalized_tube_lemma isCompact_singleton cp ow s
  apply Filter.mem_of_superset (oa.mem_nhds (av (Set.mem_singleton v)))
  intro w hw
  have kw : K ⊆ plusCut U (F w) := fun y hy =>
    ⟨(sub hy).1,ab (show (w,y) ∈ A ×ˢ B from ⟨hw,bk hy⟩)⟩
  exact big.trans_le (measure_mono kw)

theorem bisect_by {m : ℕ} (F : ShellSpace m →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (inj : Function.Injective F) (U : Fin m → Set (Ambient n))
    (o : ∀ i, IsOpen (U i)) (fin : ∀ i, volume (U i) < ⊤) :
    ∃ v : ShellSpace m, v ≠ 0 ∧ ∀ i, halfVolume (U i) (fun x => eval x (F v)) 0 := by
  let T := fun i => {v | volume (U i) / 2 < volume (plusCut (U i) (F v))}
  have zero (v) (h : v ≠ 0) : F v ≠ 0 := fun e => h (inj (e.trans (map_zero F).symm))
  have small (i) : volume (U i)/2 ≠ ⊤ := (ENNReal.div_lt_top (fin i).ne (by norm_num)).ne
  have dis (i) (v) (hv : v ∈ T i) : -v ∉ T i := by
    have h : volume (U i) / 2 < volume (plusCut (U i) (F v)) := hv
    have ne : v ≠ 0 := by
      intro e
      rw [e,map_zero] at h
      simp [plusCut] at h
    intro h'
    change volume (U i)/2 < volume (plusCut (U i) (F (-v))) at h'
    rw [map_neg] at h'
    have lt := ENNReal.add_lt_add_of_lt_of_le (small i) h h'.le
    rw [ENNReal.add_halves,cut_pair (o _) _ (zero v ne)] at lt
    exact lt_irrefl _ lt
  obtain ⟨v,hv,H⟩ := shell_point T (fun i => majority_open F (o i)) dis
  have vn := shell_ne_zero hv
  refine ⟨v,vn,fun i => ?_⟩
  have a : volume (plusCut (U i) (F v)) ≤ volume (U i)/2 := not_lt.mp (H i).1
  have b : volume (plusCut (U i) (F (-v))) ≤ volume (U i)/2 := not_lt.mp (H i).2
  rw [map_neg] at b
  have eq := cut_pair (o i) _ (zero v vn)
  have ea := le_antisymm a (by
    apply (ENNReal.add_le_add_iff_left (small i)).mp
    rw [ENNReal.add_halves]
    apply le_trans eq.symm.le
    rw [add_comm (volume (plusCut (U i) (F v)))]
    exact add_le_add_left b _)
  rw [ea] at eq
  have eb := (ENNReal.add_right_inj (small i)).mp (eq.trans (ENNReal.add_halves _).symm)
  exact ⟨by simpa [plusCut] using eb,ea⟩

noncomputable def affineCut (n : ℕ) : ShellSpace n →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun v := C (v (Fin.last n)) + ∑ i : Fin n, C (v i.castSucc) * X i
  map_add' v w := by
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,smul_eq_C_mul,
      mul_add,Finset.mul_sum,mul_assoc]

noncomputable def planeCut (v : ShellSpace n) : Ambient n →L[ℝ] ℝ :=
  ∑ i : Fin n, v i.castSucc • (ContinuousLinearMap.proj i : Ambient n →L[ℝ] ℝ)

theorem plane_value (v : ShellSpace n) (x : Ambient n) :
    eval x (affineCut n v) = v (Fin.last n) + planeCut v x := by
  change eval x (C (v (Fin.last n)) + ∑ i : Fin n, C (v i.castSucc) * X i) = _
  simp [planeCut]

theorem plane_inj (n : ℕ) : Function.Injective (affineCut n) := by
  intro x y e
  have same (w : Ambient n) := congrArg (fun p => eval w p) e
  have value (w : Ambient n) :
      x (Fin.last n) + planeCut x w = y (Fin.last n) + planeCut y w := by
    rw [← plane_value,← plane_value]; exact same w
  have v : x (Fin.last n) = y (Fin.last n) := by simpa using value 0
  funext i
  induction i using Fin.lastCases with
  | last => exact v
  | cast i =>
    have ee := value (Pi.single i 1)
    rw [v,add_right_inj] at ee
    simpa [planeCut,Pi.single_apply] using ee

theorem prove_claim_1 : claim_1 := by
  intro n hn U o fin
  obtain ⟨v,nz,cut⟩ := bisect_by (affineCut n) (plane_inj n) U o fin
  let c := -v (Fin.last n)
  have good (i) : halfVolume (U i) (planeCut v) c := by
    have e (x : Ambient n) : eval x (affineCut n v) < 0 ↔ planeCut v x < c := by
      rw [plane_value];unfold c; constructor <;> intro <;> linarith
    have f (x : Ambient n) : 0 < eval x (affineCut n v) ↔ c < planeCut v x := by
      rw [plane_value];unfold c; constructor <;> intro <;> linarith
    simpa only [halfVolume,e,f] using cut i
  by_cases z : planeCut v = 0
  · have empty (i) : volume (U i) = 0 := by
      have b := good i
      rw [z,halfVolume] at b
      have half : volume (U i)/2 = 0 := by
        rcases le_total c 0 with l|l
        · simpa [not_lt_of_ge l] using b.1.symm
        simpa [not_lt_of_ge l] using b.2.symm
      exact (ENNReal.add_halves _).symm.trans (by rw [half,add_zero])
    let i : Fin n := ⟨0,hn⟩
    refine ⟨ContinuousLinearMap.proj i,0,?_,?_⟩
    · intro h
      have e := congrArg (fun f : Ambient n →L[ℝ] ℝ => f (fun _ => 1)) h
      norm_num at e
    intro j
    rw [halfVolume,empty,ENNReal.zero_div]
    exact ⟨measure_mono_null Set.inter_subset_left (empty j),measure_mono_null Set.inter_subset_left (empty j)⟩
  exact ⟨planeCut v,c,z,good⟩

theorem prove_claim_2 : claim_2 := by
  intro n k _ U o fin
  let m := (n+k).choose n - 1
  let V := restrictTotalDegree (Fin n) ℝ k
  have dim : Module.finrank ℝ (ShellSpace m) = Module.finrank ℝ V := by
    rw [show Module.finrank ℝ V = _ from monomial_count n k]
    simp [ShellSpace,m,Nat.sub_add_cancel (Nat.choose_pos (show n ≤ n+k by omega))]
  let e := LinearEquiv.ofFinrankEq (R:=ℝ) (ShellSpace m) V dim
  let F := V.subtype.comp e.toLinearMap
  have inj : Function.Injective F := Subtype.val_injective.comp e.injective
  obtain ⟨v,ne,h⟩ := bisect_by F inj U o fin
  exact ⟨F v,fun z => ne (inj (z.trans (map_zero _).symm)),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (e v).property,h⟩

end Audit.A7656
