import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7653

open Audit.A4251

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

noncomputable def plusHalf {α : Type} (T : Finset α) (f : α → ShellSpace d →ₗ[ℝ] ℝ) (x : ShellSpace d) :=
  T.filter fun t => 0 < f t x

theorem positive_open {α : Type} (T : Finset α) (f : α → ShellSpace d →ₗ[ℝ] ℝ) :
    IsOpen {x | T.card < 2*(plusHalf T f x).card} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have high : ∀ᶠ y in 𝓝 x, ∀ t ∈ (↑(plusHalf T f x) : Set α), 0 < f t y := by
    apply (Filter.eventually_all_finite (plusHalf T f x).finite_toSet).mpr
    intro t ht
    have c := (f t).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const c).mem_nhds (Finset.mem_filter.mp ht).2
  change ∀ᶠ y in 𝓝 x, T.card < 2*(plusHalf T f y).card
  filter_upwards [high] with y hy
  have h : plusHalf T f x ⊆ plusHalf T f y :=
    fun t ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hy _ ht⟩
  exact lt_of_lt_of_le hx (Nat.mul_le_mul_left _ (Finset.card_le_card h))

theorem separate_halves {α : Type} (T : Finset α) (f : α → ShellSpace d →ₗ[ℝ] ℝ) (x : ShellSpace d) :
    T.card < 2*(plusHalf T f x).card → ¬ T.card < 2*(plusHalf T f (-x)).card := by
  have dis : Disjoint (plusHalf T f x) (plusHalf T f (-x)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have v := (Finset.mem_filter.mp ht).2
    have w := (Finset.mem_filter.mp hu).2
    rw [map_neg] at w
    linarith
  have b := Finset.card_le_card (show plusHalf T f x ∪ plusHalf T f (-x) ⊆ T from
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint dis] at b
  omega

theorem shell_ne_zero {x : ShellSpace d} (hx : x ∈ shell d) : x ≠ 0 := by
  intro e
  have t := hx.2
  norm_num [e] at t

theorem ham_finite {n k m : ℕ} (size : m+1 = (n+k).choose n)
    (S : Fin m → Finset (Vec n)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ k ∧ ∀ i, BisectsFinite p (S i) := by
  let V := restrictTotalDegree (Fin n) ℝ k
  have dim : Module.finrank ℝ (ShellSpace m) = Module.finrank ℝ V := by
    rw [show Module.finrank ℝ V = _ from monomial_count n k]
    simpa [ShellSpace] using size
  let e := LinearEquiv.ofFinrankEq (R:=ℝ) (ShellSpace m) V dim
  let f := fun t : Vec n => (MvPolynomial.aeval t).toLinearMap.comp
    (V.subtype.comp e.toLinearMap)
  let U := fun i => {x | (S i).card < 2*(plusHalf (S i) f x).card}
  obtain ⟨x,hx,h⟩ := shell_point U (fun i => positive_open (S i) f)
    (fun i x => separate_halves (S i) f x)
  refine ⟨(e x).val,?_,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp (e x).property,?_⟩
  · intro z
    exact shell_ne_zero hx (e.injective (show e x = e 0 by rw [map_zero];exact Subtype.ext z))
  intro i
  have a : 2*(plusHalf (S i) f x).card ≤ (S i).card := not_lt.mp (h i).1
  have b : 2*(plusHalf (S i) f (-x)).card ≤ (S i).card := not_lt.mp (h i).2
  have val (t) : f t x = eval t (e x).val := rfl
  simp only [plusHalf,map_neg,val,neg_pos] at a b
  unfold BisectsFinite
  constructor
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast a
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast b

theorem prove_claim_21 : Audit.A4251.claim_21 := by
  intro n k _ S
  exact ham_finite (Nat.sub_add_cancel (Nat.choose_pos (show n ≤ n+k by omega))) S

noncomputable def growth (n : ℕ) := (2:ℝ)^(1/(n:ℝ))
noncomputable def budgetStep (n j : ℕ) := ⌈(2*(n.factorial:ℝ))*(growth n)^j⌉₊
noncomputable def budgetPoly (n : ℕ) := (2*(n.factorial:ℝ)+1)/(growth n-1)

theorem growth_gt {n : ℕ} (hn : 0 < n) : 1 < growth n :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem growth_pow {n : ℕ} (hn : 0 < n) : (growth n)^n = 2 := by
  rw [growth,← Real.rpow_mul_natCast (by norm_num),one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem step_dim {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j < (n+budgetStep n j).choose n := by
  let D := budgetStep n j
  have ff : 2*n.factorial ≤ (2*n.factorial)^n := Nat.le_self_pow hn.ne' _
  have h : (n.factorial:ℝ)*(2:ℝ)^j < (D:ℝ)^n := calc
    _ < ((2:ℝ)*n.factorial)^n*(2:ℝ)^j := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have z : n.factorial < (2*n.factorial)^n := by
        have := Nat.factorial_pos n
        omega
      exact_mod_cast z
    _ = (((2:ℝ)*n.factorial)*(growth n)^j)^n := by rw [mul_pow (2*(n.factorial:ℝ)) (growth n ^ j) n,← pow_mul,mul_comm j n,pow_mul,growth_pow hn]
    _ ≤ _ := by
      have := growth_gt hn
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have v : n.factorial*2^j < D^n := by exact_mod_cast h
  have u := Nat.pow_succ_le_ascFactorial (D+1) n
  rw [Nat.ascFactorial_eq_factorial_mul_choose,add_comm D n] at u
  exact lt_of_mul_lt_mul_left' (v.trans_le ((Nat.pow_le_pow_left (Nat.le_succ D) _).trans u))

theorem step_cost {n : ℕ} (hn : 0 < n) (j : ℕ) :
    budgetPoly n * (growth n^j - 1) + (budgetStep n j:ℝ) ≤
      budgetPoly n * (growth n^(j+1) - 1) := by
  have gt := growth_gt hn
  have up : (budgetStep n j:ℝ) < 2*(n.factorial:ℝ)*growth n^j + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have e : budgetPoly n * (growth n-1) = 2*(n.factorial:ℝ)+1 :=
    div_mul_cancel₀ _ (by linarith)
  rw [pow_succ]
  have h := congrArg (fun r => r * growth n^j) e
  nlinarith [one_le_pow₀ gt.le (n:=j)]

theorem split_cells {n j : ℕ} (hn : 0 < n) (S : Finset (Vec n))
    (cells : Fin (2^j) → Set (Vec n)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ budgetStep n j ∧
      ∀ i, BisectsFinite p (S.filter fun x => x ∈ cells i) := by
  let T := fun i => S.filter (fun x => x ∈ cells i)
  let N := (n+budgetStep n j).choose n
  have h : 2^j < N := step_dim hn _
  have sz : N-1+1 = (n+budgetStep n j).choose n := Nat.sub_add_cancel (Nat.choose_pos (by omega))
  let f : Fin (2^j) → Fin (N-1) := Fin.castLE (by omega)
  have inj : Function.Injective f := Fin.castLE_injective _
  obtain ⟨p,ne,deg,bis⟩ := ham_finite sz (Function.extend f T (fun _ => ∅))
  refine ⟨p,ne,deg,fun i => ?_⟩
  have e := bis (f i)
  rw [inj.extend_apply] at e
  exact e

noncomputable def region {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (b : Bool) : Set (Vec n) :=
  if b then {x | 0 < eval x q} else {x | eval x q < 0}

theorem region_open {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (b) : IsOpen (region q b) := by
  cases b
  · exact isOpen_lt (MvPolynomial.continuous_eval q) continuous_const
  exact isOpen_lt continuous_const (MvPolynomial.continuous_eval q)

theorem sign_unique {n : ℕ} {q : MvPolynomial (Fin n) ℝ} {a b} {x}
    (ha : x ∈ region q a) (hb : x ∈ region q b) : a = b := by
  cases a <;> cases b <;> simp [region] at ha hb ⊢ <;> linarith

theorem split_one {n j : ℕ} {S : Finset (Vec n)} {p q : MvPolynomial (Fin n) ℝ}
    {O : Fin (2^j) → Set (Vec n)} (dec : CellDecomposition S j p O)
    (cut : ∀ i, BisectsFinite q (S.filter fun x => x ∈ O i)) :
    ∃ C : Fin (2^(j+1)) → Set (Vec n), CellDecomposition S (j+1) (p*q) C := by
  let e : Fin (2^(j+1)) ≃ Fin (2^j) × Bool := Fintype.equivOfCardEq (by simp [pow_succ])
  let C := fun k => O (e k).1 ∩ region q (e k).2
  obtain ⟨op,dis,cover,sz⟩ := dec
  have union (x) : (∃ i, x ∈ O i) ↔ eval x p ≠ 0 := by
    rw [← Set.mem_iUnion,cover]
    rfl
  refine ⟨C,fun i => (op _).inter (region_open q _),?_,?_,?_⟩
  · intro a b ne
    apply Set.disjoint_left.mpr
    rintro x ⟨ha,ra⟩ ⟨hb,rb⟩
    have eq : (e a).1 = (e b).1 := by
      by_contra diff
      exact Set.disjoint_left.mp (dis _ _ diff) ha hb
    exact ne (e.injective (Prod.ext eq (sign_unique ra rb)))
  · ext x
    rw [Set.mem_iUnion,Set.mem_compl_iff]
    change (∃ k, x ∈ C k) ↔ eval x (p*q) ≠ 0
    rw [map_mul,mul_ne_zero_iff,← union]
    constructor
    · rintro ⟨k,ha,ra⟩
      refine ⟨⟨_,ha⟩,?_⟩
      unfold region at ra
      split at ra
      · exact (show 0 < eval x q from ra).ne'
      exact (show eval x q < 0 from ra).ne
    rintro ⟨⟨i,hi⟩,nz⟩
    have h : ∃ b, x ∈ region q b := by
      rcases lt_or_gt_of_ne nz with h|h
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    obtain ⟨b,hb⟩ := h
    exact ⟨e.symm (i,b),by simp only [C,e.apply_symm_apply]; exact ⟨hi,hb⟩⟩
  intro k
  have sub : ((S.filter fun x => x ∈ C k).card:ℝ) ≤
      ((S.filter fun x => x ∈ O (e k).1).card:ℝ) / 2 := by
    have h := cut (e k).1
    unfold BisectsFinite at h
    rw [Finset.filter_filter,Finset.filter_filter] at h
    unfold C region
    split
    · exact h.1
    exact h.2
  refine le_trans ?_ ((div_le_div_of_nonneg_right (sz (e k).1) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  · convert sub using 1
    congr 3
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_succ,mul_inv_rev]
  ring

theorem real_partition {n : ℕ} (hn : 0 < n) (S : Finset (Vec n)) (J : ℕ) :
    ∃ (p : MvPolynomial (Fin n) ℝ) (cells : Fin (2^J) → Set (Vec n)),
      p ≠ 0 ∧ (p.totalDegree:ℝ) ≤ budgetPoly n * ((growth n)^J-1) ∧
      CellDecomposition S J p cells := by
  induction J with
  | zero =>
    refine ⟨1,fun _ => Set.univ,one_ne_zero,by simp,fun _ => isOpen_univ,
      fun i j ne => False.elim (ne (Fin.ext (by have := i.isLt;have := j.isLt; norm_num at *))),?_,?_⟩
    · ext x; simp [polyZeroSet]
    intro i; simp
  | succ J ih =>
    obtain ⟨p,O,ne,deg,cell⟩ := ih
    obtain ⟨q,nq,dq,cut⟩ := split_cells hn S O
    obtain ⟨U,hU⟩ := split_one cell cut
    refine ⟨p*q,U,mul_ne_zero ne nq,?_,hU⟩
    have b : ((p*q).totalDegree:ℝ) ≤ (p.totalDegree:ℝ)+budgetStep n J :=
      by exact_mod_cast (totalDegree_mul p q).trans (Nat.add_le_add_left dq _)
    exact b.trans ((add_le_add_left deg _).trans (step_cost hn J))

theorem prove_claim_18 : Audit.A4251.claim_18 := by
  intro n
  by_cases hn : n = 0
  · -- In dimension zero a nonempty single point cannot be divided among
    -- smaller open cells. The stated definition permits the entire zero set.
    subst n
    refine ⟨1,one_pos,fun S J h => ⟨0,fun _ => ∅,?_,fun _ => isOpen_empty,
      fun _ _ _ => by simp,?_,?_⟩⟩
    · simp
    · ext; simp [polyZeroSet]
    intro i
    simp only [Set.notMem_empty,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
    positivity
  have h : 0 < n := Nat.pos_of_ne_zero hn
  have p : 0 < budgetPoly n :=
    div_pos (by positivity) (sub_pos.mpr (growth_gt h))
  refine ⟨budgetPoly n,p,?_⟩
  intro S J _
  obtain ⟨q,U,_,d,cell⟩ := real_partition h S J
  refine ⟨q,U,d.trans (mul_le_mul_of_nonneg_left ?_ p.le),cell⟩
  rw [growth,← Real.rpow_mul_natCast (by norm_num),
    show 1/(n:ℝ)*(J:ℝ) = (J:ℝ)/n by ring]
  linarith

end Sub.S7653
