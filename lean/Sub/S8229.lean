import Mathlib
import Audit.A2356

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8229

open Audit.A2356

-- Evaluate an arbitrary statistic of the number of ascents. This
-- records all coefficients at once, including the outer slots.
abbrev Word := List ℕ

def asc (w : Word) :=
  ((w.zip w.tail).filter (fun (a,b) => a < b)).length
def total (f : ℕ → ℕ) (ws : List Word) := (ws.map (fun w => f (asc w))).sum

theorem ascNil : asc [] = 0 := rfl
theorem ascOne (x) : asc [x] = 0 := rfl
theorem ascPair (x y) (u : Word) :
    asc (x::y::u) = asc (y::u) + if x<y then 1 else 0 := by
  by_cases h : x<y <;> simp [asc,h]

theorem ascLe (w : Word) : asc w ≤ w.length := by
  unfold asc
  exact (List.length_filter_le _ _).trans (by simp)

theorem totalCons (f : ℕ → ℕ) (w : Word) (ws : List Word) :
    total f (w::ws) = f (asc w)+total f ws := by simp [total]

-- These are exactly the insertions after the first symbol, so all
-- of them keep that symbol. A common predecessor adds the same
-- ascent indicator to every word in this list.
def later (a x : ℕ) (w : Word) := (Audit.A2356.insert a w).map (x::·)

theorem prepend (f : ℕ → ℕ) (a x y) (w : Word) :
    total f ((later a y w).map (x::·)) =
    total (fun c => f (c+if x<y then 1 else 0)) (later a y w) := by
  simp [total,later,Function.comp_def,ascPair]

theorem laterCount (f : ℕ → ℕ) (a x : ℕ) (w : Word) (ok : ∀ z∈x::w, z<a) :
    total f (later a x w) =
      asc (x::w)*f (asc (x::w)) + ((x::w).length-asc (x::w))*f (asc (x::w)+1) := by
  induction w generalizing f x with
  | nil =>
    have h := ok x (by simp)
    simp [later,Audit.A2356.insert,total,ascPair,ascOne,h]
  | cons y w ih =>
    have xlt := ok x (by simp)
    have ylt := ok y (by simp)
    have tail : ∀ z ∈ y::w, z<a := fun z hz => ok z (by simp [hz])
    have split : later a x (y::w) = (x::a::y::w)::((later a y w).map (x::·)) := by
      simp only [later,Audit.A2356.insert,List.map_cons]
    rw [split,totalCons,prepend,ih _ y tail,ascPair x a,ascPair a y,ite_eq_left xlt,
      ite_eq_right ylt.not_gt,Nat.add_zero,ascPair x y,
      show (x::y::w).length=(y::w).length+1 from rfl]
    have size := ascLe (y::w)
    by_cases lt : x<y
    · simp only [lt,ite_true,Nat.add_sub_add_right]
      ring
    · simp only [lt,ite_false,Nat.add_zero]
      rw [show (y::w).length+1-asc (y::w)=(y::w).length-asc (y::w)+1 by omega]
      ring

theorem insertionCount (f : ℕ → ℕ) (a : ℕ) (w : Word) (ok : ∀ z∈w, z<a) :
    total f (Audit.A2356.insert a w) =
      (asc w+1)*f (asc w)+(w.length-asc w)*f (asc w+1) := by
  cases w with
  | nil => simp [total,Audit.A2356.insert,ascOne,ascNil]
  | cons x w =>
    have lt := ok x (by simp)
    change total f ((a::x::w)::later a x w) = _
    rw [totalCons,laterCount f a x w ok,ascPair a x,ite_eq_right lt.not_gt,Nat.add_zero]
    ring

def weightAt (m c : ℕ) := if c+1=m then 1 else 0

theorem inserted {z : Word} {a : ℕ} {w : Word} (h : z∈Audit.A2356.insert a w) :
    z.length=w.length+1 ∧ ∀ b∈z, b=a ∨ b∈w := by
  induction w generalizing z with
  | nil =>
    have : z=[a] := by simpa [Audit.A2356.insert] using h
    simp [this]
  | cons x w ih =>
    rw [Audit.A2356.insert,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨u,hu,rfl⟩
    · simp
    obtain ⟨len,sub⟩ := ih hu
    refine ⟨by simp [len],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact Or.inr (by simp)
    · exact (sub b mem).imp_right (fun e => List.mem_cons_of_mem _ e)

theorem permWord {w : Word} {n : ℕ} (h : w∈perms n) :
    w.length=n ∧ ∀ b∈w, b<n := by
  induction n generalizing w with
  | zero =>
    have : w=[] := by simpa [perms] using h
    simp [this]
  | succ n ih =>
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨size,low⟩ := ih hv
    obtain ⟨len,sub⟩ := inserted hw
    refine ⟨by rw [len,size],?_⟩
    intro b hb
    rcases sub b hb with rfl|mem
    · omega
    · exact Nat.lt_succ_of_lt (low _ mem)

theorem stepWeight (m n : ℕ) (ws : List Word)
    (valid : ∀ w∈ws, w.length=n ∧ ∀ b∈w, b<n) :
    total (weightAt (m+1)) (ws.flatMap (Audit.A2356.insert n)) =
      (m+1)*total (weightAt (m+1)) ws + (n+1-m)*total (weightAt m) ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    obtain ⟨size,low⟩ := valid w (by simp)
    have tail := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons,show ∀ f A B, total f (A++B)=total f A+total f B by
      intros;simp [total],insertionCount _ n w low,size,tail,totalCons,totalCons]
    have keep : (asc w+1)*weightAt (m+1) (asc w) = (m+1)*weightAt (m+1) (asc w) := by
      unfold weightAt;split
      · rename_i eq;rw [eq]
      · simp
    have increase : (n-asc w)*weightAt (m+1) (asc w+1) = (n+1-m)*weightAt m (asc w) := by
      by_cases eq : asc w+1=m
      · rw [←eq];simp [weightAt]
      · simp [weightAt,eq]
    rw [keep,increase]
    ring

theorem countAll (n m : ℕ) : total (weightAt m) (perms n) = formalCoeff n m := by
  induction n generalizing m with
  | zero =>
    rw [formalCoeff]
    simp [perms,total,weightAt,ascNil,show (1=m)=(m=1) by exact propext eq_comm]
  | succ n ih =>
    cases m with
    | zero =>
      have zero (ws : List Word) : total (weightAt 0) ws=0 := by
        induction ws with
        | nil => rfl
        | cons w ws h => rw [totalCons,h];simp [weightAt]
      rw [zero,formalCoeff]
    | succ m =>
      rw [perms,stepWeight m n _ (fun _ h => permWord h),ih,ih,formalCoeff]

theorem filtered (m : ℕ) (ws : List Word) :
    ((ws.map (fun w => asc w+1)).filter (· == m)).length=total (weightAt m) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases eq : asc w+1=m <;> simp [totalCons,weightAt,eq,ih]
    omega

theorem prove_claim_1 : Audit.A2356.claim_1 := by
  intro n _
  unfold check
  apply List.all_eq_true.mpr
  intro m _
  exact beq_iff_eq.mpr ((filtered m (perms n)).trans (countAll n m))

end Sub.S8229
