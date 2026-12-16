import Audit.A4292
import Audit.A4292s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4384

open Audit.A4292.Friedman0405020LateReadback Audit.A4292s20
open scoped ENNReal Classical
open Set Filter
open scoped Topology

variable {V E : Type}

def intoRoads (G : DirectedVLG V E) : Roads V E :=
  ⟨G.origin,G.destination,G.length,G.positive⟩

def intoGraph (G : Roads V E) : DirectedVLG V E :=
  ⟨G.src,G.dst,G.len,G.positive⟩

theorem run_eq (G : DirectedVLG V E) (u v : V) (es : List E) :
    G.isWalk u es v ↔ runs (intoRoads G) u v es := by
  induction es generalizing u with
  | nil => simp [DirectedVLG.isWalk,runs]
  | cons e l ih =>
    rw [DirectedVLG.isWalk,runs,ih]
    rfl

theorem walks_match (G : DirectedVLG V E) (u v : V) (k : ℕ) :
    G.walkCount u v k = walkCount (intoRoads G) u v k := by
  have p : (fun l => G.isWalk u l v ∧ (l.map G.length).sum = k) =
      (fun l => runs (intoRoads G) u v l ∧ walkSize (intoRoads G) l = k) := by
    funext l
    exact propext (and_congr (run_eq G _ _ _) Iff.rfl)
  unfold DirectedVLG.walkCount walkCount
  rw [p]

theorem strong_eq (G : DirectedVLG V E) :
    G.stronglyConnected ↔ strong (intoRoads G) := by
  unfold DirectedVLG.stronglyConnected strong
  simp only [run_eq]

abbrev Loops (G : Roads V E) (v : V) (k : ℕ) :=
  {p : List E // runs G v v p ∧ walkSize G p = k}

theorem run_append {G : Roads V E} {a b c : V} {p q : List E}
    (h : runs G a b p) (g : runs G b c q) : runs G a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    rw [runs] at h
    exact h.symm ▸ g
  | cons e p ih =>
    rw [runs] at h
    rw [List.cons_append,runs]
    exact ⟨h.1,ih h.2⟩

theorem size_add (G : Roads V E) (p q : List E) :
    walkSize G (p ++ q) = walkSize G p + walkSize G q := by
  simp [walkSize]

def appendLoops (G : Roads V E) (v : V) (m k : ℕ)
    (p : Loops G v m × Loops G v k) : Loops G v (m+k) :=
  ⟨p.1.val ++ p.2.val,run_append p.1.property.1 p.2.property.1,by
    rw [size_add,p.1.property.2,p.2.property.2]⟩

theorem size_zero_nil (G : Roads V E) {p : List E} (h : walkSize G p = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons x xs =>
    simp only [walkSize,List.map_cons,List.sum_cons] at h
    have := G.positive x
    omega

theorem concat_inj (G : Roads V E) (v : V) (m k : ℕ) :
    Function.Injective (appendLoops G v m k) := by
  rintro ⟨⟨u,_,a⟩,⟨v',_,_⟩⟩ ⟨⟨w,_,b⟩,⟨z,_,_⟩⟩ h
  have e : u ++ v' = w ++ z := congrArg Subtype.val h
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · rw [size_add,a] at b
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]
  · rw [size_add,b] at a
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]

theorem supermul (G : Roads V E) (v : V) (m k : ℕ) :
    walkCount G v v m * walkCount G v v k ≤ walkCount G v v (m+k) := by
  have le := tsum_comp_le_tsum_of_injective (concat_inj G v m k)
    (fun _ => (1 : ℝ≥0∞))
  have calcSum : (∑' _ : Loops G v m × Loops G v k, (1 : ℝ≥0∞)) =
      walkCount G v v m * walkCount G v v k := by
    rw [tsum_prod (f := fun (_ : Loops G v m) (_ : Loops G v k) => (1 : ℝ≥0∞))]
    change _ = (∑' _ : Loops G v m, (1 : ℝ≥0∞)) * (∑' _ : Loops G v k, (1 : ℝ≥0∞))
    rw [← ENNReal.tsum_mul_right]
    simp only [one_mul]
  exact calcSum.ge.trans le

theorem multiples (G : Roads V E) (v : V) (k : ℕ) :
    ∀ m : ℕ, 0 < m → walkCount G v v k ^ m ≤ walkCount G v v (k*m) := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul' ih le_rfl).trans (supermul _ _ _ _)

theorem root_identity (G : Roads V E) (v : V) :
    limsup (fun k : ℕ => walkCount G v v k ^ (1 / (k:ℝ))) atTop =
      ⨆ k : ℕ+, walkCount G v v k ^ (1 / (k.val:ℝ)) := by
  apply le_antisymm
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact le_iSup (fun k : ℕ+ => walkCount G v v k ^ (1 / (k.val:ℝ))) ⟨k,hk⟩
  apply iSup_le
  intro k
  refine le_limsup_of_frequently_le ?_
  rw [frequently_atTop]
  intro a
  have pos : 0 < k.val := k.property
  refine ⟨k.val * (a+1),le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_left _ pos),?_⟩
  apply le_trans _ (ENNReal.rpow_le_rpow (multiples G v k.val (a+1) (by omega))
    (show 0 ≤ 1 / ((k.val * (a+1) : ℕ) : ℝ) by positivity))
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  have hp : (0 : ℝ) < k.val := by exact_mod_cast pos
  apply le_of_eq
  congr 1
  push_cast
  field_simp

theorem perron_eq (G : DirectedVLG V E) :
    G.perron = perron (intoRoads G) := by
  unfold DirectedVLG.perron perron
  simp only [walks_match,root_identity]

theorem via_lengths (h : Audit.A4292.claim_20) : Audit.A4292s20.claim_1 := by
  intro V E _ _ G P stable eq grows
  let len := fun i => (G i).len
  let base := intoGraph (G 0)
  have goal := h V E base len P (fun i => (G i).positive) eq grows
  have transfer (i : ℕ) :
      ({base with length := len i, positive := (G i).positive} : DirectedVLG V E).perron =
      perron (G i) := by
    rw [perron_eq]
    congr 1
    have a : (G i).src = (G 0).src := funext fun e => (stable i e).1
    have b : (G i).dst = (G 0).dst := funext fun e => (stable i e).2
    change Roads.mk (G 0).src (G 0).dst (G i).len (G i).positive = G i
    rw [← a,← b]
  have limit : (edgeRestriction base P).perron = perron (retained (G 0) P) := by
    rw [perron_eq]
    rfl
  simp only [transfer,limit] at goal
  exact goal

theorem via_family (h : Audit.A4292s20.claim_1) : Audit.A4292.claim_20 := by
  intro V E _ _ G len P hp eq grows
  let T := fun i => intoRoads ({G with length := len i,positive := hp i} : DirectedVLG V E)
  have goal := h V E T P (fun _ _ => ⟨rfl,rfl⟩)
    (fun e he i => (eq e he i).trans (eq e he 0).symm) grows
  have matching : retained (T 0) P = intoRoads (edgeRestriction G P) := by
    have leq : (fun e : P => len 0 e.val) = (fun e : P => G.length e.val) :=
      funext fun e => eq _ e.property 0
    exact congrArg (fun f : P → ℕ => f) leq |>.rec (motive := fun m _ =>
      ∀ h : ∀ e, 0 < m e, retained (T 0) P =
        Roads.mk (fun e => G.origin e.val) (fun e => G.destination e.val) m h)
      (fun _ => rfl) (fun e => G.positive e.val)
  rw [matching] at goal
  simp only [perron_eq]
  exact goal

theorem solution : Audit.A4292.claim_20 ↔ Audit.A4292s20.claim_1 :=
  ⟨via_lengths,via_family⟩

end Sub.S4384
