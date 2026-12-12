import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A2573

abbrev Val := ℕ → Bool
def Py (a b c : ℕ) := 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2
def Trip (n a b c : ℕ) := Py a b c ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n
def Free {A : Type} (n : ℕ) (f : ℕ → A) :=
  ∀ a b c, Trip n a b c → ¬ (f a = f b ∧ f b = f c)
def Two (n : ℕ) := ∃ f : Val, Free n f
def Paint (k n : ℕ) := ∃ f : ℕ → Fin k, Free n f

def claim_1 : Prop := Two 7824 ∧ ¬ Two 7825 ∧
  ¬ ∃ f : Val, ∀ a b c, Py a b c → ¬ (f a = f b ∧ f b = f c)
def claim_2 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, 1 ≤ p ∧ Paint k (p-1) ∧ ¬ Paint k p
def claim_3 : Prop := ∀ n : ℕ, 2 < n → ¬ Two n → ∀ m, n ≤ m → ¬ Two m
theorem prove_claim_3 : claim_3 := by
  rintro n _ h m le ⟨f,hf⟩
  exact h ⟨f,fun a b c t => hf a b c ⟨t.1, Nat.le_trans t.2.1 le, Nat.le_trans t.2.2.1 le, Nat.le_trans t.2.2.2 le⟩⟩

abbrev Lit := ℕ × Bool
abbrev Cl := List Lit
abbrev Form := List Cl
def neg (x : Lit) : Lit := (x.1, !x.2)
def pos (i : ℕ) : Lit := (i,true)
def hits (s : Val) (x : Lit) := s x.1 = x.2
def holds (s : Val) (C : Cl) := ∃ x ∈ C, hits s x
def models (s : Val) (F : Form) := ∀ C ∈ F, holds s C
def sat (F : Form) := ∃ s, models s F
def occurs (F : Form) (x : Lit) := ∃ D ∈ F, x ∈ D
def setLit (s : Val) (x : Lit) : Val := fun i => if i = x.1 then x.2 else s i
theorem hv (s : Val) (x : Lit) : hits (setLit s x) x := by simp [hits,setLit]
theorem nc {s : Val} {x : Lit} (a : hits s x) (b : hits s (neg x)) : False := by
  simp [hits,neg] at a b
  simp [a] at b
theorem survive {x l : Lit} {s : Val} (h : hits s l) (ne : l ≠ neg x) :
    hits (setLit s x) l := by
  rcases l with ⟨i,b⟩
  rcases x with ⟨j,c⟩
  by_cases e : i = j
  · subst i
    cases b <;> cases c <;> simp_all [hits,setLit,neg]
  · simp_all [hits,setLit]
def resol (C D : Cl) (x : Lit) := C ++ D.filter (· != neg x)
def entails (F : Form) (C : Cl) := ∀ s, models s F → holds s C
theorem addCl {F : Form} {C : Cl} {s : Val} (h : models s F) (a : holds s C) :
    models s (C :: F) := by
  intro D hd
  rcases List.mem_cons.mp hd with rfl|hm
  · exact a
  · exact h D hm
theorem keep {F : Form} {C : Cl} {x : Lit} (xc : x ∈ C)
    (h : ∀ D ∈ F, neg x ∈ D → entails F (resol C D x)) : sat F → sat (C :: F) := by
  rintro ⟨s,hs⟩
  by_cases hc : holds s C
  · exact ⟨s,addCl hs hc⟩
  refine ⟨setLit s x, addCl ?_ ⟨x,xc,hv s x⟩⟩
  intro D d
  by_cases he : neg x ∈ D
  · obtain ⟨l,m,u⟩ := h D d he s hs
    rcases List.mem_append.mp m with m|m
    · exact (hc ⟨l,m,u⟩).elim
    obtain ⟨mm,ne⟩ := List.mem_filter.mp m
    exact ⟨l,mm,survive u (by simpa using ne)⟩
  obtain ⟨l,m,u⟩ := hs D d
  exact ⟨l,m,survive u (by intro e; exact he (e ▸ m))⟩

def satPreserving (F G : Form) := (¬ sat F) ∨ (sat F ∧ sat G)
def unsatPreserving (F G : Form) := sat F ∨ ((¬ sat F) ∧ (¬ sat G))
def satEquivalent (F G : Form) := (sat F ∧ sat G) ∨ ((¬ sat F) ∧ (¬ sat G))
theorem satPres_iff (F G : Form) : satPreserving F G ↔ (sat F → sat G) := by
  constructor
  · rintro (h|h) u
    · exact (h u).elim
    · exact h.2
  intro h
  by_cases a : sat F
  · exact Or.inr ⟨a,h a⟩
  · exact Or.inl a
theorem unsatPres_iff (F G : Form) : unsatPreserving F G ↔ (¬ sat F → ¬ sat G) := by
  constructor
  · rintro (h|h) u
    · exact (u h).elim
    · exact h.2
  intro h
  by_cases a : sat F
  · exact Or.inl a
  · exact Or.inr ⟨a,h a⟩
theorem satEquiv_iff (F G : Form) : satEquivalent F G ↔ (sat F ↔ sat G) := by
  constructor
  · rintro (h|h)
    · exact ⟨fun _ => h.2,fun _ => h.1⟩
    · exact ⟨fun u => (h.1 u).elim,fun u => (h.2 u).elim⟩
  intro h
  by_cases a : sat F
  · exact Or.inl ⟨a,h.mp a⟩
  · exact Or.inr ⟨a,fun b => a (h.mpr b)⟩

def claim_4 : Prop :=
  ∀ (F : Form) (C : Cl) (x : Lit), x ∈ C →
    (∀ D : Cl, D ∈ F → (letI : Membership Lit Form := ⟨fun G y => occurs G y⟩; neg x ∈ F) → entails F (resol C D x)) →
    satPreserving F (C :: F)

theorem comparePrintedAndLocal (F : Form) (C : Cl) (x : Lit) :
    (∀ D ∈ F, (∃ E ∈ F, neg x ∈ E) → entails F (resol C D x)) ↔
    (∀ D ∈ F, neg x ∈ D → entails F (resol C D x)) := by
  constructor
  · exact fun h D d e => h D d ⟨D,d,e⟩
  intro h D d _
  by_cases e : neg x ∈ D
  · exact h D d e
  intro s hs
  obtain ⟨l,m,u⟩ := hs D d
  have ne : l ≠ neg x := fun k => e (k ▸ m)
  exact ⟨l,List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,by simp [ne]⟩)),u⟩

theorem prove_claim_4 : claim_4 := by
  intro F C x xc h
  exact (satPres_iff _ _).mpr (keep xc ((comparePrintedAndLocal F C x).mp h))

abbrev Dimacs := List (List Int)
def unitStep (F : Dimacs) (u : Int) : Dimacs :=
  (F.filter (fun D => !(D.contains u))).map (fun D => D.filter (· != -u))
def up : ℕ → Dimacs → Bool
  | 0, F => F.contains []
  | k+1, F => F.contains [] || match F.find? (fun C => C.length == 1) with
    | some [u] => up k (unitStep F u)
    | _ => false
def testUnit (F : Dimacs) (x : Int) :=
  (F.filter (fun D => D.contains (-x))).all (fun D =>
    up 5 (F ++ [[-x]] ++ ((D.filter (· != -x)).map (fun v => [-v]))))
def figOne : Dimacs := [[1,2,-3],[-1,-2,3],[2,3,-4],[-2,-3,4],
  [-1,-3,-4],[1,3,4],[-1,2,4],[1,-2,-4]]
def satisfiesDimacs (a b c d : Bool) :=
  figOne.all (fun D => D.any (fun x =>
    let v := if x.natAbs == 1 then a else if x.natAbs == 2 then b else if x.natAbs == 3 then c else d
    if x < 0 then !v else v))
def claim_5 : Prop :=
  let F := figOne
  let G := [-1] :: F
  let H := G.erase [-1,2,4]
  up 5 (F ++ [[1],[-2],[3]]) = true ∧ up 5 (F ++ [[1],[-3],[-4]]) = true ∧
  up 5 (F ++ [[1],[2],[4]]) = true ∧ testUnit F (-1) = true ∧
  [-1,2,4] ∈ G ∧ testUnit H 2 = true ∧ up 5 ([2] :: H) = true ∧
  ∀ a b c d, satisfiesDimacs a b c d = false
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem prove_claim_5 : claim_5 := by unfold claim_5; decide

def pairCl (a b c : Bool) : Prop :=
  (a = true ∨ b = true ∨ c = true) ∧ (a = false ∨ b = false ∨ c = false)
def Fn (n : ℕ) (f : Val) := ∀ a b c, Trip n a b c → pairCl (f a) (f b) (f c)
theorem pairIff (a b c : Bool) : pairCl a b c ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> simp [pairCl]
def claim_6 : Prop := ∀ n (f : Val), Fn n f ↔ Free n f
theorem prove_claim_6 : claim_6 := by
  intro n f
  simp only [Fn,Free,pairIff]

abbrev Edge := ℕ × ℕ × ℕ
def hasV (i : ℕ) (t : Edge) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2
def good (f : Val) (t : Edge) := pairCl (f t.1) (f t.2.1) (f t.2.2)
def goodAll (f : Val) (S : List Edge) := ∀ t ∈ S, good f t
def lone (i : ℕ) (S : List Edge) := ∀ t ∈ S, ¬ hasV i t
inductive Peel : List Edge → List Edge → Prop
| stop (S) : Peel S S
| step {S R T : List Edge} {a b c i : ℕ} :
    S.Perm ((a,b,c) :: R) → hasV i (a,b,c) → lone i R →
    (a ≠ b ∨ b ≠ c) → Peel R T → Peel S T
def claim_7 : Prop := ∀ S T, Peel S T → ∀ s, goodAll s T →
  ∃ f, goodAll f S ∧ ∀ t ∈ T, ∀ i, hasV i t → f i = s i
theorem repairOne (a b c i : ℕ) (m : hasV i (a,b,c)) (d : a ≠ b ∨ b ≠ c) (s : Val) :
    ∃ z : Bool, good (fun j => if j = i then z else s j) (a,b,c) := by
  have ex : ∃ j, hasV j (a,b,c) ∧ j ≠ i := by
    simp only [hasV] at *
    by_cases h : a = i
    · by_cases k : b = i
      · exact ⟨c,Or.inr (Or.inr rfl),by intro u; rcases d with w|w <;> simp_all⟩
      · exact ⟨b,Or.inr (Or.inl rfl),k⟩
    · exact ⟨a,Or.inl rfl,h⟩
  obtain ⟨j,hm,ne⟩ := ex
  let f := fun k => if k = i then !s j else s k
  refine ⟨!s j,(pairIff (f a) (f b) (f c)).mpr ?_⟩
  rintro ⟨u,v⟩
  have eq : ∀ k, hasV k (a,b,c) → f k = f c := by
    rintro k (e|e|e) <;> subst k
    · exact u.trans v
    · exact v
    · rfl
  have bad := (eq i m).trans (eq j hm).symm
  simp [f,ne] at bad
theorem prove_claim_7 : claim_7 := by
  intro S T p
  induction p with
  | stop S => exact fun s h => ⟨s,h,fun _ _ _ _ => rfl⟩
  | @step S R T a b c i perm m l d tailP ih =>
    intro s hs
    obtain ⟨f,hf,e⟩ := ih s hs
    obtain ⟨z,g⟩ := repairOne a b c i m d f
    by_cases inT : ∃ t ∈ T, hasV i t
    · have subset : ∀ U V, Peel U V → ∀ t ∈ V, t ∈ U := by
        intro U V h
        induction h with
        | stop => exact fun _ u => u
        | step pe _ _ _ _ recH =>
          exact fun t ht => pe.mem_iff.mpr (List.mem_cons_of_mem _ (recH t ht))
      obtain ⟨t,ht,bad⟩ := inT
      exact (l t (subset R T tailP t ht) bad).elim
    refine ⟨fun j => if j = i then z else f j, ?_,?_⟩
    · intro t u
      rcases List.mem_cons.mp (perm.mem_iff.mp u) with rfl | v
      · exact g
      have h := l t v
      simp only [hasV, not_or] at h
      simpa [good,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2] using hf t v
    · intro t u j v
      have ne : j ≠ i := fun a => inT ⟨t,u,a ▸ v⟩
      simpa [ne] using e t u j v

def completeEdges (n : ℕ) (S : List Edge) :=
  S.Nodup ∧ ∀ a b c, (a,b,c) ∈ S ↔ Trip n a b c ∧ a ≤ b
def vars (S : List Edge) := (S.flatMap (fun t => [t.1,t.2.1,t.2.2])).eraseDups
def degree (S : List Edge) (i : ℕ) :=
  (S.filter (fun t => t.1 == i || t.2.1 == i || t.2.2 == i)).length
def sizeAfter (n v c w d : ℕ) :=
  ∃ S R, completeEdges n S ∧ (vars S).length = v ∧ 2*S.length = c ∧ Peel S R ∧
    (∀ i ∈ vars R, 2 ≤ degree R i) ∧ (vars R).length = w ∧ 2*R.length = d ∧
    ∀ i, degree R i ≤ degree R 2520
def claim_8 : Prop := sizeAfter 7824 6492 18930 3740 14652 ∧
  sizeAfter 7825 6494 18944 3745 14672

def claim_9 : Prop := ∀ n, (∀ f, Fn n f ↔ Fn n (fun i => !f i)) ∧
  ∀ i, 1 ≤ i → i ≤ n → ((∃ f, Fn n f) ↔ ∃ f, Fn n f ∧ f i = true)
theorem prove_claim_9 : claim_9 := by
  intro n
  have swap : ∀ f, Fn n f ↔ Fn n (fun i => !f i) := by
    intro f
    have eq : ∀ a b : Bool, ((!a) = (!b)) ↔ a = b := by decide
    simp only [Fn,pairIff,eq]
  refine ⟨swap,fun i _ _ => ⟨?_,?_⟩⟩
  · rintro ⟨f,hf⟩
    cases h : f i with
    | true => exact ⟨f,hf,h⟩
    | false => exact ⟨_,(swap f).mp hf,by simp [h]⟩
  · rintro ⟨f,hf,_⟩
    exact ⟨f,hf⟩

def cubeFile (b c e f g : Bool) := [e && !c,e && c && g,e && c && !g,!e && b,
  !e && !b && c && !f,!e && !b && c && f,!e && !b && !c]
def leafNum (b c e f g : Bool) : ℕ :=
  if e then if c then (if g then 2 else 3) else 1
  else if b then 4 else if c then (if f then 6 else 5) else 7
def claim_10 : Prop := ∀ b c e f g : Bool,
  let L := cubeFile b c e f g
  L.length = 7 ∧ L.count true = 1 ∧ L[leafNum b c e f g - 1]? = some true
theorem prove_claim_10 : claim_10 := by unfold claim_10; decide

def covers (S : List Cl) (v : Val) := ∃ C ∈ S, ∀ l ∈ C, hits v l
def claim_11 : Prop := ∀ S : List Cl,
  (¬ ∃ v, ¬ covers S v) ↔ ∀ v, covers S v
theorem prove_claim_11 : claim_11 := by intro S; simp

abbrev SecondsRow := ℕ × List (ℕ × ℕ × ℕ) × ℕ
def timing : List SecondsRow := [
  (104302,[(15298,7550,22848),(60846,17494,78340),(26323,15071,41394),(78943,26379,105322)],137287),
  (268551,[(7403,3383,10786),(9209,4882,14091),(9893,5583,15476),(48745,22027,70772)],15006),
  (934589,[(13694,7444,21138),(20628,12199,32827),(15678,10716,26394),(52921,23570,76491)],63191),
  (950025,[(14369,7409,21778),(15249,9967,25216),(20318,13809,34127),(55047,22699,77746)],33061),
  (980757,[(11222,3041,14263),(17034,5390,22424),(18114,6053,24167),(68504,16093,84597)],15557)]
def rowCheck (r : SecondsRow) : Bool :=
  match r.2.1 with
  | [] => false
  | t :: ts => ts.length == 3 && t.2.2 < r.2.2 && ts.all (fun u => t.2.2 < u.2.2) &&
      (t :: ts).all (fun u => u.1 + u.2.1 == u.2.2)
def claim_12 : Prop := timing.map Prod.fst = [104302,268551,934589,950025,980757] ∧
  timing.all rowCheck = true
theorem prove_claim_12 : claim_12 := by unfold claim_12; decide

def fixedModel (s : Val) := Fn 7824 s ∧ s 2520 = true
def rigid (i : ℕ) := ∀ f g, fixedModel f → fixedModel g → f i = g i
def claim_13 : Prop :=
  (∃ f, fixedModel f) ∧
  (∃ B : List ℕ, B.Nodup ∧ B.length = 2304 ∧ ∀ i, i ∈ B ↔ 1 ≤ i ∧ i ≤ 7824 ∧ rigid i) ∧
  (∀ f, fixedModel f → f 5180 = true ∧ f 5865 = true ∧ f 625 = false ∧ f 7800 = false) ∧
  5180^2 + 5865^2 = (7825:ℕ)^2 ∧ 625^2 + 7800^2 = (7825:ℕ)^2 ∧
  (∀ f : Val, f 5180 = true → f 5865 = true → pairCl (f 5180) (f 5865) (f 7825) → f 7825 = false) ∧
  (∀ f : Val, f 625 = false → f 7800 = false → pairCl (f 625) (f 7800) (f 7825) → f 7825 = true)
def claim_14 : Prop := ∃ S, completeEdges 7824 S ∧ (vars S).length = 6492 ∧
  ∃ (J : List ℕ) (f : Val), J.Nodup ∧ J.length = 4925 ∧ (∀ i ∈ J, i ∈ vars S) ∧
    ∀ t ∈ S, (∃ i ∈ J, hasV i t ∧ f i = true) ∧ (∃ i ∈ J, hasV i t ∧ f i = false)

theorem dropFirst {s : Val} {F : Form} {C : Cl} (h : models s (C :: F)) : models s F :=
  fun D d => h D (List.mem_cons_of_mem _ d)
def claim_15 : Prop :=
  (∀ F : Form, [] ∈ F → ¬ sat F) ∧
  (∀ F G, (∀ s, models s F → models s G) → satPreserving F G) ∧
  (∀ F G, satPreserving F G ↔ unsatPreserving G F) ∧
  (∀ F G, satEquivalent F G ↔ (satPreserving F G ∧ unsatPreserving F G)) ∧
  (∀ F C, unsatPreserving F (C :: F)) ∧ (∀ F C, satPreserving (C :: F) F)
theorem prove_claim_15 : claim_15 := by
  have del : ∀ F C, sat (C :: F) → sat F := by
    rintro F C ⟨s,h⟩
    exact ⟨s,dropFirst h⟩
  refine ⟨?_,?_,?_,?_,fun F C => (unsatPres_iff _ _).mpr (fun h u => h (del F C u)),
    fun F C => (satPres_iff _ _).mpr (del F C)⟩
  · rintro F m ⟨s,h⟩
    obtain ⟨x,v,_⟩ := h [] m
    simp at v
  · intro F G h
    apply (satPres_iff _ _).mpr
    rintro ⟨s,u⟩
    exact ⟨s,h s u⟩
  · intro F G
    rw [satPres_iff,unsatPres_iff]
    exact ⟨fun h a b => a (h b),fun h b => Classical.byContradiction (fun a => h a b)⟩
  · intro F G
    rw [satEquiv_iff,satPres_iff,unsatPres_iff]
    exact ⟨fun h => ⟨h.mp,fun u v => u (h.mpr v)⟩,
      fun h => ⟨h.1,fun v => Classical.byContradiction (fun u => h.2 u v)⟩⟩

theorem splitH {s : Val} {x : Lit} {C : Cl} (h : holds s (x::C)) : hits s x ∨ holds s C := by
  obtain ⟨y,m,v⟩ := h
  rcases List.mem_cons.mp m with e|w
  · exact Or.inl (e ▸ v)
  · exact Or.inr ⟨y,w,v⟩
def claim_16 : Prop := ∀ (F : Form) (A B : Cl) (x : Lit),
  (x :: A) ∈ F → (neg x :: B) ∈ F → entails F (A ++ B)
theorem prove_claim_16 : claim_16 := by
  intro F A B x a b s h
  rcases splitH (h _ a) with u|⟨l,m,v⟩
  · rcases splitH (h _ b) with w|⟨l,m,v⟩
    · exact (nc u w).elim
    · exact ⟨l,List.mem_append.mpr (.inr m),v⟩
  · exact ⟨l,List.mem_append.mpr (.inl m),v⟩

def fresh (F : Form) (i : ℕ) := ∀ C ∈ F, ∀ l ∈ C, l.1 ≠ i
def ext1 (i : ℕ) (a b : Lit) := [pos i,neg a,neg b]
def ext2 (i : ℕ) (a : Lit) := [neg (pos i),a]
def extF (F : Form) (i : ℕ) (a b : Lit) :=
  ext2 i b :: ext2 i a :: ext1 i a b :: F
def claim_17 : Prop := ∀ F i a b, fresh F i → occurs F a → occurs F b →
  (sat F ↔ sat (extF F i a b))
theorem prove_claim_17 : claim_17 := by
  intro F i a b fr ha hb
  constructor
  · rintro ⟨s,h⟩
    let z := (s a.1 == a.2) && (s b.1 == b.2)
    let f : Val := fun j => if j = i then z else s j
    have keepV : ∀ l, occurs F l → f l.1 = s l.1 := by
      rintro l ⟨C,d,m⟩
      simp [f,fr C d l m]
    have mh : models f F := by
      intro C d
      obtain ⟨l,m,v⟩ := h C d
      exact ⟨l,m,(keepV l ⟨C,d,m⟩).trans v⟩
    refine ⟨f,addCl (addCl (addCl mh ?_) ?_) ?_⟩
    all_goals
      simp [holds,ext1,ext2,neg,pos,hits,keepV a ha,keepV b hb]
      simp [f,z]
      cases s a.1 <;> cases s b.1 <;> cases a.2 <;> cases b.2 <;> decide
  · rintro ⟨s,h⟩
    exact ⟨s,dropFirst (dropFirst (dropFirst h))⟩

def simplifyAt (F : Form) (x : Lit) :=
  (F.filter (fun C => !(C.contains x))).map (fun C => C.filter (· != neg x))
inductive Propagates : Form → Form → Prop
| refl (F) : Propagates F F
| step {F G : Form} {x : Lit} : [x] ∈ F → Propagates (simplifyAt F x) G → Propagates F G
theorem oneStep {F : Form} {x : Lit} (m : [x] ∈ F) : sat F ↔ sat (simplifyAt F x) := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨u,mx,e⟩ := h _ m
    rw [List.mem_singleton.mp mx] at e
    refine ⟨s,?_⟩
    intro D d
    obtain ⟨C,k,rfl⟩ := List.mem_map.mp d
    obtain ⟨l,m',v⟩ := h C (List.mem_filter.mp k).1
    have ne : l ≠ neg x := by intro eq; subst l; exact nc e v
    exact ⟨l,List.mem_filter.mpr ⟨m',by simpa using ne⟩,v⟩
  · rintro ⟨s,h⟩
    refine ⟨setLit s x,?_⟩
    intro C k
    by_cases a : x ∈ C
    · exact ⟨x,a,hv s x⟩
    have b : C.filter (· != neg x) ∈ simplifyAt F x :=
      List.mem_map.mpr ⟨C,List.mem_filter.mpr ⟨k,by simpa using a⟩,rfl⟩
    obtain ⟨l,ml,v⟩ := h _ b
    obtain ⟨t,w⟩ := List.mem_filter.mp ml
    exact ⟨l,t,survive v (by simpa using w)⟩
def unitFixpoint (G : Form) := ∀ x : Lit, [x] ∉ G
def unitPropagation (F G : Form) := Propagates F G ∧ unitFixpoint G
def claim_18 : Prop := ∀ F : Form,
  (∃ G, unitPropagation F G) ∧ (∀ G, unitPropagation F G → satEquivalent F G)
theorem reachUnitFix (n : ℕ) (F : Form) (hF : F.length ≤ n) : ∃ G, unitPropagation F G := by
  induction n generalizing F with
  | zero =>
    have ee : F = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hF)
    subst F
    exact ⟨[],.refl _,by simp [unitFixpoint]⟩
  | succ n ih =>
    by_cases u : ∃ x : Lit, [x] ∈ F
    · obtain ⟨x,hx⟩ := u
      have sm : (simplifyAt F x).length < F.length := by
        rw [simplifyAt,List.length_map]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨[x],hx,by simp⟩
      obtain ⟨G,g,f⟩ := ih _ (show (simplifyAt F x).length ≤ n by omega)
      exact ⟨G,.step hx g,f⟩
    · exact ⟨F,.refl _,fun x hx => u ⟨x,hx⟩⟩
theorem prove_claim_18 : claim_18 := by
  intro F
  refine ⟨reachUnitFix F.length F le_rfl,?_⟩
  rintro G ⟨h,fg⟩
  clear fg
  apply (satEquiv_iff F G).mpr
  induction h with
  | refl => exact Iff.rfl
  | step m _ ih => exact (oneStep m).trans ih

inductive AT (F : Form) : Cl → Prop
| opposite {C : Cl} {l : Lit} : l ∈ C → neg l ∈ C → AT F C
| clash {C D : Cl} : D ∈ F → (∀ l ∈ D, l ∈ C) → AT F C
| force {C D : Cl} {x : Lit} : D ∈ F → x ∈ D → (∀ l ∈ D, l ≠ x → l ∈ C) →
    AT F (neg x :: C) → AT F C

theorem totalH (s : Val) (x : Lit) : hits s x ∨ hits s (neg x) := by
  simp only [hits,neg]
  cases s x.1 <;> cases x.2 <;> decide
theorem atSound {F : Form} {C : Cl} (h : AT F C) : entails F C := by
  intro s hs
  induction h with
  | @opposite C l a b =>
    rcases totalH s l with u|v
    · exact ⟨l,a,u⟩
    · exact ⟨_,b,v⟩
  | clash m e =>
    obtain ⟨l,k,v⟩ := hs _ m
    exact ⟨l,e l k,v⟩
  | @force C D x m _ e _ ih =>
    rcases splitH ih with t|t
    · obtain ⟨l,k,v⟩ := hs _ m
      by_cases q : l = x
      · subst l; exact (nc v t).elim
      exact ⟨l,e l k q,v⟩
    · exact t
theorem atWeak {F : Form} {C : Cl} (h : AT F C) (E : Cl) : AT F (C ++ E) := by
  induction h with
  | opposite a b => exact .opposite (List.mem_append.mpr (.inl a)) (List.mem_append.mpr (.inl b))
  | clash m e => exact .clash m (fun l k => List.mem_append.mpr (.inl (e l k)))
  | force m u e _ ih =>
    exact .force m u (fun l k q => List.mem_append.mpr (.inl (e l k q))) ih
def RAT (F : Form) (C : Cl) (x : Lit) :=
  x ∈ C ∧ ∀ D ∈ F, neg x ∈ D → AT F (resol C D x)
theorem ratSound {F : Form} {C : Cl} {x : Lit} (r : RAT F C x) : sat F → sat (C::F) :=
  keep r.1 (fun D m u => atSound (r.2 D m u))
def claim_19 : Prop :=
  (∀ F C x, RAT F C x → sat F → sat (C::F)) ∧
  (∀ F C, AT F C → ∀ x ∈ C, RAT F C x) ∧
  (∀ F i a b, fresh F i → occurs F a → occurs F b →
    RAT F (ext1 i a b) (pos i) ∧
    RAT (ext1 i a b::F) (ext2 i a) (neg (pos i)) ∧
    RAT (ext2 i a::ext1 i a b::F) (ext2 i b) (neg (pos i)))
theorem prove_claim_19 : claim_19 := by
  refine ⟨fun _ _ _ r => ratSound r, fun _ _ h x u => ⟨u,fun _ _ _ => atWeak h _⟩,?_⟩
  intro F i a b fr ha hb
  have far : ∀ l, occurs F l → l.1 ≠ i := by
    rintro l ⟨C,m,k⟩
    exact fr C m l k
  have notpos : ∀ l : Lit, l.1 ≠ i → neg l ≠ pos i := by
    intro l h e
    exact h (congrArg Prod.fst e)
  have bar : neg (neg (pos i)) = pos i := rfl
  have oo : neg (pos i) ≠ pos i := by simp [pos,neg]
  refine ⟨⟨by simp [ext1],?_⟩,⟨by simp [ext2],?_⟩,⟨by simp [ext2],?_⟩⟩
  · intro D m n
    exact (fr D m _ n rfl).elim
  · intro D m n
    rw [bar] at n
    rcases List.mem_cons.mp m with rfl|k
    · apply AT.opposite (l := a)
      · simp [resol,ext2]
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨by simp [ext1],
          by rw [bar]; simpa using notpos a (far a ha)⟩))
    · exact (fr D k _ n rfl).elim
  · intro D m n
    rw [bar] at n
    rcases List.mem_cons.mp m with rfl|k
    · simp [ext2,Ne.symm oo] at n
      exact (far a ha (congrArg Prod.fst n.symm)).elim
    rcases List.mem_cons.mp k with rfl|k
    · apply AT.opposite (l := b)
      · simp [resol,ext2]
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨by simp [ext1],
          by rw [bar]; simpa using notpos b (far b hb)⟩))
    exact (fr D k _ n rfl).elim

inductive Trace : Form → Form → Prop
| start (F) : Trace F F
| add {F G C x} : Trace F G → RAT G C x → Trace F (C::G)
| empty {F G} : Trace F G → AT G [] → Trace F ([]::G)
| delete {F G H} : Trace F G → (∀ C ∈ H, C ∈ G) → Trace F H
def claim_20 : Prop := ∀ F G, Trace F G → [] ∈ G → ¬ sat F
theorem prove_claim_20 : claim_20 := by
  intro F G h m s
  have go : sat G := by
    clear m
    induction h with
    | start => exact s
    | add _ r ih => exact ratSound r ih
    | empty _ r ih =>
      obtain ⟨v,hv'⟩ := ih
      exact ⟨_, addCl hv' (atSound r v hv')⟩
    | delete _ sub ih =>
      obtain ⟨v,hv'⟩ := ih
      exact ⟨v,fun C k => hv' C (sub C k)⟩
  exact (show [] ∈ G → ¬ sat G from fun u v => by
    obtain ⟨f,hf⟩ := v
    obtain ⟨l,k,_⟩ := hf _ u
    simp at k) m go

abbrev SplitIndex := Fin (10^6)
def cubeTrue (f : Val) (c : Cl) : Prop := ∀ l ∈ c, hits f l
def partitionsByDecisions (cubes : SplitIndex → Cl) : Prop :=
  ∀ f : Val, ∃! i : SplitIndex, cubeTrue f (cubes i)
def subproblem7824 (cubes : SplitIndex → Cl) (i : SplitIndex) : Prop :=
  ∃ f : Val, Fn 7824 f ∧ f 2520 = true ∧ cubeTrue f (cubes i)
def publishedDecisions7824 : Cl := [(3360,true),(3900,false),(2340,true),(2925,false),(1560,true),(2600,false),(1440,true),(3600,false),(2400,false),(1800,true),(960,false),(4625,true),(720,true),(900,false),(3060,false),(576,false),(1575,false),(1680,false),(1260,false),(3120,false),(2880,false),(375,false)]
def claim_21 : Prop :=
  (∃ f : Val, fixedModel f ∧ cubeTrue f publishedDecisions7824) ∧
  (∀ f : Val, fixedModel f → cubeTrue f publishedDecisions7824) ∧
  ∀ cubes : SplitIndex → Cl, partitionsByDecisions cubes →
    (∃ j, cubes j = publishedDecisions7824) →
    ∃! i : SplitIndex, subproblem7824 cubes i

theorem classificationByLeaf (cubes : SplitIndex → Cl) (part : partitionsByDecisions cubes)
    (j : SplitIndex) :
    (subproblem7824 cubes j ∧ ∀ i, i ≠ j → ¬ subproblem7824 cubes i) ↔
    ((∃ f : Val, fixedModel f ∧ cubeTrue f (cubes j)) ∧
     (∀ f : Val, fixedModel f → cubeTrue f (cubes j))) := by
  constructor
  · rintro ⟨⟨f,hf,hfix,hj⟩,off⟩
    refine ⟨⟨f,⟨hf,hfix⟩,hj⟩,?_⟩
    intro g hg
    obtain ⟨i,hi,_⟩ := part g
    by_cases h : i = j
    · exact h ▸ hi
    exact (off i h ⟨g,hg.1,hg.2,hi⟩).elim
  rintro ⟨⟨f,hf,hj⟩,all⟩
  refine ⟨⟨f,hf.1,hf.2,hj⟩,?_⟩
  rintro i hi ⟨g,hg,hfix,hin⟩
  exact hi ((part g).unique hin (all g ⟨hg,hfix⟩))

def depthsFrom12 : List ℕ :=
  [1,14,210,1152,3839,10986,23339,40789,60333,78269,93845,102224,104137,99599,89320,
   75381,60114,46345,34787,24821,16880,11780,7550,5105,3325,2179,1321,851,530,391,243,
   163,91,39,20,15,8,4]
def meanCenti (ms : ℕ) := (ms + 5000000) / 10000000
def claim_22 : Prop := depthsFrom12.sum = 10^6 ∧ depthsFrom12.head? = some 1 ∧
  12 + depthsFrom12.length - 1 = 49 ∧ depthsFrom12.getLast? = some 4 ∧
  [78871019480,47523135690,60619904450].map meanCenti = [7887,4752,6062]
theorem prove_claim_22 : claim_22 := by unfold claim_22; decide

theorem forcedDirections :
  5180^2 + 5865^2 = (7825:ℕ)^2 ∧ 625^2 + 7800^2 = (7825:ℕ)^2 ∧
  (∀ z : Bool, pairCl true true z → z = false) ∧ (∀ z : Bool, pairCl false false z → z = true) := by
  unfold pairCl
  decide

end Audit.A2573
