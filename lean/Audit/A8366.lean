import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8366

open Finset
open scoped Classical
abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := Finset (Edge n)
variable {n k s : ℕ} {G H P : Graph n} {e f A B V S T : Edge n} {i j : Fin n}

def uniform (k : ℕ) (G : Graph n) := ∀ e ∈ G, e.card=k
def pack (P : Graph n) := (P : Set (Edge n)).PairwiseDisjoint id
noncomputable def mu (G : Graph n) :=
  (G.powerset.filter pack).sup card
def optimal (k s : ℕ) (G : Graph n) :=
  uniform k G ∧ mu G=s ∧ ∀ H : Graph n, uniform k H → mu H=s → H.card ≤ G.card

def hit (k : ℕ) (S : Edge n) :=
  (univ.powersetCard k).filter fun e => ¬Disjoint e S
def cover (k s : ℕ) (G : Graph n) := ∃ S : Edge n, S.card=s ∧ G=hit k S
def clique (k s : ℕ) (G : Graph n) :=
  ∃ T : Edge n, T.card=k*s+k-1 ∧ G=T.powersetCard k

def nearlyCovered (s : ℕ) (G : Graph n) (eps : ℝ) :=
  ∃ S : Edge n, S.card=s ∧ (((G.filter (fun e => Disjoint e S)).card):ℝ) ≤ eps*G.card
def nearlyComplete (k s : ℕ) (G : Graph n) (eps : ℝ) :=
  ∃ T : Edge n, (1-eps)*k*s ≤ (T.card:ℝ) ∧ T.powersetCard k ⊆ G

def claim_1 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, 1 ≤ s → 3*s+2 ≤ n →
    (∃ G : Graph n, optimal 3 s G ∧ G.card=max (n.choose 3-(n-s).choose 3) ((3*s+2).choose 3)) ∧
    ∀ G : Graph n, optimal 3 s G → cover 3 s G ∨ clique 3 s G

def stableAt (k s : ℕ) (G : Graph n) (eps : ℝ) :=
  (nearlyCovered s G eps → cover k s G) ∧ (nearlyComplete k s G eps → clique k s G)
def claim_2 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ eps : ℝ, 0 < eps ∧ ∃ N : ℕ, ∀ n ≥ N,
  ∀ s : ℕ, 1 ≤ s → k*s ≤ n → ∀ G : Graph n, optimal k s G → stableAt k s G eps

def flipE (i j : Fin n) (e : Edge n) := e.map (Equiv.swap i j).toEmbedding
def pushes (G : Graph n) (i j : Fin n) (e : Edge n) :=
  j ∈ e ∧ i ∉ e ∧ flipE i j e ∉ G
noncomputable def slide (G : Graph n) (i j : Fin n) (e : Edge n) :=
  if pushes G i j e then flipE i j e else e
noncomputable def shift (G : Graph n) (i j : Fin n) := G.image (slide G i j)
def oneStep (G H : Graph n) := ∃ i j, i < j ∧ H=shift G i j
def shifted (G H : Graph n) := Relation.ReflTransGen oneStep G H ∧
  ∀ i j, i < j → shift H i j=H

def claim_3 : Prop := ∀ n k s, 0 < k → ∀ (G : Graph n) i j, i < j →
  optimal k s G → optimal k s (shift G i j)
def transfer (k s : ℕ) (G H : Graph n) :=
  (cover k s H → cover k s G) ∧ (clique k s H → clique k s G)
def claim_4 : Prop := ∀ n k s, 0 < k → n ≠ 2*k → ∀ (G : Graph n) i j, i < j →
  optimal k s G → transfer k s G (shift G i j)
def claim_5 : Prop := ∀ n k s, 0 < k → ∀ G : Graph n, optimal k s G →
  (∃ H, shifted G H) ∧
  ∀ H, shifted G H → optimal k s H ∧ (n ≠ 2*k → transfer k s G H)
def claim_6 : Prop := ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ n ≥ N,
  ∀ s : ℕ, 1 ≤ s → 3*s ≤ n → ∀ G H : Graph n, optimal 3 s G → shifted G H →
  nearlyCovered s H eps ∨ nearlyComplete 3 s H eps

theorem muWitness (G : Graph n) : ∃ P ⊆ G, pack P ∧ P.card=mu G := by
  obtain ⟨P,h,t⟩ := exists_mem_eq_sup (G.powerset.filter pack)
    ⟨∅,by simp [pack]⟩ card
  exact ⟨P,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,t.symm⟩
theorem muGe (u : P ⊆ G) (m : pack P) : P.card ≤ mu G :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr u,m⟩)
theorem muMono (u : G ⊆ H) : mu G ≤ mu H := by
  obtain ⟨P,v,m,e⟩ := muWitness G
  exact e.symm.trans_le (muGe (v.trans u) m)
theorem supportSize (u : uniform k P) (m : pack P) : (P.biUnion id).card=k*P.card := by
  rw [card_biUnion m]
  simp only [id_eq]
  rw [sum_congr rfl (fun x h => u x h),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
theorem full (k : ℕ) (V : Edge n) : uniform k (V.powersetCard k) :=
  fun _ h => (mem_powersetCard.mp h).2
theorem subAll (u : uniform k G) : G ⊆ univ.powersetCard k :=
  fun _ h => mem_powersetCard.mpr ⟨subset_univ _,u _ h⟩
theorem localBound (u : G ⊆ V.powersetCard k) : k*mu G ≤ V.card := by
  obtain ⟨P,v,m,e⟩ := muWitness G
  have g : uniform k P := fun _ h => full _ _ _ (u (v h))
  rw [←e,←supportSize g m]
  apply card_le_card
  intro x a
  obtain ⟨E,b,h⟩ := mem_biUnion.mp a
  exact (mem_powersetCard.mp (u (v b))).1 h
theorem naturalBound (u : uniform k G) : k*mu G ≤ n := by simpa using localBound (subAll u)

theorem addPack (m : pack P) (w : 0 < e.card) (d : ∀ x ∈ P, Disjoint e x) :
    pack (insert e P) ∧ (insert e P).card=P.card+1 := by
  have a : e ∉ P := fun h => (card_pos.mp w).ne_empty (disjoint_self.mp (d _ h))
  refine ⟨?_,card_insert_of_notMem a⟩
  intro x b y c n
  rcases mem_insert.mp b with rfl|t <;> rcases mem_insert.mp c with rfl|p
  · exact (n rfl).elim
  · exact d _ p
  · exact (d _ t).symm
  exact m t p n

theorem hitMem : e ∈ hit k S ↔ e.card=k ∧ ¬Disjoint e S := by
  simp [hit,mem_powersetCard]

theorem packCover (a : 0 < k) (t : S ⊆ V) (l : k*S.card ≤ V.card) :
    ∃ P : Graph n, pack P ∧ P.card=S.card ∧ P ⊆ V.powersetCard k ∧ P ⊆ hit k S := by
  induction S using Finset.induction_on generalizing V with
  | empty => exact ⟨∅,by simp [pack]⟩
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx,mul_add,mul_one] at l
    have d : k-1 ≤ (V \ insert x S).card := by
      rw [card_sdiff_of_subset t,card_insert_of_notMem hx]
      have := Nat.mul_le_mul_right S.card a
      omega
    obtain ⟨Y,y,e⟩ := exists_subset_card_eq d
    have z : x ∉ Y := fun h => (mem_sdiff.mp (y h)).2 (mem_insert_self _ _)
    have q : insert x Y ⊆ V := insert_subset (t (mem_insert_self _ _)) (y.trans sdiff_subset)
    have eq : (insert x Y).card=k := by rw [card_insert_of_notMem z,e];omega
    have s : S ⊆ V \ insert x Y := by
      intro u v
      refine mem_sdiff.mpr ⟨t (mem_insert_of_mem v),?_⟩
      intro m
      rcases mem_insert.mp m with rfl|b
      · contradiction
      exact (mem_sdiff.mp (y b)).2 (mem_insert_of_mem v)
    obtain ⟨P,m,p,b,h⟩ := ih s (by rw [card_sdiff_of_subset q,eq];omega)
    have r (E) (v : E ∈ P) : E ⊆ V \ insert x Y := (mem_powersetCard.mp (b v)).1
    have ds (E) (v : E ∈ P) : Disjoint (insert x Y) E :=
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (r E v j)).2 i
    obtain ⟨o,c⟩ := addPack m (eq.symm ▸ a) ds
    refine ⟨_,o,by rw [c,p,card_insert_of_notMem hx],insert_subset (mem_powersetCard.mpr ⟨q,eq⟩) ?_,
      insert_subset (hitMem.mpr ⟨eq,?_⟩) ?_⟩
    · exact fun E v => mem_powersetCard.mpr ⟨(r E v).trans sdiff_subset,full _ _ _ (b v)⟩
    · exact fun g => disjoint_left.mp g (mem_insert_self _ _) (mem_insert_self _ _)
    intro E v
    obtain ⟨i,j⟩ := hitMem.mp (h v)
    exact hitMem.mpr ⟨i,fun g => j (g.mono_right (subset_insert _ _))⟩

theorem packMany (a : 0 < k) (l : k*s ≤ V.card) :
    ∃ P ⊆ V.powersetCard k, pack P ∧ P.card=s := by
  have b : s ≤ k*s := Nat.le_mul_of_pos_left s a
  obtain ⟨S,u,e⟩ := exists_subset_card_eq (b.trans l)
  obtain ⟨P,m,c,p,_⟩ := packCover a u (by rwa [e])
  exact ⟨_,p,m,c.trans e⟩

theorem completeOptimal (a : 0 < k) (l : k*s ≤ n) (u : n < k*(s+1)) :
    optimal k s ((univ : Edge n).powersetCard k) := by
  let F := (univ : Edge n).powersetCard k
  obtain ⟨P,b,m,e⟩ := packMany (n:=n) (V:=univ) a (s:=s) (by simpa using l)
  have t : mu F=s := by
    refine le_antisymm ?_ (e.symm.trans_le (muGe b m))
    by_contra! h
    exact (not_le.mpr u) ((Nat.mul_le_mul_left k h).trans (naturalBound (full k univ)))
  exact ⟨full k univ,t,fun _ h _ => card_le_card (subAll h)⟩

theorem cliqueImpossible {eps : ℝ} (a : 0 < eps) (_p : 1 ≤ s) :
    ∃ G : Graph (3*s), optimal 3 s G ∧ nearlyComplete 3 s G eps ∧ ¬clique 3 s G := by
  refine ⟨univ.powersetCard 3,completeOptimal (by decide) le_rfl (by omega),
    ⟨univ,?_,Subset.refl _⟩,?_⟩
  · simp only [card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have : 0 ≤ eps*s := mul_nonneg a.le (by positivity)
    nlinarith
  rintro ⟨T,t,_⟩
  have h := card_le_univ T
  rw [Fintype.card_fin] at h
  omega

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  obtain ⟨eps,p,N,t⟩ := h 3 le_rfl
  let s := N+1
  obtain ⟨G,b,c,d⟩ := cliqueImpossible p (show 1 ≤ s by omega)
  exact d ((t _ (by unfold s;omega) s (by omega) le_rfl G b).2 c)

theorem memFlip {x : Fin n} : x ∈ flipE i j e ↔ Equiv.swap i j x ∈ e := by
  simp [flipE]

theorem flipI : i ∈ flipE i j e ↔ j ∈ e := by simp [memFlip]
theorem flipJ : j ∈ flipE i j e ↔ i ∈ e := by simp [memFlip]
theorem flipCard (i j : Fin n) (e : Edge n) : (flipE i j e).card=e.card := card_map _
theorem undo (i j : Fin n) (e : Edge n) : flipE i j (flipE i j e)=e := by
  ext;simp [memFlip]
theorem flipInj (i j : Fin n) : Function.Injective (flipE i j) :=
  Function.Involutive.injective (undo _ _)
theorem stays (h : i ∈ e ↔ j ∈ e) : flipE i j e=e := by
  ext x
  by_cases l : x=i
  · subst x;exact flipI.trans h.symm
  by_cases k : x=j
  · subst x;exact flipJ.trans h
  rw [memFlip,Equiv.swap_apply_of_ne_of_ne l k]

theorem slideCard (G : Graph n) (i j : Fin n) (e : Edge n) : (slide G i j e).card=e.card := by
  unfold slide
  split
  · exact flipCard i j e
  rfl

theorem shiftCard (G : Graph n) (i j : Fin n) : (shift G i j).card=G.card := by
  apply card_image_of_injOn
  intro a m b t h
  unfold slide at h
  split at h <;> rename_i p <;> split at h <;> rename_i q
  · exact flipInj i j h
  · exact (p.2.2 (h.symm ▸ t)).elim
  · exact (q.2.2 (h ▸ m)).elim
  exact h

theorem homogeneous (u : uniform k G) (i j : Fin n) : uniform k (shift G i j) := by
  intro E s
  obtain ⟨a,m,rfl⟩ := mem_image.mp s
  exact (slideCard _ _ _ _).trans (u a m)

theorem newEdge (m : e ∈ shift G i j) (u : e ∉ G) :
    i ∈ e ∧ j ∉ e ∧ flipE i j e ∈ G := by
  obtain ⟨a,b,rfl⟩ := mem_image.mp m
  unfold slide at *
  split <;> rename_i p
  · exact ⟨flipI.mpr p.1,fun z => p.2.1 (flipJ.mp z),by rwa [undo]⟩
  exact (u (by rwa [ite_eq_right p])).elim

theorem rightEdge (m : e ∈ shift G i j) (h : j ∈ e) (k : i ∉ e) :
    flipE i j e ∈ G := by
  obtain ⟨a,b,rfl⟩ := mem_image.mp m
  unfold slide at *
  split at h <;> rename_i p
  · exact (p.2.1 (flipJ.mp h)).elim
  rw [ite_eq_right p] at k ⊢
  exact by_contra fun g => p ⟨h,k,g⟩

theorem insertion (H : Graph n) (e : Edge n) : mu (insert e H) ≤ mu H+1 := by
  obtain ⟨P,u,m,b⟩ := muWitness (insert e H)
  have sub : P.erase e ⊆ H := by
    intro x t
    obtain ⟨d,g⟩ := mem_erase.mp t
    exact (mem_insert.mp (u g)).resolve_left d
  have a : pack (P.erase e) := fun _ x _ y => m (mem_of_mem_erase x) (mem_of_mem_erase y)
  have t := muGe sub a
  by_cases l : e ∈ P
  · rw [card_erase_of_mem l] at t;omega
  rw [erase_eq_of_notMem l] at t
  omega

theorem maximality (g : optimal k s G) (u : uniform k H) (t : mu H ≤ s) (l : G.card ≤ H.card) :
    optimal k s H := by
  refine ⟨u,le_antisymm t ?_,fun J v e => (g.2.2 _ v e).trans l⟩
  by_contra! small
  suffices ∀ r : ℕ, ∀ F : Graph n, uniform k F → G.card < F.card →
      mu F ≤ s → n.choose k-F.card ≤ r → False by
    have step (F : Graph n) (u : uniform k F) (h : mu F < s) :
        ∃ E ∈ G, E ∉ F := not_subset.mp fun s' => (not_lt.mpr (g.2.1 ▸ muMono s')) h
    obtain ⟨E,a,b⟩ := step H u small
    have uu : uniform k (insert E H) := by simpa [uniform] using And.intro (g.1 E a) u
    exact this (n.choose k) _ uu (by rw [card_insert_of_notMem b];omega)
      ((insertion _ _).trans small) (Nat.sub_le _ _)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro F v big h dist
    by_cases p : mu F=s
    · exact (not_lt.mpr (g.2.2 _ v p)) big
    obtain ⟨E,a,b⟩ := not_subset.mp (show ¬G ⊆ F from fun z => p
      (le_antisymm h (by rw [←g.2.1];exact muMono z)))
    have uu : uniform k (insert E F) := by simpa [uniform] using And.intro (g.1 E a) v
    have := insertion F E
    have hF : (insert E F).card ≤ n.choose k := by
      simpa [card_powersetCard] using card_le_card (subAll uu)
    have e := card_insert_of_notMem b
    exact ih (n.choose k-(insert E F).card) (by omega) _ uu (by omega) (by omega) le_rfl

theorem swapPack (m : pack P) (i j : Fin n) : pack (P.image (flipE i j)) := by
  intro x a y b n
  obtain ⟨v,t,rfl⟩ := mem_image.mp a
  obtain ⟨w,u,rfl⟩ := mem_image.mp b
  exact disjoint_left.mpr fun _ l r => disjoint_left.mp
    (m t u (fun h => n (congrArg _ h))) (memFlip.mp l) (memFlip.mp r)

theorem shiftLe (G : Graph n) (i j : Fin n) : mu (shift G i j) ≤ mu G := by
  obtain ⟨P,u,m,e⟩ := muWitness (shift G i j)
  rw [←e]
  by_cases easy : P ⊆ G
  · exact muGe easy m
  obtain ⟨E,t,b⟩ := not_subset.mp easy
  obtain ⟨p,_,a⟩ := newEdge (u t) b
  have sub : P.image (flipE i j) ⊆ G := by
    intro x h
    obtain ⟨y,s,rfl⟩ := mem_image.mp h
    by_cases q : y=E
    · exact q.symm ▸ a
    have v : i ∉ y := disjoint_left.mp (m t s (Ne.symm q)) p
    by_cases k : j ∈ y
    · exact rightEdge (u s) k v
    rw [stays (iff_of_false v k)]
    exact by_contra fun z => v (newEdge (u s) z).1
  simpa [card_image_of_injective _ (flipInj i j)] using muGe sub (swapPack m i j)

theorem prove_claim_3 : claim_3 := by
  intro n k s _ G i j _ h
  exact maximality h (homogeneous h.1 i j) ((shiftLe _ _ _).trans_eq h.2.1) (shiftCard _ _ _).ge

-- Connectivity used in Fact 4, with an arbitrary ambient subset.
theorem oneColor {r : ℕ} (l : 2*r+1 ≤ V.card) (c : Edge n → Prop)
    (h : ∀ A ∈ V.powersetCard r, ∀ B ∈ V.powersetCard r, Disjoint A B → (c A ↔ c B))
    (u : A ∈ V.powersetCard r) (v : B ∈ V.powersetCard r) : c A ↔ c B := by
  obtain ⟨b,be⟩ := mem_powersetCard.mp v
  suffices ∀ d : ℕ, ∀ F ∈ V.powersetCard r, (F \ B).card ≤ d → (c F ↔ c B) from
    this _ _ u le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro F m x
    obtain ⟨f,fe⟩ := mem_powersetCard.mp m
    by_cases e : F=B
    · rw [e]
    obtain ⟨i,t,w⟩ := not_subset.mp (show ¬F ⊆ B from fun p => e
      (eq_of_subset_of_card_le p (by omega)))
    obtain ⟨j,k,q⟩ := not_subset.mp (show ¬B ⊆ F from fun p => e
      (eq_of_subset_of_card_le p (by omega)).symm)
    let D := insert j (F.erase i)
    have z : D ∈ V.powersetCard r := by
      refine mem_powersetCard.mpr ⟨insert_subset (b k) ((erase_subset _ _).trans f),?_⟩
      have := card_pos.mpr (show F.Nonempty from ⟨i,t⟩)
      rw [show D=insert j (F.erase i) from rfl,card_insert_of_notMem
        (fun y => q (mem_of_mem_erase y)),card_erase_of_mem t]
      omega
    have p : r ≤ (V \ insert j F).card := by
      rw [card_sdiff_of_subset (insert_subset (b k) f),card_insert_of_notMem q]
      omega
    obtain ⟨Y,y,s⟩ := exists_subset_card_eq p
    have a : Y ∈ V.powersetCard r := mem_powersetCard.mpr ⟨y.trans sdiff_subset,s⟩
    have sep : Disjoint Y (insert j F) :=
      disjoint_left.mpr fun _ t => (mem_sdiff.mp (y t)).2
    have r1 := h _ a _ m (sep.mono_right (subset_insert _ _))
    have r2 := h _ a _ z (sep.mono_right (insert_subset_insert j (erase_subset _ _)))
    have proper : D \ B ⊂ F \ B := by
      refine ⟨fun g m => ?_,fun b => notMem_erase i F ?_⟩
      · obtain ⟨t,n⟩ := mem_sdiff.mp m
        have e := (mem_insert.mp t).resolve_left (fun a => n (a.symm ▸ k))
        exact mem_sdiff.mpr ⟨mem_of_mem_erase e,n⟩
      have p := (mem_sdiff.mp (b (mem_sdiff.mpr ⟨t,w⟩))).1
      exact (mem_insert.mp p).resolve_left (fun a => w (a.symm ▸ k))
    exact r1.symm.trans (r2.trans (ih _ ((card_lt_card proper).trans_le x) _ z le_rfl))

theorem saved (h : e ∈ G) (t : ¬pushes G i j e) : e ∈ shift G i j :=
  mem_image.mpr ⟨e,h,by simp [slide,t]⟩

theorem twinned (h : e ∈ shift G i j) (z : flipE i j e ∈ shift G i j) : e ∈ G := by
  by_contra a
  obtain ⟨p,q,_⟩ := newEdge h a
  exact a (by simpa [undo] using rightEdge z (flipJ.mpr p) (fun t => q (flipI.mp t)))

theorem changed (n : shift G i j ≠ G) :
    ∃ e ∈ shift G i j, e ∉ G ∧ flipE i j e ∉ shift G i j ∧ i ∈ e ∧ j ∉ e := by
  obtain ⟨e,p,t⟩ := not_subset.mp fun v => n (eq_of_subset_of_card_le v (shiftCard G i j).ge)
  obtain ⟨a,b,_⟩ := newEdge p t
  exact ⟨e,p,t,fun d => t (twinned p d),a,b⟩

theorem flipInsert (i j : Fin n) (A : Edge n) : flipE i j (insert i A)=insert j (flipE i j A) := by
  simp [flipE]

theorem flipSubset : flipE i j e ⊆ A ↔ e ⊆ flipE i j A := by
  constructor
  · intro s x a
    exact memFlip.mpr (s (memFlip.mpr (by simpa using a)))
  intro s x a
  have v := memFlip.mp (s (memFlip.mp a))
  simpa using v

theorem flipDisjoint : Disjoint (flipE i j e) A ↔ Disjoint e (flipE i j A) := by
  simp only [disjoint_left,memFlip]
  constructor
  · intro h x a b
    exact h (by simpa using a) b
  intro h x a b
  exact h a (by simpa using b)

def relabels (G : Graph n) (i j : Fin n) := G=(shift G i j).image (flipE i j)
theorem byFlip (r : relabels G i j) : e ∈ G ↔ flipE i j e ∈ shift G i j := by
  have h : e ∈ (shift G i j).image (flipE i j) ↔ flipE i j e ∈ shift G i j := by
    constructor
    · intro t
      obtain ⟨x,l,rfl⟩ := mem_image.mp t
      rwa [undo]
    intro t
    exact mem_image.mpr ⟨_,t,undo _ _ _⟩
  exact (congrArg (fun H => e ∈ H) r).to_iff.trans h

theorem orient {r : ℕ} (d : shift G i j ≠ G)
    (enough : r=0 ∨ 2*r+1 ≤ V.card) (vi : i ∉ V) (vj : j ∉ V)
    (single : ∀ e ∈ shift G i j, flipE i j e ∉ shift G i j →
      ∃ A ∈ V.powersetCard r, e=insert i A)
    (all : ∀ A ∈ V.powersetCard r, insert i A ∈ shift G i j)
    (bad : ∀ A ∈ V.powersetCard r, ∀ B ∈ V.powersetCard r, Disjoint A B →
      insert i A ∈ G → insert j B ∈ G → False) : relabels G i j := by
  let c := fun A => insert j A ∈ G
  have fl (A) (t : A ∈ V.powersetCard r) : flipE i j (insert i A)=insert j A := by
    have u := (mem_powersetCard.mp t).1
    have h : i ∈ A ↔ j ∈ A := ⟨fun x => (vi (u x)).elim,fun x => (vj (u x)).elim⟩
    rw [flipInsert,stays h]
  have get (A) (t : A ∈ V.powersetCard r) (p : insert i A ∉ G) : c A := by
    unfold c
    rw [←fl A t]
    exact (newEdge (all A t) p).2.2
  have color (A) (t : A ∈ V.powersetCard r) (B) (h : B ∈ V.powersetCard r)
      (s : Disjoint A B) : c A ↔ c B := by
    exact ⟨fun x => get B h (fun y => bad B h A t s.symm y x),
      fun y => get A t (fun x => bad A t B h s x y)⟩
  obtain ⟨e,x,w,q,_⟩ := changed d
  obtain ⟨A,t,rfl⟩ := single e x q
  apply Eq.symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z m
    obtain ⟨E,b,rfl⟩ := mem_image.mp m
    by_cases y : flipE i j E ∈ shift G i j
    · exact twinned y (by rwa [undo])
    obtain ⟨B,v,rfl⟩ := single E b y
    rw [fl B v]
    rcases enough with e|e
    · have b : A=B := (card_eq_zero.mp ((mem_powersetCard.mp t).2.trans e)).trans
        (card_eq_zero.mp ((mem_powersetCard.mp v).2.trans e)).symm
      rw [←b];exact get A t w
    exact (oneColor e c color t v).mp (get A t w)
  rw [card_image_of_injective _ (flipInj i j),shiftCard]

theorem leftOnly (h : e ∈ shift G i j) (v : flipE i j e ∉ shift G i j) :
    i ∈ e ∧ j ∉ e := by
  by_cases a : i ∈ e
  · exact ⟨a,fun b => v (by rwa [stays (iff_of_true a b)])⟩
  by_cases b : j ∈ e
  · have t := rightEdge h b a
    exact (v (saved t (fun z => z.2.1 (flipI.mpr b)))).elim
  exact (v (by rwa [stays (iff_of_false a b)])).elim

theorem labeledCover (h : shift G i j=hit k S) (r : relabels G i j) :
    G=hit k (flipE i j S) := by
  ext e
  rw [byFlip r,h,hitMem,hitMem,flipCard,flipDisjoint]
theorem labeledClique (h : shift G i j=T.powersetCard k) (r : relabels G i j) :
    G=(flipE i j T).powersetCard k := by
  ext e
  rw [byFlip r,h,mem_powersetCard,mem_powersetCard,flipCard,flipSubset]

theorem blockTwo (a : 0 < k) (g : optimal k s G) (p : 0 < s)
    (u : e ∈ G) (v : f ∈ G) (d : Disjoint e f)
    (r : pack P) (t : P.card=s-1) (y : P ⊆ G)
    (z : ∀ X ∈ P, Disjoint (e ∪ f) X) : False := by
  obtain ⟨r',b⟩ := addPack r (show 0 < f.card by rwa [g.1 _ v])
    (fun _ c => (z _ c).mono_left subset_union_right)
  have m (X) (t : X ∈ insert f P) : Disjoint e X := by
    rcases mem_insert.mp t with rfl|t'
    · exact d
    exact (z _ t').mono_left subset_union_left
  obtain ⟨u',c⟩ := addPack r' (show 0 < e.card by rwa [g.1 _ u]) m
  have w := muGe (insert_subset u (insert_subset v y)) u'
  rw [g.2.1] at w
  omega

theorem forcedDense (a : 0 < k) (g : optimal k s G) (d : shift G i j ≠ G) :
    k*(s+1) ≤ n := by
  have z := naturalBound g.1
  rw [g.2.1] at z
  by_contra! b
  have t := completeOptimal a z b
  have sub := subAll g.1
  have eq := eq_of_subset_of_card_le sub (g.2.2 _ t.1 t.2.1)
  apply d
  exact eq_of_subset_of_card_le ((subAll (homogeneous g.1 i j)).trans_eq eq.symm) (shiftCard G i j).ge

theorem apartInsert (z : i ≠ j) (t : i ∉ V) (u : j ∉ V) (x : A ⊆ V) (y : B ⊆ V)
    (a : Disjoint A B) : Disjoint (insert i A) (insert j B) := by
  simp only [disjoint_insert_left,mem_insert,disjoint_insert_right]
  exact ⟨fun h => h.elim z.symm (fun p => u (x p)),fun p => t (y p),a⟩

theorem flipAway {x : Fin n} (l : x ≠ i) (r : x ≠ j) :
    x ∈ flipE i j e ↔ x ∈ e := by
  rw [memFlip,Equiv.swap_apply_of_ne_of_ne l r]

theorem coverCore (h : shift G i j=hit k S) (t : j ∉ S)
    (b : e ∈ hit k (S.erase i)) : e ∈ G := by
  obtain ⟨c,v⟩ := hitMem.mp b
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp v
  obtain ⟨l,f⟩ := mem_erase.mp q
  have a : x ≠ j := fun a => t (a ▸ f)
  apply twinned (i:=i) (j:=j)
  · rw [h,hitMem]
    exact ⟨c,not_disjoint_iff.mpr ⟨x,p,f⟩⟩
  rw [h,hitMem,flipCard]
  exact ⟨c,not_disjoint_iff.mpr ⟨x,(flipAway l a).mpr p,f⟩⟩

theorem singleHit (h : shift G i j=hit k S) (k0 : e ∈ shift G i j)
    (z : flipE i j e ∉ shift G i j) :
    i ∈ S ∧ j ∉ S ∧ e.erase i ⊆ univ \ insert j S := by
  obtain ⟨u,v⟩ := leftOnly k0 z
  rw [h,hitMem,flipCard] at z
  rw [h,hitMem] at k0
  have di : Disjoint (flipE i j e) S := not_not.mp fun p => z ⟨k0.1,p⟩
  have t := disjoint_left.mp di (flipJ.mpr u)
  have b (x) (m : x ∈ e.erase i) : x ∉ S := by
    obtain ⟨p,r⟩ := mem_erase.mp m
    have l : x ≠ j := fun h => v (h ▸ r)
    exact disjoint_left.mp di ((flipAway p l).mpr r)
  obtain ⟨x,p,q⟩ := not_disjoint_iff.mp k0.2
  have eq : x=i := by_contra fun l => b x (mem_erase.mpr ⟨l,p⟩) q
  refine ⟨eq ▸ q,t,fun y r => mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro a
  exact (mem_insert.mp a).elim (fun e => v (e ▸ mem_of_mem_erase r)) (b _ r)

theorem backHit (a : 0 < k) (l : n ≠ 2*k) (g : optimal k s G)
    (ij : i < j) (d : shift G i j ≠ G) (z : S.card=s) (h : shift G i j=hit k S) :
    cover k s G := by
  obtain ⟨E,x,_,r,_⟩ := changed d
  obtain ⟨p,q,_⟩ := singleHit h x r
  have ps := card_pos.mpr (show S.Nonempty from ⟨i,p⟩)
  let V := (univ : Edge n) \ insert j S
  have vi : i ∉ V := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem p)
  have vj : j ∉ V := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have dn := forcedDense a g d
  rw [mul_add,mul_one] at dn
  have b : k-1=0 ∨ 2*(k-1)+1 ≤ V.card := by
    by_cases eq : k-1=0
    · exact Or.inl eq
    right
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem q]
    by_cases m : s=1
    · rw [m,mul_one] at dn;omega
    have le : 2*k+s ≤ k*s+2 := by nlinarith [show 2 ≤ s by omega]
    omega
  suffices relabels G i j from ⟨_,(flipCard i j S).trans z,labeledCover h this⟩
  apply orient d b vi vj
  · intro X t y
    have m := (leftOnly t y).1
    exact ⟨_,mem_powersetCard.mpr ⟨(singleHit h t y).2.2,by rw [card_erase_of_mem m,
      homogeneous g.1 i j X t]⟩,(insert_erase m).symm⟩
  · intro X t
    obtain ⟨u,v⟩ := mem_powersetCard.mp t
    rw [h,hitMem,card_insert_of_notMem (show i ∉ X from fun e => vi (u e))]
    exact ⟨by omega,not_disjoint_iff.mpr ⟨_,mem_insert_self _ _,p⟩⟩
  intro A t B u dis m w
  have va := (mem_powersetCard.mp t).1
  have vb := (mem_powersetCard.mp u).1
  have sep := apartInsert ij.ne vi vj va vb dis
  let R := insert i A ∪ insert j B
  have count : R.card=k+k := by
    rw [show R=insert i A ∪ insert j B from rfl,card_union_of_disjoint sep,g.1 _ m,g.1 _ w]
  have sub : S.erase i ⊆ univ \ R := by
    intro y o
    obtain ⟨ne,e⟩ := mem_erase.mp o
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have notV : y ∉ V := fun f => (mem_sdiff.mp f).2 (mem_insert_of_mem e)
    intro mem
    rcases mem_union.mp mem with s|s
    · exact notV (va ((mem_insert.mp s).resolve_left ne))
    exact notV (vb ((mem_insert.mp s).resolve_left (fun a => q (a ▸ e))))
  have big : k*(S.erase i).card ≤ (univ \ R).card := by
    rw [card_erase_of_mem p,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      count,z,Nat.mul_sub,mul_one]
    omega
  obtain ⟨P,p',c,y,f⟩ := packCover a sub big
  rw [card_erase_of_mem p,z] at c
  refine blockTwo a g (by omega) m w sep p' c (fun _ l => coverCore h q (f l)) ?_
  intro X t
  exact disjoint_left.mpr fun _ o u => (mem_sdiff.mp ((mem_powersetCard.mp (y t)).1 u)).2 o

theorem hitSize (k : ℕ) (S : Edge n) : (hit k S).card=n.choose k-(n-S.card).choose k := by
  have z : ((univ : Edge n).powersetCard k).filter (fun e => Disjoint e S) =
      (univ \ S).powersetCard k := by
    ext e
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨p,d⟩
      exact ⟨fun _ t => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp d t⟩,p⟩
    exact fun ⟨h,t⟩ => ⟨t,disjoint_left.mpr fun _ a => (mem_sdiff.mp (h a)).2⟩
  have h := card_filter_add_card_filter_not (s:=(univ : Edge n).powersetCard k)
    (fun e => Disjoint e S)
  rw [z,card_powersetCard,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at h
  change (n-S.card).choose k + (hit k S).card=n.choose k at h
  omega

theorem hitUniform (k : ℕ) (S : Edge n) : uniform k (hit k S) :=
  fun _ h => (hitMem.mp h).1

theorem hitMu (a : 0 < k) (l : k*S.card ≤ n) : mu (hit k S)=S.card := by
  obtain ⟨P,m,p,_,h⟩ := packCover a (subset_univ S) (by simpa using l)
  refine le_antisymm ?_ (p.symm.trans_le (muGe h m))
  obtain ⟨Q,u,d,c⟩ := muWitness (hit k S)
  have t (e) (v : e ∈ Q) : ∃ x ∈ e, x ∈ S := not_disjoint_iff.mp (hitMem.mp (u v)).2
  rcases Q.eq_empty_or_nonempty with hQ|⟨e,v⟩
  · rw [←c,hQ,card_empty];exact Nat.zero_le _
  obtain ⟨i,_,_⟩ := t e v
  let : Nonempty (Fin n) := ⟨i⟩
  choose! f r s using t
  rw [←c]
  refine card_le_card_of_injOn f (fun _ h => s _ h) ?_
  intro e h E b eq
  exact by_contra fun n => disjoint_left.mp (d h b n) (r e h) (eq.symm ▸ r E b)

theorem starBigger (x : Fin n) (a : 1 < k) (b : 2*k < n) :
    (2*k-1).choose k < (hit k {x}).card := by
  rw [hitSize,card_singleton]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [e,Nat.choose_succ_succ,Nat.succ_sub_one,Nat.add_sub_cancel]
  rw [Nat.choose_symm_of_eq_add (b:=r) (show 2*r.succ-1=r.succ+r by omega)]
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ (show (2*r.succ-1).succ ≤ t by omega))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [Nat.choose_succ_succ]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

theorem backClique (a : 0 < k) (l : n ≠ 2*k) (g : optimal k s G)
    (ij : i < j) (d : shift G i j ≠ G) (z : T.card=k*s+k-1) (h : shift G i j=T.powersetCard k) :
    clique k s G := by
  obtain ⟨E,x,_,r,m,w⟩ := changed d
  rw [h] at x r
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp x
  have p := sub m
  have q : j ∉ T := by
    intro b
    refine r (mem_powersetCard.mpr ⟨?_,(flipCard _ _ _).trans sz⟩)
    intro y t
    by_cases v : y=i
    · exact v.symm ▸ p
    by_cases u : y=j
    · exact u.symm ▸ b
    exact sub ((flipAway v u).mp t)
  have ps : 0 < s := by
    have y := card_le_card sub
    by_contra! s0
    rw [Nat.eq_zero_of_le_zero s0,mul_zero] at z
    omega
  let V := T.erase i
  have size : V.card=k*s+k-2 := by rw [show V=T.erase i from rfl,card_erase_of_mem p,z];omega
  have vi : i ∉ V := notMem_erase _ _
  have vj : j ∉ V := fun m => q (mem_of_mem_erase m)
  have b : k-1=0 ∨ 2*(k-1)+1 ≤ V.card := by
    by_cases c : k-1=0
    · exact Or.inl c
    right
    by_cases one : s=1
    · subst s
      have y : 2*k < n := by have t := forcedDense a g d;rw [mul_add,mul_one] at t;omega
      have hc := g.2.2 _ (hitUniform k {i}) ((hitMu (S:={i}) a (by rw [card_singleton,mul_one];omega)).trans (card_singleton i))
      have eq : G.card=(2*k-1).choose k := by
        rw [←shiftCard G i j,h,card_powersetCard,z,mul_one,two_mul]
      rw [eq] at hc
      exact ((not_lt.mpr hc) (starBigger i (by omega) y)).elim
    have le := Nat.mul_le_mul_left k (show 2 ≤ s by omega)
    omega
  suffices relabels G i j from ⟨_,(flipCard i j T).trans z,labeledClique h this⟩
  apply orient d b vi vj
  · intro X t y
    have m := (leftOnly t y).1
    rw [h] at t
    obtain ⟨xt,c⟩ := mem_powersetCard.mp t
    exact ⟨_,mem_powersetCard.mpr ⟨erase_subset_erase i xt,by rw [card_erase_of_mem m,c]⟩,
      (insert_erase m).symm⟩
  · intro X t
    obtain ⟨u,v⟩ := mem_powersetCard.mp t
    rw [h,mem_powersetCard,card_insert_of_notMem (show i ∉ X from fun e => vi (u e))]
    exact ⟨insert_subset p (u.trans (erase_subset _ _)),by omega⟩
  intro A t B u dis m w
  obtain ⟨va,ca⟩ := mem_powersetCard.mp t
  obtain ⟨vb,cb⟩ := mem_powersetCard.mp u
  have sep := apartInsert ij.ne vi vj va vb dis
  have l : k*(s-1) ≤ (V \ (A ∪ B)).card := by
    rw [card_sdiff_of_subset (union_subset va vb),card_union_of_disjoint dis,ca,cb,Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right k ps
    omega
  obtain ⟨P,r,mP,c⟩ := packMany a l
  have within (X) (t : X ∈ P) : X ⊆ V \ (A ∪ B) := (mem_powersetCard.mp (r t)).1
  have safe (X) (t : X ∈ P) : X ⊆ V := (within _ t).trans sdiff_subset
  refine blockTwo a g ps m w sep mP c ?_ ?_
  · intro X t
    have x : X ∈ shift G i j := by
      rw [h]
      exact mem_powersetCard.mpr ⟨(safe _ t).trans (erase_subset _ _),full _ _ _ (r t)⟩
    exact by_contra fun b => vi (safe _ t (newEdge x b).1)
  intro X t
  refine disjoint_left.mpr fun y x z => ?_
  obtain ⟨v,n⟩ := mem_sdiff.mp (within _ t z)
  rcases mem_union.mp x with h|h
  · exact (mem_insert.mp h).elim (fun e => vi (e ▸ v)) (fun b => n (mem_union_left _ b))
  exact (mem_insert.mp h).elim (fun e => vj (e ▸ v)) (fun b => n (mem_union_right _ b))

theorem prove_claim_4 : claim_4 := by
  intro n k s a l G i j t g
  by_cases d : shift G i j=G
  · rw [d];exact ⟨id,id⟩
  exact ⟨fun ⟨_,z,h⟩ => backHit a l g t d z h,
    fun ⟨_,z,h⟩ => backClique a l g t d z h⟩

def energy (G : Graph n) := ∑ e ∈ G, ∑ x ∈ e, x.val

theorem drops (l : i < j) (h : pushes G i j e) :
    (∑ x ∈ flipE i j e, x.val) < ∑ x ∈ e, x.val := by
  have u : i ∉ e.erase j := fun p => h.2.1 (mem_of_mem_erase p)
  have v : j ∉ e.erase j := notMem_erase _ _
  have eq : flipE i j e=insert i (e.erase j) := by
    ext x
    by_cases a : x=i
    · subst x;simp [flipI,h.1]
    by_cases b : x=j
    · subst x;simp [flipJ,h.2.1,l.ne.symm]
    simp [flipAway a b,a,b]
  rw [eq,sum_insert u]
  conv_rhs => rw [←insert_erase h.1,sum_insert v]
  exact Nat.add_lt_add_right l _

theorem decreases (l : i < j) (d : shift G i j ≠ G) : energy (shift G i j) < energy G := by
  unfold energy shift
  rw [sum_image (card_image_iff.mp (shiftCard G i j))]
  apply sum_lt_sum
  · intro e t
    unfold slide
    split
    · exact (drops l (by assumption)).le
    exact le_rfl
  obtain ⟨E,x,f,_⟩ := changed d
  obtain ⟨e,t,rfl⟩ := mem_image.mp x
  refine ⟨e,t,?_⟩
  unfold slide at *
  split at f <;> rename_i p
  · rw [ite_eq_left p]
    exact drops l p
  exact (f t).elim

theorem compress (G : Graph n) : ∃ H, shifted G H := by
  suffices ∀ r : ℕ, ∀ J : Graph n, energy J ≤ r → ∃ H, shifted J H from this _ _ le_rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro J p
    by_cases ok : ∀ i j, i < j → shift J i j=J
    · exact ⟨J,.refl,ok⟩
    push Not at ok
    obtain ⟨i,j,l,d⟩ := ok
    obtain ⟨H,t,u⟩ := ih _ ((decreases l d).trans_le p) _ le_rfl
    exact ⟨H,Relation.ReflTransGen.head ⟨i,j,l,rfl⟩ t,u⟩

theorem prove_claim_5 : claim_5 := by
  intro n k s a G h
  refine ⟨compress _,?_⟩
  rintro H ⟨t,last⟩
  clear last
  induction t with
  | refl => exact ⟨h,fun _ => ⟨id,id⟩⟩
  | @tail A B _ e m =>
    obtain ⟨i,j,l,rfl⟩ := e
    refine ⟨prove_claim_3 _ _ _ a _ _ _ l m.1,fun b => ?_⟩
    have x := prove_claim_4 _ _ _ a b _ _ _ l m.1
    exact ⟨(m.2 b).1 ∘ x.1,(m.2 b).2 ∘ x.2⟩

theorem optimum {n} (k s : ℕ) (a : 0 < k) (b : k*s ≤ n) :
    ∃ G : Graph n, optimal k s G := by
  have bound : s ≤ (univ : Edge n).card := by
    simpa using (Nat.le_mul_of_pos_left s a).trans b
  obtain ⟨S,_,z⟩ := exists_subset_card_eq bound
  let J := (univ : Finset (Graph n)).filter (fun G => uniform k G ∧ mu G=s)
  have ok (G) : G ∈ J ↔ uniform k G ∧ mu G=s := by simp [J]
  obtain ⟨G,m,p⟩ := exists_max_image J card
    ⟨_,(ok _).mpr ⟨hitUniform k S,(hitMu a (by rwa [z])).trans z⟩⟩
  exact ⟨G,((ok G).mp m).1,((ok G).mp m).2,fun F u e => p _ ((ok _).mpr ⟨u,e⟩)⟩

theorem completeMu (a : 0 < k) (c : T.card=k*s+k-1) : mu (T.powersetCard k)=s := by
  obtain ⟨P,b,m,z⟩ := packMany (V:=T) (s:=s) a (by omega)
  refine le_antisymm ?_ (z.symm.trans_le (muGe b m))
  by_contra! l
  have := (Nat.mul_le_mul_left k l).trans (localBound (Subset.refl (T.powersetCard k)))
  rw [Nat.mul_succ] at this
  omega

theorem fromStructure (a : 0 < k) (l : k*s+k-1 ≤ n) (g : optimal k s G)
    (h : cover k s G ∨ clique k s G) :
    G.card=max (n.choose k-(n-s).choose k) ((k*s+k-1).choose k) := by
  have b : k*s ≤ n := by omega
  obtain ⟨S,_,c⟩ := exists_subset_card_eq (s:=(univ : Edge n))
    (show s ≤ univ.card by simpa using (Nat.le_mul_of_pos_left s a).trans b)
  obtain ⟨T,_,e⟩ := exists_subset_card_eq (s:=(univ : Edge n))
    (show k*s+k-1 ≤ univ.card by simpa using l)
  have x := g.2.2 _ (hitUniform k S) ((hitMu a (by rwa [c])).trans c)
  have y := g.2.2 _ (full k T) (completeMu a e)
  rw [hitSize,c] at x
  rw [card_powersetCard,e] at y
  refine le_antisymm ?_ (max_le x y)
  rcases h with ⟨A,t,rfl⟩|⟨A,t,rfl⟩
  · rw [hitSize,t];exact le_max_left _ _
  rw [card_powersetCard,t];exact le_max_right _ _

def onFeasibleRange : Prop := ∃ eps : ℝ, 0 < eps ∧ ∃ N : ℕ, ∀ n ≥ N,
  ∀ s : ℕ, 1 ≤ s → 3*s+2 ≤ n → ∀ G : Graph n, optimal 3 s G → stableAt 3 s G eps

-- Only stability in the feasible clique range is needed.
theorem mainReduction (a : onFeasibleRange) (b : claim_6) : claim_1 := by
  obtain ⟨eps,p,K,t⟩ := a
  obtain ⟨L,u⟩ := b eps p
  refine ⟨max 7 (max K L),?_⟩
  intro n l s ps d
  have h (G : Graph n) (g : optimal 3 s G) : cover 3 s G ∨ clique 3 s G := by
    obtain ⟨H,w⟩ := compress G
    obtain ⟨v,r⟩ := (prove_claim_5 n 3 s (by decide) G g).2 H w
    have st := t n (by omega) s ps d H v
    have tr := r (by omega)
    exact (u n (by omega) s ps (by omega) G H g w).imp (tr.1 ∘ st.1) (tr.2 ∘ st.2)
  obtain ⟨G,g⟩ := optimum 3 s (n:=n) (by decide) (by omega)
  exact ⟨⟨G,g,by convert fromStructure (by decide) (by omega) g (h G g) using 3;omega⟩,h⟩

theorem starNear {eps : ℝ} (p : 0 < eps) (c : cover k s G) : nearlyCovered s G eps := by
  obtain ⟨S,c,rfl⟩ := c
  refine ⟨S,c,?_⟩
  have eq : (hit k S).filter (fun e => Disjoint e S)=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun _ h => ?_
    exact (hitMem.mp (mem_filter.mp h).1).2 (mem_filter.mp h).2
  rw [eq,card_empty,Nat.cast_zero]
  positivity

theorem allNear {eps : ℝ} (p : 0 < eps) (l : 3*s ≤ T.card) (t : G=T.powersetCard 3) :
    nearlyComplete 3 s G eps := by
  refine ⟨T,?_,t.ge⟩
  have x : (3:ℝ)*s ≤ T.card := by exact_mod_cast l
  push_cast
  nlinarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) s)]

theorem reverseReduction (a : claim_1) : claim_6 := by
  intro eps p
  obtain ⟨N,m⟩ := a
  refine ⟨N,?_⟩
  intro n l s b c G H g w
  have h := ((prove_claim_5 n 3 s (by decide) G g).2 H w).1
  by_cases q : 3*s+2 ≤ n
  · rcases (m n l s b q).2 H h with u|⟨T,e,r⟩
    · exact Or.inl (starNear p u)
    exact Or.inr (allNear p (by omega) r)
  have f := completeOptimal (by decide : 0 < 3) c (by omega)
  have u := eq_of_subset_of_card_le (subAll h.1) (h.2.2 _ f.1 f.2.1)
  exact Or.inr (allNear p (by simpa using c) u)

def core (k : ℕ) (G : Graph n) : Edge n :=
  univ.filter fun i => ∀ e : Edge n, e.card=k → i ∈ e → e ∈ G
def rest (k : ℕ) (G : Graph n) := G.filter fun e => Disjoint e (core k G)
def atPoint (G : Graph n) (x : Fin n) := G.filter fun e => x ∈ e

theorem coreSub (k : ℕ) (G : Graph n) : hit k (core k G) ⊆ G := by
  intro e h
  obtain ⟨p,q⟩ := hitMem.mp h
  obtain ⟨x,a,b⟩ := not_disjoint_iff.mp q
  exact (mem_filter.mp b).2 e p a

theorem splitRest (u : uniform k G) :
    (rest k G).card+(hit k (core k G)).card=G.card := by
  have eq : G.filter (fun e => ¬Disjoint e (core k G))=hit k (core k G) :=
    Subset.antisymm (fun _ t => hitMem.mpr ⟨u _ (mem_filter.mp t).1,(mem_filter.mp t).2⟩)
      (fun _ t => mem_filter.mpr ⟨coreSub _ _ t,(hitMem.mp t).2⟩)
  rw [←eq,rest,card_filter_add_card_filter_not]

theorem obstruction (g : optimal k s G) (x : i ∉ core k G) :
    ∃ P ⊆ G, pack P ∧ P.card=s ∧ i ∉ P.biUnion id := by
  unfold core at x
  simp only [mem_filter,mem_univ,true_and] at x
  push Not at x
  obtain ⟨e,c,h,n⟩ := x
  have u : uniform k (insert e G) := by simpa [uniform] using And.intro c g.1
  obtain ⟨P,b,m,p⟩ := muWitness (insert e G)
  have le : s < P.card := by
    by_contra! le
    have a := maximality g u (p ▸ le) (card_le_card (subset_insert _ _))
    exact (Nat.not_succ_le_self G.card) (by simpa [card_insert_of_notMem n] using g.2.2 _ u a.2.1)
  have ep : e ∈ P := by
    by_contra v
    have s : P ⊆ G := fun a t => (mem_insert.mp (b t)).resolve_left fun e => v (e ▸ t)
    exact (not_le.mpr le) ((muGe s m).trans_eq g.2.1)
  have z := (insertion G e).trans_eq (congrArg (·+1) g.2.1)
  refine ⟨P.erase e,?_,fun _ a _ b => m (mem_of_mem_erase a) (mem_of_mem_erase b),
    by rw [card_erase_of_mem ep];omega,?_⟩
  · intro y t
    exact (mem_insert.mp (b (mem_of_mem_erase t))).resolve_left (mem_erase.mp t).1
  intro t
  obtain ⟨A,a,j⟩ := mem_biUnion.mp t
  exact disjoint_left.mp (m (mem_of_mem_erase a) ep (mem_erase.mp a).1) j h

theorem touches (a : 0 < k) (u : uniform k G) (b : P ⊆ G) (m : pack P)
    (l : P.card=mu G) {e} (h : e ∈ G) : ∃ y ∈ P.biUnion id, y ∈ e := by
  by_contra! v
  have d : ∀ x ∈ P, Disjoint e x := fun x q =>
    disjoint_left.mpr fun y p r => v y (mem_biUnion.mpr ⟨x,q,r⟩) p
  obtain ⟨s,t⟩ := addPack m (show 0 < e.card by rwa [u e h]) d
  have := muGe (insert_subset h b) s
  omega

theorem unforcedDegree (a : 0 < k) (g : optimal k s G) (x : i ∉ core k G) :
    (atPoint G i).card ≤ k*s*n.choose (k-2) := by
  obtain ⟨P,u,m,z,t⟩ := obstruction g x
  let V := P.biUnion id
  let J : Graph n := univ.powersetCard (k-2)
  have sub : atPoint G i ⊆ V.biUnion (fun y => J.image (fun f => insert i (insert y f))) := by
    intro e l
    obtain ⟨h,p⟩ := mem_filter.mp l
    obtain ⟨y,q,r⟩ := touches a g.1 u m (z.trans g.2.1.symm) h
    have v := mem_erase.mpr ⟨show y ≠ i from fun b => t (b ▸ q),r⟩
    refine mem_biUnion.mpr ⟨y,q,mem_image.mpr ⟨(e.erase i).erase y,?_,?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem v,card_erase_of_mem p,g.1 e h];omega⟩
    simp only [insert_erase v,insert_erase p]
  have size : V.card=k*s := (supportSize (k:=k) (fun _ h => g.1 _ (u h)) m).trans
    (congrArg (k*·) z)
  have p : J.card=n.choose (k-2) := by simp [J,card_powersetCard]
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ V, J.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [size,p]

theorem fewRest (a : 0 < k) (g : optimal k s G) :
    (rest k G).card ≤ (k*mu (rest k G))*(k*s*n.choose (k-2)) := by
  let D := rest k G
  obtain ⟨P,b,m,e⟩ := muWitness D
  let V := P.biUnion id
  have u : uniform k D := fun E h => g.1 E (mem_filter.mp h).1
  have sub : D ⊆ V.biUnion (atPoint G) := by
    intro E t
    obtain ⟨y,l,p⟩ := touches a u b m e t
    exact mem_biUnion.mpr ⟨y,l,mem_filter.mpr ⟨(mem_filter.mp t).1,p⟩⟩
  have z (y) (h : y ∈ V) : y ∉ core k G := by
    obtain ⟨X,t,q⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (mem_filter.mp (b t)).2 q
  have size : V.card=k*mu D := (supportSize (k:=k) (fun _ h => u _ (b h)) m).trans (congrArg (k*·) e)
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ V, k*s*n.choose (k-2) := sum_le_sum fun _ h => unforcedDegree a g (z _ h)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id,size,D]

theorem countCore (a : 0 < k) (g : optimal k s G) (l : k*(s+1) ≤ n) :
    (core k G).card+mu (rest k G) ≤ s := by
  let D := rest k G
  obtain ⟨P,b,m,e⟩ := muWitness D
  have sub : P ⊆ G := fun _ h => (mem_filter.mp (b h)).1
  have p := (muGe sub m).trans_eq g.2.1
  have r : uniform k P := fun X t => g.1 X (sub t)
  have le : core k G ⊆ univ \ P.biUnion id := by
    intro x t
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨E,q,v⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (mem_filter.mp (b q)).2 v t
  by_contra! c
  change s < (core k G).card+mu D at c
  obtain ⟨S,u,h⟩ := exists_subset_card_eq (show s+1-P.card ≤ (core k G).card by omega)
  have size : k*S.card ≤ (univ \ P.biUnion id).card := by
    rw [h,Nat.mul_sub,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,supportSize r m]
    omega
  obtain ⟨Q,t,q,y,d⟩ := packCover a (u.trans le) size
  have v : Q ⊆ G := by
    intro E j
    obtain ⟨i,w⟩ := hitMem.mp (d j)
    exact coreSub k G (hitMem.mpr ⟨i,fun l => w (l.mono_right u)⟩)
  have sep (E) (z : E ∈ P) (F) (i : F ∈ Q) : Disjoint E F := by
    exact disjoint_left.mpr fun _ a w => (mem_sdiff.mp ((mem_powersetCard.mp (y i)).1 w)).2
      (mem_biUnion.mpr ⟨E,z,a⟩)
  have dis : Disjoint P Q := disjoint_left.mpr fun E u v =>
    (card_pos.mp (show 0 < E.card by rwa [r _ u])).ne_empty (disjoint_self.mp (sep _ u _ v))
  have full : pack (P ∪ Q) := by
    intro E x F y l
    rcases mem_union.mp x with p|p <;> rcases mem_union.mp y with q|q
    · exact m p q l
    · exact sep _ p _ q
    · exact (sep _ q _ p).symm
    exact t p q l
  have z := (muGe (union_subset sub v) full).trans_eq g.2.1
  rw [card_union_of_disjoint dis,q,h] at z
  omega

theorem chooseInterval (n d r : ℕ) :
    n.choose (r+1)+d*n.choose r ≤ (n+d).choose (r+1) ∧
    (n+d).choose (r+1) ≤ n.choose (r+1)+d*(n+d).choose r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.choose_le_choose r (show n ≤ n+d by omega)
    have z := Nat.choose_le_choose r (show n+d ≤ n+d.succ by omega)
    have y := Nat.mul_le_mul_left d z
    have e : (n+(d+1)).choose (r+1)=(n+d).choose r+(n+d).choose (r+1) :=
      Nat.choose_succ_succ _ _
    simp only [Nat.succ_eq_add_one] at z y
    rw [e,add_mul d,add_mul d,one_mul,one_mul]
    omega

theorem gapThreshold (k s : ℕ) (a : 2 ≤ k) (b : 1 ≤ s) :
    (k*k+1)*s*(k-1)+(k-2) < k^3*s := by
  have hh := Nat.mul_le_mul_right k a
  have r : k*k+1 = k+(k*k-k+1) := by omega
  have e : k^3 = (k*k+1)*(k-1)+(k*k-k+1) := by
    apply Nat.add_right_cancel (m:=k*k+1)
    calc
      _ = (k*k+1)*k+(k*k-k+1) := by nlinarith
      _ = _ := by rw [add_right_comm,←Nat.mul_succ,show (k-1).succ=k by omega]
  rw [e,add_mul _ (k*k-k+1),mul_right_comm (k*k+1) (k-1) s]
  have := Nat.le_mul_of_pos_right (k*k-k+1) b
  omega

theorem degreeGap (a : 2 ≤ k) (b : 1 ≤ s) (x : k^3*s ≤ n) :
    k*k*s*n.choose (k-2) < (n-s).choose (k-1) := by
  have h := (gapThreshold k s a b).trans_le x
  have p : 0 < n.choose (k-2) := Nat.choose_pos (by omega)
  have y := Nat.mul_lt_mul_of_pos_right
    (show (k*k+1)*s*(k-1) < n-(k-2) by omega) p
  have z := Nat.choose_succ_right_eq n (k-2)
  rw [show k-2+1=k-1 by omega] at z
  have w : (k*k+1)*s*n.choose (k-2) < n.choose (k-1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (k-1))
    rw [z]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using y
  have l : s ≤ n := by
    have f := Nat.le_mul_of_pos_left s (show 0 < k^3 by positivity)
    omega
  have v := (chooseInterval (n-s) s (k-2)).2
  rw [show k-2+1=k-1 by omega,Nat.sub_add_cancel l] at v
  rw [add_mul,one_mul,add_mul] at w
  omega

-- A uniform quantitative range, proved without asymptotic hypotheses.
theorem sparseCover (a : 2 ≤ k) (b : 1 ≤ s) (x : k^3*s ≤ n) (g : optimal k s G) :
    cover k s G := by
  have p : 0 < k := by omega
  have dn : k*(s+1) ≤ n := by
    have e : 2 ≤ k*k := by nlinarith
    have t := Nat.mul_le_mul_right s e
    calc
      _ ≤ k*(k*k*s) := Nat.mul_le_mul_left _ (by omega)
      _ = k^3*s := by ring
      _ ≤ _ := x
  have cap := countCore p g dn
  let t := (core k G).card
  have l : t ≤ s := by unfold t;omega
  have ns : s ≤ n := (Nat.le_mul_of_pos_left _ p).trans
    ((Nat.mul_le_mul_left k (Nat.le_succ s)).trans dn)
  obtain ⟨S,_,c⟩ := exists_subset_card_eq (s:=(univ : Edge n)) (show s ≤ univ.card by simpa using ns)
  have ge := g.2.2 _ (hitUniform k S)
    ((hitMu p (by rw [c];exact (Nat.mul_le_mul_left k (Nat.le_succ s)).trans dn)).trans c)
  rw [hitSize,c] at ge
  have j := splitRest g.1
  rw [hitSize] at j
  have e : t=s := by
    by_contra ne
    have w := degreeGap a b x
    have upper : (rest k G).card ≤ (s-t)*(k*k*s*n.choose (k-2)) := by
      apply (fewRest p g).trans
      calc
        _ ≤ k*(s-t)*(k*s*n.choose (k-2)) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (by unfold t;omega))
        _ = _ := by ring
    have lt := upper.trans_lt (Nat.mul_lt_mul_of_pos_left w (show 0 < s-t by omega))
    have h := (chooseInterval (n-s) (s-t) (k-1)).1
    rw [show k-1+1=k by omega,show n-s+(s-t)=n-t by omega] at h
    have z := Nat.choose_le_choose k (show n-t ≤ n by omega)
    change (rest k G).card+(n.choose k-(n-t).choose k)=G.card at j
    omega
  change (core k G).card=s at e
  refine ⟨core k G,e,Eq.symm (eq_of_subset_of_card_le (coreSub k G) ?_)⟩
  have m := fewRest p g
  rw [show mu (rest k G)=0 by omega,mul_zero,zero_mul] at m
  rw [hitSize,e]
  rw [e] at j
  omega

theorem sparseTriples (b : 1 ≤ s) (x : 27*s ≤ n) (g : optimal 3 s G) :
    cover 3 s G ∧ G.card=n.choose 3-(n-s).choose 3 := by
  have c := sparseCover (by decide) b x g
  refine ⟨c,?_⟩
  obtain ⟨S,a,rfl⟩ := c
  rw [hitSize,a]

-- The prose after Lemma 5 asserts order independence. Our proofs above
-- do not require it. Even a maximum intersecting family may have two
-- different terminal shifts when n=2k.
def sample6 : Graph 6 :=
  {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,3,5},
   {1,2,3},{1,2,5},{1,3,4}}

def testShift (G : Graph 6) (i j : Fin 6) := G.image fun e =>
  if j ∈ e ∧ i ∉ e ∧ flipE i j e ∉ G then flipE i j e else e

theorem computedShift (G : Graph 6) (i j : Fin 6) :
    shift G i j=testShift G i j := by
  apply Finset.image_congr
  intro e _
  by_cases h : j ∈ e ∧ i ∉ e ∧ flipE i j e ∉ G <;> simp [slide,pushes,h]

theorem terminalDifference :
    ∃ B C, shifted sample6 B ∧ shifted sample6 C ∧ B ≠ C := by
  let B := testShift sample6 4 5
  let C := testShift sample6 2 3
  have b : ∀ i j, i < j → testShift B i j=B := by decide +kernel
  have c : ∀ i j, i < j → testShift C i j=C := by decide +kernel
  refine ⟨B,C,⟨.single ⟨4,5,by decide,(computedShift sample6 4 5).symm⟩,?_⟩,
    ⟨.single ⟨2,3,by decide,(computedShift sample6 2 3).symm⟩,?_⟩,by decide +kernel⟩
  · exact fun _ _ t => (computedShift _ _ _).trans (b _ _ t)
  exact fun _ _ t => (computedShift _ _ _).trans (c _ _ t)

theorem meetBound (w : ∀ e ∈ G, ∀ f ∈ G, ¬ Disjoint e f) : mu G ≤ 1 := by
  obtain ⟨P,t,m,e⟩ := muWitness G
  rw [←e,Finset.card_le_one]
  exact fun _ a _ b => by_contra fun d => w _ (t a) _ (t b) (m a b d)

theorem sampleMu : mu sample6=1 := by
  have w : ∀ e ∈ sample6, ∀ f ∈ sample6, ¬ Disjoint e f := by decide +kernel
  have p : ({0,1,2} : Edge 6) ∈ sample6 := by decide
  exact le_antisymm (meetBound w) (by simpa using muGe (singleton_subset_iff.mpr p) (by simp [pack]))

theorem sampleOptimal : optimal 3 1 sample6 := by
  have u : ∀ e ∈ sample6, e.card=3 := by decide
  refine ⟨u,sampleMu,?_⟩
  intro H h g
  let c := fun e : Edge 6 => univ \ e
  have inv (e : Edge 6) : c (c e)=e := by ext;simp [c]
  have ci : Function.Injective c := Function.Involutive.injective inv
  have size (e) (m : e ∈ H) : (c e).card=3 := by
    simp [c,card_sdiff_of_subset (subset_univ e),h _ m]
  have sub : H ∪ H.image c ⊆ univ.powersetCard 3 := by
    refine union_subset (subAll h) ?_
    intro E b
    obtain ⟨e,m,rfl⟩ := mem_image.mp b
    exact mem_powersetCard.mpr ⟨subset_univ _,size _ m⟩
  have d : Disjoint H (H.image c) := by
    refine disjoint_left.mpr fun E t b => ?_
    obtain ⟨e,m,rfl⟩ := mem_image.mp b
    have dis : Disjoint (c e) e := disjoint_left.mpr fun _ v => (mem_sdiff.mp v).2
    obtain ⟨p,k⟩ := addPack (P:={e}) (e:=c e) (by simp [pack])
      (by rw [size _ m];decide) (by simpa using dis)
    have z := muGe (insert_subset t (singleton_subset_iff.mpr m)) p
    rw [k,card_singleton,g] at z
    omega
  have y := card_le_card sub
  rw [card_union_of_disjoint d,card_image_of_injective _ ci,card_powersetCard,card_univ,
    Fintype.card_fin,show Nat.choose 6 3=20 by decide] at y
  rw [show sample6.card=10 by decide]
  omega

end Audit.A8366
