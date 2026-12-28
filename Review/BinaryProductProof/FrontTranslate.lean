module

public import Review.BinaryProductProof.FrontApex
public import Review.BinaryProductProof.FrontStandard

@[expose] public section

/-! # Pairs of sets of vectors as sets of functions

The definitions of the statement file `ProductTightPairs`, with the same text, and the way from
them to the sets of zero-one functions of `FrontConfig`. A bijection of the points carries
triangles, graphs and tightness. The pair at another origin is one example. A chain is the same
as a triangle at some point, and a pair is fully tight if and only if its functions are. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## Other names of the points -/

section Pull
variable {m : ℕ} {X Y : Type} {Φ : Set (X → ℝ)}

/-- The same functions on other points. -/
def pull (E : Y ≃ X) (Φ : Set (X → ℝ)) : Set (Y → ℝ) := (fun g y => g (E y)) '' Φ

theorem pull_symm (E : Y ≃ X) (Φ : Set (X → ℝ)) : pull E.symm (pull E Φ) = Φ := by
  rw [pull, pull, image_image]
  simp

theorem pull_ncard (E : Y ≃ X) (Φ : Set (X → ℝ)) : (pull E Φ).ncard = Φ.ncard :=
  ncard_image_of_injective _ fun g h e => funext fun x => by simpa using congrFun e (E.symm x)

theorem pull_config [Finite X] (E : Y ≃ X) (c : Config m Φ) : Config m (pull E Φ) where
  bin := by rintro _ ⟨g, hg, rfl⟩ y; exact c.bin g hg _
  compl := by rintro _ ⟨g, hg, rfl⟩; exact ⟨1 - g, c.compl g hg, rfl⟩
  zero := ⟨0, c.zero, rfl⟩
  sep y y' h := E.injective (c.sep _ _ fun g hg => h _ ⟨g, hg, rfl⟩)
  rank := by
    have : Submodule.span ℝ (pull E Φ) =
        (Submodule.span ℝ Φ).map (LinearMap.funLeft ℝ ℝ E) := by
      rw [Submodule.map_span]; rfl
    rw [this]; exact (Submodule.finrank_map_le _ _).trans c.rank

theorem pull_flag (E : Y ≃ X) {φ : Fin m → X → ℝ} (f : Flag Φ φ) :
    Flag (pull E Φ) fun i y => φ i (E y) := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  refine ⟨fun i => ⟨_, mem i, rfl⟩, E.symm p, fun i => E.symm (q i), fun i => ?_, fun i j h => ?_,
    fun i => ?_⟩
  · simpa using hp i
  · simpa using low i j h
  · simpa using diag i

theorem graph_equiv {ι : Type} (E : Y ≃ X) (w : ι → ℤ) (z : ι → X → ℝ) :
    (graph w fun i y => z i (E y)) = graph w z := by
  ext i j
  refine ⟨graph_pull E, fun h => graph_pull (z := fun i y => z i (E y)) E.symm ?_⟩
  simpa using h

theorem pull_tightAt [Fintype X] [Fintype Y] (E : Y ≃ X) {φ : Fin m → X → ℝ} (t : TightAt Φ φ) :
    TightAt (pull E Φ) fun i y => φ i (E y) where
  points := by rw [graph_equiv, ← t.points]; exact Fintype.card_congr E
  functions := by rw [graph_equiv, pull_ncard]; exact t.functions

theorem pull_tight [Fintype X] [Fintype Y] (E : Y ≃ X) (t : Tight m Φ) : Tight m (pull E Φ) := by
  have back : ∀ ψ : Fin m → Y → ℝ, Flag (pull E Φ) ψ → Flag Φ fun i x => ψ i (E.symm x) :=
    fun ψ f => by simpa only [pull_symm] using pull_flag E.symm f
  refine ⟨pull_config E t.toConfig, ?_, fun ψ f => ?_, fun ψ f => ?_⟩
  · obtain ⟨φ, f⟩ := t.flag
    exact ⟨_, pull_flag E f⟩
  · simpa using pull_tightAt E (t.tight _ (back ψ f))
  · have := t.threshold _ (back ψ f)
    rwa [graph_equiv] at this
end Pull

/-! ## The definitions of the statement file -/

namespace Translate

abbrev Space (m : ℕ) := Fin m → ℝ

section Definitions
variable {V X : Type} {m k : ℕ}

def BinaryPair (A B : Set (Space m)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

def Triangle (A B : Set (Space m)) (x y : Fin m → Space m) : Prop :=
  (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ B) ∧ (∀ i j, j < i → x i ⬝ᵥ y j = 0) ∧ ∀ i, x i ⬝ᵥ y i = 1

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

def product (z : Fin m → X → ℝ) (I : Finset (Fin m)) (x : X) : ℝ := ∏ i ∈ I, z i x

def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ)
    (I : Finset (Fin m)) : Prop :=
  product z I ∉ Submodule.span ℝ (product z '' {J | Before r J I})

def graph (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Standard r z {i, j}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def xi (A : Set (Space m)) (y : Fin m → Space m) (j : Fin m) (x : A) : ℝ := x.val ⬝ᵥ y j

def lexGraph (A : Set (Space m)) (y : Fin m → Space m) : SimpleGraph (Fin m) :=
  graph LexLess (xi A y)

def Tight (A B : Set (Space m)) (y : Fin m → Space m) : Prop :=
  A.ncard = (cliques (lexGraph A y)).ncard ∧ B.ncard = (stableSets (lexGraph A y)).ncard

def functions (B : Set (Space m)) : Set (Space m → ℝ) :=
  {φ | ∃ y ∈ B, (φ = fun x => x ⬝ᵥ y) ∨ φ = fun x => 1 - x ⬝ᵥ y}

def pointsAt (p : Space m) (A : Set (Space m)) : Set (Space m) := (fun x => x - p) '' A

def formsAt (p : Space m) (B : Set (Space m)) : Set (Space m) :=
  {z | ∃ y ∈ B, (p ⬝ᵥ y = 0 ∧ z = y) ∨ (p ⬝ᵥ y = 1 ∧ z = -y)}

def Chain (T B : Set (Space m)) (S : Fin (k+1) → Set (Space m)) : Prop :=
  S 0 = T ∧ (∀ i, (S i).Nonempty) ∧ Function.Injective S ∧
    ∀ i : Fin k, ∃ φ ∈ functions B, S i.succ = {x ∈ S i.castSucc | φ x = 0}

def FullyTight (A B : Set (Space m)) : Prop :=
  (∃ S : Fin (m+1) → Set (Space m), Chain A B S) ∧
    ∀ p ∈ A, ∀ x y, Triangle (pointsAt p A) (formsAt p B) x y →
      Tight (pointsAt p A) (formsAt p B) y ∧ Threshold (lexGraph (pointsAt p A) y)
end Definitions

/-! ## Graphs and sizes -/

variable {m k : ℕ} {A B T : Set (Space m)}

theorem product_eq {X : Type} (z : Fin m → X → ℝ) : product z = monomial z := by
  funext I x
  rw [product, monomial, Finset.prod_apply]

/-- The graph of an order is the graph of its weight. -/
theorem graph_eq {X : Type} {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ}
    (s : Sums r w) (z : Fin m → X → ℝ) : graph r z = Front.graph w z := by
  have same : ∀ I, Standard r z I ↔ Front.Standard r z I := fun I => by
    rw [Standard, product_eq]; rfl
  ext i j
  refine ⟨fun h => (s.graph h.1).1 ((same _).1 h.2), fun h => ⟨h.1, ?_⟩⟩
  exact (same _).2 ((s.graph h.1).2 h)

theorem lexGraph_eq (A : Set (Space m)) (y : Fin m → Space m) :
    lexGraph A y = Front.graph (lex m) (xi A y) := graph_eq sums_lex _

theorem tight_iff [Fintype A] (pair : BinaryPair A B) (span : Submodule.span ℝ A = ⊤)
    (y : Fin m → Space m) : Tight A B y ↔ TightAt (ofPair A B) (xi A y) := by
  obtain ⟨-, fB, zA, -, bin⟩ := pair
  have card : Fintype.card A = A.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have size := pair_ncard zA fB bin span
  rw [Tight, lexGraph_eq, cliques, stableSets, cl_cliques, cl_stable]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨card.trans h, by rw [size, h']⟩
  · rintro ⟨h, h'⟩
    refine ⟨card.symm.trans h, ?_⟩
    rw [size] at h'
    omega

/-! ## The pair at another point -/

/-- The points of the pair at `p`. -/
def move (p : Space m) (A : Set (Space m)) : pointsAt p A ≃ A where
  toFun z := ⟨z.val + p, by obtain ⟨_, x, hx, rfl⟩ := z; simpa using hx⟩
  invFun x := ⟨x.val - p, x.val, x.property, rfl⟩
  left_inv z := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

theorem pair_at (pair : BinaryPair A B) {p : Space m} (hp : p ∈ A) :
    BinaryPair (pointsAt p A) (formsAt p B) := by
  obtain ⟨fA, fB, zA, zB, bin⟩ := pair
  refine ⟨fA.image _, (fB.union (fB.image fun y => -y)).subset ?_, ⟨p, hp, sub_self p⟩,
    ⟨0, zB, .inl ⟨dotProduct_zero p, rfl⟩⟩, ?_⟩
  · rintro _ ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact .inl hy
    · exact .inr ⟨y, hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ z ⟨y, hy, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · change (x - p) ⬝ᵥ z = 0 ∨ (x - p) ⬝ᵥ z = 1
      rw [sub_dotProduct, h, sub_zero]; exact bin x hx z hy
    · change (x - p) ⬝ᵥ (-y) = 0 ∨ (x - p) ⬝ᵥ (-y) = 1
      rw [dotProduct_neg, sub_dotProduct, h]
      rcases bin x hx y hy with e | e <;> rw [e] <;> norm_num

/-- As functions on the points the elements of the second set are the same as before. -/
theorem ofPair_at (pair : BinaryPair A B) {p : Space m} (hp : p ∈ A) :
    ofPair (pointsAt p A) (formsAt p B) = pull (move p A) (ofPair A B) := by
  have value : ∀ (z : pointsAt p A) (y : Space m),
      (move p A z).val ⬝ᵥ y = z.val ⬝ᵥ y + p ⬝ᵥ y := fun z y => add_dotProduct _ _ _
  ext f
  constructor
  · rintro ⟨z, ⟨y, hy, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩, rfl | rfl⟩
    · exact ⟨_, ⟨z, hy, .inl rfl⟩, funext fun x => by simp only [value, h, add_zero]⟩
    · exact ⟨_, ⟨z, hy, .inr rfl⟩, funext fun x => by simp only [value, h, add_zero]⟩
    · exact ⟨_, ⟨y, hy, .inr rfl⟩, funext fun x => by
        simp only [value, h, dotProduct_neg]; ring⟩
    · exact ⟨_, ⟨y, hy, .inl rfl⟩, funext fun x => by
        simp only [value, h, dotProduct_neg]; ring⟩
  · rintro ⟨_, ⟨y, hy, rfl | rfl⟩, rfl⟩ <;> rcases pair.2.2.2.2 p hp y hy with h | h
    · exact ⟨y, ⟨y, hy, .inl ⟨h, rfl⟩⟩, .inl (funext fun x => by simp only [value, h, add_zero])⟩
    · exact ⟨-y, ⟨y, hy, .inr ⟨h, rfl⟩⟩, .inr (funext fun x => by
        simp only [value, h, dotProduct_neg]; ring)⟩
    · exact ⟨y, ⟨y, hy, .inl ⟨h, rfl⟩⟩, .inr (funext fun x => by simp only [value, h, add_zero])⟩
    · exact ⟨-y, ⟨y, hy, .inr ⟨h, rfl⟩⟩, .inl (funext fun x => by
        simp only [value, h, dotProduct_neg]; ring)⟩

/-- The functions of a triangle at `p`, on the old points. -/
def xiAt (A : Set (Space m)) (p : Space m) (y : Fin m → Space m) (j : Fin m) (x : A) : ℝ :=
  (x.val - p) ⬝ᵥ y j

theorem lexGraph_at (p : Space m) (y : Fin m → Space m) :
    lexGraph (pointsAt p A) y = Front.graph (lex m) (xiAt A p y) := by
  rw [lexGraph_eq]
  exact (graph_equiv (move p A).symm (lex m) (xi (pointsAt p A) y)).symm

/-- What a triangle at a point gives for the functions. -/
theorem triangle_at (pair : BinaryPair A B) {p : Space m} (hp : p ∈ A) {x y : Fin m → Space m}
    (tri : Triangle (pointsAt p A) (formsAt p B) x y) :
    Flag (ofPair A B) (xiAt A p y) ∧ Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧
      Config m (ofPair A B) := by
  have at_p := pair_at pair hp
  obtain ⟨f, spanA, spanB⟩ := pair_flag at_p.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2
  have sB : Submodule.span ℝ B = ⊤ := by
    rw [eq_top_iff, ← spanB, Submodule.span_le]
    rintro _ ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact Submodule.subset_span hy
    · exact Submodule.neg_mem _ (Submodule.subset_span hy)
  refine ⟨?_, ?_, sB, pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 sB⟩
  · have := pull_flag (move p A).symm f
    rwa [ofPair_at pair hp, pull_symm] at this
  · rw [eq_top_iff, ← spanA, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hp)

/-- Tightness at `p` in terms of the functions on the old points. -/
theorem tight_at [Fintype A] (pair : BinaryPair A B) {p : Space m} (hp : p ∈ A)
    {x y : Fin m → Space m} (tri : Triangle (pointsAt p A) (formsAt p B) x y) :
    Tight (pointsAt p A) (formsAt p B) y ↔ TightAt (ofPair A B) (xiAt A p y) := by
  have at_p := pair_at pair hp
  let _ : Fintype (pointsAt p A) := at_p.1.fintype
  rw [tight_iff at_p (pair_flag at_p.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2).2.1,
    ofPair_at pair hp]
  constructor
  · intro t
    have := pull_tightAt (move p A).symm t
    rwa [pull_symm] at this
  · intro t
    have := pull_tightAt (move p A) t
    have same : (fun i z => xiAt A p y i (move p A z)) = xi (pointsAt p A) y := by
      funext i z
      change (z.val + p - p) ⬝ᵥ y i = z.val ⬝ᵥ y i
      rw [add_sub_cancel_right]
    rwa [same] at this

/-! ## Functions of a triangle as vectors -/

theorem mem_ofPair {f : T → ℝ} : f ∈ ofPair T B ↔ ∃ g ∈ functions B, f = fun x => g x.val := by
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact ⟨_, ⟨y, hy, .inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨y, hy, .inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl | rfl⟩, rfl⟩
    · exact ⟨y, hy, .inl rfl⟩
    · exact ⟨y, hy, .inr rfl⟩

/-- The functions of any triangle come from a triangle at a point. -/
theorem triangle_of_flag {φ : Fin m → A → ℝ} (f : Flag (ofPair A B) φ) :
    ∃ p ∈ A, ∃ x y, Triangle (pointsAt p A) (formsAt p B) x y ∧ φ = xiAt A p y := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  have ex : ∀ i, ∃ z ∈ formsAt p.val B, ∀ x : A, φ i x = (x.val - p.val) ⬝ᵥ z := by
    intro i
    have h := hp i
    obtain ⟨y, hy, e | e⟩ := mem i <;> rw [e] at h ⊢
    · exact ⟨y, ⟨y, hy, .inl ⟨h, rfl⟩⟩, fun x => by
        change x.val ⬝ᵥ y = _
        rw [sub_dotProduct, show p.val ⬝ᵥ y = 0 from h, sub_zero]⟩
    · have h : p.val ⬝ᵥ y = 1 := by
        change 1 - p.val ⬝ᵥ y = 0 at h; linarith
      exact ⟨-y, ⟨y, hy, .inr ⟨h, rfl⟩⟩, fun x => by
        change 1 - x.val ⬝ᵥ y = _
        rw [dotProduct_neg, sub_dotProduct, h]; ring⟩
  choose y hy eq using ex
  refine ⟨p, p.property, fun i => (q i).val - p.val, y, ⟨fun i => ⟨_, (q i).property, rfl⟩, hy,
    fun i j h => ?_, fun i => ?_⟩, funext fun i => funext fun x => eq i x⟩
  · rw [← eq]; exact low i j h
  · rw [← eq]; exact diag i

/-! ## Chains -/

/-- A chain is the same as a triangle at some point. -/
theorem chain_flag (bin : ∀ φ ∈ functions B, ∀ x ∈ T, φ x = 0 ∨ φ x = 1) :
    (∃ S : Fin (k+1) → Set (Space m), Chain T B S) ↔ ∃ φ : Fin k → T → ℝ, Flag (ofPair T B) φ := by
  constructor
  · rintro ⟨S, zero, ne, inj, step⟩
    choose φ hφ hS using step
    have anti : Antitone S := Fin.antitone_iff_succ_le.2 fun i => by
      rw [hS]; exact sep_subset _ _
    have all : ∀ i, S i ⊆ T := fun i => zero ▸ anti (Fin.zero_le i)
    obtain ⟨p, hp⟩ := ne (Fin.last k)
    have hφp : ∀ i, φ i p = 0 := fun i => by
      have := anti (Fin.le_last i.succ) hp
      rw [hS] at this; exact this.2
    have ex : ∀ i, ∃ q ∈ S i.castSucc, φ i q = 1 := by
      intro i
      by_contra no
      push Not at no
      have : S i.succ = S i.castSucc := by
        rw [hS]
        exact (sep_subset _ _).antisymm fun x hx =>
          ⟨hx, (bin _ (hφ i) x (all _ hx)).resolve_right (no x hx)⟩
      exact absurd (inj this) (Fin.castSucc_lt_succ).ne'
    choose q hq one using ex
    refine ⟨fun i x => φ i x.val, fun i => mem_ofPair.2 ⟨φ i, hφ i, rfl⟩, ⟨p, all _ hp⟩,
      fun i => ⟨q i, all _ (hq i)⟩, hφp, fun i j h => ?_, one⟩
    have := anti (Fin.succ_le_castSucc_iff.2 h) (hq i)
    rw [hS] at this; exact this.2
  · rintro ⟨φ, mem, p, q, hp, low, diag⟩
    choose g hg eq using fun i => mem_ofPair.1 (mem i)
    have eq' : ∀ i (x : T), φ i x = g i x.val := fun i x => congrFun (eq i) x
    let S : Fin (k+1) → Set (Space m) := fun i => {z ∈ T | ∀ j : Fin k, j.val < i.val → g j z = 0}
    have apart : ∀ i j : Fin (k+1), i < j → S i ≠ S j := by
      intro i j h e
      have lt : i.val < k := by have := j.isLt; have : i.val < j.val := h; omega
      have mem : (q ⟨i.val, lt⟩).val ∈ S i := ⟨(q _).property, fun j hj => by
        rw [← eq']; exact low _ _ hj⟩
      rw [e] at mem
      have := mem.2 ⟨i.val, lt⟩ h
      rw [← eq', diag] at this
      exact one_ne_zero this
    refine ⟨S, ?_, fun i => ⟨p, p.property, fun j _ => by rw [← eq', hp]⟩, ?_, fun i => ?_⟩
    · ext z; exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    · intro i j e
      by_contra ne
      rcases lt_or_gt_of_ne ne with h | h
      · exact apart _ _ h e
      · exact apart _ _ h e.symm
    · refine ⟨g i, hg i, ?_⟩
      ext z
      simp only [S, mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc, and_assoc]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩,
        fun h j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with lt | eq
      · exact h.1 j lt
      · rw [Fin.ext eq]; exact h.2

theorem functions_bin (pair : BinaryPair A B) :
    ∀ φ ∈ functions B, ∀ x ∈ A, φ x = 0 ∨ φ x = 1 := by
  rintro _ ⟨y, hy, rfl | rfl⟩ x hx
  · exact pair.2.2.2.2 x hx y hy
  · rcases pair.2.2.2.2 x hx y hy with h | h <;> simp [h]

/-- There is a chain of length `m` if and only if there is a triangle at some point. -/
theorem chain_iff (pair : BinaryPair A B) :
    (∃ S : Fin (m+1) → Set (Space m), Chain A B S) ↔
      ∃ p ∈ A, ∃ x y, Triangle (pointsAt p A) (formsAt p B) x y := by
  rw [chain_flag (functions_bin pair)]
  constructor
  · rintro ⟨φ, f⟩
    obtain ⟨p, hp, x, y, tri, -⟩ := triangle_of_flag f
    exact ⟨p, hp, x, y, tri⟩
  · rintro ⟨p, hp, x, y, tri⟩
    exact ⟨_, (triangle_at pair hp tri).1⟩

/-! ## Fully tight pairs -/

theorem fullyTight_iff [Fintype A] (pair : BinaryPair A B) :
    FullyTight A B ↔ Front.Tight m (ofPair A B) := by
  constructor
  · rintro ⟨chain, full⟩
    obtain ⟨p, hp, x, y, tri⟩ := (chain_iff pair).1 chain
    obtain ⟨f, -, -, c⟩ := triangle_at pair hp tri
    refine ⟨c, ⟨_, f⟩, fun φ g => ?_, fun φ g => ?_⟩ <;>
      obtain ⟨p, hp, x, y, tri, rfl⟩ := triangle_of_flag g
    · exact (tight_at pair hp tri).1 (full p hp x y tri).1
    · rw [← lexGraph_at]; exact (full p hp x y tri).2
  · intro t
    obtain ⟨φ, f⟩ := t.flag
    refine ⟨(chain_flag (functions_bin pair)).2 ⟨φ, f⟩, fun p hp x y tri => ?_⟩
    obtain ⟨g, -⟩ := triangle_at pair hp tri
    exact ⟨(tight_at pair hp tri).2 (t.tight _ g), by rw [lexGraph_at]; exact t.threshold _ g⟩

/-- A pair with a chain and with sizes in `F_m` is fully tight. -/
theorem fully_tight (pair : BinaryPair A B)
    (chain : ∃ S : Fin (m+1) → Set (Space m), Chain A B S)
    (sizes : (A.ncard, B.ncard) ∈ front m) : FullyTight A B := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨p, hp, x, y, tri⟩ := (chain_iff pair).1 chain
  obtain ⟨f, span, -, c⟩ := triangle_at pair hp tri
  refine (fullyTight_iff pair).2 (c.tight f (pair_ncard pair.2.2.1 pair.2.1 pair.2.2.2.2 span) ?_)
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end Translate
end SignProjection.Front
