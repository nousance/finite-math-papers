module

public import Review.BinaryProductProof.MoreGraph

@[expose] public section

/-! # The least number of all-one rectangles for the two choices of origin

A partition into `q` rectangles, and `q` ones no two of which lie in a common rectangle. -/

noncomputable section
namespace SignProjection.Rectangles

open Set Module Polytope Origin
open scoped Classical
open Model (bit)

variable {d k m j : ℕ}

def Cover (A B : Set (Space d)) (q : ℕ) : Prop :=
  ∃ X Y : Fin q → Set (Space d), ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 1 ↔ ∃ t, x ∈ X t ∧ y ∈ Y t

def Partition (A B : Set (Space d)) (q : ℕ) : Prop :=
  ∃ X Y : Fin q → Set (Space d), ∀ x ∈ A, ∀ y ∈ B, (x ⬝ᵥ y = 1 ↔ ∃ t, x ∈ X t ∧ y ∈ Y t) ∧
    ∀ t u, x ∈ X t → y ∈ Y t → x ∈ X u → y ∈ Y u → t = u

/-- Disjoint rectangles, and one selected cell in each. -/
theorem cost {P Q T : Type} [Fintype T] {p : P → Space d} {q : Q → Space d}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (rows : T → P → Prop) (cols : T → Q → Prop)
    (cover : ∀ i j, p i ⬝ᵥ q j = 1 ↔ ∃ t, rows t i ∧ cols t j)
    (unique : ∀ i j s t, rows s i → cols s j → rows t i → cols t j → s = t)
    (r : T → P) (c : T → Q) (sel : ∀ t, p (r t) ⬝ᵥ q (c t) = 1)
    (apart : ∀ s t, p (r s) ⬝ᵥ q (c t) = 1 → p (r t) ⬝ᵥ q (c s) = 1 → s = t) :
    IsLeast {n | Cover (range p \ {0}) (range q \ {0}) n} (Fintype.card T) ∧
    IsLeast {n | Partition (range p \ {0}) (range q \ {0}) n} (Fintype.card T) := by
  have part : Partition (range p \ {0}) (range q \ {0}) (Fintype.card T) := by
    let e := Fintype.equivFin T
    refine ⟨fun t => p '' {i | rows (e.symm t) i}, fun t => q '' {i | cols (e.symm t) i}, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩
    simp only [hp.mem_set_image, hq.mem_set_image, mem_ofPred_eq]
    refine ⟨(cover i j).trans ⟨fun ⟨t, h⟩ => ⟨e t, by simpa using h⟩, fun ⟨t, h⟩ => ⟨_, h⟩⟩, ?_⟩
    exact fun t u a b a' b' => e.symm.injective (unique i j _ _ a b a' b')
  have weak : ∀ {n}, Partition (range p \ {0}) (range q \ {0}) n →
      Cover (range p \ {0}) (range q \ {0}) n :=
    fun ⟨X, Y, h⟩ => ⟨X, Y, fun x hx y hy => (h x hx y hy).1⟩
  have lower : ∀ {n}, Cover (range p \ {0}) (range q \ {0}) n → Fintype.card T ≤ n := by
    rintro n ⟨X, Y, h⟩
    have hr : ∀ t, p (r t) ∈ range p \ {0} := fun t => ⟨⟨_, rfl⟩, fun z => by
      have := sel t
      rw [mem_singleton_iff.1 z, zero_dotProduct] at this
      exact zero_ne_one this⟩
    have hc : ∀ t, q (c t) ∈ range q \ {0} := fun t => ⟨⟨_, rfl⟩, fun z => by
      have := sel t
      rw [mem_singleton_iff.1 z, dotProduct_zero] at this
      exact zero_ne_one this⟩
    choose f hf using fun t => (h _ (hr t) _ (hc t)).1 (sel t)
    have inj : Function.Injective f := fun s t e => apart s t
      ((h _ (hr s) _ (hc t)).2 ⟨f s, (hf s).1, e ▸ (hf t).2⟩)
      ((h _ (hr t) _ (hc s)).2 ⟨f t, (hf t).1, e ▸ (hf s).2⟩)
    simpa using Fintype.card_le_of_injective f inj
  exact ⟨⟨weak part, fun _ h => lower h⟩, ⟨part, fun _ h => lower (weak h)⟩⟩

/-! ## Sizes and rank without the origins -/

def tableRank (A B : Set (Space d)) : ℕ :=
  finrank ℝ (Submodule.span ℝ (range fun (x : A) (y : B) => x.val ⬝ᵥ y.val))

theorem rank_eq {A B : Set (Space d)} (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤) :
    tableRank A B = d := by
  let L : Space d →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun x y => x ⬝ᵥ y.val
      map_add' := fun x x' => funext fun y => add_dotProduct x x' y.val
      map_smul' := fun c x => funext fun y => smul_dotProduct c x y.val }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine zero_of_span hb fun y hy => ?_
    rw [dotProduct_comm]
    exact congrFun hx ⟨y, hy⟩
  have e : (range fun (x : A) (y : B) => x.val ⬝ᵥ y.val) = L '' A := by
    rw [image_eq_range]; rfl
  rw [tableRank, e, Submodule.span_image, ha, Submodule.map_top, LinearMap.finrank_range_of_inj inj]
  simp

theorem reduced {A B : Set (Space d)} (h : Pair A B) :
    tableRank (A \ {0}) (B \ {0}) = d :=
  rank_eq (by rw [Submodule.span_sdiff_singleton_zero]; exact h.1)
    (by rw [Submodule.span_sdiff_singleton_zero]; exact h.2.1)

/-! ## A word as origin -/

/-- For every graph one rectangle for each vertex is best possible. -/
theorem graph_cost (G : SimpleGraph (Fin d)) :
    IsLeast {n | Cover (Graphs.inc (Graphs.stable G) \ {0}) (Graphs.inc (Graphs.cliq G) \ {0}) n} d ∧
    IsLeast {n | Partition (Graphs.inc (Graphs.stable G) \ {0}) (Graphs.inc (Graphs.cliq G) \ {0}) n}
      d := by
  have inj : ∀ F : Set (Set (Fin d)), Function.Injective fun S : F => Graphs.ind S.val :=
    fun F S T e => Subtype.ext (Graphs.ind_injective e)
  have ran : ∀ F : Set (Set (Fin d)), range (fun S : F => Graphs.ind S.val) = Graphs.inc F :=
    fun F => (image_eq_range _ _).symm
  have one : ∀ (S : Graphs.stable G) (C : Graphs.cliq G),
      Graphs.ind S.val ⬝ᵥ Graphs.ind C.val = 1 ↔ ∃ t, t ∈ S.val ∧ t ∈ C.val := by
    intro S C
    rw [Graphs.dot_eq S.property C.property, ← not_disjoint_iff]
    split <;> simp [*]
  have := cost (T := Fin d) (inj (Graphs.stable G)) (inj (Graphs.cliq G))
    (fun t S => t ∈ S.val) (fun t C => t ∈ C.val) one
    (fun S C s t a b a' b' => by
      by_contra ne
      exact S.property a a' ne (C.property b b' ne))
    (fun t => ⟨{t}, (Graphs.stable_full G).2 t⟩) (fun t => ⟨{t}, (Graphs.cliq_full G).2 t⟩)
    (fun t => (one _ _).2 ⟨t, mem_singleton t, mem_singleton t⟩)
    (fun s t a _ => by
      obtain ⟨u, hu, hu'⟩ := (one _ _).1 a
      exact (mem_singleton_iff.1 hu).symm.trans (mem_singleton_iff.1 hu'))
  rwa [ran, ran, Fintype.card_fin] at this

theorem word_cost (d m : ℕ) :
    IsLeast {n | Cover (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) n} d ∧
    IsLeast {n | Partition (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) n} d := by
  rw [← Graphs.stable_join, ← Graphs.cliq_join]
  exact graph_cost _

/-! ## An isolated unit as origin -/

abbrev Tile (m j : ℕ) := (Fin m × Bool) ⊕ Fin j

def tileRows : Tile m j → UnitPoint m j → Prop
  | .inl (l, c), .inl w => w l = c
  | .inr a, .inr o => o = some a
  | _, _ => False

def tileCols (l₀ : Fin m) : Tile m j → UnitTest m j → Prop
  | .inl (l, c), ((i, b), _) => (i = l.succ ∧ b = !c) ∨ (i = 0 ∧ b = true ∧ l = l₀)
  | .inr a, (_, τ) => τ a = true

def pickRow : Tile m j → UnitPoint m j
  | .inl (l, c) => .inl fun i => if l ≤ i then c else !c
  | .inr a => .inr (some a)

def pickCol : Tile m j → UnitTest m j
  | .inl (l, c) => ((l.succ, !c), fun _ => false)
  | .inr a => ((0, false), fun l => decide (l = a))

theorem dot_one (p : UnitPoint m j) (q : UnitTest m j) :
    unitPoint p ⬝ᵥ unitTest q = 1 ↔ unitValue p q = true := by
  rw [unit_dot]; cases unitValue p q <;> simp [digit]

theorem tiles_cover (l₀ : Fin m) (p : UnitPoint m j) (q : UnitTest m j) :
    unitValue p q = true ↔ ∃ t, tileRows t p ∧ tileCols l₀ t q := by
  obtain ⟨⟨i, b⟩, τ⟩ := q
  rcases p with w | o
  · constructor
    · intro h
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
      · have h : xor b false = true := h
        exact ⟨.inl (l₀, w l₀), rfl, Or.inr ⟨rfl, by simpa using h, rfl⟩⟩
      · have h : xor b (w l) = true := h
        refine ⟨.inl (l, w l), rfl, Or.inl ⟨rfl, ?_⟩⟩
        cases b <;> cases hw : w l <;> simp [hw] at h ⊢
    · rintro ⟨⟨l, c⟩ | a, hr, hc⟩
      · have hr : w l = c := hr
        subst hr
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
        · change xor (!w l) (w l) = true
          cases w l <;> rfl
        · rfl
      · exact hr.elim
  · constructor
    · intro h
      rcases o with _ | a
      · exact absurd h (by simp [unitValue])
      · exact ⟨.inr a, rfl, h⟩
    · rintro ⟨⟨l, c⟩ | a, hr, hc⟩
      · exact hr.elim
      · have hr : o = some a := hr
        subst hr; exact hc

theorem tiles_unique (l₀ : Fin m) (p : UnitPoint m j) (q : UnitTest m j) (s t : Tile m j)
    (h : tileRows s p) (g : tileCols l₀ s q) (h' : tileRows t p) (g' : tileCols l₀ t q) : s = t := by
  obtain ⟨⟨i, b⟩, τ⟩ := q
  rcases p with w | o <;> rcases s with ⟨l, c⟩ | a <;> rcases t with ⟨l', c'⟩ | a'
  · have h : w l = c := h
    have h' : w l' = c' := h'
    have e : l = l' := by
      rcases g with ⟨rfl, -⟩ | ⟨rfl, -, e⟩ <;> rcases g' with ⟨e', -⟩ | ⟨e', -, e''⟩
      · exact Fin.succ_injective _ e'
      · exact (Fin.succ_ne_zero _ e').elim
      · exact (Fin.succ_ne_zero _ e'.symm).elim
      · rw [e, e'']
    subst e
    rw [← h, ← h']
  · exact h'.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h'.elim
  · have h : o = some a := h
    have h' : o = some a' := h'
    rw [Option.some.inj (h.symm.trans h')]

theorem picks_apart (s t : Tile m j) (h : unitValue (pickRow s) (pickCol t) = true)
    (g : unitValue (pickRow t) (pickCol s) = true) : s = t := by
  rcases s with ⟨l, c⟩ | a <;> rcases t with ⟨l', c'⟩ | a'
  · have h : xor (!c') (if l ≤ l' then c else !c) = true := h
    have g : xor (!c) (if l' ≤ l then c' else !c') = true := g
    rcases lt_trichotomy l l' with lt | rfl | gt
    · rw [ite_eq_left lt.le] at h
      rw [ite_eq_right (not_le.2 lt)] at g
      cases c <;> cases c' <;> simp at h g
    · rw [ite_eq_left le_rfl] at h
      cases c <;> cases c' <;> simp at h ⊢
    · rw [ite_eq_right (not_le.2 gt)] at h
      rw [ite_eq_left gt.le] at g
      cases c <;> cases c' <;> simp at h g
  · exact absurd h (by simp [unitValue, pickRow, pickCol])
  · exact absurd h (by simp [unitValue, pickRow, pickCol])
  · have h : decide (a = a') = true := h
    rw [of_decide_eq_true h]

theorem unit_cost (hm : 1 ≤ m) :
    IsLeast {n | Cover (unitPoints (d := m+1+j) (m+1) \ {0}) (unitTests (m+1) \ {0}) n} (2*m+j) ∧
    IsLeast {n | Partition (unitPoints (d := m+1+j) (m+1) \ {0}) (unitTests (m+1) \ {0}) n}
      (2*m+j) := by
  let l₀ : Fin m := ⟨0, hm⟩
  have := cost (T := Tile m j) unitPoint_injective unitTest_injective tileRows (tileCols l₀)
    (fun p q => (dot_one p q).trans (tiles_cover l₀ p q)) (tiles_unique l₀) pickRow pickCol
    (fun t => (dot_one _ _).2 (by
      rcases t with ⟨l, c⟩ | a
      · change xor (!c) (if l ≤ l then c else !c) = true
        rw [ite_eq_left le_rfl]; cases c <;> rfl
      · simp [unitValue, pickRow, pickCol]))
    (fun s t a b => picks_apart s t ((dot_one _ _).1 a) ((dot_one _ _).1 b))
  rw [← unitPoints_eq, ← unitTests_eq] at this
  simpa [mul_comm] using this

/-! ## The statements for both choices -/

theorem drop_zero {A : Set (Space d)} (h : (0 : Space d) ∈ A) : (A \ {0}).ncard = A.ncard - 1 :=
  ncard_sdiff_singleton_of_mem h

theorem word_table (dim : d = m+k) :
    (wordPoints (d := d) m \ {0}).ncard = 2^m+k-1 ∧
    (wordTests (d := d) m \ {0}).ncard = (m+1)*2^k-1 ∧
    tableRank (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) = d ∧
    IsLeast {q | Cover (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) q} (m+k) ∧
    IsLeast {q | Partition (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) q} (m+k) := by
  subst dim
  have z := zero_mem_word (d := m+k) m
  have n := word_sizes m k
  exact ⟨by rw [drop_zero z.1, n.1], by rw [drop_zero z.2, n.2], reduced (word_pair m k), word_cost _ _⟩

theorem unit_table (pos : 1 ≤ k) (hm : 1 ≤ m) (dim : d = m+k) :
    (unitPoints (d := d) (m+1) \ {0}).ncard = 2^m+k-1 ∧
    (unitTests (d := d) (m+1) \ {0}).ncard = (m+1)*2^k-1 ∧
    tableRank (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) = d ∧
    IsLeast {q | Cover (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) q} (2*m+k-1) ∧
    IsLeast {q | Partition (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) q}
      (2*m+k-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain rfl : d = m+1+j := by omega
  have za : (0 : Space (m+1+j)) ∈ unitPoints (m+1) := Or.inl (Or.inl rfl)
  have zb : (0 : Space (m+1+j)) ∈ unitTests (m+1) := by
    rw [unitTests_eq]
    refine ⟨((0, false), fun _ => false), ?_⟩
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp [unitTest, halfUnit, bit]
    · simp [unitTest, digit]
  have n := unit_sizes m j
  exact ⟨by rw [drop_zero za, n.1], by rw [drop_zero zb, n.2], reduced (unit_pair m j), unit_cost hm⟩

end SignProjection.Rectangles
