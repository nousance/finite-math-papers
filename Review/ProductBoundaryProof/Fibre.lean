module

public import Review.ProductBoundaryProof.Forms

@[expose] public section

/-! # The labellings of a sign table and of its complete table -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Spanning
open scoped Classical

variable {d a b q : ℕ} {G : SimpleGraph (Fin d)} {S : Fin a → Fin b → ℝ} {x₀ : Fin a}

/-- The sign vectors in the column span with first entry one. -/
def Vector (S : Fin a → Fin b → ℝ) (x₀ : Fin a) : Type :=
  {v : Fin a → ℝ // (∀ x, IsSign (v x)) ∧ v ∈ columns S ∧ v x₀ = 1}

theorem vectors_finite' (S : Fin a → Fin b → ℝ) :
    {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns S}.Finite :=
  (signs_finite' a).subset fun _ h => h.1
where
  signs_finite' (a : ℕ) : {v : Fin a → ℝ | ∀ x, IsSign (v x)}.Finite :=
    finite_of_ncard_pos (by rw [signs_card]; positivity)

instance (S : Fin a → Fin b → ℝ) (x₀ : Fin a) : Finite (Vector S x₀) :=
  ((vectors_finite' S).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns S ∧ v x₀ = 1}.Finite).to_subtype

instance (S : Fin a → Fin b → ℝ) (x₀ : Fin a) : Fintype (Vector S x₀) := Fintype.ofFinite _

theorem sign_of {t : ℝ} (h : IsSign t) : t = sign (decide (t = -1)) := by
  rcases h with rfl | rfl <;> norm_num [sign]

theorem sign_mul_isSign {t : ℝ} (z : Bool) (h : IsSign t) : IsSign (sign z * t) := by
  rw [sign_of h, ← sign_xor]; exact isSign_sign _

/-- There are twice as many sign vectors. -/
theorem card_vector (h : cap S = 2 * q) : Fintype.card (Vector S x₀) = q := by
  let φ : Bool × Vector S x₀ → (Fin a → ℝ) := fun p => sign p.1 • p.2.val
  have inj : Function.Injective φ := by
    rintro ⟨z, v⟩ ⟨z', v'⟩ e
    have e : sign z • v.val = sign z' • v'.val := e
    have := congrFun e x₀
    simp only [Pi.smul_apply, smul_eq_mul, v.property.2.2, v'.property.2.2, mul_one] at this
    have hz := sign_inj this
    subst hz
    have : v.val = v'.val := by
      have := congrArg (fun w => sign z • w) e
      simpa only [smul_smul, sign_sq, one_smul] using this
    exact Prod.ext rfl (Subtype.ext this)
  have eq : {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns S} = range φ := by
    ext v
    constructor
    · rintro ⟨hs, hv⟩
      obtain ⟨z, hz⟩ : ∃ z, v x₀ = sign z := ⟨_, sign_of (hs x₀)⟩
      refine ⟨(z, ⟨sign z • v, fun x => sign_mul_isSign z (hs x), Submodule.smul_mem _ _ hv, ?_⟩), ?_⟩
      · rw [Pi.smul_apply, hz, smul_eq_mul, sign_sq]
      · change sign z • sign z • v = v
        rw [smul_smul, sign_sq, one_smul]
    · rintro ⟨⟨z, v⟩, rfl⟩
      exact ⟨fun x => sign_mul_isSign z (v.property.1 x), Submodule.smul_mem _ _ v.property.2.1⟩
  rw [cap, eq, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- The complete table. -/
def fullTable (S : Fin a → Fin b → ℝ) (x₀ : Fin a) : Fin a → Vector S x₀ → Bool :=
  fun x v => decide (v.val x = -1)

theorem fullTable_sign (x : Fin a) (v : Vector S x₀) : sign (fullTable S x₀ x v) = v.val x :=
  (sign_of (v.property.1 x)).symm

/-- The place of a column in the complete table. -/
def place (hS : ∀ x y, IsSign (S x y)) (x₀ : Fin a) (y : Fin b) : Vector S x₀ :=
  ⟨sign (decide (S x₀ y = -1)) • fun x => S x y, fun x => sign_mul_isSign _ (hS x y),
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩), by
      rw [Pi.smul_apply, smul_eq_mul, ← sign_of (hS x₀ y)]
      rcases hS x₀ y with h | h <;> rw [h] <;> norm_num⟩

theorem place_val (hS : ∀ x y, IsSign (S x y)) (y : Fin b) (x : Fin a) :
    (place hS x₀ y).val x = sign (decide (S x₀ y = -1)) * S x y := rfl

theorem place_injective (hS : S ∈ tables (d+1) a b q) :
    Function.Injective (place hS.1 x₀) := by
  intro y y' e
  by_contra ne
  obtain ⟨n1, n2⟩ := hS.2.2.1 y y' ne
  have e : sign (decide (S x₀ y = -1)) • (fun x => S x y) =
      sign (decide (S x₀ y' = -1)) • fun x => S x y' := congrArg Subtype.val e
  have k : (fun x => S x y) =
      (sign (decide (S x₀ y = -1)) * sign (decide (S x₀ y' = -1))) • fun x => S x y' := by
    rw [mul_smul, ← e, smul_smul, sign_sq, one_smul]
  rw [← sign_xor] at k
  cases z : (decide (S x₀ y = -1) ^^ decide (S x₀ y' = -1)) <;> rw [z] at k
  · exact n1 (k.trans (by simp [sign]))
  · exact n2 (k.trans (by funext x; simp [sign]))

/-- All labellings of a table. -/
def Fib (G : SimpleGraph (Fin d)) (S : Fin a → Fin b → ℝ) : Set (Choice a b d) :=
  {p | Full G p ∧ entries p = S}

/-- Keep the given columns. -/
def keep (hS : ∀ x y, IsSign (S x y)) (x₀ : Fin a) (p : Data (Fin a) (Vector S x₀) (Fin d)) :
    Choice a b d :=
  (p.1, fun y => p.2.1 (place hS x₀ y), p.2.2.1,
    fun y => p.2.2.2 (place hS x₀ y) ^^ decide (S x₀ y = -1))

theorem keep_mem (hs : ∀ x y, IsSign (S x y)) (hS : S ∈ tables (d+1) a b q) {p : Data (Fin a) (Vector S x₀) (Fin d)}
    (hp : p ∈ Lab (fullTable S x₀) Finset.univ Finset.univ G Finset.univ) :
    keep hs x₀ p ∈ Fib G S := by
  obtain ⟨⟨rows, cols, value⟩, -, -⟩ := hp
  rw [Finset.coe_univ] at rows cols
  have eq : entries (keep hs x₀ p) = S := by
    funext x y
    have v := value x (Finset.mem_univ x) (place hs x₀ y) (Finset.mem_univ _)
    have w := fullTable_sign x (place hs x₀ y)
    rw [v, place_val] at w
    change sign (p.2.2.1 x ^^ (p.2.2.2 (place hs x₀ y) ^^ decide (S x₀ y = -1)) ^^
      decide ((p.1 x ∩ p.2.1 (place hs x₀ y)).Nonempty)) = _
    have k : (p.2.2.1 x ^^ (p.2.2.2 (place hs x₀ y) ^^ decide (S x₀ y = -1)) ^^
        decide ((p.1 x ∩ p.2.1 (place hs x₀ y)).Nonempty)) =
        (decide (S x₀ y = -1) ^^ (p.2.2.1 x ^^ p.2.2.2 (place hs x₀ y) ^^
          decide ((p.1 x ∩ p.2.1 (place hs x₀ y)).Nonempty))) := by
      generalize decide ((p.1 x ∩ p.2.1 (place hs x₀ y)).Nonempty) = t
      cases p.2.2.1 x <;> cases p.2.2.2 (place hs x₀ y) <;> cases decide (S x₀ y = -1) <;>
        cases t <;> rfl
    rw [k, sign_xor, ← mul_right_inj' (sign_ne (decide (S x₀ y = -1))), ← mul_assoc, sign_sq,
      one_mul, ← w]
    congr!
  have stable (y : Fin b) : (keep hs x₀ p).2.1 y ∈ Stables G := cols.mapsTo (mem_univ _)
  refine ⟨⟨rows, stable, fun y y' h => place_injective hS (x₀ := x₀) (cols.injOn (mem_univ _) (mem_univ _) h),
    ?_⟩, eq⟩
  set W := Submodule.span ℝ (range fun y => indicator ((keep hs x₀ p).2.1 y)) with hW
  have le : columns S ≤ W.map (valuesOf (keep hs x₀ p)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨sign ((keep hs x₀ p).2.2.2 y) • indicator ((keep hs x₀ p).2.1 y),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩), ?_⟩
    funext x
    have fs : form ((keep hs x₀ p).1 x) (indicator ((keep hs x₀ p).2.1 y)) = _ :=
      form_sign (rows.mapsTo (mem_univ x)) (stable y)
    rw [map_smul, Pi.smul_apply, valuesOf_apply, fs]
    change _ = S x y
    conv_rhs => rw [← eq]
    rw [entries, sign_xor, sign_xor, smul_eq_mul]
    ring
  have f1 := Submodule.finrank_mono le
  rw [hS.2.2.2.1] at f1
  have f2 := Submodule.finrank_map_le (valuesOf (keep hs x₀ p)) W
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) ?_)
  rw [Module.finrank_fin_fun]
  omega

/-- A labelling of the given columns extends in exactly one way. -/
theorem keep_bij (hs : ∀ x y, IsSign (S x y)) (hS : S ∈ tables (d+1) a b q) (hq : (Stables G).card = q) :
    BijOn (keep hs x₀) (Lab (fullTable S x₀) Finset.univ Finset.univ G Finset.univ)
      (Fib G S) := by
  refine ⟨fun p hp => keep_mem hs hS hp, ?_, ?_⟩
  · rintro ⟨e, f, r, c⟩ ⟨h, -, -⟩ ⟨e', f', r', c'⟩ ⟨h', -, -⟩ q
    simp only at h h'
    simp only [keep, Prod.mk.injEq] at q
    obtain ⟨rfl, -, rfl, -⟩ := q
    obtain ⟨o, ho, eo⟩ := h.empty_row
    have C : c = c' := funext fun z => by
      have a := h.at_empty ho (Finset.mem_univ z) eo
      rw [h'.at_empty ho (Finset.mem_univ z) eo] at a
      simpa using a.symm
    subst C
    have F : f = f' := funext fun z => by
      ext i
      obtain ⟨x, hx, ex⟩ := h.single_row (Finset.mem_univ i)
      have a := h.at_single hx (Finset.mem_univ z) ex
      rw [h'.at_single hx (Finset.mem_univ z) ex] at a
      have a : decide (i ∈ f z) = decide (i ∈ f' z) := by simpa using a.symm
      exact decide_eq_decide.1 a
    rw [F]
  · rintro p ⟨full, eq⟩
    have ex (z : Vector S x₀) : ∃ D ∈ Stables G, ∃ t : Bool,
        z.val = sign t • valuesOf p (indicator D) := by
      refine full.vectors z.property.1 ?_
      rw [eq]; exact z.property.2.1
    choose D hD t ht using ex
    have entry (x : Fin a) (z : Vector S x₀) : fullTable S x₀ x z =
        (p.2.2.1 x ^^ t z ^^ decide ((p.1 x ∩ D z).Nonempty)) := by
      apply sign_inj
      rw [fullTable_sign, ht z, Pi.smul_apply, valuesOf_apply, form_sign (full.rows x) (hD z),
        sign_xor, sign_xor, smul_eq_mul, ← mul_assoc, mul_comm (sign (t z))]
    have inj : Function.Injective D := by
      intro z z' h
      have e1 := ht z
      have e2 := ht z'
      rw [← h] at e2
      have k : z.val = (sign (t z) * sign (t z')) • z'.val := by
        rw [e2, smul_smul, mul_assoc, sign_sq, mul_one]; exact e1
      have k0 := congrFun k x₀
      rw [Pi.smul_apply, z.property.2.2, z'.property.2.2, smul_eq_mul, mul_one] at k0
      rw [← k0, one_smul] at k
      exact Subtype.ext k
    have bij : BijOn D univ (Stables G) := by
      have := Finset.surjOn_of_injOn_of_card_le (s := Finset.univ) (t := Stables G) D
        (fun z _ => hD z) (inj.injOn) (by rw [Finset.card_univ, card_vector hS.2.2.2.2, hq])
      rw [Finset.coe_univ] at this
      exact ⟨fun z _ => hD z, inj.injOn, this⟩
    refine ⟨(p.1, D, p.2.2.1, t), ⟨⟨by rw [Finset.coe_univ]; exact full.1,
      by rw [Finset.coe_univ]; exact bij, fun x _ z _ => ?_⟩, fun x hx => absurd (Finset.mem_univ x) hx,
      fun x hx => absurd (Finset.mem_univ x) hx⟩, ?_⟩
    · rw [entry]; congr!
    · -- the given columns keep their labels
      have back (y : Fin b) : t (place hs x₀ y) = (decide (S x₀ y = -1) ^^ p.2.2.2 y) ∧
          D (place hs x₀ y) = p.2.1 y := by
        apply full.vector_inj
        rw [← ht]
        change sign (decide (S x₀ y = -1)) • (fun x => S x y) = _
        rw [sign_xor, mul_smul, ← full.column y, eq]
      refine Prod.ext rfl (Prod.ext (funext fun y => (back y).2) (Prod.ext rfl (funext fun y => ?_)))
      change (t (place hs x₀ y) ^^ decide (S x₀ y = -1)) = p.2.2.2 y
      rw [(back y).1]
      cases decide (S x₀ y = -1) <;> cases p.2.2.2 y <;> rfl

/-- Labels from a description by a graph. -/
theorem model_labels {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {T : X → Y → Bool}
    (hT : ∀ x y, M x y = sign (T x y)) (h : Parity.Model M G) :
    ∃ e f r c, Labels T Finset.univ Finset.univ G Finset.univ e f r c := by
  obtain ⟨x, y, r, c, hr, hc, value⟩ := h
  have mc (i) : (x i).val ∈ cliqueSets G Finset.univ :=
    mem_cliqueSets.2 ⟨Finset.subset_univ _, (x i).property⟩
  have ms (j) : (y j).val ∈ cliqueSets Gᶜ Finset.univ :=
    mem_cliqueSets.2 ⟨Finset.subset_univ _, (SimpleGraph.isClique_compl _).2 (y j).property⟩
  refine ⟨fun i => (x i).val, fun j => (y j).val, fun i => decide (r i = -1),
    fun j => decide (c j = -1), ⟨fun i _ => mc i, fun i _ j _ q => x.injective (Subtype.ext q),
      fun C hC => ?_⟩, ⟨fun i _ => ms i, fun i _ j _ q => y.injective (Subtype.ext q),
      fun C hC => ?_⟩, fun i _ j _ => ?_⟩
  · exact ⟨x.symm ⟨C, (mem_cliqueSets.1 hC).2⟩, Finset.mem_coe.2 (Finset.mem_univ _), by simp⟩
  · exact ⟨y.symm ⟨C, (SimpleGraph.isClique_compl _).1 (mem_cliqueSets.1 hC).2⟩,
      Finset.mem_coe.2 (Finset.mem_univ _), by simp⟩
  · apply sign_inj
    rw [sign_xor, sign_xor, ← sign_of (hr i), ← sign_of (hc j), ← hT, value i j,
      ← sign_card (S := Finset.univ) (K := G) (mc i) (ms j)]
    change _ * _ * (1 - 2 * (((x i).val ∩ (y j).val).card : ℝ)) = _
    congr!

/-- Every table at a maximal pair has a graph. -/
theorem exists_graph (hs : ∀ x y, IsSign (S x y)) (hS : S ∈ tables (d+1) a b q) (pair : (a, q) ∈ front d) :
    ∃ G : SimpleGraph (Fin d), Threshold G ∧ ∃ e f r c,
      Labels (fullTable S x₀) Finset.univ Finset.univ G Finset.univ e f r c := by
  let N : Matrix (Fin a) (Vector S x₀) ℝ := fun x v => v.val x
  have val (x : Fin a) (y : Fin b) : N x (place hs x₀ y) = sign (decide (S x₀ y = -1)) * S x y :=
    rfl
  have b0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · have := hS.2.2.2.1
      have z : columns S = ⊥ := by rw [columns, range_eq_empty, Submodule.span_empty]
      rw [z, finrank_bot] at this
      omega
    · exact h
  have rows : Parity.Distinct N.row := by
    constructor
    · intro x x' h
      by_contra ne
      apply (hS.2.1 x x' ne).1
      funext y
      have := h (place hs x₀ y)
      change N x _ = N x' _ at this
      rw [val, val] at this
      exact mul_left_cancel₀ (sign_ne _) this
    · intro x x' h
      have key : ∀ y, S x y = -S x' y := fun y => by
        have := h (place hs x₀ y)
        change N x _ = -N x' _ at this
        rw [val, val, ← mul_neg] at this
        exact mul_left_cancel₀ (sign_ne _) this
      by_cases ne : x = x'
      · subst ne
        have := key ⟨0, b0⟩
        rcases hs x ⟨0, b0⟩ with k | k <;> rw [k] at this <;> norm_num at this
      · exact (hS.2.1 x x' ne).2 (funext key)
  have cols : Parity.Distinct N.col := by
    constructor
    · exact fun v v' h => Subtype.ext (funext h)
    · intro v v' h
      have := h x₀
      change v.val x₀ = -v'.val x₀ at this
      rw [v.property.2.2, v'.property.2.2] at this
      norm_num at this
  have rank : N.rank = d + 1 := by
    rw [← hS.2.2.2.1, ← Matrix.finrank_span_range_col]
    suffices Submodule.span ℝ (range N.col) = columns S by rw [this]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩; exact v.property.2.1
    · rintro _ ⟨y, rfl⟩
      have : (fun x => S x y) = sign (decide (S x₀ y = -1)) • N.col (place hs x₀ y) := by
        funext x
        change _ = sign (decide (S x₀ y = -1)) * N x (place hs x₀ y)
        rw [val, ← mul_assoc, sign_sq, one_mul]
      change (fun x => S x y) ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨G, t, model⟩ := Parity.sign_model (S := N) (fun x v => v.property.1 x) rows cols rank
    (by rw [Fintype.card_fin, card_vector hS.2.2.2.2]; exact pair)
  exact ⟨G, t, model_labels (fun x v => (fullTable_sign x v).symm) model⟩

end SignProjection.Boundary
