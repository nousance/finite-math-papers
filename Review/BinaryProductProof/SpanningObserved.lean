module

public import Review.BinaryProductProof.SpanningTypes

@[expose] public section

/-! # Sign matrices by rank, capacity and numbers of observed types -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r m n a b q : ℕ}

/-- The number of vectors in a list up to sign. -/
def types {n : ℕ} (X : Fin m → Space n) : ℕ := {T : Set (Space n) | ∃ i, T = {X i, -X i}}.ncard

def turned (X : Fin m → Fin n → ℝ) : Fin n → Fin m → ℝ := fun y x => X x y

theorem pick_iff {S : Finset (Space n)} (hS : ∀ x ∈ S, -x ∉ S) {x y : Space n} (hy : y ∈ S ∨ -y ∈ S) :
    ({x, -x} : Set (Space n)) = {y, -y} ↔ pick S x = pick S y := by
  constructor
  · intro e
    have h : x ∈ ({y, -y} : Set (Space n)) := e ▸ Set.mem_insert _ _
    have key : ∀ z : Space n, z ∈ S ∨ -z ∈ S → pick S (-z) = pick S z := by
      intro z hz
      rcases hz with hz | hz
      · simp [pick, hz, hS z hz]
      · have := hS _ hz
        rw [neg_neg] at this
        simp [pick, hz, this]
    rcases h with rfl | h
    · rfl
    · rw [Set.mem_singleton_iff.mp h, key y hy]
  · intro e
    rcases pick_eq (S := S) x with c | c <;> rcases pick_eq (S := S) y with d | d <;> rw [c, d] at e
    · rw [e]
    · rw [e, neg_neg, Set.pair_comm]
    · rw [← e, neg_neg, Set.pair_comm]
    · rw [neg_injective e]

theorem types_eq (hn : 1 ≤ n) {X : Fin m → Space n} (sg : ∀ x y, IsSign (X x y)) :
    types X = #(trace (half n) X) := by
  have hS := half_proj hn
  have mem : ∀ i, X i ∈ half n ∨ -X i ∈ half n := fun i => (half_or hn).mpr (sg i)
  rw [types, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun x _ => {x, -x}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    refine ⟨i, ?_⟩
    have h := pick_mem (mem i)
    refine (pick_iff hS (mem i)).mpr ?_
    exact ite_eq_left h
  · intro x y hx hy e
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    have h := (pick_iff hS (Or.inl (pick_mem (mem j)))).mp e
    rwa [show pick (half n) (pick (half n) (X i)) = pick (half n) (X i) from ite_eq_left (pick_mem (mem i)),
      show pick (half n) (pick (half n) (X j)) = pick (half n) (X j) from ite_eq_left (pick_mem (mem j))] at h
  · rintro T ⟨i, rfl⟩
    refine ⟨pick (half n) (X i), mem_coe.mpr (mem_image_of_mem _ (mem_univ i)), ?_⟩
    exact (pick_iff hS (mem i)).mpr (ite_eq_left (pick_mem (mem i)))

/-! ## What repetition of rows keeps -/

/-- Repeat the entries of a column and change signs. -/
def spread (f : Fin m → Fin a) (ε : Fin m → ℝ) : (Fin a → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v x := ε x * v (f x)
  map_add' v w := by funext x; simp [mul_add]
  map_smul' t v := by funext x; simp [mul_left_comm]

theorem spread_injective {f : Fin m → Fin a} (hf : Function.Surjective f) {ε : Fin m → ℝ}
    (hε : ∀ x, IsSign (ε x)) : Function.Injective (spread f ε) := by
  intro v w e
  funext k
  obtain ⟨x, rfl⟩ := hf k
  exact mul_left_cancel₀ (sign_ne_zero (hε x)) (congrFun e x)

theorem spread_sign {f : Fin m → Fin a} (hf : Function.Surjective f) {ε : Fin m → ℝ}
    (hε : ∀ x, IsSign (ε x)) (v : Fin a → ℝ) :
    (∀ x, IsSign (spread f ε v x)) ↔ ∀ k, IsSign (v k) := by
  constructor
  · intro h k
    obtain ⟨x, rfl⟩ := hf k
    have h := h x
    change IsSign (ε x * v (f x)) at h
    rcases hε x with e | e <;> rw [e] at h
    · rwa [one_mul] at h
    · rwa [neg_one_mul, isSign_neg] at h
  · exact fun h x => (hε x).prod (h _)

variable {T : Fin a → Space n} {X : Fin m → Space n}

theorem Expands.turned (h : Expands T X) : ∃ (f : Fin m → Fin a) (ε : Fin m → ℝ),
    Function.Surjective f ∧ (∀ x, IsSign (ε x)) ∧ ∀ y, turned X y = spread f ε (turned T y) := by
  obtain ⟨f, ε, hf, hε, e⟩ := h
  refine ⟨f, ε, hf, hε, fun y => funext fun x => ?_⟩
  change X x y = _
  rw [e]
  rfl

theorem columns_spread {f : Fin m → Fin a} {ε : Fin m → ℝ}
    (e : ∀ y, turned X y = spread f ε (turned T y)) :
    columns X = (columns T).map (spread f ε) := by
  have h : (Set.range fun y x => X x y) = spread f ε '' Set.range fun y x => T x y := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext e)
  rw [columns, h, ← Submodule.map_span]
  rfl

theorem Expands.rank (h : Expands T X) :
    Module.finrank ℝ (columns X) = Module.finrank ℝ (columns T) := by
  obtain ⟨f, ε, hf, hε, e⟩ := h.turned
  rw [columns_spread e]
  exact ((Submodule.equivMapOfInjective _ (spread_injective hf hε) _).finrank_eq).symm

theorem Expands.cap (h : Expands T X) : cap X = cap T := by
  obtain ⟨f, ε, hf, hε, e⟩ := h.turned
  have s : {v : Fin m → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns X} =
      spread f ε '' {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns T} := by
    rw [columns_spread e]
    ext v
    constructor
    · rintro ⟨sg, w, hw, rfl⟩
      exact ⟨w, ⟨(spread_sign hf hε w).mp sg, hw⟩, rfl⟩
    · rintro ⟨w, ⟨sg, hw⟩, rfl⟩
      exact ⟨(spread_sign hf hε w).mpr sg, w, hw, rfl⟩
  rw [Spanning.cap, s, Set.ncard_image_of_injective _ (spread_injective hf hε)]
  rfl

theorem Expands.dis (h : Expands T X) : Dis (Spanning.turned X) ↔ Dis (Spanning.turned T) := by
  obtain ⟨f, ε, hf, hε, e⟩ := h.turned
  have inj := spread_injective hf hε
  refine forall_congr' fun i => forall_congr' fun j => imp_congr Iff.rfl ?_
  rw [e, e, ← map_neg]
  exact and_congr inj.ne_iff inj.ne_iff

theorem Expands.types (h : Expands T X) : types (Spanning.turned X) = types (Spanning.turned T) := by
  obtain ⟨f, ε, hf, hε, e⟩ := h.turned
  have inj := spread_injective hf hε
  have s : {U : Set (Space m) | ∃ i, U = {Spanning.turned X i, -Spanning.turned X i}} =
      (fun U => spread f ε '' U) '' {U : Set (Space a) | ∃ i, U = {Spanning.turned T i, -Spanning.turned T i}} := by
    ext U
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by beta_reduce; rw [Set.image_pair, map_neg, e]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by beta_reduce; rw [Set.image_pair, map_neg, e]⟩
  rw [Spanning.types, s, Set.ncard_image_of_injective _ inj.image_injective]
  rfl

theorem turned_turned (X : Fin m → Fin n → ℝ) : turned (turned X) = X := rfl

/-! ## What repetition of columns keeps -/

theorem Expands.columns {T : Fin b → Space m} {X : Fin n → Space m} (h : Expands T X) :
    columns (Spanning.turned X) = columns (Spanning.turned T) := by
  obtain ⟨f, ε, hf, hε, e⟩ := h
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_
  · rintro _ ⟨y, rfl⟩
    change X y ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f y, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    obtain ⟨y, rfl⟩ := hf k
    change T (f y) ∈ _
    have h : X y ∈ Spanning.columns (Spanning.turned X) := Submodule.subset_span ⟨y, rfl⟩
    rw [e] at h
    exact (Submodule.smul_mem_iff _ (sign_ne_zero (hε y))).mp h

/-! ## The counts -/

/-- Sign matrices with `a` row types, projectively distinct columns, rank `r`, capacity `q`. -/
def rowKinds (r m b a q : ℕ) : Set (Fin m → Fin b → ℝ) :=
  {X | (∀ x y, IsSign (X x y)) ∧ types X = a ∧ Dis (turned X) ∧
    Module.finrank ℝ (columns X) = r ∧ cap X = 2*q}

/-- Sign matrices with `a` row types, `b` column types, rank `r`, capacity `q`. -/
def kinds (r m n a b q : ℕ) : Set (Fin m → Fin n → ℝ) :=
  {X | (∀ x y, IsSign (X x y)) ∧ types X = a ∧ types (turned X) = b ∧
    Module.finrank ℝ (columns X) = r ∧ cap X = 2*q}

theorem mem_signs (hn : 1 ≤ n) {X : Fin m → Space n} :
    X ∈ Fintype.piFinset (fun _ : Fin m => half n ∪ (half n).image Neg.neg) ↔ ∀ x y, IsSign (X x y) := by
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun x => ?_
  rw [mem_union, mem_image, ← half_or hn]
  exact or_congr Iff.rfl ⟨fun ⟨y, hy, e⟩ => by rwa [← e, neg_neg], fun h => ⟨_, h, neg_neg _⟩⟩

/-- Passing from observed rows to reduced rows. -/
theorem rows_count (hn : 1 ≤ n) (Φ : ∀ k, (Fin k → Space n) → Prop)
    (inv : ∀ l (T : Fin a → Space n) (X : Fin l → Space n), Expands T X → (Φ l X ↔ Φ a T)) :
    {X : Fin m → Fin n → ℝ | (∀ x y, IsSign (X x y)) ∧ types X = a ∧ Φ m X}.ncard * 2^a =
      2^m * Nat.stirlingSecond m a *
        {T : Fin a → Fin n → ℝ | (∀ x y, IsSign (T x y)) ∧ Dis T ∧ Φ a T}.ncard := by
  have h := expansion_count (m := m) (half_proj hn) Φ inv
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at h
  have e1 : {X : Fin m → Fin n → ℝ | (∀ x y, IsSign (X x y)) ∧ types X = a ∧ Φ m X} =
      ({X ∈ Fintype.piFinset fun _ : Fin m => half n ∪ (half n).image Neg.neg |
        #(trace (half n) X) = a ∧ Φ m X} : Finset (Fin m → Space n)) := by
    ext X
    rw [mem_coe, mem_filter, mem_signs hn]
    exact and_congr_right fun sg => by rw [types_eq hn sg]
  have e2 : {T : Fin a → Fin n → ℝ | (∀ x y, IsSign (T x y)) ∧ Dis T ∧ Φ a T} =
      ({T ∈ signed (half n) a | Φ a T} : Finset (Fin a → Space n)) := by
    ext X
    rw [mem_coe, mem_filter, mem_signed, and_assoc]
    exact and_congr (forall_congr' fun _ => (half_or hn).symm) Iff.rfl
  rw [e1, e2]
  exact h

theorem rowKinds_card (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (rowKinds r m b a q).ncard * 2^a = 2^m * Nat.stirlingSecond m a * (2^(a+b-1) * J (r-1) a b q) := by
  rw [← tables_ncard hr ha hb]
  exact rows_count hb (fun _ X => Dis (turned X) ∧ Module.finrank ℝ (columns X) = r ∧ cap X = 2*q)
    fun l T X h => and_congr h.dis (by rw [h.rank, h.cap])

theorem turned_ncard (p : (Fin m → Fin n → ℝ) → Prop) :
    {X | p X}.ncard = {Y : Fin n → Fin m → ℝ | p (turned Y)}.ncard := by
  refine Set.ncard_congr (fun X _ => turned X) (fun X h => h) (fun X Y _ _ e => ?_) fun Y h => ⟨turned Y, h, rfl⟩
  exact congrArg turned e

theorem kinds_card (hr : 1 ≤ r) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (kinds r m n a b q).ncard * 2^a * 2^b =
      2^m * Nat.stirlingSecond m a * (2^n * Nat.stirlingSecond n b * (2^(a+b-1) * J (r-1) a b q)) := by
  have one : (kinds r m n a b q).ncard * 2^a = 2^m * Nat.stirlingSecond m a *
      {T : Fin a → Fin n → ℝ | (∀ x y, IsSign (T x y)) ∧ Dis T ∧ types (turned T) = b ∧
        Module.finrank ℝ (columns T) = r ∧ cap T = 2*q}.ncard :=
    rows_count hn (fun _ X => types (turned X) = b ∧ Module.finrank ℝ (columns X) = r ∧ cap X = 2*q)
      fun l T X h => by rw [h.types, h.rank, h.cap]
  have two := rows_count (m := n) (a := b) (n := a) ha
    (fun _ Y => Dis (turned Y) ∧ Module.finrank ℝ (columns (turned Y)) = r ∧ cap (turned Y) = 2*q)
    fun l T X h => by
      refine and_congr h.dis ?_
      unfold cap
      rw [h.columns]
  have e1 : {T : Fin a → Fin n → ℝ | (∀ x y, IsSign (T x y)) ∧ Dis T ∧ types (turned T) = b ∧
      Module.finrank ℝ (columns T) = r ∧ cap T = 2*q}.ncard =
      {Y : Fin n → Fin a → ℝ | (∀ x y, IsSign (Y x y)) ∧ types Y = b ∧
        Dis (turned Y) ∧ Module.finrank ℝ (columns (turned Y)) = r ∧ cap (turned Y) = 2*q}.ncard := by
    rw [turned_ncard]
    congr 1
    ext Y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
  have e2 : {T : Fin b → Fin a → ℝ | (∀ x y, IsSign (T x y)) ∧ Dis T ∧
      Dis (turned T) ∧ Module.finrank ℝ (columns (turned T)) = r ∧ cap (turned T) = 2*q}.ncard =
      (tables r a b q).ncard := by
    unfold tables
    rw [turned_ncard (m := a)]
    congr 1
    ext Y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
  rw [one, mul_assoc, e1, two, e2, tables_ncard hr ha hb]

/-- The number of sign matrices of rank `r` and capacity `q` with `a, b` observed types. -/
theorem border (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (kinds r m n a b q).ncard =
      2^(m+n-1) * J (r-1) a b q * Nat.stirlingSecond m a * Nat.stirlingSecond n b := by
  have h := kinds_card (m := m) (n := n) (q := q) hr hn ha hb
  apply mul_right_cancel₀ (show (2^a * 2^b : ℕ) ≠ 0 by positivity)
  rw [← mul_assoc, h]
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  rw [show i+1+b-1 = i+b by omega, show k+1+n-1 = k+n by omega]
  ring

end SignProjection.Spanning
