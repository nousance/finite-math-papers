module

public import Review.BinaryProductProof.OriginPair
public import Review.BinaryProductProof.DirectionChart

@[expose] public section

/-! # The two explicit pairs

The coordinates of the first pair have a word as origin, those of the second an isolated
unit. Each is the table of the model, read from a row and a column with positive entry. -/

noncomputable section
namespace SignProjection.Origin

open Set Polytope
open scoped Classical
open Model (bit entry)

variable {d m k : ℕ}

def wordPoints {d : ℕ} (m : ℕ) : Set (Space d) :=
  {x | (∀ i, i.val < m → x i = 0 ∨ x i = 1) ∧ ∀ i, m ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, m ≤ i.val ∧ x = Pi.single i 1}

def wordTests {d : ℕ} (m : ℕ) : Set (Space d) :=
  {y | (∀ i, y i = 0 ∨ y i = 1) ∧
    ∀ i j, i.val < m → j.val < m → y i = 1 → y j = 1 → i = j}

def unitPoints {d : ℕ} (s : ℕ) : Set (Space d) :=
  {0} ∪ {x | (∀ i, i.val = 0 → x i = 1) ∧ (∀ i, i.val < s → x i = 1 ∨ x i = -1) ∧
      ∀ i, s ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, s ≤ i.val ∧ x = Pi.single i 1}

def unitTests {d : ℕ} (s : ℕ) : Set (Space d) :=
  {y | (∃ (i : Fin d) (α : ℝ), i.val < s ∧ (α = 1 ∨ α = -1) ∧
      ∀ l, l.val < s → y l = ((if l.val = 0 then 1 else 0) - if l = i then α else 0) / 2) ∧
    ∀ l, s ≤ l.val → y l = 0 ∨ y l = 1}

/-! ## Coordinates in two blocks -/

theorem left_block {i : Fin (m + k)} (h : i.val < m) : ∃ l, i = Fin.castAdd k l :=
  ⟨⟨i.val, h⟩, rfl⟩

theorem right_block {i : Fin (m + k)} (h : m ≤ i.val) : ∃ j, i = Fin.natAdd m j :=
  ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem single_right (j : Fin k) : (Pi.single (Fin.natAdd m j) 1 : Space (m + k)) =
    Fin.append 0 (Pi.single j 1) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [Pi.single_apply, Fin.ext_iff]; omega
  · simp [Pi.single_apply, Fin.ext_iff]

theorem bit_or (b : Bool) : bit b = 1 ∨ bit b = -1 := by cases b <;> simp [bit]

theorem bit_inj : Function.Injective bit := by
  intro a b; cases a <;> cases b <;> norm_num [bit]

theorem bit_surj {x : ℝ} (h : x = 1 ∨ x = -1) : ∃ b, bit b = x := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-! ## A word as origin -/

theorem wordPoints_eq : wordPoints (d := m + k) m = range (Pyramid.point : Pyramid.Point m k → _) := by
  ext x; constructor
  · rintro (⟨h, h'⟩ | ⟨i, hi, rfl⟩)
    · choose w hw using fun i : Fin m => digit_surj (h (Fin.castAdd k i) i.isLt)
      refine ⟨.inl w, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [Pyramid.point, hw]
      · simp [Pyramid.point, h' (Fin.natAdd m i) (by simp)]
    · obtain ⟨j, rfl⟩ := right_block hi
      exact ⟨.inr j, (single_right j).symm⟩
  · rintro ⟨w | j, rfl⟩
    · refine Or.inl ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨l, rfl⟩ := left_block hi
        simpa [Pyramid.point] using digit_or (w l)
      · obtain ⟨l, rfl⟩ := right_block hi
        simp [Pyramid.point]
    · exact Or.inr ⟨Fin.natAdd m j, by simp, (single_right j).symm⟩

theorem wordTests_eq : wordTests (d := m + k) m = range (Wedge.point : Wedge.Point m k → _) := by
  ext x; constructor
  · rintro ⟨h, one⟩
    choose w hw using fun j : Fin k => digit_surj (h (Fin.natAdd m j))
    by_cases e : ∃ i : Fin m, x (Fin.castAdd k i) = 1
    · obtain ⟨i, hi⟩ := e
      refine ⟨(some i, w), ?_⟩
      funext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · by_cases a : l = i
        · subst a; simp [Wedge.point, Wedge.corner, hi]
        · have : x (Fin.castAdd k l) = 0 := (h _).resolve_right fun q =>
            a (Fin.castAdd_injective _ _ (one _ _ l.isLt i.isLt q hi))
          simp [Wedge.point, Wedge.corner, this, a]
      · simp [Wedge.point, hw]
    · refine ⟨(none, w), ?_⟩
      funext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · have : x (Fin.castAdd k l) = 0 := (h _).resolve_right fun q => e ⟨l, q⟩
        simp [Wedge.point, Wedge.corner, this]
      · simp [Wedge.point, hw]
  · rintro ⟨⟨o, w⟩, rfl⟩
    refine ⟨fun i => ?_, fun i j hi hj a b => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rcases o with _ | l
        · simp [Wedge.point, Wedge.corner]
        · by_cases a : i = l
          · subst a; simp [Wedge.point, Wedge.corner]
          · simp [Wedge.point, Wedge.corner, a]
      · simpa [Wedge.point] using digit_or (w i)
    · obtain ⟨i, rfl⟩ := left_block hi
      obtain ⟨j, rfl⟩ := left_block hj
      rcases o with _ | l
      · simp [Wedge.point, Wedge.corner] at a
      · have : ∀ i, (Wedge.point (some l, w) : Space (m + k)) (Fin.castAdd k i) = 1 → i = l := by
          intro i a
          by_contra ne
          simp [Wedge.point, Wedge.corner, ne] at a
        rw [this i a, this j b]

/-- The value of a test at a point. -/
def wordValue : Pyramid.Point m k → Wedge.Point m k → Bool
  | .inl w, (o, _) => o.elim false w
  | .inr j, (_, τ) => τ j

theorem word_dot (p : Pyramid.Point m k) (q : Wedge.Point m k) :
    Pyramid.point p ⬝ᵥ Wedge.point q = digit (wordValue p q) := by
  obtain ⟨o, τ⟩ := q
  rcases p with w | j
  · rcases o with _ | l <;> simp [Pyramid.point, Wedge.point, Wedge.corner, dot_append, wordValue, digit]; rfl
  · simp [Pyramid.point, Wedge.point, dot_append, wordValue]

/-! ## An isolated unit as origin -/

abbrev UnitPoint (m k : ℕ) := (Fin m → Bool) ⊕ Option (Fin k)
abbrev UnitTest (m k : ℕ) := (Fin (m + 1) × Bool) × (Fin k → Bool)

def signWord (w : Fin m → Bool) : Fin (m + 1) → ℝ := fun i => bit (Fin.cons (α := fun _ => Bool) false w i)

def unitPoint : UnitPoint m k → Space (m + 1 + k)
  | .inl w => Fin.append (signWord w) 0
  | .inr o => Fin.append 0 (Wedge.corner o)

def halfUnit (i : Fin (m + 1)) (b : Bool) : Fin (m + 1) → ℝ :=
  fun l => ((if l = 0 then 1 else 0) - if l = i then bit b else 0) / 2

def unitTest (q : UnitTest m k) : Space (m + 1 + k) :=
  Fin.append (halfUnit q.1.1 q.1.2) fun j => digit (q.2 j)

theorem halfUnit_dot (i : Fin (m + 1)) (b : Bool) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ halfUnit i b = (x 0 - bit b * x i) / 2 := by
  have e : halfUnit i b = (1 / 2 : ℝ) • (Pi.single 0 1 - Pi.single i (bit b)) := by
    funext l
    simp only [halfUnit, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    ring
  rw [e, dotProduct_smul, dotProduct_sub, dotProduct_single, dotProduct_single, smul_eq_mul]
  ring

def unitValue : UnitPoint m k → UnitTest m k → Bool
  | .inl w, ((i, b), _) => xor b (Fin.cons (α := fun _ => Bool) false w i)
  | .inr o, (_, τ) => o.elim false τ

theorem unit_dot (p : UnitPoint m k) (q : UnitTest m k) :
    unitPoint p ⬝ᵥ unitTest q = digit (unitValue p q) := by
  obtain ⟨⟨i, b⟩, τ⟩ := q
  rcases p with w | o
  · rw [unitPoint, unitTest, dot_append, zero_dotProduct, add_zero, halfUnit_dot, unitValue, signWord,
      signWord, Fin.cons_zero]
    generalize Fin.cons (α := fun _ => Bool) false w i = c
    cases b <;> cases c <;> norm_num [bit, digit]
  · rcases o with _ | l <;> simp [unitPoint, unitTest, dot_append, unitValue, Wedge.corner, digit]; rfl

theorem unitPoints_eq :
    unitPoints (d := m + 1 + k) (m + 1) = range (unitPoint : UnitPoint m k → _) := by
  ext x; constructor
  · rintro ((rfl | ⟨h0, h, h'⟩) | ⟨i, hi, rfl⟩)
    · exact ⟨.inr none, append_zero⟩
    · choose w hw using fun i : Fin m => bit_surj (h (Fin.castAdd k i.succ) (by simp))
      refine ⟨.inl w, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [unitPoint, signWord, bit, h0 (Fin.castAdd k 0) (by simp)]
        · simp [unitPoint, signWord, hw]
      · simp [unitPoint, h' (Fin.natAdd (m + 1) i) (by simp)]
    · obtain ⟨j, rfl⟩ := right_block hi
      exact ⟨.inr (some j), (single_right j).symm⟩
  · rintro ⟨w | o, rfl⟩
    · refine Or.inl (Or.inr ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩)
      · obtain ⟨l, rfl⟩ := left_block (m := m + 1) (by omega : i.val < m + 1)
        obtain rfl : l = 0 := Fin.ext hi
        simp [unitPoint, signWord, bit]
      · obtain ⟨l, rfl⟩ := left_block hi
        simpa [unitPoint, signWord] using bit_or _
      · obtain ⟨l, rfl⟩ := right_block hi
        simp [unitPoint]
    · rcases o with _ | j
      · exact Or.inl (Or.inl append_zero)
      · exact Or.inr ⟨Fin.natAdd (m + 1) j, by simp, (single_right j).symm⟩

theorem unitTests_eq :
    unitTests (d := m + 1 + k) (m + 1) = range (unitTest : UnitTest m k → _) := by
  have left : ∀ (i l : Fin (m + 1)) (b : Bool), halfUnit i b l =
      ((if (Fin.castAdd k l).val = 0 then 1 else 0) -
        if Fin.castAdd k l = Fin.castAdd k i then bit b else 0) / 2 := by
    intro i l b
    rw [halfUnit]
    congr 2
    · exact if_congr Fin.ext_iff rfl rfl
    · exact if_congr (Fin.castAdd_injective _ _).eq_iff.symm rfl rfl
  ext y; constructor
  · rintro ⟨⟨i, α, hi, hα, h⟩, h'⟩
    obtain ⟨i, rfl⟩ := left_block hi
    obtain ⟨b, rfl⟩ := bit_surj hα
    choose τ hτ using fun j : Fin k => digit_surj (h' (Fin.natAdd (m + 1) j) (by simp))
    refine ⟨((i, b), τ), ?_⟩
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [h _ l.isLt, unitTest, Fin.append_left, left]
    · simp [unitTest, hτ]
  · rintro ⟨⟨⟨i, b⟩, τ⟩, rfl⟩
    refine ⟨⟨Fin.castAdd k i, bit b, i.isLt, bit_or b, fun l hl => ?_⟩, fun l hl => ?_⟩
    · obtain ⟨l, rfl⟩ := left_block hl
      rw [unitTest, Fin.append_left, left]
    · obtain ⟨l, rfl⟩ := right_block hl
      simpa [unitTest] using digit_or (τ l)

/-! ## Both pairs in the model -/

/-- The pair read from the model table at a point and a test with entry one. -/
def Represents {s k : ℕ} (A B : Set (Space d)) (p₀ : Model.Point s k) (t₀ : Model.Test s k) : Prop :=
  ∃ (f : Model.Point s k → Space d) (g : Model.Test s k → Space d),
    f '' {i | entry i t₀ = 1} = A ∧ g '' {j | entry p₀ j = 1} = B ∧
    ∀ i j, entry i t₀ = 1 → entry p₀ j = 1 → f i ⬝ᵥ g j = (1 - entry i j) / 2

theorem image_onto {X Y : Type} {S : Set X} {φ : X → Y} (h : ∀ y, ∃ x ∈ S, φ x = y)
    (p : Y → Space d) : (fun x => p (φ x)) '' S = range p := by
  ext z; constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h y
    exact ⟨x, hx, rfl⟩

theorem half_xor (a b : Bool) : (1 - bit a * bit b) / 2 = digit (xor a b) := by
  cases a <;> cases b <;> norm_num [bit, digit]

theorem represents_word (w₀ : Fin (m + 1) → Bool) (t₀ : Model.Test (m + 1) k)
    (one : entry (.inl w₀) t₀ = 1) :
    Represents (wordPoints (d := m + k) m) (wordTests m) (.inl w₀) t₀ := by
  obtain ⟨⟨i₀, b₀⟩, σ₀⟩ := t₀
  obtain rfl : w₀ i₀ = b₀ := bit_mul_one.1 one
  let φ : Model.Point (m + 1) k → Pyramid.Point m k
    | .inl w => .inl fun l => xor (w (i₀.succAbove l)) (w₀ (i₀.succAbove l))
    | .inr (j, _) => .inr j
  let ψ : Model.Test (m + 1) k → Wedge.Point m k := fun q =>
    (i₀.insertNth (α := fun _ => Option (Fin m)) none some q.1.1, fun j => xor (σ₀ j) (q.2 j))
  rw [wordPoints_eq, wordTests_eq]
  refine ⟨fun i => Pyramid.point (φ i), fun j => Wedge.point (ψ j), image_onto ?_ _, image_onto ?_ _, ?_⟩
  · rintro (w | j)
    · refine ⟨.inl (i₀.insertNth (α := fun _ => Bool) (w₀ i₀) fun l => xor (w l) (w₀ (i₀.succAbove l))),
        bit_mul_one.2 (by simp), ?_⟩
      simp [φ]
    · exact ⟨.inr (j, σ₀ j), bit_mul_one.2 rfl, rfl⟩
  · rintro ⟨o, τ⟩
    rcases o with _ | l
    · exact ⟨((i₀, w₀ i₀), fun j => xor (σ₀ j) (τ j)), bit_mul_one.2 rfl, by simp [ψ]⟩
    · exact ⟨((i₀.succAbove l, w₀ (i₀.succAbove l)), fun j => xor (σ₀ j) (τ j)), bit_mul_one.2 rfl,
        by simp [ψ]⟩
  · rintro (w | ⟨j, c⟩) ⟨⟨i, b⟩, σ⟩ hi hj
    · have hi : w i₀ = w₀ i₀ := bit_mul_one.1 hi
      obtain rfl : w₀ i = b := bit_mul_one.1 hj
      change _ = (1 - bit (w i) * bit (w₀ i)) / 2
      rw [word_dot, half_xor]
      congr 1
      rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨l, rfl⟩
      · simp [φ, ψ, wordValue, hi]
      · simp [φ, ψ, wordValue]
    · obtain rfl : c = σ₀ j := bit_mul_one.1 hi
      change _ = (1 - bit (σ₀ j) * bit (σ j)) / 2
      rw [word_dot, half_xor]; rfl

theorem represents_unit (e₀ : Fin (k + 1) × Bool) (t₀ : Model.Test (m + 1) (k + 1))
    (one : entry (.inr e₀) t₀ = 1) :
    Represents (unitPoints (d := m + 1 + k) (m + 1)) (unitTests (m + 1)) (.inr e₀) t₀ := by
  obtain ⟨⟨i₀, b₀⟩, σ₀⟩ := t₀
  obtain ⟨j₀, c₀⟩ := e₀
  obtain rfl : c₀ = σ₀ j₀ := bit_mul_one.1 one
  let π := Equiv.swap (0 : Fin (m + 1)) i₀
  have π0 : π 0 = i₀ := Equiv.swap_apply_left _ _
  have ππ : ∀ i, π (π i) = i := fun i => Equiv.swap_apply_self _ _ i
  let φ : Model.Point (m + 1) (k + 1) → UnitPoint m k
    | .inl w => .inl fun l => xor b₀ (w (π l.succ))
    | .inr (j, _) => .inr (j₀.insertNth (α := fun _ => Option (Fin k)) none some j)
  let ψ : Model.Test (m + 1) (k + 1) → UnitTest m k := fun q =>
    ((π q.1.1, xor b₀ q.1.2), fun l => xor (σ₀ (j₀.succAbove l)) (q.2 (j₀.succAbove l)))
  rw [unitPoints_eq, unitTests_eq]
  refine ⟨fun i => unitPoint (φ i), fun j => unitTest (ψ j), image_onto ?_ _, image_onto ?_ _, ?_⟩
  · rintro (w | o)
    · refine ⟨.inl fun i => xor b₀ (Fin.cons (α := fun _ => Bool) false w (π i)),
        bit_mul_one.2 ?_, ?_⟩
      · change xor b₀ (Fin.cons (α := fun _ => Bool) false w (π i₀)) = b₀
        rw [← π0, ππ]; simp
      · simp [φ, ππ]
    · rcases o with _ | l
      · exact ⟨.inr (j₀, σ₀ j₀), bit_mul_one.2 rfl, by simp [φ]⟩
      · exact ⟨.inr (j₀.succAbove l, σ₀ (j₀.succAbove l)), bit_mul_one.2 rfl, by simp [φ]⟩
  · rintro ⟨⟨i, b⟩, τ⟩
    refine ⟨((π i, xor b₀ b), j₀.insertNth (α := fun _ => Bool) (σ₀ j₀)
      fun l => xor (σ₀ (j₀.succAbove l)) (τ l)), bit_mul_one.2 (by simp), ?_⟩
    simp [ψ, ππ]
  · rintro (w | ⟨j, c⟩) ⟨⟨i, b⟩, σ⟩ hi hj
    · have hi : w i₀ = b₀ := bit_mul_one.1 hi
      change _ = (1 - bit (w i) * bit b) / 2
      rw [unit_dot, half_xor]
      congr 1
      have val : ∀ l, Fin.cons (α := fun _ => Bool) false (fun l : Fin m => xor b₀ (w (π l.succ))) l =
          xor b₀ (w (π l)) := by
        intro l
        refine Fin.cases ?_ (fun l => ?_) l
        · rw [π0, hi]; simp
        · simp
      simp only [φ, ψ, unitValue, val, ππ]
      cases b₀ <;> cases b <;> cases w i <;> rfl
    · obtain rfl : c = σ₀ j := bit_mul_one.1 hi
      have hj : σ₀ j₀ = σ j₀ := bit_mul_one.1 hj
      change _ = (1 - bit (σ₀ j) * bit (σ j)) / 2
      rw [unit_dot, half_xor]
      congr 1
      rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨l, rfl⟩
      · simp [φ, ψ, unitValue, hj]
      · simp [φ, ψ, unitValue]

end SignProjection.Origin
