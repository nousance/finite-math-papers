module

public import Review.ExpansionSuppMoreProof.ExampleCount
public import Review.ExpansionSuppMoreProof.Count
public import Review.ExpansionSuppProof.Optimal

@[expose] public section

/-! # The listed planes for three rows, and their number at a sign array -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.Example

open Module Finset Supp.S
open scoped Classical

variable {m n : ℕ}

abbrev sgn := FiniteMath.Boundary.Core.sign

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b
  · right; rfl
  · left; rfl

theorem sgn_eqv (a b c : Bool) : sgn a = sgn b * sgn c ↔ a = (b == c) := by
  have h1 : sgn true = 1 := rfl
  have h2 : sgn false = -1 := rfl
  cases a <;> cases b <;> cases c <;> simp only [h1, h2] <;> norm_num

/-- An array of signs as a matrix of letters. -/
def cast (y : Fin m → Fin n → Bool) : Draw m n := fun i j => if y i j then 1 else 2

theorem letter_cast (y : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : real (cast y) i j = sgn (y i j) := by
  have h : Supp.S.letter (if y i j = true then 1 else 2) = sgn (y i j) := by cases y i j <;> rfl
  exact h

theorem cast_injective : Function.Injective (cast (m := m) (n := n)) := by
  intro x y h
  funext i j
  have : (if x i j then (1 : Fin 3) else 2) = if y i j then 1 else 2 := congrFun (congrFun h i) j
  cases hx : x i j <;> cases hy : y i j <;> simp_all

theorem entry_fair : entry 0 0 = ![0, 1/2, 1/2] := by
  unfold entry
  norm_num

theorem law_cast (y : Fin m → Fin n → Bool) : law 0 0 (cast y) = 1 / 2 ^ (m * n) := by
  have h : ∀ i j, entry 0 0 (cast y i j) = 1/2 := by
    intro i j
    rw [entry_fair]
    change ![(0:ℝ), 1/2, 1/2] (if y i j then 1 else 2) = _
    cases y i j <;> rfl
  simp only [law, h, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, one_div_pow, mul_comm]

theorem law_zero {x : Draw m n} (h : ∀ y, cast y ≠ x) : law 0 0 x = 0 := by
  have : ∃ i j, x i j = 0 := by
    by_contra! hc
    refine h (fun i j => decide (x i j = 1)) ?_
    funext i j
    have := hc i j
    change (if decide (x i j = 1) then (1 : Fin 3) else 2) = x i j
    generalize x i j = a at *
    fin_cases a <;> simp_all
  obtain ⟨i, j, hij⟩ := this
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [hij, entry_fair]
  rfl

/-- Under the fair law only sign arrays count. -/
theorem sum_fair (f : Draw m n → ℝ) :
    ∑ x, law 0 0 x * f x = (∑ y : Fin m → Fin n → Bool, f (cast y)) / 2 ^ (m * n) := by
  rw [← sum_subset (subset_univ (univ.image (cast (m := m) (n := n)))) (by
    intro x _ hx
    rw [law_zero fun y hy => hx (mem_image.mpr ⟨y, mem_univ _, hy⟩), zero_mul]),
    sum_image cast_injective.injOn, sum_div]
  exact sum_congr rfl fun y _ => by rw [law_cast]; ring

/-- The relation `x_i = ± x_k`. -/
def rel (p : Fin 3 × Fin 3 × Bool) : Fin 3 → ℝ := Pi.single p.1 1 - sgn p.2.2 • Pi.single p.2.1 1

def pl (p : Fin 3 × Fin 3 × Bool) : Plane 3 := Submodule.span ℝ {rel p}

def T : Finset (Fin 3 × Fin 3 × Bool) := univ.filter fun p => p.1 < p.2.1

theorem rel_dot (p : Fin 3 × Fin 3 × Bool) (x : Fin 3 → ℝ) :
    ∑ i, rel p i * x i = x p.1 - sgn p.2.2 * x p.2.1 := by
  simp only [rel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_assoc,
    ← mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem satisfies_pl (p : Fin 3 × Fin 3 × Bool) (x : Fin 3 → ℝ) :
    Satisfies (pl p) x ↔ x p.1 = sgn p.2.2 * x p.2.1 := by
  rw [← sub_eq_zero, ← rel_dot]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  · intro h u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h, mul_zero]

theorem satisfies_word (p : Fin 3 × Fin 3 × Bool) (x : Fin 3 → Bool) :
    Satisfies (pl p) (fun i => sgn (x i)) ↔ x p.1 = (p.2.2 == x p.2.1) := by
  rw [satisfies_pl, sgn_eqv]

theorem pl_injOn : Set.InjOn pl (T : Set (Fin 3 × Fin 3 × Bool)) := by
  intro p hp q hq h
  have key : ∀ p ∈ (univ.filter fun p : Fin 3 × Fin 3 × Bool => p.1 < p.2.1),
      ∀ q ∈ (univ.filter fun p : Fin 3 × Fin 3 × Bool => p.1 < p.2.1),
      (∀ x : Fin 3 → Bool, x p.1 = (p.2.2 == x p.2.1) ↔ x q.1 = (q.2.2 == x q.2.1)) → p = q := by
    decide +kernel
  refine key p hp q hq fun x => ?_
  rw [← satisfies_word, ← satisfies_word, h]

theorem finrank_pl {p : Fin 3 × Fin 3 × Bool} (hp : p ∈ T) : finrank ℝ (pl p) = 1 := by
  have hp : p.1 < p.2.1 := (mem_filter.mp hp).2
  refine finrank_span_singleton fun h => ?_
  have := congrFun h p.1
  simp [rel, hp.ne] at this

theorem accepted_pl (p : Fin 3 × Fin 3 × Bool) : Core.accepted (Supp.perp (pl p)) =
    univ.filter fun x : Fin 3 → Bool => x p.1 = (p.2.2 == x p.2.1) := by
  ext x
  rw [Core.mem_accepted, mem_filter, and_iff_right (mem_univ x), ← satisfies_word]
  exact Supp.mem_perp

theorem listed_pl {p : Fin 3 × Fin 3 × Bool} (hp : p ∈ T) : pl p ∈ Supp.S.listed 3 1 := by
  rw [mem_listed, Correction.strict_iff]
  have h := Supp.finrank_perp (pl p)
  rw [finrank_pl hp] at h
  refine ⟨h, ?_⟩
  have hc : ∀ p ∈ (univ.filter fun p : Fin 3 × Fin 3 × Bool => p.1 < p.2.1),
      (univ.filter fun x : Fin 3 → Bool => x p.1 = (p.2.2 == x p.2.1)).card = 4 := by decide +kernel
  rw [fair, accepted_pl, hc p hp, Correction.cutoff]
  norm_num

/-- Three rows: every listed plane is a signed pair. -/
theorem pl_listed {H : Plane 3} (hH : H ∈ Supp.S.listed 3 1) : ∃ p ∈ T, pl p = H := by
  have hd := hH.1
  rw [mem_listed, Correction.strict_iff] at hH
  obtain ⟨hV, hf⟩ := hH
  have hc : 2 < (Core.accepted (Supp.perp H)).card := by
    rw [fair, Correction.cutoff, lt_div_iff₀ (by positivity)] at hf
    norm_num at hf
    exact_mod_cast hf
  obtain ⟨x, hx⟩ : (Core.accepted (Supp.perp H)).Nonempty := card_pos.mp (by omega)
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Core.accepted (Supp.perp H), y ∉ ({x, fun i => !x i} : Finset _) := by
    by_contra! h
    have := card_le_card (show Core.accepted (Supp.perp H) ⊆ {x, fun i => !x i} from h)
    exact absurd (this.trans card_le_two) (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hxy
  have key : ∀ x y : Fin 3 → Bool, y ≠ x → y ≠ (fun i => !x i) →
      (∃ j, x j = y j) ∧ (∃ j, x j = !y j) ∧
      ∃ i k : Fin 3, i < k ∧ (x i == x k) = (y i == y k) := by decide +kernel
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩, i, k, hik, he⟩ := key x y hxy.1 hxy.2
  have hx' := Core.mem_accepted.mp hx
  have hy' := Core.mem_accepted.mp hy
  have hli : LinearIndependent ℝ ![Core.signs x, Core.signs y] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 : s * sgn (x j) + t * sgn (y j) = 0 := congrFun h j
    have h2 : s * sgn (x l) + t * sgn (y l) = 0 := congrFun h l
    rw [hj] at h1
    rw [hl, show sgn (!y l) = - sgn (y l) by cases y l <;> simp [FiniteMath.Review.ExpansionGeometry.sign]] at h2
    have h3 : s + t = 0 := by rcases sgn_cases (y j) with h | h <;> rw [h] at h1 <;> linarith
    have h4 : t - s = 0 := by rcases sgn_cases (y l) with h | h <;> rw [h] at h2 <;> linarith
    constructor <;> linarith
  have hs : Submodule.span ℝ (Set.range ![Core.signs x, Core.signs y]) = Supp.perp H := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · exact hx'
      · exact hy'
    · rw [finrank_span_eq_card hli, Fintype.card_fin]
      omega
  let p : Fin 3 × Fin 3 × Bool := (i, k, x i == x k)
  have hp : p ∈ T := mem_filter.mpr ⟨mem_univ _, hik⟩
  refine ⟨p, hp, ?_⟩
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [finrank_pl hp, hd])
  rw [← Supp.perp_le, ← hs, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  fin_cases a
  · refine Supp.mem_perp.mpr ((satisfies_word p x).mpr ?_)
    change x i = ((x i == x k) == x k)
    cases x i <;> cases x k <;> rfl
  · refine Supp.mem_perp.mpr ((satisfies_word p y).mpr ?_)
    change y i = ((x i == x k) == y k)
    rw [he]
    cases y i <;> cases y k <;> rfl

theorem planes_three : Supp.S.planes 3 1 = T.image pl := by
  ext H
  rw [Supp.S.mem_planes, mem_image]
  exact ⟨pl_listed, fun ⟨p, hp, h⟩ => h ▸ listed_pl hp⟩

theorem holds_cast (p : Fin 3 × Fin 3 × Bool) (y : Fin 3 → Line) :
    Holds (Sum.inl (pl p) : Supp.S.Witness 3 4) (cast y) ↔ ∀ j, y p.1 j = (p.2.2 == y p.2.1 j) := by
  refine forall_congr' fun j => ?_
  rw [show (fun i => real (cast y) i j) = fun i => sgn (y i j) from funext fun i => letter_cast y i j]
  exact satisfies_word p fun i => y i j

/-- The number of witnesses of a sign array is its number of ties. -/
theorem number_cast (y : Fin 3 → Line) : number (Supp.S.full 1 3 4) (cast y) = ties y := by
  have key : ∀ a b : Line, (∑ s : Bool, if ∀ j, a j = (s == b j) then 1 else 0) = tie a b := by
    decide +kernel
  have hT : T = (univ : Finset (Bool)).image (fun s => ((0 : Fin 3), (1 : Fin 3), s)) ∪
      ((univ : Finset (Bool)).image (fun s => ((0 : Fin 3), (2 : Fin 3), s)) ∪
        (univ : Finset (Bool)).image (fun s => ((1 : Fin 3), (2 : Fin 3), s))) := by decide +kernel
  have inj : ∀ a b : Fin 3, Set.InjOn (fun s : Bool => (a, b, s)) (univ : Finset Bool) := by
    intro a b s _ t _ h
    simpa using h
  rw [← coe_list, number_eq, Supp.S.list, ite_eq_right (by norm_num), sum_disjSum, sum_empty, add_zero, planes_three,
    sum_image pl_injOn]
  simp only [holds_cast]
  rw [hT, sum_union (by decide), sum_union (by decide), sum_image (inj _ _), sum_image (inj _ _),
    sum_image (inj _ _), ties, add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (key _ _) <;> congr

end FiniteMath.Boundary.Expansion.SuppMore.Example
end
