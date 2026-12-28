module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Counts of formulas over the co-clones of Post's lattice

For a clone `C` of operations on `{0,1}`, here `ZMod 2`, the language `Inv C` consists of all
relations that every operation of `C` preserves. Its counts above each density are sums of
boundedly many powers of two, or polynomially many, exactly when `C` contains the majority
operation or `x + y + z`. Every other clone lies in one of five clones. This is Post's classification
in the form that the proof uses. It is stated as `PostCase`, and `post_case` proves it. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones

open Finset Filter Real Matrix
open scoped Classical

/-- A relation of arity `r ≥ 1`: a set of assignments of `r` variables with values in `ZMod 2`. -/
structure Relation where
  arity : ℕ
  one_le : 1 ≤ arity
  tuples : Set (Fin arity → ZMod 2)

/-- A formula on the variables `0, …, k-1`. Constraint `j` applies the relation `rel j` to the
variables `var j 0, var j 1, …`, which need not be distinct. -/
structure Formula (k : ℕ) where
  size : ℕ
  rel : Fin size → Relation
  var : ∀ j, Fin (rel j).arity → Fin k

/-- The solutions of a formula. -/
def Formula.solutions {k : ℕ} (φ : Formula k) : Finset (Fin k → ZMod 2) :=
  univ.filter fun x => ∀ j, (fun i => x (φ.var j i)) ∈ (φ.rel j).tuples

/-- `N_L(k)`: the counts of the formulas over `L` on `k` variables. -/
def counts (L : Set Relation) (k : ℕ) : Set ℕ :=
  {c | ∃ φ : Formula k, (∀ j, φ.rel j ∈ L) ∧ c = #φ.solutions}

/-- The minor of `R` for `p`: the `z` with `(z (p 0), z (p 1), …) ∈ R`. In `CA` the map `p` is
surjective, so that the minor identifies coordinates of `R`. -/
def minor (R : Relation) {s : ℕ} (p : Fin R.arity → Fin s) : Set (Fin s → ZMod 2) :=
  {z | z ∘ p ∈ R.tuples}

/-- The restriction `Q|_β` to the values `β` on the coordinates in `B`: the assignments `y` of the
free coordinates, those outside `B`, such that `Q` contains the tuple with `β` on `B` and `y`
elsewhere. -/
def restrict {s : ℕ} (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    Set ({i // i ∉ B} → ZMod 2) :=
  {y | (fun i => if h : i ∈ B then β ⟨i, h⟩ else y ⟨i, h⟩) ∈ Q}

/-- Affine over `𝔽₂`: the set of solutions of a system of linear equations over `ZMod 2`. An
inconsistent system gives the empty set, the empty system the full one. -/
def IsAffine {Y : Type} [Fintype Y] (A : Set (Y → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) Y (ZMod 2)) (c : Fin m → ZMod 2), A = {y | M *ᵥ y = c}

/-- (CA), conditional affineness: for every minor of a relation of `L` and every set `B` of its
coordinates that leaves at least two of them free, if the restriction to some values on `B` is
full, then the restriction to any values on `B` is affine. -/
def CA (L : Set Relation) : Prop :=
  ∀ R ∈ L, ∀ (s : ℕ) (p : Fin R.arity → Fin s), Function.Surjective p →
    ∀ B : Finset (Fin s), 2 ≤ s - #B →
      (∃ β, restrict (minor R p) B β = Set.univ) →
      ∀ β', IsAffine (restrict (minor R p) B β')

/-- `a` is a sum of at most `T` powers of two, repetitions allowed. -/
def IsPowerSum (T a : ℕ) : Prop :=
  ∃ E : List ℕ, E.length ≤ T ∧ a = (E.map (2 ^ ·)).sum

/-- `t = ⌊log_{4/3} (1/α)⌋`. -/
def steps (α : ℝ) : ℕ := ⌊logb (4/3) (1/α)⌋₊

/-- `𝒦₂`: the clauses with one or two literals, `{0,1}^r` without one assignment `ξ`, `r ≤ 2`. -/
def clauses2 : Set Relation :=
  {R | R.arity ≤ 2 ∧ ∃ ξ, R.tuples = {ξ}ᶜ}

/-- An operation of arity `m` on `{0,1}`. -/
abbrev Operation (m : ℕ) := (Fin m → ZMod 2) → ZMod 2

/-- `f` preserves `R`: applied coordinatewise to any `m` elements `t 0, …, t (m-1)` of `R`, it gives
an element of `R`. -/
def Preserves {m : ℕ} (f : Operation m) (R : Relation) : Prop :=
  ∀ t : Fin m → Fin R.arity → ZMod 2, (∀ i, t i ∈ R.tuples) → (fun j => f fun i => t i j) ∈ R.tuples

/-- A clone: a set of operations, given arity by arity, that contains the projections and is closed
under composition. Operations without arguments are allowed but not required: a clone of operations
of the arities `m ≥ 1` is the case `C 0 = ∅`. -/
structure IsClone (C : ∀ m, Set (Operation m)) : Prop where
  proj : ∀ m (i : Fin m), (fun x => x i) ∈ C m
  comp : ∀ {n m : ℕ} (f : Operation n) (g : Fin n → Operation m),
    f ∈ C n → (∀ i, g i ∈ C m) → (fun x => f fun i => g i x) ∈ C m

/-- `Inv(C)`: the language of all relations preserved by every operation of `C`. -/
def Inv (C : ∀ m, Set (Operation m)) : Set Relation :=
  {R | ∀ m, ∀ f ∈ C m, Preserves f R}

/-- The majority operation of three arguments. -/
def maj : Operation 3 := fun x => if x 0 = x 1 then x 0 else x 2

/-- The operation `x + y + z` modulo two. -/
def minority : Operation 3 := fun x => x 0 + x 1 + x 2

/-- The clause `x ∨ y ∨ z`. -/
def or3 : Relation := ⟨3, by norm_num, {x | x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1}⟩

/-- The clause `¬x ∨ ¬y ∨ ¬z`. -/
def nand3 : Relation := ⟨3, by norm_num, {x | x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0}⟩

/-- `S₀³`: the operations that preserve `x ∨ y ∨ z`. -/
def S03 : ∀ m, Set (Operation m) := fun _ => {f | Preserves f or3}

/-- `S₁³`: the operations that preserve `¬x ∨ ¬y ∨ ¬z`. -/
def S13 : ∀ m, Set (Operation m) := fun _ => {f | Preserves f nand3}

/-- `E`, the clone generated by `∧` and the constants: the constants and the conjunctions of a
nonempty set of arguments. -/
def cloneE : ∀ m, Set (Operation m) := fun m =>
  {f | (∃ c, ∀ x, f x = c) ∨ ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ x, f x = ∏ i ∈ S, x i}

/-- `V`, the clone generated by `∨` and the constants: the constants and the disjunctions of a
nonempty set of arguments. -/
def cloneV : ∀ m, Set (Operation m) := fun m =>
  {f | (∃ c, ∀ x, f x = c) ∨ ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ x, f x = 1 + ∏ i ∈ S, (1 + x i)}

/-- `N`, the clone generated by `¬` and the constants: the constants, the projections and their
negations. -/
def cloneN : ∀ m, Set (Operation m) := fun m =>
  {f | (∃ c, ∀ x, f x = c) ∨ ∃ i : Fin m, (∀ x, f x = x i) ∨ ∀ x, f x = x i + 1}

/-- `C` lies, in every positive arity, in one of the five clones `S₀³`, `S₁³`, `E`, `V` and `N`. -/
def InFive (C : ∀ m, Set (Operation m)) : Prop :=
  (∀ m, 1 ≤ m → C m ⊆ S03 m) ∨ (∀ m, 1 ≤ m → C m ⊆ S13 m) ∨ (∀ m, 1 ≤ m → C m ⊆ cloneE m) ∨
  (∀ m, 1 ≤ m → C m ⊆ cloneV m) ∨ (∀ m, 1 ≤ m → C m ⊆ cloneN m)

/-- Post's classification of the clones on `{0,1}`, in the form that the proof of Corollary 11.7 uses:
a clone that contains neither `maj` nor `x + y + z` lies in one of the five clones. E. L. Post, The
two-valued iterative systems of mathematical logic, Annals of Mathematics Studies 5, 1941, determined
all clones. The paper reads this form off the list of them in E. Böhler, N. Creignou, S. Reith and
H. Vollmer, Playing with Boolean blocks, part I: Post's lattice with applications to complexity theory,
ACM SIGACT News 34 (4), 2003, 38-52, Figures 1 and 2. -/
def PostCase : Prop :=
  ∀ C : ∀ m, Set (Operation m), IsClone C → maj ∉ C 3 → minority ∉ C 3 → InFive C

/-- Post's classification, in the form of `PostCase`. -/
theorem post_case : PostCase := by
  sorry

/-- Corollary 11.7, first item: if `C` contains `x + y + z`, every count of `Inv C` is zero or a
power of two. -/
theorem xor_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : minority ∈ C 3) (k : ℕ) :
    ∀ q ∈ counts (Inv C) k, q = 0 ∨ ∃ e : ℕ, q = 2^e := by
  sorry

/-- Corollary 11.7, second item: if `C` contains `maj`, every count of `Inv C` on `k` variables is a
count of `𝒦₂` on `k` variables, each count at least `α 2^k` is a sum of at most `4^t` powers of two,
and for `2^(-d-1) < α ≤ 2^(-d)` there are `O(k^(2^d-1))` such counts. -/
theorem maj_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : maj ∈ C 3) :
    (∀ k, counts (Inv C) k ⊆ counts clauses2 k) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q →
      IsPowerSum (4^steps α) q) ∧
    ∀ (d : ℕ) (α : ℝ), 1 < α * 2^(d+1) → α * 2^d ≤ 1 →
      ∃ K : ℕ, ∀ᶠ k in atTop, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^(2^d-1) := by
  sorry

/-- A step of Corollary 11.7, third item, the part after Post's classification: if `C` lies in one of
the five clones, `Inv C` contains a relation of arity at most four without (CA), and for some
`b ∈ {1,2}` the counts on `k + b` variables in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem five_case (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : InFive C) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  sorry

/-- Corollary 11.7, third item: if `C` contains neither `maj` nor `x + y + z`, then `Inv C` contains a
relation of arity at most four without (CA), and for some `b ∈ {1,2}` the counts on `k + b` variables
in `[2^k, 2^(k+b)]` outgrow every power of `k`. -/
theorem other_case (C : ∀ m, Set (Operation m)) (hC : IsClone C)
    (h₁ : maj ∉ C 3) (h₂ : minority ∉ C 3) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  sorry

/-- A step of Corollary 11.7, last sentence, the direction from the operations to the bounds: if `C`
contains `maj` or `x + y + z`, the counts of `Inv C` above each density are sums of boundedly many
powers of two, and they are polynomially many. -/
theorem coclones_of_mem (C : ∀ m, Set (Operation m)) (hC : IsClone C)
    (h : maj ∈ C 3 ∨ minority ∈ C 3) :
    (∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q → IsPowerSum T q) ∧
    ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e := by
  sorry

/-- Corollary 11.7, last sentence: the counts of `Inv C` above each density are sums of boundedly many
powers of two, or polynomially many, exactly when `C` contains `maj` or `x + y + z`. -/
theorem coclones (C : ∀ m, Set (Operation m)) (hC : IsClone C) :
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k,
      α * 2^k ≤ q → IsPowerSum T q) ∧
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k,
      {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e) := by
  sorry

end FiniteMath.Verification.CubeSectionCoclones
