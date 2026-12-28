module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.MoreCount
public import Review.BinaryProductProof.MoreLength

@[expose] public section

/-! # The labelled count in closed form, and the largest product for every deletion length

Reduced sign matrices of rank `h + 1`, with more columns than the rank and at least as many
rows as columns. Labels are retained: signs and permutations give different matrices when
they change an entry. The definitions are those of the comparisons `ProductCounts` and
`ProductDeletion`. -/

noncomputable section
namespace FiniteMath.Verification.ProductFurther

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def Admissible (M : Matrix I J ℝ) (h : ℕ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧
  M.rank = h+1 ∧ h+1 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I

open scoped Classical in
/-- The matrix without the rows in `E`. -/
def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

/-! ## The labelled count -/

def Drops (M : Matrix I J ℝ) (E : Finset I) := (remaining M E).rank < M.rank

def Minimal (M : Matrix I J ℝ) (E : Finset I) : Prop :=
  Drops M E ∧ ∀ F : Finset I, F ⊂ E → ¬ Drops M F

/-- Matrices on fixed labels with a minimal set of `e` rows whose deletion lowers the rank. -/
def family (X Y : Type) [Fintype X] [Fintype Y] (h e : ℕ) :=
  {M : Matrix X Y ℝ | Admissible M h ∧ ∃ E : Finset X, E.card = e ∧ Minimal M E}

/-- The product at the smallest width, `h + 2` columns and `3 * 2^(h-2)` rows. -/
def four (h : ℕ) := 3*(h+2)*2^(h-2)

/-- The product for `2h - t` columns and `2^(h-1) + 2^t` rows. -/
def pairs (h t : ℕ) := (2*h-t)*(2^(h-1)+2^t)

/-- The number of matrices on `a` row labels and `b` column labels. The quotient of
factorials is exact, and the last factor counts injections of `a - e` labels into
`2^(h-1)` positions. -/
theorem count (h e : ℕ) (hs : 5 ≤ h)
    (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (high : max (four h) (pairs h 2) < Fintype.card I * Fintype.card J)
    (low : 1 ≤ e) (small : e ≤ 2) (one : Fintype.card J = 2*h → e = 1) :
    (family I J h e).ncard =
      (Fintype.card I).choose e * ((Fintype.card J).factorial / (Fintype.card J - h).factorial) *
        2^(Fintype.card I + h - 1) * (2^(h-1) : ℕ).descFactorial (Fintype.card I - e) := by
  have hi : SignProjection.Spectrum.cutoff h 2 < Fintype.card I * Fintype.card J := by
    refine lt_of_eq_of_lt ?_ high
    exact SignProjection.Length.limit_eq h 2
  have eq : family I J h e = SignProjection.Spectrum.family I J h e := by
    ext M
    constructor
    · rintro ⟨⟨sg,hr,hc,r,s,t⟩,m⟩
      exact ⟨⟨hs,sg,hr,hc,r,s,t,hi⟩,m⟩
    · rintro ⟨⟨_,sg,hr,hc,r,s,t,_⟩,m⟩
      exact ⟨⟨sg,hr,hc,r,s,t⟩,m⟩
  rw [eq]
  exact SignProjection.Spectrum.closed_count hs cols hi low small one

#print axioms count

/-! ## Deletions -/

/-- Deleting fewer than `l` rows never lowers the rank. -/
def Preserve (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → (remaining M E).rank = M.rank

/-- Two columns agree up to sign off the rows in `E`. -/
def Same (M : Matrix I J ℝ) (E : Finset I) (j k : J) : Prop :=
  ∃ b : Bool, ∀ i, i ∉ E → M i j = if b then -M i k else M i k

/-- Deleting fewer than `l` rows never makes two columns equal up to sign. -/
def Separate (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → ∀ j k, k ≠ j → ¬ Same M E j k

/-- The products of the two sizes under either requirement. -/
def products (h l : ℕ) (weaker : Bool) : Set ℕ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix X Y ℝ),
    Admissible M h ∧ (if weaker then Separate M l else Preserve M l) ∧
    p = Fintype.card X * Fintype.card Y}

open scoped Classical in
omit [Fintype J] in
private theorem same_iff (M : Matrix I J ℝ) (E : Finset I) (j k : J) : Same M E j k ↔
    SignProjection.Labels.Same (SignProjection.Spectrum.remaining M E).transpose j k := by
  refine exists_congr fun b => ⟨fun h i => ?_, fun h i hi => ?_⟩
  · have := h i.val (Finset.mem_compl.1 i.property)
    cases b <;> exact this
  · have := h ⟨i, Finset.mem_compl.2 hi⟩
    cases b <;> exact this

/-- The first requirement implies the second. -/
theorem weaker (M : Matrix I J ℝ) (l : ℕ) (cols : Distinct M.col) (safe : Preserve M l) :
    Separate M l := by
  exact fun E he j k ne same => SignProjection.Length.of_survival cols safe E he j k ne
    ((same_iff M E j k).1 same)

#print axioms weaker

private theorem products_eq (h l : ℕ) (weaker : Bool) : products h l weaker =
    if weaker then SignProjection.Length.pairProducts (h+1) l
    else SignProjection.products (h+1) l := by
  ext p
  cases weaker
  · constructor
    · rintro ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,safe,size⟩
      exact ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,safe,size⟩
    · rintro ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,safe,size⟩
      exact ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,safe,size⟩
  · constructor
    · rintro ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,safe,size⟩
      exact ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,
        fun E he j k ne same => safe E he j k ne ((same_iff M E j k).2 same),size⟩
    · rintro ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,safe,size⟩
      exact ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,
        fun E he j k ne same => safe E he j k ne ((same_iff M E j k).1 same),size⟩

/-- Tables exist exactly up to length `2^(h-2)`. The largest product is the larger one of
`four h` and `pairs h t`, where `t` is the least number with `l ≤ 2^t`. This includes `l = 1`,
where nothing is deleted. -/
theorem deletion (h l : ℕ) (hs : 5 ≤ h) (pos : 1 ≤ l) (weaker : Bool) :
    ((products h l weaker).Nonempty ↔ l ≤ 2^(h-2)) ∧
    (l ≤ 2^(h-2) →
      IsGreatest (products h l weaker) (max (four h) (pairs h (Nat.clog 2 l)))) := by
  have q : products h l weaker = if weaker then SignProjection.Length.pairProducts (h+1) l
      else SignProjection.products (h+1) l := products_eq h l weaker
  have a := SignProjection.Length.exists_iff hs pos
  have b := SignProjection.Length.greatest hs pos
  rw [q]
  cases weaker
  · exact ⟨a.1, fun le => (b le).1⟩
  · exact ⟨a.2, fun le => (b le).2⟩

#print axioms deletion

/-- The difference of the two candidates, and which one is larger. -/
theorem crossover (h t : ℕ) (hs : 5 ≤ h) (room : t+2 ≤ h) :
    (pairs h t : ℤ) - four h = ((h : ℤ)-2*t-6)*2^(h-2) + (2*h-t)*2^t ∧
    four h < pairs h 0 ∧ pairs h (h-2) = four h ∧
    (1 ≤ t → (four h < pairs h t ↔ 2*t+6 ≤ h)) := by
  exact ⟨SignProjection.Length.difference hs room, SignProjection.Length.zero_wins hs,
    SignProjection.Length.last_equal hs, fun pos => SignProjection.Length.crosses hs pos room⟩

#print axioms crossover

/-- Some values. An entry `(h, l, p)` says that `p` is the largest product at rank `h + 1`
when any `l - 1` rows can be lost. -/
theorem table (weaker : Bool) :
    ∀ p ∈ [(5,1,170), (5,2,168), (5,4,168), (5,8,168),
           (8,1,2064), (8,2,1950), (8,4,1920), (8,8,1920),
           (10,1,10260), (10,2,9766), (10,4,9288), (10,8,9216),
           (12,1,49176), (12,2,47150), (12,4,45144), (12,8,43176)],
      IsGreatest (products p.1 p.2.1 weaker) p.2.2 := by
  have key : ∀ h l p, 5 ≤ h → 1 ≤ l → l ≤ 2^(h-2) → max (four h) (pairs h (Nat.clog 2 l)) = p →
      IsGreatest (products h l weaker) p := by
    rintro h l _ hs pos le rfl
    exact (deletion h l hs pos weaker).2 le
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact key _ _ _ (by decide) (by decide) (by decide) (by decide)

#print axioms table

end FiniteMath.Verification.ProductFurther
