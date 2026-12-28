module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ProductReconstructionProof.Final

@[expose] public section

/-! # Recovering a graph and an integer basis from the entries of a table

The first program finds a threshold graph from its table of cliques and stable sets, when the
rows and columns are given in any order and with any signs. It looks for two columns that
differ up to sign in just one row, and any choice of this row works. The second program finds a
triangle in a zero-one table at a maximal pair, and then integer coefficients for all columns.
Any column with half its entries zero works, if the other columns stay distinct on the rows of
these zeros. Tables have Boolean entries. The entry `true` stands for the sign `-1`, and for the
number one in a zero-one table. -/

noncomputable section
namespace FiniteMath.Verification.ProductReconstruction

open Set

/-! ## Tables of graphs -/

section Graphs
variable {α β V : Type}

/-- The vertices can be added in the order `e` such that each one is adjacent to all earlier
ones or to none of them. -/
def Threshold {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∃ (e : Fin m ≃ Fin m) (U : Set (Fin m)), ∀ i j, e i < e j → (G.Adj i j ↔ e j ∈ U)

/-- On the rows `X` and columns `Y`, the table is that of the cliques `C` and the stable sets `D`
inside `S`, with the sign `1 - 2 |C ∩ D|`, up to the signs `r` and `c` of rows and columns. The
empty set belongs to both families. -/
def IsTable [DecidableEq V] (T : α → β → Bool) (X : Finset α) (Y : Finset β) (G : SimpleGraph V)
    (S : Finset V) (C : α → Finset V) (D : β → Finset V) (r : α → Bool) (c : β → Bool) : Prop :=
  BijOn C X {K | K ⊆ S ∧ G.IsClique ↑K} ∧ BijOn D Y {I | I ⊆ S ∧ G.IsIndepSet ↑I} ∧
    ∀ x ∈ X, ∀ y ∈ Y, T x y = (r x ^^ c y ^^ decide ((C x ∩ D y).Nonempty))

/-- The columns `y` and `y'` agree up to sign on the rows in `X`. -/
def Same (T : α → β → Bool) (X : Finset α) (y y' : β) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, (T x y ^^ T x y') = (T x' y ^^ T x' y')

instance (T : α → β → Bool) (X : Finset α) (y y' : β) : Decidable (Same T X y y') :=
  inferInstanceAs (Decidable (∀ x ∈ X, ∀ x' ∈ X, (T x y ^^ T x y') = (T x' y ^^ T x' y')))

variable {T : α → β → Bool} {X : Finset α} {Y : Finset β} {G : SimpleGraph V} {S : Finset V}
  {C : α → Finset V} {D : β → Finset V} {r : α → Bool} {c : β → Bool}

private theorem labels [DecidableEq V] (h : IsTable T X Y G S C D r c) :
    SignProjection.Reconstruct.Labels T X Y G S C D r c := by
  obtain ⟨a, b, v⟩ := h
  refine ⟨?_, ?_, fun x hx y hy => ?_⟩
  · convert a using 1
    ext K; simp [SignProjection.Front.mem_cliqueSets]
  · convert b using 1
    ext K; simp [SignProjection.Front.mem_cliqueSets, SimpleGraph.isClique_compl]
  · rw [v x hx y hy]
    congr!

private theorem table [DecidableEq V] (h : SignProjection.Reconstruct.Labels T X Y G S C D r c) :
    IsTable T X Y G S C D r c := by
  obtain ⟨a, b, v⟩ := h
  refine ⟨?_, ?_, fun x hx y hy => ?_⟩
  · convert a using 1
    ext K; simp [SignProjection.Front.mem_cliqueSets]
  · convert b using 1
    ext K; simp [SignProjection.Front.mem_cliqueSets, SimpleGraph.isClique_compl]
  · rw [v x hx y hy]
    congr!

/-- The table determines a threshold graph up to isomorphism. -/
theorem recognize {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    {C : α → Finset (Fin m)} {D : β → Finset (Fin m)} {r : α → Bool} {c : β → Bool}
    {C' : α → Finset (Fin n)} {D' : β → Finset (Fin n)} {r' : α → Bool} {c' : β → Bool}
    (hG : Threshold G) (hH : Threshold H) (h : IsTable T X Y G Finset.univ C D r c)
    (h' : IsTable T X Y H Finset.univ C' D' r' c') : Nonempty (G ≃g H) := by
  have t {k : ℕ} {K : SimpleGraph (Fin k)} (h : Threshold K) :
      SignProjection.Front.Threshold K := by
    unfold SignProjection.Front.Threshold
    rw [Fintype.card_fin]; exact h
  exact (labels h).recognize (t hG) (t hH) (labels h')

/-- Two columns that differ up to sign in the row `x` alone. Either the row belongs to an
isolated vertex, the only one in which the two stable sets differ. Or it is the row of the empty
set, there are no edges, and the two stable sets are complementary. This holds for all graphs. -/
theorem exceptional [DecidableEq V] [DecidableEq α] (h : IsTable T X Y G S C D r c) {x : α}
    (hx : x ∈ X) {y y' : β} (hy : y ∈ Y) (hy' : y' ∈ Y) (s : Same T (X.erase x) y y')
    (n : ¬ Same T X y y') :
    (∃ v ∈ S, C x = {v} ∧ (∀ w ∈ S, ¬ G.Adj v w) ∧ ∀ w ∈ S, (¬ (w ∈ D y ↔ w ∈ D y') ↔ w = v)) ∨
    (C x = ∅ ∧ S.Nonempty ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
      ∀ w ∈ S, ¬ (w ∈ D y ↔ w ∈ D y')) := by
  exact (labels h).exceptional hx (fun a => Finset.mem_erase) hy hy' s n

end Graphs

/-! ## The program for the graph -/

section Program
variable {α β V : Type}
variable [LinearOrder α] [LinearOrder β]

/-- The rows such that two columns differ up to sign in this row alone. -/
def apexes (T : α → β → Bool) (X : Finset α) (Y : Finset β) : Finset α :=
  X.filter fun x => ∃ y ∈ Y, ∃ y' ∈ Y, Same T (X.erase x) y y' ∧ ¬ Same T X y y'

/-- The first one of the columns that agree with `y` up to sign. -/
def first (T : α → β → Bool) (X : Finset α) (Y : Finset β) (y : β) : β :=
  if h : (Y.filter fun y' => Same T X y' y).Nonempty then
    (Y.filter fun y' => Same T X y' y).min' h else y

/-- Whether the column has the other sign. -/
def turned (T : α → β → Bool) (X : Finset α) (Y : Finset β) (y : β) : Bool :=
  decide (∃ x ∈ X, T x y ≠ T x (first T X Y y))

/-- The output: a word, a set for each row, a set for each column, and the signs of rows and
columns. -/
abbrev Model (α β : Type) := List Bool × (α → Finset ℕ) × (β → Finset ℕ) × (α → Bool) × (β → Bool)

/-- The model for the transposed table. -/
def Model.swap (M : Model α β) : Model β α :=
  (M.1.map not, M.2.2.1, M.2.1, M.2.2.2.2, M.2.2.2.1)

/-- Put back the row `x` and all columns, with a new isolated vertex. -/
def extend (T : α → β → Bool) (X : Finset α) (Y : Finset β) (x : α) (M : Model α β) :
    Model α β :=
  let c : β → Bool := fun y => turned T X Y y ^^ M.2.2.2.2 (first T X Y y)
  (M.1 ++ [false], Function.update M.2.1 x {M.1.length},
    fun y => if (T x y ^^ c y) = true then insert M.1.length (M.2.2.1 (first T X Y y))
      else M.2.2.1 (first T X Y y),
    Function.update M.2.2.2.1 x false, c)

end Program

/-- Find a row, delete it, keep the first column of each class, and go on. If there is no such
row, exchange rows and columns. -/
def recover : ℕ → {α β : Type} → [LinearOrder α] → [LinearOrder β] → (α → β → Bool) →
    Finset α → Finset β → Option (Model α β)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, _, _, _, _, T, X, Y =>
    if X.card = 1 ∧ Y.card = 1 then
      some ([], fun _ => ∅, fun _ => ∅, fun x => decide (∃ y ∈ Y, T x y = true), fun _ => false)
    else if h : (apexes T X Y).Nonempty then
      let x := (apexes T X Y).min' h
      let X' := X.erase x
      (recover n T X' (Y.image (first T X' Y))).map (extend T X' Y x)
    else if h : (apexes (fun y x => T x y) Y X).Nonempty then
      let y := (apexes (fun y x => T x y) Y X).min' h
      let Y' := Y.erase y
      ((recover n (fun y x => T x y) Y' (X.image (first (fun y x => T x y) Y' X))).map
        (extend (fun y x => T x y) Y' X y)).map Model.swap
    else none

/-- The graph of a word on the vertices `0, 1, …`. The later one of two vertices decides whether
they are joined, and the letter `true` joins it to all earlier ones. -/
def graph (w : List Bool) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ w[max i j]? = some true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Correct
variable {α β V : Type} [LinearOrder α] [LinearOrder β] [DecidableEq V] {T : α → β → Bool}
  {X : Finset α} {Y : Finset β} {G : SimpleGraph V} {S : Finset V}
  {C : α → Finset V} {D : β → Finset V} {r : α → Bool} {c : β → Bool}

/-- Any row that the test finds can be deleted. With one column from each class, what remains is
the table of the graph without an isolated vertex. Every class has two columns. -/
theorem any_choice (h : IsTable T X Y G S C D r c) {x : α} (hx : x ∈ apexes T X Y) :
    ∃ v ∈ S, (∀ w ∈ S, ¬ G.Adj v w) ∧
      Y.card = 2 * (Y.image (first T (X.erase x) Y)).card ∧
      ∃ C' D' r' c',
        IsTable T (X.erase x) (Y.image (first T (X.erase x) Y)) G (S.erase v) C' D' r' c' := by
  obtain ⟨v, hv, iso, S', hS, C', D', r', c', l, d⟩ :=
    SignProjection.Reconstruct.any_choice (labels h) hx
  obtain rfl : S' = S.erase v := by ext w; rw [hS, Finset.mem_erase]
  exact ⟨v, hv, iso, d, C', D', r', c', table l⟩

/-- For a threshold graph with at least one vertex the test finds a row or a column. -/
theorem some_choice {m : ℕ} {G : SimpleGraph (Fin m)} {S : Finset (Fin m)}
    {C : α → Finset (Fin m)} {D : β → Finset (Fin m)} (hG : Threshold G) (hS : S.Nonempty)
    (h : IsTable T X Y G S C D r c) :
    (apexes T X Y).Nonempty ∨ (apexes (fun y x => T x y) Y X).Nonempty := by
  have t : SignProjection.Front.Threshold G := by
    unfold SignProjection.Front.Threshold
    rw [Fintype.card_fin]; exact hG
  obtain ⟨v, hv, k | k⟩ := SignProjection.Reconstruct.Threshold.peel t S S subset_rfl hS
  · exact .inl (SignProjection.Reconstruct.some_choice (labels h) hv k)
  · exact .inr (SignProjection.Reconstruct.some_choice (labels h).transpose hv
      fun w hw z => z.2 (k w hw z.1.symm))

private theorem recover_eq : ∀ (n : ℕ) {α β : Type} [LinearOrder α] [LinearOrder β]
    (T : α → β → Bool) (X : Finset α) (Y : Finset β),
    recover n T X Y = SignProjection.Reconstruct.recover n T X Y
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, T, X, Y => by
    simp only [recover, SignProjection.Reconstruct.recover, recover_eq n]
    rfl

/-- The program finds a word for the graph, and labels and signs that give every entry. -/
theorem reconstruct {m : ℕ} {G : SimpleGraph (Fin m)} {C : α → Finset (Fin m)}
    {D : β → Finset (Fin m)} (hG : Threshold G) (h : IsTable T X Y G Finset.univ C D r c) :
    ∃ w C' D' r' c', recover (X.card + Y.card) T X Y = some (w, C', D', r', c') ∧
      w.length = m ∧ IsTable T X Y (graph w) (Finset.range m) C' D' r' c' ∧
      Nonempty (G ≃g (graph w).comap (Fin.val : Fin m → ℕ)) := by
  have t : SignProjection.Front.Threshold G := by
    unfold SignProjection.Front.Threshold
    rw [Fintype.card_fin]; exact hG
  obtain ⟨M, eq, len, g, ⟨i⟩⟩ := SignProjection.Reconstruct.reconstruct t (labels h)
  refine ⟨M.1, M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2, by rw [recover_eq]; exact eq, len, ?_, ?_⟩
  · have := table g
    rwa [len] at this
  · have e : (graph M.1).comap (Fin.val : Fin m → ℕ) =
        SignProjection.Front.placed (SignProjection.Quota.places M.1) m := by
      ext a b
      rw [SignProjection.Quota.placed_numbers]; rfl
    rw [e]; exact ⟨i⟩

/-! ## Maximal pairs -/

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- The zero-one matrix on the rows `X` and columns `Y`. -/
def matrix (T : α → β → Bool) (X : Finset α) (Y : Finset β) :
    Matrix {x // x ∈ X} {y // y ∈ Y} ℝ := fun x y => if T x.val y.val = true then 1 else 0

/-- A zero-one table of rank `m` with distinct rows and columns and with sizes in `F_m`. -/
def Extremal (T : α → β → Bool) (X : Finset α) (Y : Finset β) (m : ℕ) : Prop :=
  Function.Injective (matrix T X Y).row ∧ Function.Injective (matrix T X Y).col ∧
    (matrix T X Y).rank = m ∧ (X.card, Y.card) ∈ front m

private theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

omit [LinearOrder α] [LinearOrder β] in
private theorem extreme {m : ℕ} (h : Extremal T X Y m) :
    SignProjection.Front.Parity.Extreme (SignProjection.Reconstruct.matrix T X Y) m := by
  obtain ⟨a, b, r, p⟩ := h
  refine ⟨fun x y => ?_, a, b, r, ?_⟩
  · unfold SignProjection.Reconstruct.matrix; split_ifs <;> simp
  · rw [Fintype.card_coe, Fintype.card_coe, ← front_same]; exact p

omit [LinearOrder α] [LinearOrder β] in
private theorem extremal {m : ℕ}
    (h : SignProjection.Front.Parity.Extreme (SignProjection.Reconstruct.matrix T X Y) m) :
    Extremal T X Y m := by
  refine ⟨h.rows, h.cols, h.rank, ?_⟩
  have := h.pair
  rwa [Fintype.card_coe, Fintype.card_coe, ← front_same] at this

/-- So the program recovers every such table. -/
theorem reconstruct_extremal {m : ℕ} (h : Extremal T X Y m) :
    ∃ w C' D' r' c', recover (X.card + Y.card) T X Y = some (w, C', D', r', c') ∧
      w.length = m ∧ IsTable T X Y (graph w) (Finset.range m) C' D' r' c' := by
  obtain ⟨G, t, C, D, r, c, l⟩ := SignProjection.Reconstruct.extreme_labels (extreme h)
  obtain ⟨M, eq, len, g, -⟩ := SignProjection.Reconstruct.reconstruct t l
  refine ⟨M.1, M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2, by rw [recover_eq]; exact eq, len, ?_⟩
  have := table g
  rwa [len] at this

/-! ## The program for the basis -/

/-- The columns with half of their entries zero such that the other columns are distinct on
these rows. -/
def cuts (T : α → β → Bool) (X : Finset α) (Y : Finset β) : Finset β :=
  Y.filter fun y => 2 * (X.filter fun x => T x y = false).card = X.card ∧
    ∀ y' ∈ Y.erase y, ∀ y'' ∈ Y.erase y,
      (∀ x ∈ X.filter (fun x => T x y = false), T x y' = T x y'') → y' = y''

end Correct

/-- Pairs of a row and a column that form a triangle. A cut deletes its column and the rows with
a one, and gives the first pair. If there is no cut, exchange rows and columns. -/
def triangle : ℕ → {α β : Type} → [LinearOrder α] → [LinearOrder β] → (α → β → Bool) →
    Finset α → Finset β → Option (List (α × β))
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, _, _, _, _, T, X, Y =>
    if X.card = 1 ∧ Y.card = 1 then some []
    else if h : (cuts T X Y).Nonempty then
      let y := (cuts T X Y).min' h
      if h' : (X.filter fun x => T x y = true).Nonempty then
        (triangle n T (X.filter fun x => T x y = false) (Y.erase y)).map
          fun l => ((X.filter fun x => T x y = true).min' h', y) :: l
      else none
    else if h : (cuts (fun y x => T x y) Y X).Nonempty then
      let x := (cuts (fun y x => T x y) Y X).min' h
      if h' : (Y.filter fun y => T x y = true).Nonempty then
        (triangle n (fun y x => T x y) (Y.filter fun y => T x y = false) (X.erase x)).map
          fun l => ((((Y.filter fun y => T x y = true).min' h', x) :: l).map Prod.swap).reverse
      else none
    else none

def digit (b : Bool) : ℤ := if b = true then 1 else 0

/-- The coefficients of all columns in the chosen ones, from the last row up. -/
def coefficients {α β : Type} (T : α → β → Bool) : List (α × β) → List (β × (β → ℤ))
  | [] => []
  | p :: l => (p.2, fun j => digit (T p.1 j) -
      ((coefficients T l).map fun q => digit (T p.1 q.1) * q.2 j).sum) :: coefficients T l

section Basis
variable {α β : Type} [LinearOrder α] [LinearOrder β] {T : α → β → Bool} {X : Finset α}
  {Y : Finset β} {m : ℕ}

/-- Every cut leads to a table of the same kind for the next smaller rank. -/
theorem any_cut (h : Extremal T X Y m) {y : β} (hy : y ∈ cuts T X Y) : ∃ k, m = k + 1 ∧
    Extremal T (X.filter fun x => T x y = false) (Y.erase y) k := by
  obtain ⟨-, k, e, x⟩ := SignProjection.Reconstruct.any_cut (extreme h) hy
  exact ⟨k, e, extremal x⟩

/-- One of the two sides has a cut. -/
theorem some_cut (h : Extremal T X Y m) (pos : 0 < m) :
    (cuts T X Y).Nonempty ∨ (cuts (fun y x => T x y) Y X).Nonempty := by
  exact SignProjection.Reconstruct.some_cut (extreme h) pos

private theorem triangle_eq : ∀ (n : ℕ) {α β : Type} [LinearOrder α] [LinearOrder β]
    (T : α → β → Bool) (X : Finset α) (Y : Finset β),
    triangle n T X Y = SignProjection.Reconstruct.triangle n T X Y
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, T, X, Y => by
    simp only [triangle, SignProjection.Reconstruct.triangle, triangle_eq n]
    rfl

omit [LinearOrder α] [LinearOrder β] in
private theorem coefficients_eq : ∀ l : List (α × β),
    coefficients T l = SignProjection.Reconstruct.coefficients T l
  | [] => rfl
  | p :: l => by
    rw [coefficients, SignProjection.Reconstruct.coefficients, coefficients_eq l]; rfl

/-- The program finds `m` rows and `m` columns that form a unit triangular matrix. All columns of
the table are combinations of the chosen ones, with the integer coefficients that back
substitution gives. -/
theorem basis (h : Extremal T X Y m) : ∃ l, triangle (X.card + Y.card) T X Y = some l ∧
    l.length = m ∧ (∀ p ∈ l, p.1 ∈ X ∧ p.2 ∈ Y ∧ T p.1 p.2 = true) ∧
    l.Pairwise (fun p q => T q.1 p.2 = false) ∧
    ∀ x ∈ X, ∀ j ∈ Y, digit (T x j) =
      ((coefficients T l).map fun q => digit (T x q.1) * q.2 j).sum := by
  have e := extreme h
  obtain ⟨l, eq, t⟩ := SignProjection.Reconstruct.triangle_correct (X.card + Y.card) e
    (SignProjection.Reconstruct.extreme_lt e)
  refine ⟨l, by rw [triangle_eq]; exact eq, t.length, t.mem, t.low, fun x hx j hj => ?_⟩
  rw [coefficients_eq]
  exact SignProjection.Reconstruct.factorization e t x hx j hj

end Basis
end FiniteMath.Verification.ProductReconstruction
