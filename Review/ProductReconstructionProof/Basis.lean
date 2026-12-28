module

public import Review.BinaryProductProof.FrontParityIntegral
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # The program that finds a triangle and an integer basis -/

namespace SignProjection.Reconstruct

open Set SignProjection.Front SignProjection.Front.Parity

section Definitions
variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- The columns with half of their entries zero such that the other columns are distinct on
these rows. -/
def cuts (T : α → β → Bool) (X : Finset α) (Y : Finset β) : Finset β :=
  Y.filter fun y => 2 * (X.filter fun x => T x y = false).card = X.card ∧
    ∀ y' ∈ Y.erase y, ∀ y'' ∈ Y.erase y,
      (∀ x ∈ X.filter (fun x => T x y = false), T x y' = T x y'') → y' = y''

end Definitions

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

/-- A triangle: ones on the diagonal, and zeros in the later rows of each column. -/
structure Triangle {α β : Type} (T : α → β → Bool) (X : Finset α) (Y : Finset β) (m : ℕ)
    (l : List (α × β)) : Prop where
  length : l.length = m
  mem : ∀ p ∈ l, p.1 ∈ X ∧ p.2 ∈ Y ∧ T p.1 p.2 = true
  low : l.Pairwise fun p q => T q.1 p.2 = false

theorem Triangle.transpose {α β : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β} {m : ℕ}
    {l : List (β × α)} (t : Triangle (fun y x => T x y) Y X m l) :
    Triangle T X Y m (l.map Prod.swap).reverse := by
  refine ⟨by simpa using t.length, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    obtain ⟨a, b, c⟩ := t.mem q hq
    exact ⟨b, a, c⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact t.low

variable {α β : Type} {T : α → β → Bool} {X : Finset α} {Y : Finset β} {m : ℕ}

/-- The zero-one matrix of a table. -/
noncomputable def matrix (T : α → β → Bool) (X : Finset α) (Y : Finset β) :
    Matrix {x // x ∈ X} {y // y ∈ Y} ℝ := fun x y => if T x.val y.val = true then 1 else 0

theorem matrix_transpose : matrix (fun y x => T x y) Y X = (matrix T X Y).transpose := rfl

theorem matrix_eq {x x' : {x // x ∈ X}} {y y' : {y // y ∈ Y}} :
    matrix T X Y x y = matrix T X Y x' y' ↔ T x.val y.val = T x'.val y'.val := by
  unfold matrix
  cases T x.val y.val <;> cases T x'.val y'.val <;> simp

theorem matrix_zero {x : {x // x ∈ X}} {y : {y // y ∈ Y}} :
    matrix T X Y x y = 0 ↔ T x.val y.val = false := by
  unfold matrix
  cases T x.val y.val <;> simp

theorem matrix_one {x : {x // x ∈ X}} {y : {y // y ∈ Y}} :
    matrix T X Y x y = 1 ↔ T x.val y.val = true := by
  unfold matrix
  cases T x.val y.val <;> simp

variable [LinearOrder α] [LinearOrder β]

theorem mem_cuts {y : β} : y ∈ cuts T X Y ↔ y ∈ Y ∧
    2 * (X.filter fun x => T x y = false).card = X.card ∧
      ∀ y' ∈ Y.erase y, ∀ y'' ∈ Y.erase y,
        (∀ x ∈ X.filter (fun x => T x y = false), T x y' = T x y'') → y' = y'' :=
  Finset.mem_filter

/-- Every cut works. -/
theorem any_cut (e : Extreme (matrix T X Y) m) {y : β} (hy : y ∈ cuts T X Y) :
    (X.filter fun x => T x y = true).Nonempty ∧ ∃ k, m = k + 1 ∧
      Extreme (matrix T (X.filter fun x => T x y = false) (Y.erase y)) k := by
  obtain ⟨mem, half, apart⟩ := mem_cuts.1 hy
  have pos : 0 < X.card := by
    obtain ⟨x, -⟩ := e.zeroes.1
    exact Finset.card_pos.2 ⟨x.val, x.property⟩
  have one : (X.filter fun x => T x y = true).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro none
    have : X.filter (fun x => T x y = false) = X := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      have := Finset.filter_eq_empty_iff.1 none hx
      simpa using this
    rw [this] at half
    omega
  refine ⟨one, ?_⟩
  obtain ⟨u, hu⟩ := one
  obtain ⟨uX, on_⟩ := Finset.mem_filter.1 hu
  set X' := X.filter fun x => T x y = false with hX'
  have subX : ∀ x ∈ X', x ∈ X := fun x hx => (Finset.mem_filter.1 hx).1
  have subY : ∀ z ∈ Y.erase y, z ∈ Y := fun z hz => Finset.mem_of_mem_erase hz
  let row : {x // x ∈ X'} → {x // x ∈ X} := fun x => ⟨x.val, subX x.val x.property⟩
  let col : {z // z ∈ Y.erase y} → {z // z ∈ Y} := fun z => ⟨z.val, subY z.val z.property⟩
  have off : ∀ x, matrix T X Y (row x) ⟨y, mem⟩ = 0 := fun x =>
    matrix_zero.2 (Finset.mem_filter.1 x.property).2
  have lt := rank_cut (M := matrix T X Y) row off (u := ⟨u, uX⟩) (matrix_one.2 on_)
  rw [e.rank] at lt
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨k, rfl, ?_⟩
  have bits (x z) : matrix T X' (Y.erase y) x z = 0 ∨ matrix T X' (Y.erase y) x z = 1 := by
    unfold matrix; split_ifs <;> simp
  have rows : Function.Injective (matrix T X' (Y.erase y)).row := by
    intro x x' h
    have : row x = row x' := by
      refine e.rows (funext fun z => ?_)
      by_cases k : z.val = y
      · have : z = ⟨y, mem⟩ := Subtype.ext k
        rw [this]
        exact (off x).trans (off x').symm
      · exact congrFun h ⟨z.val, Finset.mem_erase.2 ⟨k, z.property⟩⟩
    have q := congrArg Subtype.val this
    exact Subtype.ext q
  have cols : Function.Injective (matrix T X' (Y.erase y)).col := by
    intro z z' h
    refine Subtype.ext (apart z.val z.property z'.val z'.property fun x hx => ?_)
    exact matrix_eq.1 (congrFun h ⟨x, hx⟩)
  have rank : (matrix T X' (Y.erase y)).rank ≤ k :=
    le_trans (((matrix T X Y).submatrix row id).rank_submatrix_le id col) (Nat.le_of_lt_succ lt)
  have pair : (2 * Fintype.card {x // x ∈ X'}, Fintype.card {z // z ∈ Y.erase y} + 1) ∈
      front (k+1) := by
    have p := e.pair
    rw [Fintype.card_coe, Fintype.card_coe] at p ⊢
    rwa [half, Finset.card_erase_add_one mem]
  obtain ⟨same, frontier⟩ := parent (sizes _ bits rows cols) rank pair
  exact ⟨bits, rows, cols, same, frontier⟩

/-- One of the two sides has a cut. -/
theorem some_cut (e : Extreme (matrix T X Y) m) (pos : 0 < m) :
    (cuts T X Y).Nonempty ∨ (cuts (fun y x => T x y) Y X).Nonempty := by
  have step {α β : Type} [LinearOrder α] [LinearOrder β] {T : α → β → Bool} {X : Finset α}
      {Y : Finset β} (f : Frame (matrix T X Y) m) (h : Isolated f.H) :
      (cuts T X Y).Nonempty := by
    obtain ⟨i, iso⟩ := h
    obtain ⟨v, col, unit⟩ := f.unit i
    have zero (x : {x // x ∈ X}) : f.p i x = 0 ↔ T x.val v.val = false := by
      rw [col]
      change reduce (matrix T X Y) x v = 0 ↔ _
      rw [← matrix_zero (T := T) (X := X) (Y := Y) (x := x) (y := v)]
      rcases f.bits x v with k | k <;> simp [reduce, k]
    refine ⟨v.val, mem_cuts.2 ⟨v.property, ?_, fun y hy y' hy' s => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := f.half_card i iso
      rw [← h1, Fintype.card_coe] at h2
      rw [h2, ← Fintype.card_coe]
      congr 1
      refine Fintype.card_congr ⟨fun x => ⟨⟨x.val, (Finset.mem_filter.1 x.property).1⟩,
        (zero _).2 (Finset.mem_filter.1 x.property).2⟩,
        fun x => ⟨x.val.val, Finset.mem_filter.2 ⟨x.val.property, (zero _).1 x.property⟩⟩,
        fun x => rfl, fun x => rfl⟩
    · obtain ⟨n, my⟩ := Finset.mem_erase.1 hy
      obtain ⟨n', my'⟩ := Finset.mem_erase.1 hy'
      have := f.delete_col i iso unit (y := ⟨y, my⟩) (y' := ⟨y', my'⟩)
        (fun k => n (congrArg Subtype.val k)) (fun k => n' (congrArg Subtype.val k)) fun x =>
          matrix_eq.2 (s x.val.val (Finset.mem_filter.2 ⟨x.val.property, (zero _).1 x.property⟩))
      exact congrArg Subtype.val this
  obtain ⟨f⟩ := e.frame
  obtain ⟨g⟩ := e.transpose.frame
  exact (f.orient g pos).imp (step f) (step (T := fun y x => T x y) g)

theorem reach_pos {m a b : ℕ} (h : Reach m a b) : 1 ≤ a ∧ (m = 0 ∨ 2 ≤ a) := by
  induction h with
  | zero => exact ⟨le_rfl, .inl rfl⟩
  | double _ ih => exact ⟨by omega, .inr (by omega)⟩
  | succ _ ih => exact ⟨by omega, .inr (by omega)⟩

theorem size_one (e : Extreme (matrix T X Y) m) : X.card = 1 ∧ Y.card = 1 ↔ m = 0 := by
  have p := e.pair
  rw [Fintype.card_coe, Fintype.card_coe] at p
  constructor
  · rintro ⟨a, b⟩
    by_contra ne
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [a, b] at p
    have := (reach_pos (front_reach p)).2
    omega
  · rintro rfl
    have : (X.card, Y.card) = (1, 1) := p
    exact Prod.ext_iff.1 this

theorem Triangle.cons {y : β} (hy : y ∈ Y) {x : α} (hx : x ∈ X) (one : T x y = true)
    {l : List (α × β)} (t : Triangle T (X.filter fun x => T x y = false) (Y.erase y) m l) :
    Triangle T X Y (m+1) ((x, y) :: l) := by
  refine ⟨by simp [t.length], fun p hp => ?_, List.pairwise_cons.2 ⟨fun p hp => ?_, t.low⟩⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hx, hy, one⟩
    · obtain ⟨a, b, c⟩ := t.mem p hp
      exact ⟨(Finset.mem_filter.1 a).1, Finset.mem_of_mem_erase b, c⟩
  · exact (Finset.mem_filter.1 (t.mem p hp).1).2

/-- The program finds a triangle at every maximal pair. -/
theorem triangle_correct (n : ℕ) : ∀ {α β : Type} [LinearOrder α] [LinearOrder β]
    {T : α → β → Bool} {X : Finset α} {Y : Finset β} {m : ℕ}, Extreme (matrix T X Y) m → m < n →
    ∃ l, triangle n T X Y = some l ∧ Triangle T X Y m l := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro α β _ _ T X Y m e lt
    by_cases one : X.card = 1 ∧ Y.card = 1
    · obtain rfl := (size_one e).1 one
      exact ⟨[], by rw [triangle, if_pos one], rfl, by simp, by simp⟩
    · have pos : 0 < m := Nat.pos_of_ne_zero fun k => one ((size_one e).2 k)
      by_cases a : (cuts T X Y).Nonempty
      · obtain ⟨ne, k, rfl, e'⟩ := any_cut e (Finset.min'_mem _ a)
        obtain ⟨l, eq, t⟩ := ih e' (by omega)
        refine ⟨_, by rw [triangle, if_neg one, dif_pos a]; simp only [dif_pos ne, eq,
          Option.map_some]; rfl, ?_⟩
        obtain ⟨u, v⟩ := Finset.mem_filter.1 (Finset.min'_mem _ ne)
        exact Triangle.cons (mem_cuts.1 (Finset.min'_mem _ a)).1 u v t
      · have b := (some_cut e pos).resolve_left a
        obtain ⟨ne, k, rfl, e'⟩ := any_cut (T := fun y x => T x y) e.transpose (Finset.min'_mem _ b)
        obtain ⟨l, eq, t⟩ := ih e' (by omega)
        refine ⟨_, by rw [triangle, if_neg one, dif_neg a, dif_pos b]; simp only [dif_pos ne, eq,
          Option.map_some]; rfl, ?_⟩
        obtain ⟨u, v⟩ := Finset.mem_filter.1 (Finset.min'_mem _ ne)
        exact Triangle.transpose
          (Triangle.cons (T := fun y x => T x y) (mem_cuts.1 (Finset.min'_mem _ b)).1 u v t)

omit [LinearOrder α] [LinearOrder β] in
/-- The coefficients agree with any factorization. -/
theorem coefficients_eq {F : β → β → ℤ} (l : List (α × β)) (diag : ∀ p ∈ l, T p.1 p.2 = true)
    (fac : ∀ p t, (p :: t) <:+ l → ∀ j ∈ Y,
      digit (T p.1 j) = ((p :: t).map fun q => digit (T p.1 q.2) * F q.2 j).sum) :
    ∀ g : β → ℤ, ∀ j ∈ Y, ((coefficients T l).map fun q => g q.1 * q.2 j).sum =
      (l.map fun q => g q.2 * F q.2 j).sum := by
  induction l with
  | nil => intro g j _; rfl
  | cons p l ih =>
    intro g j hj
    have ih := ih (fun q hq => diag q (List.mem_cons_of_mem _ hq))
      fun q t h => fac q t (h.trans (List.suffix_cons _ _))
    have f := fac p l List.suffix_rfl j hj
    have d : digit (T p.1 p.2) = 1 := by rw [diag p List.mem_cons_self]; rfl
    rw [List.map_cons, List.sum_cons, d, one_mul] at f
    simp only [coefficients, List.map_cons, List.sum_cons]
    rw [ih g j hj, ih (fun y => digit (T p.1 y)) j hj, f]
    ring

omit [LinearOrder α] [LinearOrder β] in
/-- The columns of a triangle form an integer basis, with the computed coefficients. -/
theorem factorization (e : Extreme (matrix T X Y) m) {l : List (α × β)}
    (t : Triangle T X Y m l) : ∀ x ∈ X, ∀ j ∈ Y, digit (T x j) =
      ((coefficients T l).map fun q => digit (T x q.1) * q.2 j).sum := by
  obtain ⟨rfl, mem, low⟩ := t
  let A : Matrix {x // x ∈ X} {y // y ∈ Y} ℤ := fun x y => digit (T x.val y.val)
  have real : A.map (Int.castRingHom ℝ) = matrix T X Y := by
    ext x y
    change ((digit (T x.val y.val) : ℤ) : ℝ) = matrix T X Y x y
    unfold digit matrix
    split_ifs <;> simp
  let r : Fin l.length → {x // x ∈ X} := fun k => ⟨l[k].1, (mem _ (List.getElem_mem _)).1⟩
  let c : Fin l.length → {y // y ∈ Y} := fun k => ⟨l[k].2, (mem _ (List.getElem_mem _)).2.1⟩
  have diag : ∀ k : Fin l.length, T l[k].1 l[k].2 = true := fun k =>
    (mem _ (List.getElem_mem _)).2.2
  have below : ∀ i j : Fin l.length, j < i → T l[i].1 l[j].2 = false := fun i j lt =>
    List.pairwise_iff_getElem.1 low j.val i.val j.isLt i.isLt lt
  have det : (A.submatrix r c).det = 1 := by
    have tri : (A.submatrix r c).IsUpperTriangular := fun {i j} lt => by
      change digit (T l[i].1 l[j].2) = 0
      rw [below i j lt]; rfl
    rw [Matrix.det_of_isUpperTriangular tri]
    refine Finset.prod_eq_one fun i _ => ?_
    change digit (T l[i].1 l[i].2) = 1
    rw [diag i]; rfl
  obtain ⟨C, fac⟩ := integer_factor A (by rw [real]; exact e.rank) r c det
  have inj : Function.Injective fun k : Fin l.length => l[k].2 := by
    intro i j h
    by_contra ne
    have h : l[i].2 = l[j].2 := h
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := below j i lt
      rw [h, diag j] at this; simp at this
    · have := below i j lt
      rw [← h, diag i] at this; simp at this
  classical
  let F : β → β → ℤ := Function.extend (fun k : Fin l.length => l[k].2)
    (fun k j => if h : j ∈ Y then C k ⟨j, h⟩ else 0) 0
  have hF (k : Fin l.length) {j : β} (hj : j ∈ Y) : F l[k].2 j = C k ⟨j, hj⟩ := by
    have : F l[k].2 = fun j => if h : j ∈ Y then C k ⟨j, h⟩ else 0 := inj.extend_apply _ _ k
    rw [this]; simp [hj]
  have full : ∀ x ∈ X, ∀ j ∈ Y, digit (T x j) =
      (l.map fun q => digit (T x q.2) * F q.2 j).sum := by
    intro x hx j hj
    have := congrFun (congrFun fac ⟨x, hx⟩) ⟨j, hj⟩
    change digit (T x j) = _ at this
    rw [this, Matrix.mul_apply]
    have e : (l.map fun q => digit (T x q.2) * F q.2 j) =
        List.ofFn fun k : Fin l.length => digit (T x l[k].2) * F l[k].2 j := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [e, List.sum_ofFn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF k hj]; rfl
  have suffix : ∀ p t, (p :: t) <:+ l → ∀ j ∈ Y,
      digit (T p.1 j) = ((p :: t).map fun q => digit (T p.1 q.2) * F q.2 j).sum := by
    rintro p t ⟨s, rfl⟩ j hj
    rw [full p.1 (mem p (by simp)).1 j hj, List.map_append, List.sum_append]
    have zero : (s.map fun q => digit (T p.1 q.2) * F q.2 j).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      rw [(List.pairwise_append.1 low).2.2 q hq p List.mem_cons_self]
      simp [digit]
    rw [zero, zero_add]
  intro x hx j hj
  rw [full x hx j hj]
  exact (coefficients_eq l (fun p hp => (mem p hp).2.2) suffix (fun y => digit (T x y)) j hj).symm

end SignProjection.Reconstruct
