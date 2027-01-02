module

public import Review.BinaryProductProof.CapacityMaps

@[expose] public section

/-! # A faster evaluation of the square counts

The table is read by rows. The square counts do not change when a cell is transposed, so each
listed cell above the diagonal counts twice. -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open scoped Nat

/-! ## Powers of `y - 1` by Horner's scheme -/

/-- `∑ l_b (y-1)^b`. -/
def horner : List ℤ → List ℤ
  | [] => []
  | c::l => add [c] (add (0 :: horner l) (scale (-1) (horner l)))

def hsum (n k : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | b, c::l => c * ev n k (beta b) + hsum n k (b+1) l

theorem hsum_step (n k b : ℕ) (l : List ℤ) : hsum n k (b+1) l = hsum n (k+1) b l - hsum n k b l := by
  induction l generalizing b with
  | nil => simp [hsum]
  | cons c l ih =>
    rw [hsum, hsum, hsum, ih (b+1), beta, ev_add, ev_scale, ev]
    ring

theorem ev_horner (n k : ℕ) (l : List ℤ) : ev n k (horner l) = hsum n k 0 l := by
  induction l generalizing k with
  | nil => simp [horner, ev, hsum]
  | cons c l ih =>
    rw [horner, ev_add, ev_add, ev_scale]
    simp only [ev]
    rw [ih, ih, hsum, hsum_step]
    simp only [ev, beta]
    ring

/-! ## Rows of a table -/

def rowsOf : List (ℕ × ℕ × ℕ) → List (ℕ × List ℕ)
  | [] => []
  | t::T => match rowsOf T with
    | [] => [(t.1, [t.2.2])]
    | (i, l)::R => if i = t.1 then (i, t.2.2::l)::R else (t.1, [t.2.2])::(i, l)::R

def lineCells (i : ℕ) : ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | j, v::l => (i, j, v) :: lineCells i (j+1) l

/-- The cells `(i,i), (i,i+1), …` of every row. -/
def flat : List (ℕ × List ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | p::R => lineCells p.1 p.1 p.2 ++ flat R

/-- The integer weight of a listed cell, doubled off the diagonal. -/
def double (L i j v : ℕ) : ℤ := (if i = j then 1 else 2) * ((L * v / ((i+1)! * (j+1)!) : ℕ) : ℤ)

def lineWeights (L i : ℕ) : ℕ → List ℕ → List ℤ
  | _, [] => []
  | j, v::l => double L i j v :: lineWeights L i (j+1) l

def zeros : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k+1, l => 0 :: zeros k l

def rowPoly (L : ℕ) (p : ℕ × List ℕ) : List ℤ := horner (zeros (p.1+1) (lineWeights L p.1 p.1 p.2))

def gather (L : ℕ) : List (ℕ × List ℕ) → List (ℕ × ℤ)
  | [] => []
  | p::R => merge 1000 (collect 0 (outer (beta (p.1+1)) (rowPoly L p))) (gather L R)

/-- The value of all listed cells. -/
def total (n L : ℕ) : List (ℕ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => double L t.1 t.2.1 t.2.2 * ev n 0 (beta (t.1+1)) * ev n 0 (beta (t.2.1+1)) + total n L T

theorem total_append (n L : ℕ) (S T : List (ℕ × ℕ × ℕ)) :
    total n L (S ++ T) = total n L S + total n L T := by
  induction S with
  | nil => simp [total]
  | cons s S ih => rw [List.cons_append, total, total, ih]; ring

theorem hsum_zeros (n k b m : ℕ) (l : List ℤ) : hsum n k b (zeros m l) = hsum n k (b+m) l := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => rw [zeros, hsum, ih, zero_mul, zero_add]; congr 1; omega

theorem total_line (n L i j : ℕ) (l : List ℕ) :
    total n L (lineCells i j l) = ev n 0 (beta (i+1)) * hsum n 0 (j+1) (lineWeights L i j l) := by
  induction l generalizing j with
  | nil => simp [lineCells, total, lineWeights, hsum]
  | cons v l ih => rw [lineCells, total, lineWeights, hsum, ih]; ring

theorem pw_gather (n L : ℕ) (R : List (ℕ × List ℕ)) : pw n (gather L R) = total (n+1) L (flat R) := by
  induction R with
  | nil => simp [gather, pw, flat, total]
  | cons p R ih =>
    rw [gather, pw_merge, ih, pw_collect, ev2_outer, rowPoly, ev_horner, hsum_zeros, Nat.zero_add,
      flat, total_append, total_line]

theorem total_expand {r L : ℕ} (n : ℕ) (T : List (ℕ × ℕ × ℕ)) (low : fits (r+1) T = true) :
    ev2 n n 0 (expand r L T) = -total n L T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [fits, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at low
    have ih := ih low.2
    have big := low.1.1
    rw [expand, ite_eq_right (by omega), total, ev2_addRows, ev2_outer, ev_scale, weight,
      ite_eq_right (by omega), double]
    split
    · rename_i e
      rw [ih]
      simp only [e]
      ring
    · rw [ev2_addRows, ev2_outer, ev_scale, ih]; ring

theorem fits_low {r : ℕ} {T : List (ℕ × ℕ × ℕ)} (low : fits (r+1) T = true) (i j : ℕ)
    (h : entry T i j ≠ 0) : r < min i j := by
  induction T with
  | nil => exact (h rfl).elim
  | cons t T ih =>
    rw [fits, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at low
    rw [entry] at h
    split at h
    · rename_i e
      have := low.1.1
      omega
    · exact ih low.2 h

/-- The square counts from the rows. -/
theorem squares_rows {r L K : ℕ} {T : List (ℕ × ℕ × ℕ)} (hv : valid r L K T = true)
    (low : fits (r+1) T = true) (rows : flat (rowsOf T) = T) (n : ℕ) :
    (L : ℚ) * gapMap 0 (fun i j => (entry T i j : ℚ)) n = (pw n (gather L (rowsOf T)) : ℤ) := by
  rw [squares_terms hv (fits_low low), pw_collect, total_expand _ T low, pw_gather, rows]
  push_cast; ring

end SignProjection.Spanning.Tables.Terms
