module

public import Review.ProductQuotaProof.Cost
public import Review.ProductQuotaProof.Optimum

@[expose] public section

/-! # The program for a prescribed number of cliques

One table for each number of remaining vertices. An entry belongs to the number `h` of halvings
of the prescribed number and to a correction `e`. -/

namespace SignProjection.Quota

/-- `⌈x / 2^h⌉` for `h = 0, …, n`. -/
def halvings : ℕ → ℕ → Cost (List ℕ)
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← add x 1
    let y ← half y
    let l ← halvings n y
    pure (x :: l)

/-- Reading a place in a list. -/
def look {α : Type} (l : List α) (i : ℕ) : Cost (Option α) := (l[i]?, 1, 0)

/-- The list of the values of `f` at `0, …, n - 1`. -/
def table {α : Type} (f : ℕ → Cost α) : ℕ → Cost (List α)
  | 0 => pure []
  | n + 1 => do
    let l ← table f n
    let a ← f n
    pure (l ++ [a])

def addUniversal : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← shift a.1 1
    let s ← add a.2.1 1
    let w ← shift a.2.2.2 1
    let w ← add w 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

def addIsolated : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← add a.1 1
    let s ← shift a.2.1 1
    let w ← shift a.2.2.2 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

/-- More stable sets are better, then more cliques. At a tie the numbers are added. -/
def choose : Option Answer → Option Answer → Cost (Option Answer)
  | none, b => pure b
  | some a, none => pure (some a)
  | some a, some b => do
    if ← compare a.2.1 b.2.1 then
      if ← compare b.2.1 a.2.1 then
        if ← compare a.1 b.1 then
          if ← compare b.1 a.1 then
            let n ← add a.2.2.1 b.2.2.1
            pure (some (a.1, a.2.1, n, a.2.2.2))
          else pure (some b)
        else pure (some a)
      else pure (some b)
    else pure (some a)

/-- One entry of the table for `k` vertices, from the table for `k - 1` vertices. -/
def entry (k : ℕ) (xs : List ℕ) (previous : List (List (Option Answer))) (h e : ℕ) :
    Cost (Option Answer) := do
  let y ← look xs h
  let x ← sub (y.getD 0) e
  let k1 ← add k 1
  if ← compare x k1 then
    let s ← shift 1 k
    pure (some ⟨k1, s, 1, 0⟩)
  else
    -- the last vertex is universal
    let h1 ← add h 1
    let z ← look xs h1
    let x ← add x 1
    let x ← half x
    let e1 ← sub (z.getD 0) x
    let row ← look previous h1
    let a ← look (row.getD []) e1
    let a ← addUniversal a.join
    -- the last vertex is isolated
    let e2 ← add e 1
    let row ← look previous h
    let b ← look (row.getD []) e2
    let b ← addIsolated b.join
    choose a b

/-- The tables for `0, …, k` vertices. Only the last one is kept. -/
def layers (m : ℕ) (xs : List ℕ) : ℕ → Cost (List (List (Option Answer)))
  | 0 => do
    let n ← add m 1
    table (fun h => table (entry 0 xs [] h) n) n
  | k + 1 => do
    let previous ← layers m xs k
    let n ← sub m k
    table (fun h => table (entry (k+1) xs previous h) n) n

/-- The best pair for graphs with `m` vertices and at least `x` cliques, the number of its
graphs and a word. -/
def quota (m x : ℕ) : Cost (Option Answer) := do
  let xs ← halvings m x
  let t ← layers m xs m
  let row ← look t 0
  let a ← look (row.getD []) 0
  pure a.join

/-! ## Values -/

def ceilHalf (x : ℕ) : ℕ := (x + 1) / 2

@[simp] theorem value_look {α : Type} (l : List α) (i : ℕ) : (look l i).value = l[i]? := rfl
@[simp] theorem ops_look {α : Type} (l : List α) (i : ℕ) : (look l i).ops = 1 := rfl
@[simp] theorem digits_look {α : Type} (l : List α) (i : ℕ) : (look l i).digits = 0 := rfl

theorem value_halvings (n x h : ℕ) (hh : h ≤ n) :
    (halvings n x).value[h]? = some (ceilHalf^[h] x) := by
  induction n generalizing x h with
  | zero => obtain rfl : h = 0 := by omega
            rfl
  | succ n ih =>
    cases h with
    | zero => rfl
    | succ h =>
      have := ih (ceilHalf x) h (by omega)
      rw [Function.iterate_succ_apply, ← this]; rfl

theorem value_table {α : Type} (f : ℕ → Cost α) (n : ℕ) :
    (table f n).value = (List.range n).map fun i => (f i).value := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih, List.range_succ]

theorem value_grid {α : Type} (f : ℕ → ℕ → Cost α) (n h e : ℕ) :
    ((table (fun h => table (f h) n) n).value[h]?.getD [])[e]? =
      if h < n ∧ e < n then some (f h e).value else none := by
  rw [value_table]
  simp only [value_table, List.getElem?_map]
  by_cases hh : h < n
  · rw [List.getElem?_range hh, Option.map_some, Option.getD_some, List.getElem?_map]
    by_cases he : e < n
    · rw [List.getElem?_range he, if_pos ⟨hh, he⟩]; rfl
    · rw [List.getElem?_eq_none (by simpa using he), if_neg fun c => he c.2]; rfl
  · rw [List.getElem?_eq_none (l := List.range n) (by simpa using hh), if_neg fun c => hh c.1]
    simp

theorem value_universal (a : Option Answer) :
    (addUniversal a).value = a.map universal := by
  cases a <;> simp [addUniversal, universal]

theorem value_isolated (a : Option Answer) :
    (addIsolated a).value = a.map isolated := by
  cases a <;> simp [addIsolated, isolated]

theorem value_choose (a b : Option Answer) : (choose a b).value = join a b := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      by_cases h1 : a.2.1 ≤ b.2.1 <;> by_cases h2 : b.2.1 ≤ a.2.1 <;>
        by_cases h3 : a.1 ≤ b.1 <;> by_cases h4 : b.1 ≤ a.1 <;>
        simp [choose, join, h1, h2, h3, h4] <;>
        split_ifs <;> first | rfl | (exfalso; omega) | (intro _; exfalso; omega) | skip

/-- The content of the table for `k` vertices. -/
def Holds (m x k : ℕ) (t : List (List (Option Answer))) : Prop :=
  ∀ h e, h < m - k + 1 → e < m - k + 1 →
    (t[h]?.getD [])[e]? = some (best k (ceilHalf^[h] x - e))

theorem table_holds {m x k : ℕ} {f : ℕ → ℕ → Cost (Option Answer)}
    (hf : ∀ h e, h < m - k + 1 → e < m - k + 1 → (f h e).value = best k (ceilHalf^[h] x - e)) :
    Holds m x k (table (fun h => table (f h) (m - k + 1)) (m - k + 1)).value := by
  intro h e hh he
  rw [value_table]
  simp only [value_table]
  rw [List.getElem?_map, List.getElem?_range hh, Option.map_some, Option.getD_some,
    List.getElem?_map, List.getElem?_range he, Option.map_some, hf h e hh he]

theorem value_entry_zero {xs : List ℕ} {x h e : ℕ} (hx : xs[h]? = some (ceilHalf^[h] x)) :
    (entry 0 xs [] h e).value = best 0 (ceilHalf^[h] x - e) := by
  by_cases c : ceilHalf^[h] x - e ≤ 1
  · simp [entry, hx, best, c]
  · simp [entry, hx, best, c, value_choose, value_universal, value_isolated, join]

theorem value_entry {xs : List ℕ} {m x k h e : ℕ} {prev : List (List (Option Answer))}
    (hx : ∀ h ≤ m, xs[h]? = some (ceilHalf^[h] x)) (hk : k + 1 ≤ m) (holds : Holds m x k prev)
    (hh : h < m - (k+1) + 1) (he : e < m - (k+1) + 1) :
    (entry (k+1) xs prev h e).value = best (k+1) (ceilHalf^[h] x - e) := by
  by_cases c : ceilHalf^[h] x - e ≤ k + 1 + 1
  · simp [entry, hx h (by omega), best, c]
  · have c' : ¬ ceilHalf^[h] x - e ≤ k + 2 := c
    set y := ceilHalf^[h] x with hy
    have next : ceilHalf^[h+1] x = (y+1)/2 := by rw [Function.iterate_succ_apply']; rfl
    have a := holds (h+1) ((y+1)/2 - (y - e + 1)/2) (by omega) (by omega)
    have b := holds h (e+1) (by omega) (by omega)
    rw [next, show (y+1)/2 - ((y+1)/2 - (y - e + 1)/2) = (y - e + 1)/2 by omega] at a
    rw [← hy, show y - (e+1) = y - e - 1 by omega] at b
    simp [entry, hx h (by omega), hx (h+1) (by omega), best, c', value_choose, value_universal,
      value_isolated, next, ← hy, a, b]

theorem value_layers {xs : List ℕ} {m x : ℕ} (hx : ∀ h ≤ m, xs[h]? = some (ceilHalf^[h] x))
    (k : ℕ) (hk : k ≤ m) : Holds m x k (layers m xs k).value := by
  induction k with
  | zero =>
    exact table_holds (k := 0) fun h e hh _ => value_entry_zero (hx h (by omega))
  | succ k ih =>
    have := table_holds (m := m) (x := x) (k := k+1)
      (f := entry (k+1) xs (layers m xs k).value)
      fun h e hh he => value_entry hx hk (ih (by omega)) hh he
    rw [show m - (k+1) + 1 = m - k by omega] at this
    exact this

theorem value_quota (m x : ℕ) : (quota m x).value = best m x := by
  have := value_layers (value_halvings m x) m le_rfl 0 0 (by omega) (by omega)
  simp only [quota, Cost.value_bind, value_look, Cost.value_pure]
  rw [this]; rfl

/-! ## The number of operations -/

theorem ops_halvings (n x : ℕ) : (halvings n x).ops = 2 * n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [halvings, ih]; omega

theorem ops_table {α : Type} {f : ℕ → Cost α} {c : ℕ} (hf : ∀ i, (f i).ops ≤ c) (n : ℕ) :
    (table f n).ops ≤ n * c := by
  induction n with
  | zero => simp [table]
  | succ n ih => simp only [table, Cost.ops_bind, Cost.ops_pure]; have := hf n; rw [Nat.succ_mul]; omega

theorem ops_universal (a : Option Answer) : (addUniversal a).ops ≤ 4 := by
  cases a <;> simp [addUniversal]

theorem ops_isolated (a : Option Answer) : (addIsolated a).ops ≤ 3 := by
  cases a <;> simp [addIsolated]

theorem ops_choose (a b : Option Answer) : (choose a b).ops ≤ 5 := by
  cases a with
  | none => simp [choose]
  | some a =>
    cases b with
    | none => simp [choose]
    | some b =>
      by_cases h1 : a.2.1 ≤ b.2.1 <;> by_cases h2 : b.2.1 ≤ a.2.1 <;>
        by_cases h3 : a.1 ≤ b.1 <;> by_cases h4 : b.1 ≤ a.1 <;>
        simp [choose, h1, h2, h3, h4]

theorem ops_entry (k : ℕ) (xs : List ℕ) (prev : List (List (Option Answer))) (h e : ℕ) :
    (entry k xs prev h e).ops ≤ 27 := by
  by_cases c : xs[h]?.getD 0 - e ≤ k + 1
  · simp [entry, c]
  · simp only [entry, Cost.ops_bind, ops_look, ops_sub, ops_add, ops_compare, value_look,
      value_sub, value_add, value_compare, c, decide_false, Bool.false_eq_true, if_false, ops_half]
    have a1 := ops_universal
    have a2 := ops_isolated
    have a3 := ops_choose
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add (a1 _) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add (a2 _) (a3 _ _)) _) _) _)) _) _) _) _) _) _) _) _) _) _) _) ?_
    norm_num

theorem ops_layers (m : ℕ) (xs : List ℕ) (k : ℕ) (hk : k ≤ m) :
    (layers m xs k).ops ≤ (k+1) * (27 * (m+1)^2 + 1) := by
  have sq (n : ℕ) (hn : n ≤ m + 1) (f : ℕ → ℕ → Cost (Option Answer))
      (hf : ∀ h e, (f h e).ops ≤ 27) :
      (table (fun h => table (f h) n) n).ops ≤ 27 * (m+1)^2 := by
    refine (ops_table (c := n * 27) (fun h => ops_table (hf h) n) n).trans ?_
    calc n * (n * 27) = 27 * n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
  induction k with
  | zero =>
    have := sq (m+1) le_rfl _ (ops_entry 0 xs [])
    simp only [layers, Cost.ops_bind, ops_add, value_add]
    omega
  | succ k ih =>
    have := sq (m-k) (by omega) _ (ops_entry (k+1) xs (layers m xs k).value)
    simp only [layers, Cost.ops_bind, ops_sub, value_sub]
    have := ih (by omega)
    rw [Nat.succ_mul (k+1)]; omega

theorem ops_quota (m x : ℕ) : (quota m x).ops ≤ 32 * (m+1)^3 := by
  have a := ops_layers m (halvings m x).value m le_rfl
  simp only [quota, Cost.ops_bind, ops_halvings, ops_look, Cost.ops_pure]
  have e : (m+1) * (27 * (m+1)^2 + 1) = 27 * (m+1)^3 + (m+1) := by ring
  rw [e] at a
  have p : m + 1 ≤ (m+1)^3 := Nat.le_self_pow (by norm_num) _
  omega

/-! ## The size of the integers -/

def Small (k : ℕ) (a : Answer) : Prop :=
  a.1 ≤ 2^k ∧ a.2.1 ≤ 2^k ∧ a.2.2.1 ≤ 2^k ∧ a.2.2.2 < 2^k

theorem small_universal {k : ℕ} {a : Answer} (h : Small k a) : Small (k+1) (universal a) := by
  unfold Small at *; rw [pow_succ]; simp only [universal]
  have := Nat.one_le_two_pow (n := k); omega

theorem small_isolated {k : ℕ} {a : Answer} (h : Small k a) : Small (k+1) (isolated a) := by
  unfold Small at *; rw [pow_succ]; simp only [isolated]
  have := Nat.one_le_two_pow (n := k); omega

theorem small_best (k x : ℕ) : ∀ a ∈ best k x, Small k a := by
  have empty (k : ℕ) : Small k ⟨k+1, 2^k, 1, 0⟩ :=
    ⟨Nat.lt_two_pow_self, le_rfl, Nat.one_le_two_pow, Nat.two_pow_pos k⟩
  induction k generalizing x with
  | zero =>
    intro a ha
    by_cases h : x ≤ 1
    · rw [best, if_pos h] at ha
      obtain rfl : _ = a := by simpa using ha
      exact empty 0
    · rw [best, if_neg h] at ha; simp at ha
  | succ k ih =>
    intro a ha
    by_cases h : x ≤ k + 2
    · rw [best, if_pos h] at ha
      obtain rfl : _ = a := by simpa using ha
      exact empty (k+1)
    · rw [best, if_neg h] at ha
      have i1 := ih ((x+1)/2)
      have i2 := ih (x-1)
      cases h1 : best k ((x+1)/2) with
      | none =>
        cases h2 : best k (x-1) with
        | none => rw [h1, h2] at ha; simp [join] at ha
        | some b =>
          rw [h1, h2] at ha
          obtain rfl : isolated b = a := by simpa [join] using ha
          exact small_isolated (i2 b h2)
      | some b =>
        cases h2 : best k (x-1) with
        | none =>
          rw [h1, h2] at ha
          obtain rfl : universal b = a := by simpa [join] using ha
          exact small_universal (i1 b h1)
        | some c =>
          rw [h1, h2] at ha
          have sb := small_universal (i1 b h1)
          have sc := small_isolated (i2 c h2)
          simp only [Option.map_some, join] at ha
          split_ifs at ha
          · obtain rfl : isolated c = a := by simpa using ha
            exact sc
          · obtain rfl : ((universal b).1, (universal b).2.1, (universal b).2.2.1 + (isolated c).2.2.1, (universal b).2.2.2) = a := by
              simpa using ha
            refine ⟨sb.1, sb.2.1, ?_, sb.2.2.2⟩
            have t1 := (i1 b h1).2.2.1
            have t2 := (i2 c h2).2.2.1
            simp only [universal, isolated]
            rw [pow_succ]; omega
          · obtain rfl : universal b = a := by simpa using ha
            exact sb

theorem digits_table {α : Type} {f : ℕ → Cost α} {D n : ℕ} (hf : ∀ i < n, (f i).digits ≤ D) :
    (table f n).digits ≤ D := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    simp only [table, Cost.digits_bind, Cost.digits_pure]
    have := ih fun i hi => hf i (by omega)
    have := hf n (by omega)
    omega

theorem ceilHalf_iterate_le {x B : ℕ} (hx : x ≤ B) (h : ℕ) : ceilHalf^[h] x ≤ B ∨ B = 0 := by
  induction h with
  | zero => exact Or.inl hx
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ih | ih
    · change (ceilHalf^[h] x + 1)/2 ≤ B ∨ B = 0; omega
    · exact Or.inr ih

theorem digits_halvings {n x D : ℕ} (hx : x + 1 < 2^D) : (halvings n x).digits ≤ D := by
  induction n generalizing x with
  | zero => simp [halvings]
  | succ n ih =>
    simp only [halvings, Cost.digits_bind, max_le_iff, digits_add, digits_half, value_add,
      value_half, Cost.digits_pure]
    exact ⟨hx, by omega, ih (by omega), Nat.zero_le _⟩

theorem digits_universal {k D : ℕ} {a : Option Answer} (h : ∀ b ∈ a, Small k b)
    (hD : 2^(k+2) ≤ 2^D) : (addUniversal a).digits ≤ D := by
  cases a with
  | none => simp [addUniversal]
  | some a =>
    obtain ⟨h1, h2, h3, h4⟩ := h a rfl
    have p := Nat.one_le_two_pow (n := k)
    rw [pow_add] at hD
    simp only [addUniversal, Cost.digits_bind, max_le_iff, digits_shift, digits_add, value_shift,
      Cost.digits_pure, pow_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem digits_isolated {k D : ℕ} {a : Option Answer} (h : ∀ b ∈ a, Small k b)
    (hD : 2^(k+2) ≤ 2^D) : (addIsolated a).digits ≤ D := by
  cases a with
  | none => simp [addIsolated]
  | some a =>
    obtain ⟨h1, h2, h3, h4⟩ := h a rfl
    have p := Nat.one_le_two_pow (n := k)
    rw [pow_add] at hD
    simp only [addIsolated, Cost.digits_bind, max_le_iff, digits_shift, digits_add,
      Cost.digits_pure, pow_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem digits_choose {k D : ℕ} {a b : Option Answer} (ha : ∀ c ∈ a, Small k c)
    (hb : ∀ c ∈ b, Small k c) (hD : 2^(k+2) ≤ 2^D) : (choose a b).digits ≤ D := by
  cases a with
  | none => simp [choose]
  | some a =>
    cases b with
    | none => simp [choose]
    | some b =>
      have h1 := (ha a rfl).2.2.1
      have h2 := (hb b rfl).2.2.1
      have p := Nat.one_le_two_pow (n := k)
      rw [pow_add] at hD
      by_cases h1 : a.2.1 ≤ b.2.1 <;> by_cases h2 : b.2.1 ≤ a.2.1 <;>
        by_cases h3 : a.1 ≤ b.1 <;> by_cases h4 : b.1 ≤ a.1 <;>
        simp [choose, h1, h2, h3, h4]
      omega

theorem digits_entry {xs : List ℕ} {k h e m x : ℕ} {prev : List (List (Option Answer))}
    (hx : ∀ h : ℕ, xs[h]?.getD 0 ≤ 2^m) (hk : k ≤ m) (hh : h ≤ m) (he : e ≤ m)
    (small : ∀ h e : ℕ, ∀ a ∈ (((prev[h]?.getD [])[e]?).join : Option Answer), Small (k-1) a)
    (zero : k = 0 → prev = []) : (entry k xs prev h e).digits ≤ m + 3 := by
  have pm := Nat.one_le_two_pow (n := m)
  have mm : m < 2^m := Nat.lt_two_pow_self
  have pk : 2^k ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hk
  have e3 : 2^(m+3) = 8 * 2^m := by rw [pow_add]; ring
  have x1 := hx h
  have x2 := hx (h+1)
  by_cases c : xs[h]?.getD 0 - e ≤ k + 1
  · simp only [entry, Cost.digits_bind, max_le_iff, digits_look, digits_sub, digits_add,
      digits_compare, value_look, value_sub, value_add, value_compare, c, decide_true, if_true,
      digits_shift, Cost.digits_pure, one_mul, Nat.zero_le, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · simp only [entry, Cost.digits_bind, max_le_iff, digits_look, digits_sub, digits_add,
      digits_half, digits_compare, value_look, value_sub, value_add, value_half, value_compare, c,
      decide_false, Bool.false_eq_true, if_false, Nat.zero_le, true_and, and_true]
    have hD : 2^(k-1+2) ≤ 2^(m+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hD' : 2^(k-1+1+2) ≤ 2^(m+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      digits_universal (small _ _) hD, by omega, digits_isolated (small _ _) hD,
      digits_choose (k := k-1+1) ?_ ?_ hD'⟩
    · rw [value_universal]
      rintro a ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact small_universal (small _ _ b hb)
    · rw [value_isolated]
      rintro a ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact small_isolated (small _ _ b hb)

/-- All answers in the tables are small. -/
theorem small_layers {xs : List ℕ} {m x : ℕ} (hx : ∀ h ≤ m, xs[h]? = some (ceilHalf^[h] x))
    (k : ℕ) (hk : k ≤ m) (h e : ℕ) :
    ∀ a ∈ ((((layers m xs k).value[h]?.getD [])[e]?).join : Option Answer), Small k a := by
  have shape : ∃ f : ℕ → ℕ → Cost (Option Answer),
      (layers m xs k).value = (table (fun h => table (f h) (m-k+1)) (m-k+1)).value := by
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => exact ⟨entry (k+1) xs (layers m xs k).value, by
        rw [show m - (k+1) + 1 = m - k by omega]; rfl⟩
  intro a ha
  by_cases c : h < m - k + 1 ∧ e < m - k + 1
  · rw [value_layers hx k hk h e c.1 c.2] at ha
    exact small_best _ _ a ha
  · obtain ⟨f, hf⟩ := shape
    rw [hf, value_grid, if_neg c] at ha
    simp at ha

theorem digits_layers {xs : List ℕ} {m x : ℕ} (hx : ∀ h ≤ m, xs[h]? = some (ceilHalf^[h] x))
    (hb : ∀ h : ℕ, xs[h]?.getD 0 ≤ 2^m) (k : ℕ) (hk : k ≤ m) :
    (layers m xs k).digits ≤ m + 3 := by
  have mm : m < 2^m := Nat.lt_two_pow_self
  have e3 : 2^(m+3) = 8 * 2^m := by rw [pow_add]; ring
  induction k with
  | zero =>
    simp only [layers, Cost.digits_bind, max_le_iff, digits_add, value_add]
    refine ⟨by omega, digits_table fun h hh => digits_table fun e he => ?_⟩
    exact digits_entry (x := x) hb (by omega) (by omega) (by omega) (by simp) (fun _ => rfl)
  | succ k ih =>
    simp only [layers, Cost.digits_bind, max_le_iff, digits_sub, value_sub]
    refine ⟨ih (by omega), by omega, digits_table fun h hh => digits_table fun e he => ?_⟩
    exact digits_entry (x := x) hb hk (by omega) (by omega)
      (by simpa using small_layers hx k (by omega)) (by simp)

theorem digits_quota {m x : ℕ} (hx : x ≤ 2^m) : (quota m x).digits ≤ m + 3 := by
  have e3 : 2^(m+3) = 8 * 2^m := by rw [pow_add]; ring
  have pm := Nat.one_le_two_pow (n := m)
  have hv := value_halvings m x
  have len : (halvings m x).value.length = m + 1 := by
    have : ∀ n x, (halvings n x).value.length = n + 1 := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; simp [halvings, ih]
    exact this m x
  simp only [quota, Cost.digits_bind, max_le_iff, digits_look, Cost.digits_pure, Nat.zero_le,
    and_true]
  refine ⟨digits_halvings (by omega), digits_layers hv (fun h => ?_) m le_rfl⟩
  by_cases hh : h ≤ m
  · rw [hv h hh, Option.getD_some]
    have := ceilHalf_iterate_le hx h
    omega
  · rw [List.getElem?_eq_none (by omega)]; simp

end SignProjection.Quota
