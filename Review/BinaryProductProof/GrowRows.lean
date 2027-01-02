module

public import Review.BinaryProductProof.GrowChild

@[expose] public section

/-! # The certificate gives the numbers of column lists -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## Trees of rows -/

def Tree.At : ℕ → Tree → Finset ℕ → List ℕ
  | 0, .leaf l, _ => l
  | k+1, .node p q, S => if k ∈ S then q.At k S else p.At k S
  | _, _, _ => []

def Tree.Shape : ℕ → Tree → Prop
  | 0, .leaf _ => True
  | k+1, .node p q => p.Shape k ∧ q.Shape k
  | _, _ => False

theorem at_congr {k : ℕ} {t : Tree} {S S' : Finset ℕ} (h : ∀ i < k, i ∈ S ↔ i ∈ S') : t.At k S = t.At k S' := by
  induction k generalizing t with
  | zero => cases t <;> rfl
  | succ k ih =>
    cases t with
    | leaf l => rfl
    | node p q =>
      simp only [Tree.At, h k (Nat.lt_succ_self k)]
      rw [ih fun i hi => h i (hi.trans (Nat.lt_succ_self k)), ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))]

theorem sumRows_get (l m : List ℕ) (i : ℕ) : (sumRows l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => change m.getD i 0 = _; simp
  | cons a l ih =>
    cases m with
    | nil => change (a::l).getD i 0 = _; simp
    | cons b m =>
      change ((a+b) :: sumRows l m).getD i 0 = _
      cases i with
      | zero => rfl
      | succ i => simpa using ih m i

theorem plus_get {k : ℕ} {t s : Tree} (ht : t.Shape k) (hs : s.Shape k) (S : Finset ℕ) (i : ℕ) :
    ((t.plus s).At k S).getD i 0 = (t.At k S).getD i 0 + (s.At k S).getD i 0 ∧ (t.plus s).Shape k := by
  induction k generalizing t s with
  | zero =>
    cases t with
    | leaf l => cases s with
      | leaf m => exact ⟨sumRows_get l m i, trivial⟩
      | node a b => exact hs.elim
    | node a b => exact ht.elim
  | succ k ih =>
    cases t with
    | leaf l => exact ht.elim
    | node a b => cases s with
      | leaf m => exact hs.elim
      | node c d =>
        have h1 := ih ht.1 hs.1
        have h2 := ih ht.2 hs.2
        refine ⟨?_, h1.2, h2.2⟩
        change (if k ∈ S then (b.plus d).At k S else (a.plus c).At k S).getD i 0 =
          (if k ∈ S then b.At k S else a.At k S).getD i 0 + (if k ∈ S then d.At k S else c.At k S).getD i 0
        split_ifs
        · exact h2.1
        · exact h1.1

theorem empty_get (k : ℕ) (l : List ℕ) (S : Finset ℕ) (hS : S ⊆ range k) :
    (empty k l).Shape k ∧ (empty k l).At k S = if S = ∅ then l else [] := by
  induction k generalizing l S with
  | zero =>
    rw [range_zero, subset_empty] at hS
    exact ⟨trivial, by rw [ite_eq_left hS]; rfl⟩
  | succ k ih =>
    have shape : ∀ l, (empty k l).Shape k := fun l => (ih l ∅ (empty_subset _)).1
    refine ⟨⟨shape _, shape _⟩, ?_⟩
    change (if k ∈ S then (empty k []).At k S else (empty k l).At k S) = _
    split_ifs with h h'
    · subst h'; exact absurd h (notMem_empty k)
    · have := (ih [] (S.erase k) fun i hi => ?_).2
      · rw [at_congr (S' := S.erase k), this]
        · split_ifs <;> rfl
        · intro i hi; rw [mem_erase]; exact ⟨fun h => ⟨hi.ne, h⟩, fun h => h.2⟩
      · have := mem_erase.mp hi
        have b := mem_range.mp (hS this.2)
        exact mem_range.mpr (by omega)
    · rename_i h'
      subst h'
      rw [(ih l ∅ (empty_subset _)).2, ite_eq_left rfl]
    · rename_i h'
      have sub : S ⊆ range k := fun i hi => by
        have b := mem_range.mp (hS hi)
        have : i ≠ k := fun e => h (e ▸ hi)
        exact mem_range.mpr (by omega)
      rw [(ih l S sub).2, ite_eq_right h']

/-! ## The recurrence -/

/-- The recurrence for `A(K,t)`, with sets of numbers. -/
structure Recurrence (a : Finset ℕ → ℕ → ℕ) (e : Finset ℕ → ℕ) : Prop where
  first : ∀ K ⊆ range 6, a K 0 = (if K = ∅ then 1 else 0) + ∑ j ∈ K, a (K.erase j) 0
  next : ∀ K ⊆ range 6, ∀ t, t < e K → a K (t+1) = ∑ j ∈ K, a (K.erase j) (t+1) + (e K - t) * a K t
  after : ∀ K ⊆ range 6, ∀ t, e K < t → a K t = 0

theorem integrate_get {g p : ℕ → ℕ} {e : ℕ} (next : ∀ t < e, g (t+1) = p (t+1) + (e-t) * g t)
    (after : ∀ t, e < t → g t = 0) (n s : ℕ) (hs : s + n = e) (P : List ℕ) (hP : ∀ i, P.getD i 0 = p (s+1+i)) (i : ℕ) :
    (integrate n (g s) P).getD i 0 = g (s+1+i) := by
  induction n generalizing s P i with
  | zero =>
    change ([] : List ℕ).getD i 0 = _
    rw [after _ (by omega)]; simp
  | succ n ih =>
    have value : g (s+1) = p (s+1) + (n+1) * g s := by rw [next s (by omega), show e - s = n+1 by omega]
    cases P with
    | nil =>
      have zero : ∀ i, p (s+1+i) = 0 := fun i => by rw [← hP]; simp
      have value' : (n+1) * g s = g (s+1) := by rw [value, show p (s+1) = 0 from zero 0, zero_add]
      change ((n+1) * g s :: integrate n ((n+1) * g s) []).getD i 0 = _
      rw [value']
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, ih (s+1) (by omega) [] (fun i => by rw [show s+1+1+i = s+1+(i+1) by omega, zero]; simp)]
        congr 1; omega
    | cons c P =>
      have hc : c = p (s+1) := hP 0
      have value' : c + (n+1) * g s = g (s+1) := by rw [value, hc]
      change ((c + (n+1) * g s) :: integrate n (c + (n+1) * g s) P).getD i 0 = _
      rw [value']
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, ih (s+1) (by omega) P (fun i => ?_)]
        · congr 1; omega
        · have := hP (i+1)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; omega

theorem without_eq (k : ℕ) (l : List ℕ) : without k l = l.filter fun u => !u.testBit k := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have e : without k (u::l) = cond (has u k) (without k l) (u :: without k l) := rfl
    rw [e, ih, has_eq]
    cases c : u.testBit k <;> simp [c]

/-- The support `u` lies in `N` from bit `k` on. -/
def Upper (k : ℕ) (N : Finset ℕ) (u : ℕ) : Prop := ∀ i < 6, k ≤ i → u.testBit i = true → i ∈ N

def above (U : List ℕ) (k : ℕ) (N : Finset ℕ) : List ℕ := U.filter fun u => decide (Upper k N u)

theorem solve_get {a : Finset ℕ → ℕ → ℕ} {U : List ℕ} (H : Recurrence a fun K => (above U 0 K).length) (k : ℕ) (hk : k ≤ 6)
    (t : Tree) (N : Finset ℕ) (h6 : N ⊆ range 6) (hN : ∀ i ∈ N, k ≤ i) (ht : t.Shape k)
    (pend : ∀ S ⊆ range k, ∀ i, (t.At k S).getD i 0 =
      (if S ∪ N = ∅ ∧ i = 0 then 1 else 0) + ∑ j ∈ N, a ((S ∪ N).erase j) i) :
    (solve k t (above U k N)).Shape k ∧ ∀ S ⊆ range k, ∀ i, ((solve k t (above U k N)).At k S).getD i 0 = a (S ∪ N) i := by
  induction k generalizing t N with
  | zero =>
    cases t with
    | node p q => exact ht.elim
    | leaf P =>
      refine ⟨trivial, fun S hS i => ?_⟩
      obtain rfl : S = ∅ := by rwa [range_zero, subset_empty] at hS
      have hp := pend ∅ (empty_subset _)
      rw [empty_union] at hp ⊢
      simp only [Tree.At] at hp
      change ((P.headD 0) :: integrate (above U 0 N).length (P.headD 0) P.tail).getD i 0 = _
      have h0 : P.headD 0 = a N 0 := by
        have := hp 0
        rw [H.first N h6]
        cases P <;> simpa using this
      rw [h0]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, integrate_get (g := a N) (p := fun t => ∑ j ∈ N, a (N.erase j) t) (H.next N h6) (H.after N h6) _ 0
          (by rw [zero_add]) _ (fun i => ?_)]
        · congr 1; omega
        · have := hp (i+1)
          rw [ite_eq_right (by simp), zero_add] at this
          rw [show 0+1+i = i+1 by omega, ← this]
          cases P <;> simp
  | succ k ih =>
    cases t with
    | leaf P => exact ht.elim
    | node p q =>
      have kN : k ∉ N := fun h => absurd (hN k h) (by omega)
      have low : without k (above U (k+1) N) = above U k N := by
        rw [without_eq, above, above, List.filter_filter]
        refine List.filter_congr fun u _ => ?_
        rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ i hi ki b
          by_cases e : i = k
          · subst e; rw [h1] at b; exact absurd b (by decide)
          · exact h2 i hi (by omega) b
        · intro h
          refine ⟨?_, fun i hi ki b => h i hi (by omega) b⟩
          by_contra b
          exact kN (h k (by omega) le_rfl (by simpa using b))
      have high : above U (k+1) N = above U k (insert k N) := by
        refine List.filter_congr fun u _ => ?_
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro h i hi ki b
          by_cases e : i = k
          · exact e ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (h i hi (by omega) b)
        · intro h i hi ki b
          exact (mem_insert.mp (h i hi (by omega) b)).resolve_left (by omega)
      obtain ⟨sL, gL⟩ := ih (by omega) p N h6 (fun i hi => by have := hN i hi; omega) ht.1 fun S hS i => by
        have kS : k ∉ S := fun h => absurd (mem_range.mp (hS h)) (by omega)
        have := pend S (hS.trans (range_subset_range.mpr (by omega))) i
        rw [Tree.At, ite_eq_right kS] at this
        exact this
      set L := solve k p (above U k N) with hL
      have pl := fun S i => plus_get ht.2 sL S i
      obtain ⟨sR, gR⟩ := ih (by omega) (q.plus L) (insert k N) (insert_subset (mem_range.mpr (by omega)) h6)
        (fun i hi => (mem_insert.mp hi).elim (fun e => e ▸ le_rfl) fun h => by have := hN i h; omega)
        (pl ∅ 0).2 fun S hS i => by
          have kS : k ∉ S := fun h => absurd (mem_range.mp (hS h)) (by omega)
          have sub : insert k S ⊆ range (k+1) := insert_subset (self_mem_range_succ k) (hS.trans (range_subset_range.mpr (by omega)))
          have := pend (insert k S) sub i
          rw [Tree.At, ite_eq_left (mem_insert_self _ _), at_congr (S' := S) (fun j hj => by
            rw [mem_insert]; exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)] at this
          rw [(pl S i).1, this, gL S hS i, sum_insert kN, union_insert, insert_union, erase_insert (by
            rw [mem_union]; exact fun h => h.elim kS kN)]
          ring
      have e : solve (k+1) (.node p q) (above U (k+1) N) = .node L (solve k (q.plus L) (above U k (insert k N))) := by
        change Tree.node (solve k p (without k (above U (k+1) N)))
          (solve k (q.plus (solve k p (without k (above U (k+1) N)))) (above U (k+1) N)) = _
        rw [low, high]
      rw [e]
      refine ⟨⟨sL, sR⟩, fun S hS i => ?_⟩
      rw [Tree.At]
      split_ifs with kS
      · have sub : S.erase k ⊆ range k := fun j hj => by
          have h := mem_erase.mp hj
          have := mem_range.mp (hS h.2)
          exact mem_range.mpr (by omega)
        rw [at_congr (S' := S.erase k) (fun j hj => by rw [mem_erase]; exact ⟨fun h => ⟨hj.ne, h⟩, fun h => h.2⟩), gR _ sub i,
          union_insert, ← insert_union, insert_erase kS]
      · exact gL S (fun j hj => by
          have := mem_range.mp (hS hj)
          have ne : j ≠ k := fun e => kS (e ▸ hj)
          exact mem_range.mpr (by omega)) i

theorem last_at {k : ℕ} {t : Tree} (ht : t.Shape k) : t.last = t.At k (range k) := by
  induction k generalizing t with
  | zero => cases t with
    | leaf l => rfl
    | node p q => exact ht.elim
  | succ k ih => cases t with
    | leaf l => exact ht.elim
    | node p q =>
      rw [Tree.At, ite_eq_left (self_mem_range_succ k), Tree.last, ih ht.2]
      exact at_congr fun i hi => by simp only [mem_range]; omega

theorem last_length {k : ℕ} {t : Tree} (ht : t.Shape k) (us : List ℕ) : (solve k t us).last.length = us.length + 1 ∧
    (solve k t us).Shape k := by
  have int : ∀ n x P, (integrate n x P).length = n := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro x P
      cases P with
      | nil => change (integrate n _ _).length + 1 = _; rw [ih]
      | cons p P => change (integrate n _ _).length + 1 = _; rw [ih]
  induction k generalizing t us with
  | zero => cases t with
    | leaf P => exact ⟨by change (integrate _ _ _).length + 1 = _; rw [int], trivial⟩
    | node p q => exact ht.elim
  | succ k ih => cases t with
    | leaf P => exact ht.elim
    | node p q =>
      have h1 := ih ht.1 (without k us)
      have h2 := ih (plus_get ht.2 h1.2 ∅ 0).2 us
      exact ⟨h2.1, h1.2, h2.2⟩

/-- The row of a list of supports satisfies any recurrence with these numbers of supports. -/
theorem columnRow_get {a : Finset ℕ → ℕ → ℕ} {F : List Form} (H : Recurrence a fun K => (above (supports F) 0 K).length)
    (t : ℕ) : (columnRow F).getD t 0 = a (range 6) t ∧
      (columnRow F).length = (supports F).length + 1 := by
  have all : above (supports F) 6 ∅ = supports F := by
    rw [above, List.filter_eq_self]
    exact fun u _ => decide_eq_true fun i hi h => absurd h (by omega)
  have sh := (empty_get 6 [1] ∅ (empty_subset _)).1
  obtain ⟨s, g⟩ := solve_get H 6 le_rfl (empty 6 [1]) ∅ (empty_subset _) (by simp) sh fun S hS i => by
    rw [(empty_get 6 [1] S hS).2, sum_empty, add_zero, union_empty]
    split_ifs with h1 h2 h2
    · rw [h2.2]; rfl
    · have : i ≠ 0 := fun e => h2 ⟨h1, e⟩
      cases i with
      | zero => exact (this rfl).elim
      | succ i => simp
    · exact (h1 h2.1).elim
    · simp
  rw [all] at s g
  refine ⟨?_, (last_length sh _).1⟩
  rw [columnRow, last_at s, g _ Subset.rfl, union_empty]

theorem same_eq {l m : List ℕ} (h : same l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b m => exact absurd h (by simp [same])
  | cons a l ih => cases m with
    | nil => exact absurd h (by simp [same])
    | cons b m =>
      rw [same, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

end SignProjection.Grow.Six
