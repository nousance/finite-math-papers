module

public import Review.ProductSupportProof.Support

@[expose] public section

/-! # The number of positions -/

namespace SignProjection.Support

open Set SignProjection.Front

/-- The sum cover a list of pairs with increasing first entries, from the value `x`. -/
def area (d : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | x, p :: l => (p.1 - x) * (p.2 - d) + area d p.1 l

/-- Increasing first and decreasing second entries. -/
def Stair (l : List (ℕ × ℕ)) : Prop := l.Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2

/-- The points of the staircase right of `x` and above `d`. -/
def region (d x : ℕ) (l : List (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {p | x < p.1 ∧ d < p.2 ∧ ∃ q ∈ l, p.1 ≤ q.1 ∧ p.2 ≤ q.2}

theorem region_card (d : ℕ) (l : List (ℕ × ℕ)) (h : Stair l) (x : ℕ) (hx : ∀ p ∈ l, x ≤ p.1) :
    (region d x l).Finite ∧ (region d x l).ncard = area d x l := by
  induction l generalizing x with
  | nil =>
    have : region d x [] = ∅ := by ext; simp [region]
    rw [this]; exact ⟨finite_empty, ncard_empty _⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨fin, card⟩ := ih h2 p.1 fun q hq => (h1 q hq).1.le
    have eq : region d x (p :: l) =
        ((Finset.Ioc x p.1 ×ˢ Finset.Ioc d p.2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∪
          region d p.1 l := by
      ext ⟨u, v⟩
      simp only [region, mem_setOf_eq, mem_union, Finset.coe_product, mem_prod, Finset.coe_Ioc,
        mem_Ioc, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ⟨a, b, ⟨c, e⟩ | ⟨q, hq, c, e⟩⟩
        · exact .inl ⟨⟨a, c⟩, b, e⟩
        · by_cases k : u ≤ p.1
          · exact .inl ⟨⟨a, k⟩, b, e.trans (h1 q hq).2.le⟩
          · exact .inr ⟨by omega, b, q, hq, c, e⟩
      · rintro (⟨⟨a, c⟩, b, e⟩ | ⟨a, b, q, hq, c, e⟩)
        · exact ⟨a, b, .inl ⟨c, e⟩⟩
        · exact ⟨lt_of_le_of_lt (hx p List.mem_cons_self) a, b, .inr ⟨q, hq, c, e⟩⟩
    have disj : Disjoint ((Finset.Ioc x p.1 ×ˢ Finset.Ioc d p.2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
        (region d p.1 l) := by
      rw [disjoint_left]
      rintro ⟨u, v⟩ a b
      have a := (Finset.mem_product.1 (Finset.mem_coe.1 a)).1
      have b : p.1 < u := b.1
      have a : u ≤ p.1 := (Finset.mem_Ioc.1 a).2
      omega
    rw [eq]
    refine ⟨(Finset.finite_toSet _).union fin, ?_⟩
    rw [ncard_union_eq disj (Finset.finite_toSet _) fin, ncard_coe_finset, card,
      Finset.card_product, Nat.card_Ioc, Nat.card_Ioc, area]

/-- All positions of positive entries. -/
theorem positions_card {d : ℕ} {l : List (ℕ × ℕ)} (h : Stair l) (mem : ∀ p, p ∈ l ↔ p ∈ front d) :
    {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard = area d d l := by
  have low : ∀ p ∈ l, d ≤ p.1 := fun p hp => by
    have := ((front_reach ((mem p).1 hp)).swap).lower; omega
  rw [← (region_card d l h d low).2]
  have : (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) '' {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2} =
      region d d l := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨i, j⟩, hp, e⟩
      obtain ⟨h1, h2, q, hq, le⟩ := basics_pos.1 hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2, q, (mem q).2 hq, le.1, le.2⟩
    · rintro ⟨h1, h2, q, hq, le1, le2⟩
      simp only at h1 h2 le1 le2
      refine ⟨(u-1, v-1), basics_pos.2 ⟨by simp only; omega, by simp only; omega, q, (mem q).1 hq,
        ?_⟩, Prod.ext (by simp only; omega) (by simp only; omega)⟩
      exact ⟨by simp only; omega, by simp only; omega⟩
  rw [← this, ncard_image_of_injective]
  intro p q e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact Prod.ext (by omega) (by omega)

/-- The members in order. -/
theorem exists_list (d : ℕ) : ∃ l : List (ℕ × ℕ), Stair l ∧ ∀ p, p ∈ l ↔ p ∈ front d := by
  classical
  let s := (front_finite d).toFinset
  let l := s.toList.mergeSort (fun p q => decide (p.1 ≤ q.1))
  have mem : ∀ p, p ∈ l ↔ p ∈ front d := fun p => by simp [l, s, List.mem_mergeSort]
  have sorted : l.Pairwise fun p q => p.1 ≤ q.1 := by
    have := List.pairwise_mergeSort (le := fun p q : ℕ × ℕ => decide (p.1 ≤ q.1))
      (by intro a b c; simp only [decide_eq_true_iff]; exact le_trans)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_iff]; exact le_total _ _) s.toList
    simpa using this
  have nodup : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 s.nodup_toList
  refine ⟨l, ?_, mem⟩
  have := sorted.and nodup
  refine this.imp_of_mem fun {p q} hp hq h => ?_
  have hp := (mem p).1 hp
  have hq := (mem q).1 hq
  have ne : p ≠ q := h.2
  have b : ¬ p ≤ q := fun le => ne (antichain hp le ⟨q, hq, le_rfl⟩).symm
  have b' : ¬ q ≤ p := fun le => ne (antichain hq le ⟨p, hp, le_rfl⟩)
  rw [Prod.le_def] at b b'
  have := h.1
  omega

theorem area_sum (d n k : ℕ) (a q : ℕ → ℕ) :
    area d (a k) ((List.range n).map fun i => (a (k+i+1), q (k+i+1))) =
      ∑ i ∈ Finset.range n, (a (k+i+1) - a (k+i)) * (q (k+i+1) - d) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, area, Finset.sum_range_succ', add_comm]
    have := ih (k+1)
    simp only [Function.comp_def, Nat.add_zero, Nat.succ_eq_add_one]
    rw [show (List.range n).map (fun i => (a (k+(i+1)+1), q (k+(i+1)+1))) =
      (List.range n).map fun i => (a (k+1+i+1), q (k+1+i+1)) from
        List.map_congr_left fun i _ => by rw [show k+(i+1)+1 = k+1+i+1 by ring], this]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show k+(i+1)+1 = k+1+i+1 by ring,
      show k+(i+1) = k+1+i by ring]

/-- The number of positions for any increasing enumeration. -/
theorem positions_sum {d n : ℕ} {a q : ℕ → ℕ} (zero : a 0 = d)
    (inc : ∀ i < n, a i < a (i+1)) (mem : ∀ p, p ∈ front d ↔ ∃ i < n, p = (a (i+1), q (i+1))) :
    {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard =
      ∑ i ∈ Finset.range n, (a (i+1) - a i) * (q (i+1) - d) := by
  have up : ∀ i j, i < j → j ≤ n → a i < a j := by
    intro i j lt hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with h | rfl
      · exact (ih h (by omega)).trans (inc j (by omega))
      · exact inc i (by omega)
  let l := (List.range n).map fun i => (a (0+i+1), q (0+i+1))
  have ml : ∀ p, p ∈ l ↔ p ∈ front d := fun p => by
    rw [mem]
    simp only [l, List.mem_map, List.mem_range, Nat.zero_add]
    exact exists_congr fun i => and_congr_right fun _ => eq_comm
  have stair : Stair l := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt => ?_)
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have a1 := up (0+i+1) (0+j+1) (by omega) (by omega)
    refine ⟨a1, ?_⟩
    by_contra no
    have hp := (mem (a (0+i+1), q (0+i+1))).2 ⟨i, hi, by rw [Nat.zero_add]⟩
    have hq := (mem (a (0+j+1), q (0+j+1))).2 ⟨j, hj, by rw [Nat.zero_add]⟩
    have := antichain hp (Prod.mk_le_mk.2 ⟨a1.le, not_lt.1 no⟩) ⟨_, hq, le_rfl⟩
    have := (Prod.mk.inj this).1
    omega
  have := positions_card stair ml
  rw [this]
  have s := area_sum d n 0 a q
  rw [zero] at s
  rw [s]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]

/-- There is such an enumeration. -/
theorem exists_sequence (d : ℕ) : ∃ (n : ℕ) (a q : ℕ → ℕ), a 0 = d ∧ (∀ i < n, a i < a (i+1)) ∧
    ∀ p, p ∈ front d ↔ ∃ i < n, p = (a (i+1), q (i+1)) := by
  obtain ⟨l, s, mem⟩ := exists_list d
  let a : ℕ → ℕ := fun i => if i = 0 then d else (l[i-1]?.getD (0,0)).1
  let q : ℕ → ℕ := fun i => (l[i-1]?.getD (0,0)).2
  have val (i : ℕ) (h : i < l.length) : (a (i+1), q (i+1)) = l[i] := by
    simp [a, q, List.getElem?_eq_getElem h]
  refine ⟨l.length, a, q, rfl, fun i hi => ?_, fun p => ?_⟩
  · have v := congrArg Prod.fst (val i hi)
    simp only at v
    rw [v]
    cases i with
    | zero =>
      have := (front_reach ((mem _).1 (List.getElem_mem hi))).swap.lower
      exact Nat.lt_of_succ_le this
    | succ i =>
      have w := congrArg Prod.fst (val i (by omega))
      simp only at w
      rw [w]
      exact (List.pairwise_iff_getElem.1 s i (i+1) (by omega) hi (by omega)).1
  · rw [← mem]
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨i, hi, (val i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      rw [val i hi]; exact List.getElem_mem hi

/-! ## Computed lists -/

def stairs : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: l => decide (p.1 < q.1) && decide (q.2 < p.2) && stairs (q :: l)

theorem stairs_spec : ∀ {l : List (ℕ × ℕ)}, stairs l = true → Stair l
  | [], _ => List.Pairwise.nil
  | [p], _ => List.pairwise_singleton _ _
  | p :: q :: l, h => by
    simp only [stairs, Bool.and_eq_true, decide_eq_true_iff] at h
    have t := stairs_spec h.2
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, t⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h.1
    · have := (List.pairwise_cons.1 t).1 r hr
      omega

/-- A check that `l'` lists the maximal pairs among the steps from `l`. -/
def valid (l l' : List (ℕ × ℕ)) : Bool :=
  stairs l' && l'.all (fun p => l.any fun q =>
      decide (p = (2*q.1, q.2+1)) || decide (p = (q.1+1, 2*q.2))) &&
    l.all fun q => l'.any (fun p => decide (2*q.1 ≤ p.1 ∧ q.2+1 ≤ p.2)) &&
      l'.any fun p => decide (q.1+1 ≤ p.1 ∧ 2*q.2 ≤ p.2)

theorem valid_spec {l l' : List (ℕ × ℕ)} {m : ℕ} (h : valid l l' = true)
    (mem : ∀ p, p ∈ l ↔ p ∈ front m) : Stair l' ∧ ∀ p, p ∈ l' ↔ p ∈ front (m+1) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_iff] at h
  obtain ⟨⟨s, steps⟩, dom⟩ := h
  have s := stairs_spec s
  have step : ∀ p ∈ l', Step m p := fun p hp => by
    obtain ⟨q, hq, e⟩ := steps p hp
    exact ⟨q.1, q.2, (mem q).1 hq, e⟩
  have cover : ∀ r, Step m r → ∃ p ∈ l', r ≤ p := by
    rintro r ⟨a, b, hab, rfl | rfl⟩
    · obtain ⟨p, hp, le⟩ := (dom (a, b) ((mem _).2 hab)).1
      exact ⟨p, hp, le⟩
    · obtain ⟨p, hp, le⟩ := (dom (a, b) ((mem _).2 hab)).2
      exact ⟨p, hp, le⟩
  have anti : ∀ p ∈ l', ∀ q ∈ l', p ≤ q → p = q := by
    intro p hp q hq le
    by_contra ne
    have key : p.1 < q.1 ∧ q.2 < p.2 ∨ q.1 < p.1 ∧ p.2 < q.2 := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rcases lt_trichotomy i j with lt | eq | gt
      · exact .inl (List.pairwise_iff_getElem.1 s i j hi hj lt)
      · subst eq; exact absurd rfl ne
      · exact .inr (List.pairwise_iff_getElem.1 s j i hj hi gt)
    have h1 : p.1 ≤ q.1 := le.1
    have h2 : p.2 ≤ q.2 := le.2
    omega
  refine ⟨s, fun p => ⟨fun hp => mem_front.2 ⟨step p hp, fun r hr le => ?_⟩, fun hp => ?_⟩⟩
  · obtain ⟨q, hq, le'⟩ := cover r hr
    rwa [anti p hp q hq (le.trans le')]
  · have hp := mem_front.1 hp
    obtain ⟨q, hq, le⟩ := cover p hp.prop
    rwa [le_antisymm le (hp.le_of_ge (step q hq) le)]

/-- Drop the pairs that a later one dominates. -/
def prune : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: l => match prune l with
    | [] => [p]
    | q :: r => if p.2 ≤ q.2 then q :: r else p :: q :: r

def merge : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], l => l
  | _ + 1, l, [] => l
  | n + 1, p :: l, q :: l' =>
    if p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 then p :: merge n l (q :: l') else q :: merge n (p :: l) l'

def next (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  prune (merge (2 * l.length + 1) (l.map fun p => (2*p.1, p.2+1)) (l.map fun p => (p.1+1, 2*p.2)))

def layer : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | n + 1 => next (layer n)

theorem layers_valid : ∀ n < 12, valid (layer n) (layer (n+1)) = true := by decide +kernel

theorem layer_spec {n : ℕ} (h : n ≤ 12) : Stair (layer n) ∧ ∀ p, p ∈ layer n ↔ p ∈ front n := by
  induction n with
  | zero => exact ⟨List.pairwise_singleton _ _, fun p => List.mem_singleton⟩
  | succ n ih => exact valid_spec (layers_valid n h) (ih (by omega)).2

theorem values : (List.range' 4 9).map (fun d => (area d d (layer d), (layer d).length)) =
    [(46,8), (157,14), (490,22), (1431,34), (3948,52), (10421,72), (26648,104), (66307,140),
      (161919,178)] := by decide +kernel

theorem layer_count {n : ℕ} (h : n ≤ 12) : (front n).ncard = (layer n).length := by
  obtain ⟨s, mem⟩ := layer_spec h
  have nodup : (layer n).Nodup := s.imp fun h e => by rw [e] at h; omega
  rw [← List.toFinset_card_of_nodup nodup, ← ncard_coe_finset]
  congr 1
  ext p
  simp [mem]

end SignProjection.Support
