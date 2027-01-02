module

public import Review.BallsAlgorithmProof.Label
public import Review.BallsAlgorithmProof.Ways

@[expose] public section

/-! The cases with their assignments are the labelings. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {m n a b : ℕ}

lemma Constant.mono {u v : ℕ} (h : v ≤ u) {X : Table m n} (hX : Constant u X) : Constant v X := by
  obtain ⟨I, J, b, hI, hJ, hb⟩ := hX
  obtain ⟨I', h1, h2⟩ := exists_subset_card_eq (hI ▸ h)
  obtain ⟨J', h3, h4⟩ := exists_subset_card_eq (hJ ▸ h)
  exact ⟨I', J', b, h2, h4, fun i hi j hj => hb i (h1 hi) j (h3 hj)⟩

lemma not_constant (X : Table m n) : ¬ Constant (m + 1) X := by
  rintro ⟨I, J, b, hI, -, -⟩
  have := card_le_univ I
  simp at this; omega

lemma least_spec (X : Table m n) : 1 ≤ least X ∧ ¬ Constant (least X) X :=
  Nat.sInf_mem (s := {k | 1 ≤ k ∧ ¬ Constant k X}) ⟨m + 1, by omega, not_constant X⟩

/-- The labeled patterns that turn X into a table of the required kind. -/
def goodLabels (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) : Finset (Lab m n a b) :=
  univ.filter fun p => Distinct p.1 ∧ (Matrix.of fun s t => (p.1 s t : ℚ)).rank = ρ ∧
    Function.Surjective p.2.1 ∧ Function.Surjective p.2.2 ∧
    (∀ i j, Fits (X i j) (p.1 (p.2.1 i) (p.2.2 j)) (q i j)) ∧
    (∀ i, ∑ j, (p.1 (p.2.1 i) (p.2.2 j) : ℚ) = 0) ∧ ∀ j, ∑ i, (p.1 (p.2.1 i) (p.2.2 j) : ℚ) = 0

lemma sum_types {l : ℕ} (τ : Fin l → Fin a) (F : Fin a → ℚ) : ∑ i, F (τ i) = ∑ s, (#{i | τ i = s} : ℚ) * F s := by
  rw [← sum_fiberwise (g := τ)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), sum_const, nsmul_eq_mul]

lemma sum_hist {l : ℕ} (τ : Fin l → Fin a) : ∑ s, #{i | τ i = s} = l := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin l))) (t := univ) (f := τ) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  exact this.symm

lemma fits_zero {x : Bool} {o : Option Bool} : Fits x 0 o ↔ ∀ b, o = some b → x = b := by
  unfold Fits
  constructor
  · rintro ⟨y, h1, h2⟩ b hb
    have : y = x := by cases x <;> cases y <;> simp at h1 <;> rfl
    rw [← this]; exact h2 b hb
  · intro h; exact ⟨x, by simp, h⟩

lemma fits_const {x : Bool} {w : SignType} {o : Option Bool} (h : Fits x w o) (hw : w ≠ 0) : x = decide (w = -1) := by
  obtain ⟨y, h1, -⟩ := h
  rcases SignType.trichotomy w with rfl | rfl | rfl
  · cases x <;> cases y <;> simp at h1 ⊢ <;> norm_num at h1
  · exact absurd rfl hw
  · cases x <;> cases y <;> simp at h1 ⊢ <;> norm_num at h1

/-- Where a line is placed is determined by its type. -/
def place {l : ℕ} (k : ℕ) (τ : Fin l → Fin a) (i : Fin l) : Option (Fin a) :=
  if #{i' | τ i' = τ i} < k then some (τ i) else none

lemma place_some {l k : ℕ} {τ : Fin l → Fin a} {i : Fin l} {s : Fin a} :
    place k τ i = some s ↔ τ i = s ∧ #{i' | τ i' = s} < k := by
  unfold place
  split_ifs with h
  · constructor
    · intro h2; have := Option.some.inj h2; subst this; exact ⟨rfl, h⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro h2; cases h2
    · rintro ⟨rfl, h2⟩; exact absurd h2 h

lemma place_none {l k : ℕ} {τ : Fin l → Fin a} {i : Fin l} : place k τ i = none ↔ k ≤ #{i' | τ i' = τ i} := by
  unfold place
  split_ifs with h
  · simp; omega
  · simp; omega

lemma place_card {l k : ℕ} {τ : Fin l → Fin a} (s : Fin a) :
    #{i | place k τ i = some s} = if #{i | τ i = s} < k then #{i | τ i = s} else 0 := by
  simp only [place_some]
  split_ifs with h <;> simp [h]

/-- A placement that agrees with τ is the placement of τ. -/
lemma place_unique {l k : ℕ} {τ : Fin l → Fin a} {P : Fin l → Option (Fin a)}
    (h1 : ∀ s, #{i | P i = some s} = if #{i | τ i = s} < k then #{i | τ i = s} else 0)
    (h2 : ∀ i, P i = some (τ i) ∨ P i = none ∧ k ≤ #{i' | τ i' = τ i}) : P = place k τ := by
  funext i
  rcases h2 i with h | ⟨h, h3⟩
  · rw [h]; symm; rw [place_some]; refine ⟨rfl, ?_⟩
    by_contra h4
    have h5 := h1 (τ i)
    rw [ite_eq_right h4, card_eq_zero, filter_eq_empty_iff] at h5
    exact h5 (mem_univ i) h
  · rw [h]; symm; exact place_none.2 h3

def rowAssign (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) : Finset (Fin m → Fin a) :=
  univ.filter fun τ => (∀ i, τ i ∈ rowChoices X q k c i) ∧ ∀ s, #{i | τ i = s} = (c.rowSize s : ℕ)
def colAssign (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) : Finset (Fin n → Fin b) :=
  univ.filter fun κ => (∀ j, κ j ∈ colChoices X q k c j) ∧ ∀ t, #{j | κ j = t} = (c.colSize t : ℕ)

lemma caseCount_eq (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) :
    caseCount X q k c = #(rowAssign X q k c ×ˢ colAssign X q k c) := by
  unfold caseCount
  rw [ways_eq, ways_eq, card_product]; rfl

lemma hist_lt {l : ℕ} (τ : Fin l → Fin a) (s : Fin a) : #{i | τ i = s} < l + 1 := by
  have := card_filter_le (univ : Finset (Fin l)) (fun i => τ i = s)
  simp at this; omega

/-- The case of a labeling. -/
def caseOf (k : ℕ) (p : Lab m n a b) : Case m n a b :=
  (p.1, fun s => ⟨#{i | p.2.1 i = s}, hist_lt _ _⟩, fun t => ⟨#{j | p.2.2 j = t}, hist_lt _ _⟩, place k p.2.1, place k p.2.2)

lemma case_ext {c c' : Case m n a b} (h1 : c.pattern = c'.pattern) (h2 : c.rowSize = c'.rowSize) (h3 : c.colSize = c'.colSize)
    (h4 : c.rowPlace = c'.rowPlace) (h5 : c.colPlace = c'.colPlace) : c = c' := by
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))

/-- An assignment of a case determines the case. -/
lemma case_unique {X : Table m n} {ρ : ℕ} {q : Prescription m n} {k : ℕ} {c : Case m n a b} (hc : Passes X ρ q k c)
    {τ : Fin m → Fin a} {κ : Fin n → Fin b} (hτ : τ ∈ rowAssign X q k c) (hκ : κ ∈ colAssign X q k c) :
    c = caseOf k (c.pattern, τ, κ) := by
  have h1 := (mem_filter.1 hτ).2
  have h2 := (mem_filter.1 hκ).2
  refine case_ext rfl (funext fun s => Fin.ext (h1.2 s).symm) (funext fun s => Fin.ext (h2.2 s).symm) ?_ ?_
  · refine place_unique (fun s => by rw [hc.row_placed, h1.2]) fun i => ?_
    have := (mem_filter.1 (h1.1 i)).2
    rw [h1.2]; tauto
  · refine place_unique (fun s => by rw [hc.col_placed, h2.2]) fun i => ?_
    have := (mem_filter.1 (h2.1 i)).2
    rw [h2.2]; tauto

lemma assign_good {X : Table m n} {ρ : ℕ} {q : Prescription m n} {k : ℕ} {c : Case m n a b} (hc : Passes X ρ q k c)
    {τ : Fin m → Fin a} {κ : Fin n → Fin b} (hτ : τ ∈ rowAssign X q k c) (hκ : κ ∈ colAssign X q k c) :
    (c.pattern, τ, κ) ∈ goodLabels X ρ q a b := by
  have h1 := (mem_filter.1 hτ).2
  have h2 := (mem_filter.1 hκ).2
  refine mem_filter.2 ⟨mem_univ _, ⟨hc.rows_distinct, hc.cols_distinct⟩, hc.rank, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have h := hc.row_pos s
    rw [← h1.2 s, card_pos] at h
    obtain ⟨i, hi⟩ := h; exact ⟨i, (mem_filter.1 hi).2⟩
  · intro s
    have h := hc.col_pos s
    rw [← h2.2 s, card_pos] at h
    obtain ⟨i, hi⟩ := h; exact ⟨i, (mem_filter.1 hi).2⟩
  · intro i j
    have hi := (mem_filter.1 (h1.1 i)).2
    have hj := (mem_filter.1 (h2.1 j)).2
    rcases hi with hi | ⟨hi, hi2, hi3⟩
    · rcases hj with hj | ⟨hj, hj2, hj3⟩
      · exact hc.small_small i j _ _ hi hj
      · exact hj3 i _ hi
    · rcases hj with hj | ⟨hj, hj2, hj3⟩
      · exact hi3 j _ hj
      · simp only
        rw [hc.large_zero _ _ hi2 hj2, fits_zero]; exact hc.large_large i j hi hj
  · intro i
    simp only
    rw [sum_types κ fun t => (c.pattern (τ i) t : ℚ), ← hc.row_sum (τ i)]
    exact sum_congr rfl fun t _ => by rw [h2.2 t]
  · intro j
    simp only
    rw [sum_types τ fun s => (c.pattern s (κ j) : ℚ), ← hc.col_sum (κ j)]
    exact sum_congr rfl fun t _ => by rw [h1.2 t]

lemma good_case {X : Table m n} {ρ : ℕ} {q : Prescription m n} {p : Lab m n a b} (hp : p ∈ goodLabels X ρ q a b) :
    caseOf (least X) p ∈ listed m n a b (least X) ∧ Passes X ρ q (least X) (caseOf (least X) p) ∧
      p.2.1 ∈ rowAssign X q (least X) (caseOf (least X) p) ∧ p.2.2 ∈ colAssign X q (least X) (caseOf (least X) p) := by
  obtain ⟨W, τ, κ⟩ := p
  obtain ⟨hW, hr, hτ, hκ, hf, h1, h2⟩ := (mem_filter.1 hp).2
  simp only at hW hr hτ hκ hf h1 h2
  have hk := least_spec X
  obtain ⟨k, hkd⟩ : ∃ k, k = least X := ⟨_, rfl⟩
  rw [← hkd] at hk ⊢
  have zero : ∀ s t, k ≤ #{i | τ i = s} → k ≤ #{j | κ j = t} → W s t = 0 := by
    intro s t hs ht
    by_contra hw
    obtain ⟨I, hI, hI2⟩ := exists_subset_card_eq hs
    obtain ⟨J, hJ, hJ2⟩ := exists_subset_card_eq ht
    refine hk.2 ⟨I, J, decide (W s t = -1), hI2, hJ2, fun i hi j hj => ?_⟩
    have a1 := (mem_filter.1 (hI hi)).2
    have a2 := (mem_filter.1 (hJ hj)).2
    have := hf i j
    rw [a1, a2] at this
    exact fits_const this hw
  refine ⟨mem_filter.2 ⟨mem_univ _, fun s => ?_, fun s => ?_⟩, ?_, ?_, ?_⟩
  · change #{i | place k τ i = some s} < k
    rw [place_card]; split_ifs <;> omega
  · change #{i | place k κ i = some s} < k
    rw [place_card]; split_ifs <;> omega
  · refine ⟨hW.1, hW.2, hr, fun s => ?_, fun s => ?_, sum_hist τ, sum_hist κ, fun s => ?_, fun t => ?_, fun s => place_card s,
      fun s => place_card s, fun i j s t hi hj => ?_, zero, fun i j hi hj => ?_⟩
    · obtain ⟨i, hi⟩ := hτ s; exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    · obtain ⟨i, hi⟩ := hκ s; exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    · obtain ⟨i, rfl⟩ := hτ s
      rw [← h1 i, sum_types κ fun t => (W (τ i) t : ℚ)]; rfl
    · obtain ⟨j, rfl⟩ := hκ t
      rw [← h2 j, sum_types τ fun s => (W s (κ j) : ℚ)]; rfl
    · have h3 : τ i = s := (place_some.1 hi).1
      have h4 : κ j = t := (place_some.1 hj).1
      have := hf i j
      rw [h3, h4] at this; exact this
    · have := hf i j
      rw [zero _ _ (place_none.1 hi) (place_none.1 hj), fits_zero] at this; exact this
  · refine mem_filter.2 ⟨mem_univ _, fun i => mem_filter.2 ⟨mem_univ _, ?_⟩, fun s => rfl⟩
    by_cases h : #{i' | τ i' = τ i} < k
    · exact Or.inl (place_some.2 ⟨rfl, h⟩)
    · push Not at h
      refine Or.inr ⟨place_none.2 h, h, fun j t hj => ?_⟩
      have h3 : κ j = t := (place_some.1 hj).1
      have := hf i j
      rw [h3] at this; exact this
  · refine mem_filter.2 ⟨mem_univ _, fun i => mem_filter.2 ⟨mem_univ _, ?_⟩, fun s => rfl⟩
    by_cases h : #{i' | κ i' = κ i} < k
    · exact Or.inl (place_some.2 ⟨rfl, h⟩)
    · push Not at h
      refine Or.inr ⟨place_none.2 h, h, fun j t hj => ?_⟩
      have h3 : τ j = t := (place_some.1 hj).1
      have := hf j i
      rw [h3] at this; exact this

theorem cases_eq (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    ∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c = #(goodLabels X ρ q a b) := by
  simp only [caseCount_eq]
  rw [← card_sigma]
  refine card_bij (fun x _ => (x.1.pattern, x.2.1, x.2.2)) ?_ ?_ ?_
  · intro x hx
    have h := mem_sigma.1 hx
    have h2 := mem_product.1 h.2
    exact assign_good (mem_filter.1 h.1).2 h2.1 h2.2
  · rintro ⟨c, τ, κ⟩ hx ⟨c', τ', κ'⟩ hx' he
    have h := mem_sigma.1 hx
    have h2 := mem_product.1 h.2
    have h' := mem_sigma.1 hx'
    have h2' := mem_product.1 h'.2
    have e1 := case_unique (mem_filter.1 h.1).2 h2.1 h2.2
    have e2 := case_unique (mem_filter.1 h'.1).2 h2'.1 h2'.2
    simp only [Prod.mk.injEq] at he e1 e2
    obtain ⟨p1, p2, p3⟩ := he
    subst p2 p3
    rw [p1, ← e2] at e1
    rw [e1]
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := good_case hp
    exact ⟨⟨caseOf (least X) p, p.2⟩, mem_sigma.2 ⟨mem_filter.2 ⟨h1, h2⟩, mem_product.2 ⟨h3, h4⟩⟩, rfl⟩

end BallsAlg
