module

public import Review.BallsSwitchProof.Count

@[expose] public section

/-! # Inclusion and exclusion for one rectangle -/

noncomputable section
namespace BallsSw
open Finset BallsMove
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- Two solid blocks with a rectangle I × J turned over. -/
def pat (σ τ : ι → Bool) (I J : Finset ι) : Board ι :=
  fun i j => xor (σ i == τ j) (decide (i ∈ I) && decide (j ∈ J))

/-- The signs of the other side after reading the side of R. -/
def tw (τ : ι → Bool) (J : Finset ι) (b : Bool) : ι → Bool :=
  fun j => xor (b && decide (j ∈ J)) (τ j)

/-- Line sets on one side of the cut. -/
def one (σ : ι → Bool) (I : Finset ι) : Finset (Finset ι) := nb σ I ∪ nb σ Iᶜ

def side (σ τ : ι → Bool) (I J : Finset ι) : Finset (Finset ι × Finset ι) :=
  univ.filter fun p => p.1 ∈ one σ I ∧ p.2 ∈ nb (tw τ J (decide (p.1 ⊆ I))) univ

lemma mem_nb {s : ι → Bool} {S R : Finset ι} : R ∈ nb s S ↔ R.Nonempty ∧ R ⊆ S ∧ Bal s R := by
  simp [nb]

lemma mem_one {s : ι → Bool} {S R : Finset ι} :
    R ∈ one s S ↔ R.Nonempty ∧ (R ⊆ S ∨ R ⊆ Sᶜ) ∧ Bal s R := by
  rw [one, mem_union, mem_nb, mem_nb]; tauto

lemma not_both {S R : Finset ι} (h : R.Nonempty) (h1 : R ⊆ Sᶜ) : ¬ R ⊆ S := by
  obtain ⟨a, ha⟩ := h
  exact fun h2 => (mem_compl.mp (h1 ha)) (h2 ha)

lemma one_card (s : ι → Bool) (S : Finset ι) (h k : ℕ) (a1 : #{i ∈ S | s i = true} = k)
    (a0 : #{i ∈ S | s i = false} = k) (b1 : #{i | s i = true} = h) (b0 : #{i | s i = false} = h) :
    #(one s S) + 2 = (2 * k).choose k + (2 * (h - k)).choose (h - k) := by
  have dj : Disjoint (nb s S) (nb s Sᶜ) := by
    rw [disjoint_left]; intro R h1 h2
    rw [mem_nb] at h1 h2
    exact not_both h1.1 h2.2.1 h1.2.1
  have cp (b : Bool) (x : ℕ) (hx : #{i ∈ S | s i = b} = x) (hy : #{i | s i = b} = h) :
      #{i ∈ Sᶜ | s i = b} = h - x := by
    have : {i ∈ Sᶜ | s i = b} = ({i | s i = b} : Finset ι) \ {i ∈ S | s i = b} := by
      ext i; simp; tauto
    rw [this, card_sdiff_of_subset (by intro i; simp), hx, hy]
  have e1 := nb_card s S k a1 a0
  have e2 := nb_card s Sᶜ (h - k) (cp _ _ a1 b1) (cp _ _ a0 b0)
  rw [one, card_union_of_disjoint dj]
  omega

/-- Reversing a balanced set of signs keeps the balance of the whole list. -/
lemma tw_bal (τ : ι → Bool) (J : Finset ι) (b : Bool) (l h : ℕ) (a1 : #{i ∈ J | τ i = true} = l)
    (a0 : #{i ∈ J | τ i = false} = l) (b1 : #{i | τ i = true} = h) (b0 : #{i | τ i = false} = h)
    (c : Bool) : #{i | tw τ J b i = c} = h := by
  cases b
  · simp only [tw, Bool.false_and, Bool.false_xor]; cases c <;> assumption
  have sp (f : ι → Bool) (c : Bool) :
      #{i | f i = c} = #{i ∈ J | f i = c} + #{i ∈ Jᶜ | f i = c} := by
    rw [← card_union_of_disjoint
      (disjoint_filter_filter (disjoint_compl_right (a := J)))]
    congr 1; ext i; simp; tauto
  have i1 : {i ∈ J | tw τ J true i = c} = {i ∈ J | τ i = !c} := by
    refine filter_congr fun i hi => ?_
    cases h : τ i <;> cases c <;> simp [tw, hi, h]
  have i2 : {i ∈ Jᶜ | tw τ J true i = c} = {i ∈ Jᶜ | τ i = c} := by
    refine filter_congr fun i hi => ?_
    simp [tw, mem_compl.mp hi]
  have t1 := sp τ true
  have t0 := sp τ false
  rw [sp, i1, i2]
  cases c <;> simp only [Bool.not_true, Bool.not_false] <;> omega

lemma side_card (σ τ : ι → Bool) (I J : Finset ι) (l h : ℕ) (a1 : #{i ∈ J | τ i = true} = l)
    (a0 : #{i ∈ J | τ i = false} = l) (b1 : #{i | τ i = true} = h) (b0 : #{i | τ i = false} = h) :
    #(side σ τ I J) = #(one σ I) * ((2 * h).choose h - 1) := by
  have e : side σ τ I J = (one σ I).biUnion fun R =>
      (nb (tw τ J (decide (R ⊆ I))) univ).map ⟨fun K => (R, K), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨R, K⟩
    simp only [side, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨R, h1, K, h2, rfl⟩
    · rintro ⟨R', h1, K', h2, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      exact ⟨h1, h2⟩
  rw [e, card_biUnion]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun R _ => ?_
    rw [card_map]
    have := nb_card (tw τ J (decide (R ⊆ I))) univ h (tw_bal τ J _ l h a1 a0 b1 b0 _)
      (tw_bal τ J _ l h a1 a0 b1 b0 _)
    omega
  · intro R _ R' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    simp only [mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.ext_iff.mp h).1.symm

lemma bal_of_prod {s t s' t' : ι → Bool} {R K : Finset ι} (hK : K.Nonempty)
    (h : ∀ i ∈ R, ∀ j ∈ K, (s i == t j) = (s' i == t' j)) (hb : Bal s R) : Bal s' R := by
  obtain ⟨j, hj⟩ := hK
  rw [bal_congr (t := fun i => xor (xor (t j) (t' j)) (s i))
    (fun i hi => by
      have := h i hi j hj
      revert this
      cases s i <;> cases t j <;> cases s' i <;> cases t' j <;> decide), bal_xor]
  exact hb

lemma pat_swap (σ τ : ι → Bool) (I J : Finset ι) (i j : ι) : pat σ τ I J i j = pat τ σ J I j i := by
  unfold pat; cases σ i <;> cases τ j <;> cases decide (i ∈ I) <;> cases decide (j ∈ J) <;> rfl

lemma pat_tw {σ τ : ι → Bool} {I J R : Finset ι} (hR : R.Nonempty) (h : R ⊆ I ∨ R ⊆ Iᶜ) {i : ι}
    (hi : i ∈ R) (j : ι) : pat σ τ I J i j = (σ i == tw τ J (decide (R ⊆ I)) j) := by
  have : decide (i ∈ I) = decide (R ⊆ I) := by
    rcases h with h | h
    · simp [h, h hi]
    · simp [not_both hR h, mem_compl.mp (h hi)]
  unfold pat tw
  rw [this]
  cases σ i <;> cases τ j <;> cases decide (R ⊆ I) <;> cases decide (j ∈ J) <;> rfl

lemma side_fit {σ τ : ι → Bool} {I J : Finset ι} {p : Finset ι × Finset ι}
    (hp : p ∈ side σ τ I J) : Fit (pat σ τ I J) p := by
  obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
  rw [mem_one] at h1
  rw [mem_nb] at h2
  exact ⟨h1.1, h2.1, σ, _, h1.2.2, h2.2.2, fun i hi j _ => pat_tw h1.1 h1.2.1 hi j⟩

lemma fit_side {σ τ : ι → Bool} {I J : Finset ι} {p : Finset ι × Finset ι}
    (hp : Fit (pat σ τ I J) p) (h : p.1 ⊆ I ∨ p.1 ⊆ Iᶜ) : p ∈ side σ τ I J := by
  obtain ⟨h1, h2, s, t, hs, ht, hX⟩ := hp
  have e : ∀ i ∈ p.1, ∀ j ∈ p.2, (s i == t j) = (σ i == tw τ J (decide (p.1 ⊆ I)) j) :=
    fun i hi j hj => by rw [← hX i hi j hj, pat_tw h1 h hi]
  refine mem_filter.mpr ⟨mem_univ _, mem_one.mpr ⟨h1, h, bal_of_prod h2 e hs⟩,
    mem_nb.mpr ⟨h2, subset_univ _, bal_of_prod h1 (s := t) (t := s) (t' := σ) ?_ ht⟩⟩
  intro j hj i hi
  rw [Bool.beq_comm, e i hi j hj, Bool.beq_comm]

lemma fit_swap {σ τ : ι → Bool} {I J : Finset ι} {p : Finset ι × Finset ι}
    (hp : Fit (pat σ τ I J) p) : Fit (pat τ σ J I) p.swap := by
  obtain ⟨h1, h2, s, t, hs, ht, hX⟩ := hp
  refine ⟨h2, h1, t, s, ht, hs, fun j hj i hi => ?_⟩
  rw [← pat_swap, hX i hi j hj, Bool.beq_comm]

/-- A pair crossing the cut both ways would contain a square with one reversed bit. -/
lemma fit_cut {σ τ : ι → Bool} {I J : Finset ι} {p : Finset ι × Finset ι}
    (hp : Fit (pat σ τ I J) p) : (p.1 ⊆ I ∨ p.1 ⊆ Iᶜ) ∨ (p.2 ⊆ J ∨ p.2 ⊆ Jᶜ) := by
  obtain ⟨h1, h2, s, t, hs, ht, hX⟩ := hp
  by_contra hc
  push Not at hc
  simp only [not_subset, mem_compl, not_not] at hc
  obtain ⟨⟨⟨a, a1, a2⟩, b, b1, b2⟩, ⟨c, c1, c2⟩, d, d1, d2⟩ := hc
  have e1 := hX a a1 c c1
  have e2 := hX a a1 d d1
  have e3 := hX b b1 c c1
  have e4 := hX b b1 d d1
  simp only [pat, a2, b2, c2, d2, decide_true, decide_false] at e1 e2 e3 e4
  revert e1 e2 e3 e4
  cases σ a <;> cases σ b <;> cases τ c <;> cases τ d <;> cases s a <;> cases s b <;>
    cases t c <;> cases t d <;> decide

lemma fit_eq (σ τ : ι → Bool) (I J : Finset ι) : univ.filter (Fit (pat σ τ I J)) =
    side σ τ I J ∪ (side τ σ J I).map (Equiv.prodComm _ _).toEmbedding := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, Equiv.coe_toEmbedding,
    Equiv.prodComm_apply]
  constructor
  · intro hp
    rcases fit_cut hp with h | h
    · exact Or.inl (fit_side hp h)
    · exact Or.inr ⟨p.swap, fit_side (fit_swap hp) h, Prod.swap_swap p⟩
  · rintro (h | ⟨q, h, rfl⟩)
    · exact side_fit h
    · exact fit_swap (side_fit h)

lemma tw_one {τ : ι → Bool} {J K : Finset ι} (h : K ∈ one τ J) (b : Bool) :
    K ∈ nb (tw τ J b) univ := by
  rw [mem_one] at h
  refine mem_nb.mpr ⟨h.1, subset_univ _, ?_⟩
  rw [bal_congr (t := fun j => xor (b && decide (K ⊆ J)) (τ j)), bal_xor]
  · exact h.2.2
  intro j hj
  unfold tw
  rcases h.2.1 with h' | h'
  · simp [h', h' hj]
  · simp [not_both h.1 h', mem_compl.mp (h' hj)]

lemma both_eq (σ τ : ι → Bool) (I J : Finset ι) :
    side σ τ I J ∩ (side τ σ J I).map (Equiv.prodComm _ _).toEmbedding = one σ I ×ˢ one τ J := by
  ext p
  simp only [mem_inter, mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply, mem_product]
  constructor
  · rintro ⟨h, q, hq, rfl⟩
    exact ⟨(mem_filter.mp h).2.1, (mem_filter.mp hq).2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _, h1, tw_one h2 _⟩, p.swap,
      mem_filter.mpr ⟨mem_univ _, h2, tw_one h1 _⟩, Prod.swap_swap p⟩

lemma pat_regular (σ τ : ι → Bool) (I J : Finset ι) (k l h : ℕ)
    (a1 : #{i ∈ I | σ i = true} = k) (a0 : #{i ∈ I | σ i = false} = k)
    (b1 : #{i | σ i = true} = h) (b0 : #{i | σ i = false} = h)
    (c1 : #{i ∈ J | τ i = true} = l) (c0 : #{i ∈ J | τ i = false} = l)
    (d1 : #{i | τ i = true} = h) (d0 : #{i | τ i = false} = h) : Regular (pat σ τ I J) h := by
  constructor
  · intro i
    rw [← tw_bal τ J (decide (i ∈ I)) l h c1 c0 d1 d0 (σ i)]
    unfold row pat tw
    congr 1
    refine filter_congr fun j _ => ?_
    generalize decide (i ∈ I) = x, decide (j ∈ J) = y
    cases σ i <;> cases τ j <;> cases x <;> cases y <;> decide
  · intro j
    rw [← tw_bal σ I (decide (j ∈ J)) k h a1 a0 b1 b0 (τ j)]
    unfold col pat tw
    congr 1
    refine filter_congr fun i _ => ?_
    generalize decide (i ∈ I) = x, decide (j ∈ J) = y
    cases σ i <;> cases τ j <;> cases x <;> cases y <;> decide

/-- Exact count of the nontrivial moves. -/
theorem switch_count (σ τ : ι → Bool) (I J : Finset ι) (k l h : ℕ)
    (a1 : #{i ∈ I | σ i = true} = k) (a0 : #{i ∈ I | σ i = false} = k)
    (b1 : #{i | σ i = true} = h) (b0 : #{i | σ i = false} = h)
    (c1 : #{i ∈ J | τ i = true} = l) (c0 : #{i ∈ J | τ i = false} = l)
    (d1 : #{i | τ i = true} = h) (d0 : #{i | τ i = false} = h) :
    #(changes (pat σ τ I J) h) + #(one σ I) * #(one τ J) =
      (#(one σ I) + #(one τ J)) * ((2 * h).choose h - 1) := by
  rw [moves_card (pat_regular σ τ I J k l h a1 a0 b1 b0 c1 c0 d1 d0), fit_eq, ← card_product,
    ← both_eq, card_union_add_card_inter, card_map, side_card σ τ I J l h c1 c0 d1 d0,
    side_card τ σ J I k h a1 a0 b1 b0, add_mul]

end BallsSw
