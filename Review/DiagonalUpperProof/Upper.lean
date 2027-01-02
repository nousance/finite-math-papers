module

public import Review.DiagonalUpperProof.Orders
public import Review.DiagonalUpperProof.Concave
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # Biregular tables: the bound and the shape of the tables that attain it -/

set_option autoImplicit false

noncomputable section
namespace DiagonalUpper
open Finset
open scoped Nat Classical

variable {α β : Type} [Fintype α] [Fintype β] {d e : ℕ}

/-- Row sums d and column sums e. -/
structure Bireg (d e : ℕ) (G : α → β → Prop) : Prop where
  row : ∀ i, #{j | G i j} = d
  col : ∀ j, #{i | G i j} = e

/-- The matchings of all rows. -/
def full (G : α → β → Prop) : Finset (α → β) := {f | Function.Injective f ∧ ∀ i, G i (f i)}

variable {G : α → β → Prop}

lemma full_eq (τ : α → β) : fill G univ τ = full G := by
  ext f; simp [fill, full, and_comm]

lemma Bireg.count (h : Bireg d e G) : Fintype.card α * d = Fintype.card β * e := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset α)) (t := (univ : Finset β)) G
  unfold bipartiteAbove bipartiteBelow at this
  rw [sum_congr rfl fun i _ => h.row i, sum_congr rfl fun j _ => h.col j] at this
  simpa using this

lemma Bireg.free (h : Bireg d e G) (τ : α → β) (j : α) : free G univ τ j = d := by
  rw [← h.row j]; unfold DiagonalUpper.free; congr 1; ext k; simp

lemma cost_le (h : Bireg d e G) (he : 1 ≤ e) (ed : e ≤ d) {f : α → β} (hf : f ∈ full G) :
    cost G univ f ≤ Fintype.card α * phi d e := by
  obtain ⟨s, hs⟩ := phi_line he ed
  obtain ⟨f1, f2⟩ := (mem_filter.1 hf).2
  have tot : ∑ j, (hits G univ f j : ℝ) = Fintype.card α * e := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset α)) (t := (univ : Finset α))
      fun j i => G j (f i)
    unfold bipartiteAbove bipartiteBelow at this
    rw [sum_congr (s₁ := (univ : Finset α)) rfl fun i _ => h.col (f i)] at this
    unfold hits
    exact_mod_cast by simpa using this
  calc cost G univ f = ∑ j, phi d (hits G univ f j) := by unfold cost; simp only [h.free]
    _ ≤ ∑ j, (phi d e + s * ((hits G univ f j : ℝ) - e)) := by
        apply sum_le_sum
        intro j _
        apply hs
        · exact card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, f2 j⟩⟩
        · rw [← h.row j]
          exact card_le_card_of_injOn f (fun i hi => by simpa using hi) f1.injOn
    _ = Fintype.card α * phi d e := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, tot]; simp

/-- The logarithm of the bound. -/
lemma bound_log (h : Bireg d e G) (hd : 1 ≤ d) (he : 1 ≤ e) (ed : e ≤ d) :
    (Fintype.card β : ℝ) / d * Real.log (d.descFactorial e : ℝ) = Fintype.card α * phi d e := by
  have c : (Fintype.card α : ℝ) * d = Fintype.card β * e := by exact_mod_cast h.count
  have d0 : (d : ℝ) ≠ 0 := by positivity
  have e0 : (e : ℝ) ≠ 0 := by positivity
  rw [log_desc ed, ← mul_phi]
  field_simp
  linear_combination (-(phi d e)) * c

lemma desc_pos (ed : e ≤ d) : (0 : ℝ) < d.descFactorial e := by
  exact_mod_cast Nat.pos_of_ne_zero fun c => by rw [Nat.descFactorial_eq_zero_iff_lt] at c; omega

theorem upper (h : Bireg d e G) (hd : 1 ≤ d) (he : 1 ≤ e) (ed : e ≤ d) :
    (#(full G) : ℝ) ≤ (d.descFactorial e : ℝ) ^ ((Fintype.card β : ℝ) / d) := by
  have p := desc_pos ed
  rcases (full G).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
  have c : (0 : ℝ) < #(full G) := by exact_mod_cast card_pos.2 h0
  obtain ⟨τ, hτ⟩ := h0
  have o := orders G _ univ rfl τ
  rw [full_eq] at o
  have s := sum_le_sum fun f hf => cost_le h he ed (f := f) hf
  rw [sum_const, nsmul_eq_mul] at s
  rw [← Real.log_le_log_iff c (by positivity), Real.log_rpow p, bound_log h hd he ed]
  exact le_of_mul_le_mul_left (o.trans s) c

/-- Equality makes every step of every order exact. -/
theorem tight_of_eq (h : Bireg d e G) (hd : 1 ≤ d) (he : 1 ≤ e) (ed : e ≤ d)
    (q : (#(full G) : ℝ) = (d.descFactorial e : ℝ) ^ ((Fintype.card β : ℝ) / d)) :
    (full G).Nonempty ∧ ∀ τ, Tight G univ τ := by
  have p := desc_pos ed
  have c : (0 : ℝ) < #(full G) := by rw [q]; positivity
  refine ⟨card_pos.1 (by exact_mod_cast c), fun τ => ?_⟩
  have o := orders G _ univ rfl τ
  unfold Tight
  rw [full_eq] at o ⊢
  have s := sum_le_sum fun f hf => cost_le h he ed (f := f) hf
  rw [sum_const, nsmul_eq_mul] at s
  have l : Real.log #(full G) = Fintype.card α * phi d e := by rw [q, Real.log_rpow p, bound_log h hd he ed]
  rw [← l] at s
  exact le_antisymm o s

/-- Two rows that share a neighbour have the same neighbours. -/
theorem same_row (h : Bireg d e G) (ne : (full G).Nonempty) (t : ∀ τ, Tight G univ τ) {i j : α} {x : β}
    (hi : G i x) (hj : G j x) {y : β} (hy : G i y) : G j y := by
  by_contra hjy
  have ij : i ≠ j := by rintro rfl; exact hjy hy
  have yx : y ≠ x := by rintro rfl; exact hjy hj
  obtain ⟨τ, hτ⟩ := ne
  have ne' : (fill G univ τ).Nonempty := ⟨τ, by rwa [full_eq]⟩
  -- the common number of matchings with one row prescribed
  obtain ⟨-, ex, ti⟩ := tight_step (t τ) (mem_univ i) ne'
  obtain ⟨li, -, -⟩ := tight_step (t τ) (mem_univ i) ne'
  obtain ⟨lj, exj, -⟩ := tight_step (t τ) (mem_univ j) ne'
  obtain ⟨g, hg, gx⟩ := exj x hj (by simp)
  set L : ℝ := left G univ g j with hL
  have L0 : 0 < L := left_pos hg
  have Ld : L * d = #(fill G univ τ) := by rw [← lj g hg, h.free]
  have d0 : (0 : ℝ) < d := by
    have : (0 : ℝ) < #(fill G univ τ) := by exact_mod_cast card_pos.2 ne'
    rw [← Ld] at this
    exact pos_of_mul_pos_right this L0.le
  -- two rows prescribed
  let c : β → ℝ := fun z => #{f ∈ fill G univ τ | f j = x ∧ f i = z}
  have two : ∀ z, G i z → z ≠ x → c z * ((d - if G j z then 1 else 0 : ℕ) : ℝ) = L := by
    intro z hz zx
    obtain ⟨f, hf, fz⟩ := ex z hz (by simp)
    have fj := ti f hf
    have jm : j ∈ (univ : Finset α).erase i := mem_erase.2 ⟨ij.symm, mem_univ _⟩
    obtain ⟨l2, ex2, -⟩ := tight_step fj jm ⟨f, self_mem hf⟩
    obtain ⟨k, hk, kx⟩ := ex2 x hj (by
      intro l hl
      have : l = i := by simpa using hl
      rw [this, fz]; exact zx)
    have a := l2 k hk
    have fr : free G ((univ : Finset α).erase i) f j = d - if G j z then 1 else 0 := by
      rw [free_erase (mem_fill.1 hf).2.2 (mem_univ i), h.free, fz]
    have b : (#(fill G ((univ : Finset α).erase i) f) : ℝ) = L := by
      have := li f hf
      rw [h.free, ← Ld] at this
      exact mul_right_cancel₀ d0.ne' this
    rw [fr, b] at a
    rw [← a]
    congr 1
    change ((#{f ∈ fill G univ τ | f j = x ∧ f i = z} : ℕ) : ℝ) = left G _ k j
    unfold left
    rw [fill_erase jm hk, fill_erase (mem_univ i) hf, filter_filter, fz, kx]
    congr 2
    ext w; simp only [and_comm]
  have parts : ∑ z ∈ (univ.filter fun z => G i z).erase x, c z = L := by
    have : L = #{f ∈ fill G univ τ | f j = x} := by rw [hL]; unfold left; rw [fill_erase (mem_univ j) hg, gx]
    rw [this]
    have maps : ∀ f ∈ (fill G univ τ).filter (fun f => f j = x), f i ∈ (univ.filter fun z => G i z).erase x := by
      intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.1 hf
      obtain ⟨-, h3, h4⟩ := mem_fill.1 h1
      refine mem_erase.2 ⟨fun c => ij (h4 (c.trans h2.symm)), mem_filter.2 ⟨mem_univ _, h3 i (mem_univ i)⟩⟩
    rw [card_eq_sum_card_fiberwise maps]
    push_cast
    apply sum_congr rfl
    intro z _
    change ((#{f ∈ fill G univ τ | f j = x ∧ f i = z} : ℕ) : ℝ) = _
    rw [filter_filter]
  have cd : (#((univ.filter fun z => G i z).erase x) : ℝ) = d - 1 := by
    have := card_erase_add_one (mem_filter.2 ⟨mem_univ x, hi⟩ : x ∈ univ.filter fun z => G i z)
    rw [h.row i] at this
    rw [← this]; push_cast; ring
  have c0 : ∀ z, 0 ≤ c z := fun z => Nat.cast_nonneg _
  have ym : y ∈ (univ.filter fun z => G i z).erase x := mem_erase.2 ⟨yx, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  have d1 : 1 ≤ d := by exact_mod_cast d0
  have lt : ∑ z ∈ (univ.filter fun z => G i z).erase x, ((d : ℝ) - 1) * c z < ∑ z ∈ (univ.filter fun z => G i z).erase x, L := by
    apply sum_lt_sum
    · intro z hz
      obtain ⟨z1, z2⟩ := mem_erase.1 hz
      rw [← two z (mem_filter.1 z2).2 z1, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (c0 z)
      split_ifs
      · rw [Nat.cast_sub d1]; simp
      · simp
    · refine ⟨y, ym, ?_⟩
      have := two y hy yx
      rw [ite_eq_right hjy, Nat.sub_zero] at this
      have : 0 < c y := pos_of_mul_pos_left (by rw [this]; exact L0) d0.le
      linarith
  rw [← mul_sum, parts, sum_const, nsmul_eq_mul, cd] at lt
  exact lt_irrefl _ lt

end DiagonalUpper
