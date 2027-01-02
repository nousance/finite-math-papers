module

public import Review.DiagonalRowsProof.Change
public import Review.DiagonalRowsProof.Tests

@[expose] public section

/-! # The average over the split of two rows

Under the law with prescribed rows, exchange the columns v and w of the rows i and j when the two rows differ at both. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {h m n a c : ℕ} {p : ℝ}

/-- Exchange the columns v and w in the rows i and j. -/
def exch (i j : Fin m) (v w : Fin n) (X : Fin m → Fin n → Bool) : Fin m → Fin n → Bool :=
  if v ∈ dif (X i) (X j) ∧ w ∈ dif (X i) (X j) then fun r l => if r = i ∨ r = j then X r (Equiv.swap v w l) else X r l else X

lemma mem_dif {x y : Fin n → Bool} {l : Fin n} : l ∈ dif x y ↔ x l ≠ y l := by simp [dif]

lemma exch_row {i j k : Fin m} (v w : Fin n) (X : Fin m → Fin n → Bool) (h1 : k ≠ i) (h2 : k ≠ j) : exch i j v w X k = X k := by
  unfold exch; split_ifs <;> simp [h1, h2]

lemma swap_mem {I : Finset (Fin n)} {v w : Fin n} (hv : v ∈ I) (hw : w ∈ I) (l : Fin n) : Equiv.swap v w l ∈ I ↔ l ∈ I := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hv, hw]
  · subst h2; simp [hv, hw]
  · rfl

lemma exch_dif {i j : Fin m} (v w : Fin n) (X : Fin m → Fin n → Bool) :
    dif (exch i j v w X i) (exch i j v w X j) = dif (X i) (X j) := by
  unfold exch
  split_ifs with hc
  · ext l
    rw [mem_dif]
    simp only [true_or, or_true, if_true]
    rw [← mem_dif]
    exact swap_mem hc.1 hc.2 l
  · rfl

lemma exch_exch {i j : Fin m} (v w : Fin n) (X : Fin m → Fin n → Bool) : exch i j v w (exch i j v w X) = X := by
  by_cases hc : v ∈ dif (X i) (X j) ∧ w ∈ dif (X i) (X j)
  · have hc' : v ∈ dif (exch i j v w X i) (exch i j v w X j) ∧ w ∈ dif (exch i j v w X i) (exch i j v w X j) := by
      rw [exch_dif]; exact hc
    funext r l
    rw [exch, if_pos hc']
    by_cases hr : r = i ∨ r = j
    · simp only [if_pos hr]
      rw [exch, if_pos hc]
      simp only [if_pos hr]
      rw [Equiv.swap_apply_self]
    · simp only [if_neg hr]
      rw [exch, if_pos hc]
      simp only [if_neg hr]
  · have e : exch i j v w X = X := by rw [exch, if_neg hc]
    rw [e, e]

lemma two_rows {i j : Fin m} (ij : i ≠ j) (f : Fin m → ℕ) : ∑ r, f r = f i + f j + ∑ r ∈ univ \ {i, j}, f r := by
  rw [← sum_sdiff (subset_univ ({i, j} : Finset (Fin m))), sum_pair ij, add_comm]

lemma exch_comp {i j : Fin m} (ij : i ≠ j) (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool) (hi : ∀ q, ρ q ≠ i) (hj : ∀ q, ρ q ≠ j)
    (v w : Fin n) {X : Fin m → Fin n → Bool} (hX : X ∈ comp a c ρ U) : exch i j v w X ∈ comp a c ρ U := by
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.1 hX
  refine mem_filter.2 ⟨mem_univ _, ⟨fun r => ?_, fun l => ?_⟩, fun q => by rw [exch_row v w X (hi q) (hj q), h3]⟩
  · rw [← h1 r]
    unfold exch
    split_ifs with hc
    · by_cases hr : r = i ∨ r = j
      · simp only [if_pos hr]
        refine card_bij' (fun l _ => Equiv.swap v w l) (fun l _ => Equiv.swap v w l) ?_ ?_ ?_ ?_ <;> simp
      · simp only [if_neg hr]
    · rfl
  · rw [← h2 l]
    by_cases hc : v ∈ dif (X i) (X j) ∧ w ∈ dif (X i) (X j)
    swap
    · rw [exch, if_neg hc]
    have cnt : ∀ Z : Fin m → Fin n → Bool, #{r | Z r l = true} = ∑ r, (Z r l).toNat := fun Z => ones fun r => Z r l
    rw [cnt, cnt, two_rows ij, two_rows ij fun r => (X r l).toNat]
    have rest : ∑ r ∈ univ \ {i, j}, (exch i j v w X r l).toNat = ∑ r ∈ univ \ {i, j}, (X r l).toNat := by
      refine sum_congr rfl fun r hr => ?_
      have : r ≠ i ∧ r ≠ j := by simpa [not_or] using hr
      rw [exch_row v w X this.1 this.2]
    rw [rest]
    congr 1
    have A := mem_dif.1 hc.1
    have B := mem_dif.1 hc.2
    have e : ∀ r, r = i ∨ r = j → exch i j v w X r l = X r (Equiv.swap v w l) := by
      intro r hr; rw [exch, if_pos hc]; simp only [if_pos hr]
    rw [e i (Or.inl rfl), e j (Or.inr rfl), Equiv.swap_apply_def]
    split_ifs with s1 s2
    · subst s1; revert A B; cases X i l <;> cases X j l <;> cases X i w <;> cases X j w <;> simp
    · subst s2; revert A B; cases X i l <;> cases X j l <;> cases X i v <;> cases X j v <;> simp
    · rfl

/-- The difference of the rows i and j. -/
def eps (i j : Fin m) (X : Fin m → Fin n → Bool) (l : Fin n) : ℝ := bit 0 (X i l) - bit 0 (X j l)

lemma eps_bit (p : ℝ) (i j : Fin m) (X : Fin m → Fin n → Bool) (l : Fin n) : eps i j X l = bit p (X i l) - bit p (X j l) := by
  unfold eps bit; ring

lemma eps_sq (i j : Fin m) (X : Fin m → Fin n → Bool) (l : Fin n) : eps i j X l ^ 2 = if l ∈ dif (X i) (X j) then 1 else 0 := by
  simp only [mem_dif]
  unfold eps bit; cases X i l <;> cases X j l <;> simp

/-- One pair of columns: the two signs have product -1/(b-1) on average. -/
lemma sign_pair {i j : Fin m} (ij : i ≠ j) (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool) (hi : ∀ q, ρ q ≠ i) (hj : ∀ q, ρ q ≠ j)
    {u v : Fin n} (uv : u ≠ v) (C : (Fin m → Fin n → Bool) → ℝ) (hC : ∀ w X, C (exch i j v w X) = C X)
    (C0 : ∀ X, v ∉ dif (X i) (X j) → C X = 0) (C1 : ∀ X, u ∉ dif (X i) (X j) → C X = 0) :
    ∑ X ∈ comp a c ρ U, C X * ((#(dif (X i) (X j)) : ℝ) - 1) * (eps i j X u * eps i j X v) = -∑ X ∈ comp a c ρ U, C X := by
  -- exchange v and w
  have ex : ∀ w ∈ (univ.erase u).erase v, ∑ X ∈ comp a c ρ U, C X * eps i j X w ^ 2 * (eps i j X u * eps i j X v) =
      ∑ X ∈ comp a c ρ U, C X * (eps i j X u * eps i j X w) := by
    intro w hw
    have wv : w ≠ v := (mem_erase.1 hw).1
    have wu : w ≠ u := (mem_erase.1 (mem_erase.1 hw).2).1
    refine sum_bij' (fun X _ => exch i j v w X) (fun X _ => exch i j v w X) (fun X hX => exch_comp ij ρ U hi hj v w hX)
      (fun X hX => exch_comp ij ρ U hi hj v w hX) (fun X _ => exch_exch v w X) (fun X _ => exch_exch v w X) ?_
    intro X _
    rw [hC]
    by_cases h1 : v ∈ dif (X i) (X j)
    swap
    · rw [C0 X h1]; ring
    by_cases h2 : w ∈ dif (X i) (X j)
    · have hc := And.intro h1 h2
      have e : ∀ l, eps i j (exch i j v w X) l = eps i j X (Equiv.swap v w l) := by
        intro l; unfold eps; rw [exch, if_pos hc]; simp
      rw [e, e, Equiv.swap_apply_of_ne_of_ne uv wu.symm, Equiv.swap_apply_right, eps_sq, if_pos h2]; ring
    · have hc : ¬(v ∈ dif (X i) (X j) ∧ w ∈ dif (X i) (X j)) := fun q => h2 q.2
      have z : eps i j X w = 0 := by
        have := eps_sq i j X w
        rw [if_neg h2] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      rw [exch, if_neg hc, z]; ring
  have S := sum_congr rfl ex
  rw [sum_comm, sum_comm (s := (univ.erase u).erase v)] at S
  have key : ∑ X ∈ comp a c ρ U, (C X * ((#(dif (X i) (X j)) : ℝ) - 1) * (eps i j X u * eps i j X v) + C X) = 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib] at S
    rw [← S]
    refine sum_congr rfl fun X hX => ?_
    have pull : ∀ f : Fin n → ℝ, ∑ w ∈ (univ.erase u).erase v, f w = ∑ w, f w - f u - f v := by
      intro f
      have h1 := add_sum_erase univ f (mem_univ u)
      have h2 := add_sum_erase (univ.erase u) f (mem_erase.2 ⟨uv.symm, mem_univ v⟩)
      linarith
    rw [← sum_mul, ← mul_sum, pull, ← mul_sum, ← mul_sum, pull]
    have s0 : ∑ l, eps i j X l = 0 := by
      have r := (mem_filter.1 hX).2.1.1
      unfold eps bit
      rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, real_ones (r i), real_ones (r j)]; ring
    have s1 : ∑ l, eps i j X l ^ 2 = #(dif (X i) (X j)) := by simp only [eps_sq]; simp
    rw [s0, s1]
    by_cases h1 : v ∈ dif (X i) (X j)
    swap
    · rw [C0 X h1]; ring
    by_cases h2 : u ∈ dif (X i) (X j)
    swap
    · rw [C1 X h2]; ring
    have q1 := eps_sq i j X v
    have q2 := eps_sq i j X u
    rw [if_pos h1] at q1
    rw [if_pos h2] at q2
    rw [q1, q2]
    linear_combination (-(C X)) * q2
  rw [sum_add_distrib] at key
  linarith

/-- T_ijk - D_ijk for the rows of X. -/
def tdiff (p : ℝ) (X : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ :=
  (lap p (X i) (X k) - lap p (X j) (X k)) ^ 2 - ∑ l ∈ dif (X i) (X j), bit p (X k l) ^ 2

/-- The average over the split of rows i and j. -/
theorem split_average (ha : (a : ℝ) = p * n) {i j k : Fin m} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (ρ : Fin h ↪ Fin m)
    (U : Fin h → Fin n → Bool) (hi : ∀ q, ρ q ≠ i) (hj : ∀ q, ρ q ≠ j) :
    avU a c ρ U (fun X => tdiff p X i j k) = avU a c ρ U (fun X => core p (dif (X i) (X j)) (X k)) := by
  unfold avU
  congr 1
  let C : Fin n → Fin n → (Fin m → Fin n → Bool) → ℝ := fun u v X =>
    if u ∈ dif (X i) (X j) ∧ v ∈ dif (X i) (X j) then bit p (X k u) * bit p (X k v) / ((#(dif (X i) (X j)) : ℝ) - 1) else 0
  have pair : ∀ u, ∀ v ∈ univ.erase u,
      ∑ X ∈ comp a c ρ U, C u v X * ((#(dif (X i) (X j)) : ℝ) - 1) * (eps i j X u * eps i j X v) = -∑ X ∈ comp a c ρ U, C u v X := by
    intro u v hv
    refine sign_pair ij ρ U hi hj (ne_of_mem_erase hv).symm (C u v) ?_ ?_ ?_
    · intro w X; simp only [C]; rw [exch_dif, exch_row v w X ki kj]
    · intro X h; simp [C, h]
    · intro X h; simp [C, h]
  have tot := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun u _ => sum_congr rfl (pair u)
  have cm : ∀ f : Fin n → Fin n → (Fin m → Fin n → Bool) → ℝ, ∑ u, ∑ v ∈ univ.erase u, ∑ X ∈ comp a c ρ U, f u v X =
      ∑ X ∈ comp a c ρ U, ∑ u, ∑ v ∈ univ.erase u, f u v X := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  simp only [← sum_neg_distrib] at tot
  rw [cm, cm] at tot
  have off : ∀ f : Fin n → ℝ, ∑ u, ∑ v ∈ univ.erase u, f u * f v = (∑ u, f u) ^ 2 - ∑ u, f u ^ 2 := by
    intro f
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← add_sum_erase univ _ (mem_univ u)]; ring
  refine Eq.trans (sum_congr rfl fun X hX => ?_) (tot.trans (sum_congr rfl fun X hX => ?_))
  · -- the left side
    have r := (mem_filter.1 hX).2.1.1
    have b1 : (#(dif (X i) (X j)) : ℝ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast dif_ne_one ha (mem_filter.2 ⟨mem_univ _, r i⟩) (mem_filter.2 ⟨mem_univ _, r j⟩)
    have e : ∀ u v, C u v X * ((#(dif (X i) (X j)) : ℝ) - 1) * (eps i j X u * eps i j X v) =
        (eps i j X u * bit p (X k u)) * (eps i j X v * bit p (X k v)) := by
      intro u v
      have z : ∀ w, w ∉ dif (X i) (X j) → eps i j X w = 0 := by
        intro w hw
        have := eps_sq i j X w
        rw [if_neg hw] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      simp only [C]
      split_ifs with hc
      · field_simp
      · rw [not_and_or] at hc
        rcases hc with hc | hc <;> rw [z _ hc] <;> ring
    simp only [e]
    rw [off]
    unfold tdiff
    congr 1
    · congr 1
      unfold lap
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by rw [eps_bit p]; ring
    · simp only [mul_pow, eps_sq, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  · -- the right side
    have e : ∀ u v, -C u v X = -(((#(dif (X i) (X j)) : ℝ) - 1)⁻¹ *
        ((if u ∈ dif (X i) (X j) then bit p (X k u) else 0) * (if v ∈ dif (X i) (X j) then bit p (X k v) else 0))) := by
      intro u v
      simp only [C]
      by_cases h1 : u ∈ dif (X i) (X j) <;> by_cases h2 : v ∈ dif (X i) (X j) <;> simp [h1, h2]
      ring
    simp only [e]
    have fac : ∀ (K : ℝ) (f : Fin n → ℝ), ∑ u, ∑ v ∈ univ.erase u, -(K * (f u * f v)) = -(K * ∑ u, ∑ v ∈ univ.erase u, f u * f v) := by
      intro K f; simp only [sum_neg_distrib, mul_sum]
    rw [fac _ fun u => if u ∈ dif (X i) (X j) then bit p (X k u) else 0, off]
    unfold core
    simp only [ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
    ring

end DiagonalRows
