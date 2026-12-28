module

public import Review.CliqueWindowProof.Merge
public import Review.CliqueTopologyProof.SmallOrders

@[expose] public section

/-! # Windows

Points on one side of a core see a prefix of the core and a subset of the window after it. Windows
that follow one another can be used together. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-- With `ν` further points on one side of a core of `κ` points, all of which see the first `j` core
points and none of which sees a core point after the first `j + w`, exactly `2^j·v` antichains meet the
further points. -/
def Fits (κ j w v ν : ℕ) : Prop :=
  ∃ G : Frame (Fin κ) (Fin ν), G.Up ∧ (∀ x, ∀ c : Fin κ, c.val < j → c ∈ G.sees x) ∧
    (∀ x, ∀ c ∈ G.sees x, c.val < j+w) ∧ G.meeting = 2^j*v

variable {κ j w w' v v' ν ν' : ℕ}

theorem Fits.zero : Fits κ j w 0 0 := by
  refine ⟨⟨fun _ => 1, fun _ => ∅, fun _ => one_ne_zero, fun x => x.elim0⟩, fun x => x.elim0,
    fun x => x.elim0, fun x => x.elim0, ?_⟩
  rw [Frame.meeting_eq, mul_zero]
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨x, -⟩ := (mem_filter.mp hS).2.2
  exact x.elim0

theorem Fits.wider (h : Fits κ j w v ν) (hw : w ≤ w') : Fits κ j w' v ν := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  exact ⟨G, h1, h2, fun x c hc => (h3 x c hc).trans_le (by omega), h4⟩

/-- Two windows that follow one another. -/
theorem Fits.append (h : Fits κ j w v ν) (h' : Fits κ (j+w) w' v' ν') :
    Fits κ j (w+w') (v+2^w*v') (ν+ν') := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  obtain ⟨G', h1', h2', h3', h4'⟩ := h'
  obtain ⟨F, f1, f2, f3⟩ := G.merge True G' h1' fun x _ y c hc => h2' y c (h3 x c hc)
  obtain ⟨E, e1, e2⟩ := F.rename finSumFinEquiv.symm
  refine ⟨E, fun x => ?_, fun x c hc => ?_, fun x c hc => ?_, ?_⟩
  · rw [(e1 x).1]
    rcases finSumFinEquiv.symm x with y | y
    · rw [(f1 y).1]
      exact h1 y
    · exact (f2 y).1.mpr trivial
  · rw [(e1 x).2]
    rcases finSumFinEquiv.symm x with y | y
    · rw [(f1 y).2]
      exact h2 y c hc
    · rw [(f2 y).2]
      exact h2' y c (by omega)
  · rw [(e1 x).2] at hc
    revert hc
    rcases finSumFinEquiv.symm x with y | y <;> intro hc
    · rw [(f1 y).2] at hc
      have := h3 y c hc
      omega
    · rw [(f2 y).2] at hc
      have := h3' y c hc
      omega
  · rw [e2, f3, h4, h4', pow_add]
    ring

/-- One point that sees the first `j + w` core points. -/
theorem Fits.single (h : j + w ≤ κ) : Fits κ j w (2^w) 1 := by
  refine ⟨⟨fun _ => 1, fun _ => univ.filter fun c => c.val < j+w, fun _ => one_ne_zero,
    fun _ _ _ h => absurd h (lt_irrefl _)⟩, fun _ => one_pos, fun _ c hc => ?_, fun _ c hc => ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  · exact (mem_filter.mp hc).2
  · generalize hG : (Frame.mk _ _ _ _ : Frame (Fin κ) (Fin 1)) = G
    rw [G.meeting_one fun x y => congrArg _ (Subsingleton.elim x y),
      show (univ : Finset (Fin 1)) = {0} from rfl, Frame.part_single, ← pow_add]
    congr 1
    subst hG
    change #(univ.filter fun c : Fin κ => c.val < j+w) = _
    rw [Fin.card_filter_val_lt]
    exact min_eq_right h

/-! ## Powers of two -/

/-- Points that are alone on their levels. -/
theorem Fits.powers {l : List ℕ} : ∀ {j : ℕ}, l.Pairwise (· ≤ ·) → (∀ i ∈ l, j ≤ i ∧ i ≤ κ) → j ≤ κ →
    ∀ x, (l.map (2^·)).sum = 2^j*x → Fits κ j (κ-j) x l.length := by
  induction l with
  | nil =>
    intro j _ _ _ x hx
    have : x = 0 := by
      have h := Nat.two_pow_pos j
      rcases Nat.eq_zero_or_pos x with h' | h'
      · exact h'
      · have := Nat.mul_pos h h'
        simp at hx
        omega
    subst this
    exact Fits.zero
  | cons i l ih =>
    intro j sorted range hj x hx
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp sorted
    obtain ⟨r1, r2⟩ := range i List.mem_cons_self
    have div : 2^i ∣ (l.map (2^·)).sum := by
      refine List.dvd_sum fun a ha => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact pow_dvd_pow 2 (h1 k hk)
    obtain ⟨z, hz⟩ := div
    have rest := ih h2 (fun k hk => ⟨h1 k hk, (range k (List.mem_cons_of_mem _ hk)).2⟩) r2 z hz
    have first : Fits κ j (i-j) (2^(i-j)) 1 := Fits.single (by omega)
    have both := first.append (w' := κ-i) (v' := z) (ν' := l.length) (by
      rw [show j + (i-j) = i by omega]
      exact rest)
    have e : 2^(i-j) + 2^(i-j)*z = x := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) ?_
      rw [← hx, List.map_cons, List.sum_cons, hz, mul_add, ← mul_assoc, ← pow_add,
        show j + (i-j) = i by omega]
    rw [e, show i-j+(κ-i) = κ-j by omega, add_comm 1] at both
    exact both

/-! ## The number of ones -/

/-- The number of ones in the binary expansion. -/
def ones (v : ℕ) : ℕ := (Nat.digits 2 v).count 1

theorem ones_zero : ones 0 = 0 := by simp [ones]

theorem ones_step (v : ℕ) : ones v = v%2 + ones (v/2) := by
  rcases Nat.eq_zero_or_pos v with rfl | h
  · simp [ones_zero]
  · unfold ones
    rw [Nat.digits_def' one_lt_two h]
    rcases Nat.mod_two_eq_zero_or_one v with e | e <;> rw [e] <;> simp [add_comm]

theorem ones_add (w a b : ℕ) (h : a < 2^w) : ones (a + 2^w*b) = ones a + ones b := by
  induction w generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using h
    simp [ones_zero]
  | succ w ih =>
    rw [pow_succ] at h
    have e : a + 2^(w+1)*b = a + 2*(2^w*b) := by rw [pow_succ]; ring
    rw [ones_step, ones_step a, e, show (a + 2*(2^w*b))%2 = a%2 by omega,
      show (a + 2*(2^w*b))/2 = a/2 + 2^w*b by omega, ih _ (by omega), add_assoc]

theorem ones_pow (w : ℕ) : ones (2^w) = 1 := by
  have h := ones_add w 0 1 (Nat.two_pow_pos w)
  rw [zero_add, mul_one, ones_zero, zero_add] at h
  rw [h]
  decide +kernel

theorem ones_pos {v : ℕ} (h : v ≠ 0) : 0 < ones v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rw [ones_step]
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · have := ih (v/2) (by omega) (by omega)
      omega
    · omega

theorem ones_le {w v : ℕ} (h : v < 2^w) : ones v ≤ w := by
  induction w generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using h
    simp [ones_zero]
  | succ w ih =>
    rw [pow_succ] at h
    have := ih (v := v/2) (by omega)
    rw [ones_step]
    omega

/-- The lowest one is at the place `i`. -/
theorem lowest {v : ℕ} (h : v ≠ 0) : ∃ i, v = 2^i + 2^(i+1)*(v/2^(i+1)) ∧ ones v = 1 + ones (v/2^(i+1)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · obtain ⟨i, h1, h2⟩ := ih (v/2) (by omega) (by omega)
      have e1 : v/2/2^(i+1) = v/2^(i+1+1) := by rw [Nat.div_div_eq_div_mul, pow_succ' 2 (i+1)]
      rw [e1] at h1 h2
      refine ⟨i+1, ?_, ?_⟩
      · generalize v/2^(i+1+1) = x at *
        have : 2^(i+1) + 2^(i+1+1)*x = 2*(2^i + 2^(i+1)*x) := by ring
        omega
      · rw [ones_step, e, h2]
        omega
    · refine ⟨0, by simp; omega, ?_⟩
      rw [ones_step, e]
      simp

/-- One point for each one. -/
theorem Fits.singles {w : ℕ} : ∀ {j v : ℕ}, j + w ≤ κ → v < 2^w → Fits κ j w v (ones v) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro j v hκ hv
    by_cases h0 : v = 0
    · subst h0
      rw [ones_zero]
      exact Fits.zero
    obtain ⟨i, h1, h2⟩ := lowest h0
    generalize hx : v/2^(i+1) = x at h1 h2
    have hi : i < w := by
      by_contra hlt
      have := Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hlt)
      omega
    have hx' : x < 2^(w-(i+1)) := by
      rw [← hx, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        Nat.sub_add_cancel (by omega)]
      exact hv
    have h3 := ((Fits.single (κ := κ) (j := j) (w := i) (by omega)).wider
      (Nat.le_succ i)).append (ih (w-(i+1)) (by omega) (j := j+(i+1)) (by omega) hx')
    rw [← h1, ← h2, show i+1+(w-(i+1)) = w by omega] at h3
    exact h3

/-- Split off the lowest one. -/
theorem Fits.split {w i v ν : ℕ} (hκ : j + w ≤ κ) (hi : i < w)
    (e : v = 2^i + 2^(i+1)*(v/2^(i+1)))
    (h : Fits κ (j+(i+1)) (w-(i+1)) (v/2^(i+1)) ν) : Fits κ j w v (ν+1) := by
  have h3 := ((Fits.single (κ := κ) (j := j) (w := i) (by omega)).wider (Nat.le_succ i)).append h
  rw [← e, show i+1+(w-(i+1)) = w by omega, add_comm 1] at h3
  exact h3

end CliqueTopology
