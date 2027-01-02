module

public import Review.ExpansionSuppMoreProof.Witnesses

@[expose] public section

/-! # The second witness: an average and repeated coordinates -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Correction
open scoped Classical

variable {k d : ℕ}

def fst2 : Fin (k+1+2) := ⟨0, by omega⟩
def snd2 : Fin (k+1+2) := ⟨1, by omega⟩
def mid2 : Fin (k+1+2) := ⟨2, by omega⟩
def rep (i : Fin k) : Fin (k+1+2) := ⟨i.val+3, by omega⟩

theorem label2 (i : Fin (k+1+2)) : i = fst2 ∨ i = snd2 ∨ i = mid2 ∨ ∃ a, i = rep a := by
  rcases Nat.lt_or_ge i.val 3 with h | h
  · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨i.val-3, by omega⟩, Fin.ext (by change _ = i.val-3+3; omega)⟩))

theorem avg_zero (a : Fin (k+1+2)) : V.averageRows (k+1) 0 a =
    if a.val < 2 then 1/2 else if a.val = 2 then -1 else 0 := ite_eq_left (Fin.val_zero _)

theorem avg_succ (i : Fin k) (a : Fin (k+1+2)) : V.averageRows (k+1) i.succ a =
    if a.val = 0 then 1 else if a.val = i.val + 1 + 2 then -1 else 0 := ite_eq_right (by simp)

theorem average_iff (x : Fin (k+1+2) → ℝ) : V.Satisfies (V.average (k+1)) x ↔
    x fst2 / 2 + x snd2 / 2 = x mid2 ∧ ∀ i : Fin k, x fst2 = x (rep i) := by
  rw [V.average, satisfies_rows, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [sum_three (i := fst2) (j := snd2) (l := mid2) (fun h => by have := Fin.mk.inj h; omega)
      (fun h => by have := Fin.mk.inj h; omega) (fun h => by have := Fin.mk.inj h; omega)]
    · rw [avg_zero, avg_zero, avg_zero]
      rw [ite_eq_left (show (fst2 : Fin (k+1+2)).val < 2 by simp [fst2]),
        ite_eq_left (show (snd2 : Fin (k+1+2)).val < 2 by simp [snd2]),
        ite_eq_right (show ¬ (mid2 : Fin (k+1+2)).val < 2 by simp [mid2]),
        ite_eq_left (show (mid2 : Fin (k+1+2)).val = 2 from rfl)]
      constructor <;> intro h <;> linarith
    · intro a h1 h2 h3
      have h1 : a.val ≠ 0 := fun h => h1 (Fin.ext h)
      have h2 : a.val ≠ 1 := fun h => h2 (Fin.ext h)
      have h3 : a.val ≠ 2 := fun h => h3 (Fin.ext h)
      rw [avg_zero, ite_eq_right (by omega), ite_eq_right h3, zero_mul]
  · rw [sum_two (i := fst2) (j := rep i) (fun h => by have := Fin.mk.inj h; omega)]
    · rw [avg_succ, avg_succ, ite_eq_left (show (fst2 : Fin (k+1+2)).val = 0 from rfl),
        ite_eq_right (show ¬ (rep i).val = 0 by simp [rep]), ite_eq_left (show (rep i).val = i.val+1+2 from rfl)]
      constructor <;> intro h <;> linarith
    · intro a h1 h2
      have h1 : a.val ≠ 0 := fun h => h1 (Fin.ext h)
      have h2 : a.val ≠ i.val+1+2 := fun h => h2 (Fin.ext h)
      rw [avg_succ, ite_eq_right h1, ite_eq_right h2, zero_mul]

theorem average_finrank : finrank ℝ (V.average (k+1)) = k+1 := by
  let p : Fin (k+1) → Fin (k+1+2) := fun i => ⟨i.val+2, by omega⟩
  refine (finrank_of_private (V.averageRows (k+1)) p ?_ ?_).trans (Fintype.card_fin _)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [avg_zero, ite_eq_right (by simp [p]), ite_eq_left (by simp [p])]
      norm_num
    · rw [avg_succ, ite_eq_right (by simp [p]), ite_eq_left (by simp [p])]
      norm_num
  · intro i j h
    have h : i.val ≠ j.val := fun e => h (Fin.ext e)
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · intro h
      rw [Fin.val_zero] at h
      rw [avg_zero, ite_eq_right (by simp [p]), ite_eq_right (by simp only [p]; omega)]
    · intro h
      rw [Fin.val_succ] at h
      rw [avg_succ, ite_eq_right (by simp [p]), ite_eq_right (by simp only [p]; omega)]

theorem average_active : V.active (V.average (k+1)) = univ := by
  refine eq_univ_of_forall fun i => ?_
  rcases label2 i with rfl | rfl | rfl | ⟨a, rfl⟩
  · refine mem_active_of (i := 0) ?_
    rw [avg_zero, ite_eq_left (by simp [fst2])]
    norm_num
  · refine mem_active_of (i := 0) ?_
    rw [avg_zero, ite_eq_left (by simp [snd2])]
    norm_num
  · refine mem_active_of (i := 0) ?_
    rw [avg_zero, ite_eq_right (by simp [mid2]),
      ite_eq_left (show (mid2 : Fin (k+1+2)).val = 2 from rfl)]
    norm_num
  · refine mem_active_of (i := a.succ) ?_
    rw [avg_succ, ite_eq_right (by simp [rep]), ite_eq_left (show (rep a).val = a.val+1+2 from rfl)]
    norm_num

/-- Signs with equal halves are equal. -/
theorem half_signs {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (h : a / 2 + b / 2 = c) : b = a ∧ c = a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | (constructor <;> rfl) | (norm_num at h)

theorem average_signs (y : Fin (k+1+2) → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    V.Satisfies (V.average (k+1)) y ↔ (∀ i, y i = 1) ∨ ∀ i, y i = -1 := by
  rw [average_iff]
  constructor
  · rintro ⟨h, hr⟩
    obtain ⟨h1, h2⟩ := half_signs (hy _) (hy _) (hy _) h
    have : ∀ i, y i = y fst2 := by
      intro i
      rcases label2 i with rfl | rfl | rfl | ⟨a, rfl⟩
      · rfl
      · exact h1
      · exact h2
      · exact (hr a).symm
    rcases hy fst2 with h | h
    · exact Or.inl fun i => (this i).trans h
    · exact Or.inr fun i => (this i).trans h
  · rintro (h | h)
    · simp only [h]
      norm_num
    · simp only [h]
      norm_num

theorem average_mass : V.mass 0 0 (V.average (k+1)) = (1/2)^(k+1+1) := by
  have e : (univ.filter fun y : Fin (k+1+2) → Bool =>
      V.Satisfies (V.average (k+1)) fun i => V.sign (y i)) = {fun _ => true, fun _ => false} := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ y), average_signs _ fun i => sg_cases (y i), mem_insert,
      mem_singleton, funext_iff, funext_iff]
    have h1 : V.sign true = 1 := rfl
    have h2 : V.sign false = -1 := rfl
    refine or_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · rw [← h1]
      exact ⟨sg_inj, congrArg _⟩
    · rw [← h2]
      exact ⟨sg_inj, congrArg _⟩
  rw [mass_count, e, card_pair (fun h => by simpa using congrFun h fst2), one_div_pow]
  rw [pow_succ _ (k+1+1)]
  push_cast
  field_simp

/-- A zero is possible only at the average, and then the first two signs are opposite. -/
theorem average_one (i : Fin (k+1+2)) :
    V.one (V.average (k+1)) i = if i.val = 2 then 2 * (1/2)^(k+1+1) else 0 := by
  have hv : ∀ (y : Fin (k+1+2) → Bool) (a : Fin (k+1+2)), a ≠ i →
      Function.update (fun j => V.sign (y j)) i 0 a = V.sign (y a) := fun y a h => Function.update_of_ne h _ _
  have n01 : (fst2 : Fin (k+1+2)) ≠ snd2 := fun h => by have := Fin.mk.inj h; omega
  have n02 : (fst2 : Fin (k+1+2)) ≠ mid2 := fun h => by have := Fin.mk.inj h; omega
  have n12 : (snd2 : Fin (k+1+2)) ≠ mid2 := fun h => by have := Fin.mk.inj h; omega
  have n0r : ∀ a : Fin k, (fst2 : Fin (k+1+2)) ≠ rep a := fun a h => by have := Fin.mk.inj h; omega
  have n1r : ∀ a : Fin k, (snd2 : Fin (k+1+2)) ≠ rep a := fun a h => by have := Fin.mk.inj h; omega
  have n2r : ∀ a : Fin k, (mid2 : Fin (k+1+2)) ≠ rep a := fun a h => by have := Fin.mk.inj h; omega
  split
  · rename_i hi
    obtain rfl : i = mid2 := Fin.ext hi
    let p : Option (Fin k) → Fin (k+1+2) := fun o => o.elim snd2 rep
    let f : Option (Fin k) → (Fin (k+1+2) → Bool) → Bool := fun o y => match o with
      | none => !y fst2
      | some _ => y fst2
    have hp : Function.Injective p := by
      intro o o' h
      cases o <;> cases o'
      · rfl
      · exact absurd h (n1r _)
      · exact absurd h.symm (n1r _)
      · have := Fin.mk.inj h
        exact congrArg some (Fin.ext (by omega))
    have h0 : (fst2 : Fin (k+1+2)) ∉ Set.range p := by
      rintro ⟨o, ho⟩
      cases o
      · exact n01 ho.symm
      · exact n0r _ ho.symm
    have h := card_fixed p hp f fun o x y hxy => by
      cases o <;> simp only [f, hxy _ h0]
    rw [Fintype.card_option, Fintype.card_fin] at h
    have e : (univ.filter fun y : Fin (k+1+2) → Bool =>
        V.Satisfies (V.average (k+1)) (Function.update (fun j => V.sign (y j)) mid2 0)) =
        univ.filter fun y => ∀ o, y (p o) = f o y := by
      refine filter_congr fun y _ => ?_
      rw [average_iff, hv y _ n02, hv y _ n12, Function.update_self]
      constructor
      · rintro ⟨h1, h2⟩ o
        cases o with
        | none =>
          change y snd2 = !y fst2
          have h1' : V.sign true = 1 := rfl
          have h2' : V.sign false = -1 := rfl
          generalize y fst2 = a at *
          generalize y snd2 = b at *
          cases a <;> cases b <;> simp only [h1', h2'] at h1 ⊢ <;> first | rfl | (norm_num at h1)
        | some a =>
          have := h2 a
          rw [hv y _ (n2r a).symm] at this
          exact (sg_inj this).symm
      · intro h
        have h1 : y snd2 = !y fst2 := h none
        refine ⟨?_, fun a => ?_⟩
        · rw [h1]
          have h1' : V.sign true = 1 := rfl
          have h2' : V.sign false = -1 := rfl
          generalize y fst2 = a
          cases a <;> simp only [Bool.not_true, Bool.not_false, h1', h2'] <;> norm_num
        · rw [hv y _ (n2r a).symm, show y (rep a) = y fst2 from h (some a)]
    have h' : ((univ.filter fun y : Fin (k+1+2) → Bool =>
        V.Satisfies (V.average (k+1)) (Function.update (fun j => V.sign (y j)) mid2 0)).card : ℝ) *
          2^(k+1) = 2^(k+1+2) := by
      rw [e]
      convert (by exact_mod_cast h : ((univ.filter fun y : Fin (k+1+2) → Bool =>
        ∀ o, y (p o) = f o y).card : ℝ) * 2^(k+1) = 2^(k+1+2))
    rw [V.one, div_eq_iff (by positivity), one_div_pow, pow_succ _ (k+1)]
    have h2 : ((2:ℝ)^(k+1)) ≠ 0 := by positivity
    rw [← mul_right_cancel_iff_of_pos (show (0:ℝ) < 2^(k+1) by positivity), h']
    field_simp
  · rename_i hi
    have hi' : i ≠ mid2 := fun h => hi (by rw [h]; rfl)
    rw [V.one, filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_div]
    intro y _ hy
    rw [average_iff] at hy
    obtain ⟨h1, h2⟩ := hy
    rw [hv y mid2 (Ne.symm hi')] at h1
    have s0 := sg_cases (y fst2)
    have s1 := sg_cases (y snd2)
    have s2 := sg_cases (y mid2)
    rcases label2 i with rfl | rfl | rfl | ⟨a, rfl⟩
    · rw [Function.update_self, hv y _ n01.symm] at h1
      rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rw [s1, s2] at h1 <;> norm_num at h1
    · rw [Function.update_self, hv y _ n01] at h1
      rcases s0 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rw [s1, s2] at h1 <;> norm_num at h1
    · exact hi' rfl
    · have := h2 a
      rw [Function.update_self, hv y _ (n0r a)] at this
      rcases s0 with s0 | s0 <;> rw [s0] at this <;> norm_num at this

theorem average_span (y : Fin (k+1+2) → ℝ) : V.Satisfies (V.average (k+1)) y ↔ y ∈ Submodule.span ℝ
    {fun _ => 1, fun i => if i.val = 1 then -1 else if i.val = 2 then 0 else 1} := by
  rw [average_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨y mid2, y fst2 - y mid2, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases label2 i with rfl | rfl | rfl | ⟨a, rfl⟩
    · simp [fst2]
    · rw [ite_eq_left (show (snd2 : Fin (k+1+2)).val = 1 from rfl)]
      linarith
    · simp [mid2]
    · rw [ite_eq_right (show ¬ (rep a).val = 1 by simp [rep]),
        ite_eq_right (show ¬ (rep a).val = 2 by simp [rep]), ← h2 a]
      ring
  · rintro ⟨a, b, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, fun i => ?_⟩
    · simp [fst2, snd2, mid2]
      ring
    · simp [fst2, rep]

theorem average_facts (hd : 1 ≤ d) : finrank ℝ (V.average d) = d ∧
    V.mass 0 0 (V.average d) = (1/2)^(d+1) ∧ V.active (V.average d) = univ ∧
    (∀ i, V.one (V.average d) i = if i.val = 2 then 2 * (1/2)^(d+1) else 0) ∧
    V.gain (V.average d) = 2 ∧
    (∀ y : Fin (d+2) → ℝ, (∀ i, y i = 1 ∨ y i = -1) →
      (V.Satisfies (V.average d) y ↔ (∀ i, y i = 1) ∨ ∀ i, y i = -1)) ∧
    ∀ y : Fin (d+2) → ℝ, V.Satisfies (V.average d) y ↔ y ∈ Submodule.span ℝ
      {fun _ => 1, fun i => if i.val = 1 then -1 else if i.val = 2 then 0 else 1} := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  refine ⟨average_finrank, average_mass, average_active, average_one, ?_, average_signs, average_span⟩
  refine gain_single average_active (i := mid2) (by rw [average_mass]; positivity) fun a => ?_
  rw [average_one, average_mass]
  exact if_congr (Fin.ext_iff (b := mid2)).symm rfl rfl

end FiniteMath.Boundary.Expansion.SuppMore.B
end
