module

public import Review.CliqueTopologyProof.Frame
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Correction points

Further points can be added on one side of a core, nearer than all old points of this side, so that the
number of antichains grows by a prescribed amount. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X Y : Type}

/-! ## Sums of a given number of powers of two -/

/-- The binary digits. -/
theorem digit_list (b d D : ℕ) (hD : 2^b ∣ D) (h : D < 2^(b+d)) :
    ∃ l : List ℕ, l.length ≤ d ∧ (∀ i ∈ l, b ≤ i ∧ i < b+d) ∧ (l.map (2^·)).sum = D := by
  induction d generalizing D with
  | zero =>
    have : D = 0 := Nat.eq_zero_of_dvd_of_lt hD h
    exact ⟨[], le_rfl, by simp, by simp [this]⟩
  | succ d ih =>
    by_cases hs : D < 2^(b+d)
    · obtain ⟨l, h1, h2, h3⟩ := ih D hD hs
      exact ⟨l, by omega, fun i hi => ⟨(h2 i hi).1, by have := (h2 i hi).2; omega⟩, h3⟩
    · have hp : 2^(b+(d+1)) = 2*2^(b+d) := by rw [← add_assoc, pow_succ]; ring
      obtain ⟨l, h1, h2, h3⟩ := ih (D-2^(b+d)) (Nat.dvd_sub hD (pow_dvd_pow 2 (by omega))) (by omega)
      refine ⟨(b+d) :: l, by simpa using h1, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := h2 i hi
          omega
      · simp only [List.map_cons, List.sum_cons, h3]
        omega

/-- A sum of powers can be made longer, as long as one of them is not the least one. -/
theorem longer_list {b κ ν D : ℕ} (hν : ν*2^b ≤ D) (l : List ℕ) (hl : l.length ≤ ν)
    (range : ∀ i ∈ l, b ≤ i ∧ i ≤ κ) (sum : (l.map (2^·)).sum = D) :
    ∃ l : List ℕ, l.length = ν ∧ (∀ i ∈ l, b ≤ i ∧ i ≤ κ) ∧ (l.map (2^·)).sum = D := by
  induction hk : ν - l.length generalizing l with
  | zero => exact ⟨l, by omega, range, sum⟩
  | succ k ih =>
    have big : ∃ i ∈ l, b < i := by
      by_contra hno
      push Not at hno
      have h : (l.map (2^·)).sum = l.length * 2^b := by
        rw [List.map_congr_left (g := fun _ => 2^b)
          fun i hi => by rw [le_antisymm (hno i hi) (range i hi).1]]
        simp
      have : l.length * 2^b < ν * 2^b := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)
      omega
    obtain ⟨i, hi, hbi⟩ := big
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hi
    refine ih ((i-1) :: (i-1) :: (s ++ t)) ?_ ?_ ?_ ?_
    · simp only [List.length_append, List.length_cons] at hl hk ⊢
      omega
    · intro j hj
      have h0 := range i hi
      simp only [List.mem_cons, List.mem_append] at hj
      rcases hj with rfl | rfl | hj | hj
      · omega
      · omega
      · exact range j (by simp [hj])
      · exact range j (by simp [hj])
    · rw [← sum]
      have : 2^i = 2^(i-1) + 2^(i-1) := by
        rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, this]
      omega
    · simp only [List.length_append, List.length_cons] at hk ⊢
      omega

/-- The amount is a sum of exactly `ν` powers of two with exponents between `b` and `κ`. -/
theorem power_sum {κ b ν Δ : ℕ} (hb : b ≤ κ) (multiple : 2^b ∣ Δ) (large : 2^(κ+1) ≤ Δ)
    (small : Δ < 2^(κ+3)) (enough : κ - b + 7 ≤ ν) (few : ν ≤ 2^(κ+1-b)) :
    ∃ e : Fin ν → ℕ, (∀ j, b ≤ e j ∧ e j ≤ κ) ∧ ∑ j, 2^e j = Δ := by
  have hmod : 2^b ∣ Δ % 2^κ := (Nat.dvd_mod_iff (pow_dvd_pow 2 hb)).mpr multiple
  obtain ⟨l, h1, h2, h3⟩ := digit_list b (κ-b) (Δ % 2^κ) hmod
    (by rw [Nat.add_sub_cancel' hb]; exact Nat.mod_lt _ (Nat.two_pow_pos κ))
  have h7 : Δ / 2^κ < 8 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos κ)]
    calc Δ < 2^(κ+3) := small
      _ = 8*2^κ := by rw [pow_add]; ring
  have hν : ν*2^b ≤ Δ := by
    calc ν*2^b ≤ 2^(κ+1-b)*2^b := Nat.mul_le_mul_right _ few
      _ = 2^(κ+1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ Δ := large
  obtain ⟨l', rfl, h5, h6⟩ := longer_list (κ := κ) hν (List.replicate (Δ/2^κ) κ ++ l)
    (by simp only [List.length_append, List.length_replicate]; omega)
    (by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · rw [List.eq_of_mem_replicate hi]
        exact ⟨hb, le_rfl⟩
      · have := h2 i hi
        omega)
    (by
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, h3,
        smul_eq_mul]
      exact Nat.div_add_mod' _ _)
  exact ⟨fun j => l'[j.val], fun j => h5 _ (List.getElem_mem _),
    (Fin.sum_univ_fun_getElem l' (2^·)).trans h6⟩

/-! ## New points -/

namespace Frame

/-- New points that are alone on their levels. -/
theorem extend_count [Fintype C] [Fintype X] [Fintype Y] (F : Frame C X) (F' : Frame C (X ⊕ Y))
    (old : ∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x)
    (alone : ∀ j j', F'.level (.inr j) = F'.level (.inr j') → j = j')
    (new : ∀ x j, F.level x ≠ F'.level (.inr j)) :
    F'.count = F.count + ∑ j, 2^#(F'.sees (.inr j)) := by
  have h := F'.parts_sum ((univ.image F.same).disjSum univ)
    (Sum.elim (fun R => R.map Function.Embedding.inl) fun j => {.inr j}) ?_ ?_
  · rw [count, count, meeting_eq F', ← h, sum_disjSum, add_assoc]
    congr 2
    · refine sum_congr rfl fun R _ => ?_
      simp only [Sum.elim_inl]
      rw [part_map]
      refine sum_congr rfl fun S _ => ?_
      congr 2
      ext c
      simp [(old _).2, common]
    · exact sum_congr rfl fun j _ => F'.part_single _
  · rintro (R | j) hi (R' | j') hj z hz hz'
    · obtain ⟨y, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
      obtain ⟨w, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hj)
      simp only [Sum.elim_inl, mem_map] at hz hz'
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨x', hx', e⟩ := hz'
      obtain rfl : x' = x := Sum.inl.inj e
      congr 1
      ext v
      rw [mem_same, mem_same, ← F.mem_same.mp hx, F.mem_same.mp hx']
    · simp only [Sum.elim_inl, Sum.elim_inr, mem_map, mem_singleton] at hz hz'
      subst hz'
      obtain ⟨x, -, e⟩ := hz
      exact absurd e Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr, mem_map, mem_singleton] at hz hz'
      subst hz
      obtain ⟨x, -, e⟩ := hz'
      exact absurd e Sum.inl_ne_inr
    · simp only [Sum.elim_inr, mem_singleton] at hz hz'
      rw [hz] at hz'
      rw [Sum.inr.inj hz']
  · rintro S ⟨z, hz⟩
    constructor
    · intro hS
      rcases z with x | j
      · refine ⟨.inl (F.same x), inl_mem_disjSum.mpr (mem_image_of_mem _ (mem_univ x)), ?_⟩
        rintro (y | j) hw
        · refine mem_map.mpr ⟨y, F.mem_same.mpr ?_, rfl⟩
          have := hS _ hw _ hz
          rwa [(old _).1, (old _).1] at this
        · have := hS _ hz _ hw
          rw [(old _).1] at this
          exact absurd this (new x j)
      · refine ⟨.inr j, inr_mem_disjSum.mpr (mem_univ j), ?_⟩
        rintro (y | j') hw
        · have := hS _ hw _ hz
          rw [(old _).1] at this
          exact absurd this (new y j)
        · exact mem_singleton.mpr (congrArg _ (alone _ _ (hS _ hw _ hz)))
    · rintro ⟨R | j, hi, hS⟩ w hw w' hw'
      · obtain ⟨y, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hS hw)
        obtain ⟨x', hx', rfl⟩ := mem_map.mp (hS hw')
        change F'.level (.inl x) = F'.level (.inl x')
        rw [(old _).1, (old _).1, F.mem_same.mp hx, F.mem_same.mp hx']
      · rw [mem_singleton.mp (hS hw), mem_singleton.mp (hS hw')]

end Frame

/-- The lemma on correction points. -/
theorem corrections {κ b ν Δ : ℕ} [Fintype X] (F : Frame (Fin κ) X) (side : Prop) (hb : b ≤ κ)
    (low : ∀ x, (0 < F.level x ↔ side) → ∀ c ∈ F.sees x, c.val < b)
    (multiple : 2^b ∣ Δ) (large : 2^(κ+1) ≤ Δ) (small : Δ < 2^(κ+3))
    (enough : κ - b + 7 ≤ ν) (few : ν ≤ 2^(κ+1-b)) :
    ∃ F' : Frame (Fin κ) (X ⊕ Fin ν),
      (∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x) ∧
      (∀ j, 0 < F'.level (.inr j) ↔ side) ∧ F'.count = F.count + Δ := by
  obtain ⟨e, he, hsum⟩ := power_sum hb multiple large small enough few
  obtain ⟨ε, hε, near⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ |F.level x| := by
    rcases isEmpty_or_nonempty X with h | h
    · exact ⟨1, one_pos, fun x => h.elim x⟩
    · obtain ⟨x, -, hx⟩ := exists_min_image univ (fun x => |F.level x|) univ_nonempty
      exact ⟨_, abs_pos.mpr (F.level_ne x), fun y => hx y (mem_univ y)⟩
  let d : Fin ν → ℕ := fun j => 2 + ν * e j + j
  have d_two (j) : (2:ℝ) ≤ d j := by
    have : 2 ≤ d j := by simp only [d]; omega
    exact_mod_cast this
  have d_pos (j) : (0:ℝ) < d j := two_pos.trans_le (d_two j)
  have d_inj (j j') (h : d j = d j') : j = j' := by
    have h' : (ν * e j + j) % ν = (ν * e j' + j') % ν := by
      simp only [d] at h
      congr 1
      omega
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at h'
    exact Fin.ext h'
  have d_mono (j j') (h : d j' < d j) : e j' ≤ e j := by
    by_contra hlt
    have h1 : ν * (e j + 1) ≤ ν * e j' := Nat.mul_le_mul_left _ (by omega)
    have := j.2
    simp only [d] at h
    rw [mul_add] at h1
    omega
  let level : Fin ν → ℝ := fun j => (if side then 1 else -1) * (ε / d j)
  have size (j) : |level j| = ε / d j := by
    simp only [level]
    rw [abs_mul, abs_of_pos (div_pos hε (d_pos j))]
    split <;> simp
  have less (j) : ε / d j < ε := div_lt_self hε (one_lt_two.trans_le (d_two j))
  have onside (j) : 0 < level j ↔ side := by
    have := div_pos hε (d_pos j)
    simp only [level]
    split
    · rename_i hs
      simpa [hs] using this
    · rename_i hs
      simpa [hs] using this.le
  let F' : Frame (Fin κ) (X ⊕ Fin ν) :=
    { level := Sum.elim F.level level
      sees := Sum.elim F.sees fun j => univ.filter fun c => c.val < e j
      level_ne := by
        rintro (x | j)
        · exact F.level_ne x
        · exact abs_pos.mp ((size j).symm ▸ div_pos hε (d_pos j))
      nested := by
        rintro (x | j) (y | j') hs h
        · exact F.nested x y hs h
        · simp only [Sum.elim_inl, Sum.elim_inr, size] at h
          exact absurd (near x) (not_le.mpr (h.trans (less j')))
        · simp only [Sum.elim_inl, Sum.elim_inr] at hs ⊢
          intro c hc
          exact mem_filter.mpr ⟨mem_univ _, (low y (hs.symm.trans (onside j)) c hc).trans_le (he j).1⟩
        · simp only [Sum.elim_inr, size] at h ⊢
          have h' : d j' < d j := by
            have := (div_lt_div_iff_of_pos_left hε (d_pos j) (d_pos j')).mp h
            exact_mod_cast this
          intro c hc
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.trans_le (d_mono j j' h')⟩ }
  refine ⟨F', fun x => ⟨rfl, rfl⟩, onside, ?_⟩
  rw [F.extend_count F' (fun x => ⟨rfl, rfl⟩)]
  · congr 1
    rw [← hsum]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    change #(univ.filter fun c : Fin κ => c.val < e j) = e j
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (he j).2
  · intro j j' h
    refine d_inj j j' ?_
    have h' : |level j| = |level j'| := congrArg _ h
    rw [size, size, div_eq_div_iff (d_pos j).ne' (d_pos j').ne'] at h'
    have := mul_left_cancel₀ hε.ne' h'
    exact_mod_cast this.symm
  · intro x j h
    have h' : |F.level x| = |level j| := congrArg _ h
    rw [size] at h'
    exact absurd (near x) (not_le.mpr (h' ▸ less j))

end CliqueTopology
