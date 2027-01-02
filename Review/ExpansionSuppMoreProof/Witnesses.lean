module

public import Review.ExpansionSuppMoreProof.Placed
public import Review.ExpansionSuppProof.Support

@[expose] public section

/-! # The two witnesses at the cutoff mass -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Correction
open scoped Classical

variable {m d : ℕ}

theorem sg_cases (b : Bool) : V.sign b = 1 ∨ V.sign b = -1 := by
  cases b
  · right; rfl
  · left; rfl

theorem sg_inj {a b : Bool} (h : V.sign a = V.sign b) : a = b := by
  have h1 : V.sign true = 1 := rfl
  have h2 : V.sign false = -1 := rfl
  cases a <;> cases b <;> simp only [h1, h2] at h ⊢ <;> norm_num at h

/-- The span of the sign solutions is the library's sign span. -/
theorem signSpan_eq (H : V.Plane m) : V.signSpan H = Core.signSpan (Supp.perp H) := by
  unfold V.signSpan Core.signSpan
  congr 1
  ext y
  constructor
  · rintro ⟨hs, hy⟩
    have he : Core.signs (fun i => decide (y i = 1)) = y := by
      funext i
      change V.sign (decide (y i = 1)) = y i
      rcases hs i with h | h <;> rw [h]
      · simp [V.sign]
      · rw [show decide ((-1:ℝ) = 1) = false by simp; norm_num]
        rfl
    exact ⟨_, mem_coe.mpr (Core.mem_accepted.mpr (by rw [he]; exact hy)), he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => sg_cases (x i), Core.mem_accepted.mp (mem_coe.mp hx)⟩

theorem mass_count (H : V.Plane m) : V.mass 0 0 H =
    (univ.filter fun y : Fin m → Bool => V.Satisfies H fun k => V.sign (y k)).card / 2 ^ m := by
  rw [fair_eq]
  rfl

theorem satisfies_rows {ι : Type} (v : ι → Fin m → ℝ) (x : Fin m → ℝ) :
    V.Satisfies (Submodule.span ℝ (Set.range v)) x ↔ ∀ i, ∑ k, v i k * x k = 0 := satisfies_span v x

/-! ### Witness I -/

section Five
variable {k : ℕ}

abbrev c5 (a : ℕ) (h : a < 2*(k+1)+3) : Fin (2*(k+1)+3) := ⟨a, h⟩

def head5 (a : Fin 5) : Fin (2*(k+1)+3) := ⟨a.val, by omega⟩
def low (i : Fin k) : Fin (2*(k+1)+3) := ⟨2*i.val+5, by omega⟩
def high (i : Fin k) : Fin (2*(k+1)+3) := ⟨2*i.val+6, by omega⟩

theorem head5_injective : Function.Injective (head5 (k := k)) := fun _ _ h => Fin.ext (Fin.mk.inj h)

theorem low_injective : Function.Injective (low (k := k)) := by
  intro a b h
  have := Fin.mk.inj h
  exact Fin.ext (by omega)

/-- Every label is one of the first five or belongs to a pair. -/
theorem label5 (i : Fin (2*(k+1)+3)) : (∃ a, head5 a = i) ∨ (∃ a, low a = i) ∨ ∃ a, high a = i := by
  by_cases h : i.val < 5
  · exact Or.inl ⟨⟨i.val, h⟩, rfl⟩
  · rcases Nat.even_or_odd' (i.val - 5) with ⟨c, hc | hc⟩
    · exact Or.inr (Or.inl ⟨⟨c, by omega⟩, Fin.ext (by change 2*c+5 = _; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨c, by omega⟩, Fin.ext (by change 2*c+6 = _; omega)⟩)

theorem row_head (a : Fin 5) : V.fiveRows (k+1) 0 (head5 a) =
    if a.val < 4 then 1 else if a.val = 4 then 2 else 0 := ite_eq_left (Fin.val_zero _)

theorem row_low (i : Fin k) : V.fiveRows (k+1) i.succ (low i) = 1 := by
  unfold V.fiveRows low
  rw [ite_eq_right (by simp), ite_eq_left (by simp; omega)]

theorem row_high (i : Fin k) : V.fiveRows (k+1) i.succ (high i) = -1 := by
  unfold V.fiveRows high
  rw [ite_eq_right (by simp), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]

theorem five_iff (x : Fin (2*(k+1)+3) → ℝ) : V.Satisfies (V.five (k+1)) x ↔
    x (head5 0) + x (head5 1) + x (head5 2) + x (head5 3) + 2 * x (head5 4) = 0 ∧
      ∀ i : Fin k, x (low i) = x (high i) := by
  rw [V.five, satisfies_rows, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · have : ∑ a, V.fiveRows (k+1) 0 a * x a = ∑ a : Fin 5, V.fiveRows (k+1) 0 (head5 a) * x (head5 a) := by
      rw [← sum_image (f := fun a => V.fiveRows (k+1) 0 a * x a) (g := head5) head5_injective.injOn]
      symm
      refine sum_subset (subset_univ _) fun a _ ha => ?_
      have h5 : 5 ≤ a.val := by
        by_contra h
        exact ha (mem_image.mpr ⟨⟨a.val, by omega⟩, mem_univ _, rfl⟩)
      have : V.fiveRows (k+1) 0 a = 0 := by
        unfold V.fiveRows
        rw [ite_eq_left (Fin.val_zero _), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, zero_mul]
    rw [this, Fin.sum_univ_five]
    simp only [row_head]
    norm_num
  · rw [sum_two (i := low i) (j := high i) (fun h => by have := Fin.mk.inj h; omega)]
    · rw [row_low, row_high]
      constructor <;> intro h <;> linarith
    · intro a h1 h2
      have h1 : a.val ≠ 2*i.val+5 := fun h => h1 (Fin.ext h)
      have h2 : a.val ≠ 2*i.val+6 := fun h => h2 (Fin.ext h)
      unfold V.fiveRows
      rw [ite_eq_right (by simp), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), zero_mul]

/-- The count of words for a condition on the first five labels and equality in all pairs. -/
theorem count5 (P : (Fin 5 → Bool) → Prop) :
    (univ.filter fun y : Fin (2*(k+1)+3) → Bool => P (y ∘ head5) ∧ ∀ i : Fin k, y (low i) = y (high i)).card *
      2^k * 2^5 = (univ.filter P).card * 2^(2*(k+1)+3) := by
  have hne : ∀ (i j : Fin k), low i ≠ high j := fun i j h => by have := Fin.mk.inj h; omega
  have h1 := card_determined (low (k := k)) low_injective (fun i y => y (high i)) (fun y => P (y ∘ head5))
    (fun i x y h => h _ fun ⟨j, hj⟩ => hne j i hj)
    (fun x y h hx => by
      have : x ∘ head5 = y ∘ head5 := funext fun a => h _ fun ⟨j, hj⟩ => by
        have := Fin.mk.inj hj
        omega
      rwa [← this])
  rw [Fintype.card_fin] at h1
  refine Eq.trans ?_ (card_local head5 head5_injective P)
  rw [← h1]
  congr!

theorem five_mass : V.mass 0 0 (V.five (k+1)) = (1/2)^(k+1+1) := by
  let P : (Fin 5 → Bool) → Prop := fun z =>
    V.sign (z 0) + V.sign (z 1) + V.sign (z 2) + V.sign (z 3) + 2 * V.sign (z 4) = 0
  have hP : (univ.filter P).card = 8 := by
    have : univ.filter P = univ.filter fun z : Fin 5 → Bool =>
        (if z 0 then 1 else -1) + (if z 1 then 1 else -1) + (if z 2 then 1 else -1) +
          (if z 3 then 1 else -1) + 2 * (if z 4 then 1 else -1) = (0:ℤ) := by
      refine filter_congr fun z _ => ?_
      have e : ∀ b : Bool, V.sign b = ((if b then 1 else -1 : ℤ) : ℝ) := by
        intro b
        cases b <;> simp [V.sign]
      simp only [P, e]
      norm_cast
    rw [this]
    decide +kernel
  have h := count5 (k := k) P
  rw [hP] at h
  rw [mass_count]
  have h' : ((univ.filter fun y : Fin (2*(k+1)+3) → Bool =>
      V.Satisfies (V.five (k+1)) fun i => V.sign (y i)).card : ℝ) * 2^k * 2^5 = 8 * 2^(2*(k+1)+3) := by
    have e : (univ.filter fun y : Fin (2*(k+1)+3) → Bool =>
        V.Satisfies (V.five (k+1)) fun i => V.sign (y i)) =
        univ.filter fun y => P (y ∘ head5) ∧ ∀ i : Fin k, y (low i) = y (high i) := by
      refine filter_congr fun y _ => ?_
      rw [five_iff]
      exact and_congr_right fun _ => forall_congr' fun i => ⟨sg_inj, congrArg _⟩
    rw [e]
    exact_mod_cast h
  rw [div_eq_iff (by positivity), one_div_pow, pow_succ, pow_succ]
  field_simp
  linarith

theorem five_finrank : finrank ℝ (V.five (k+1)) = k+1 := by
  let p : Fin (k+1) → Fin (2*(k+1)+3) := Fin.cons (head5 0) low
  refine (finrank_of_private (V.fiveRows (k+1)) p ?_ ?_).trans (Fintype.card_fin _)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show p 0 = head5 0 from rfl, row_head]
      norm_num
    · rw [show p i.succ = low i from rfl, row_low]
      norm_num
  · intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact fun h => absurd rfl h
      · intro _
        simp only [p, Fin.cons_zero, head5, V.fiveRows]
        rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        simp only [p, Fin.cons_succ, low, V.fiveRows]
        rw [ite_eq_left (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
      · intro h
        have h : i.val ≠ j.val := fun e => h (congrArg Fin.succ (Fin.ext e))
        simp only [p, Fin.cons_succ, low, V.fiveRows]
        rw [ite_eq_right (by simp), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]

theorem mem_active_of {m : ℕ} {ι : Type} {v : ι → Fin m → ℝ} {i : ι} {a : Fin m} (h : v i a ≠ 0) :
    a ∈ V.active (Submodule.span ℝ (Set.range v)) :=
  mem_filter.mpr ⟨mem_univ _, v i, Submodule.subset_span ⟨i, rfl⟩, h⟩

theorem five_active : V.active (V.five (k+1)) = univ := by
  refine eq_univ_of_forall fun i => ?_
  rcases label5 i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine mem_active_of (i := 0) ?_
    rw [row_head]
    fin_cases a <;> norm_num
  · refine mem_active_of (i := a.succ) ?_
    rw [row_low]
    norm_num
  · refine mem_active_of (i := a.succ) ?_
    rw [row_high]
    norm_num

/-- Only the fifth label can be a single zero. -/
theorem five_one (i : Fin (2*(k+1)+3)) :
    V.one (V.five (k+1)) i = if i.val = 4 then 3/2 * (1/2)^(k+1+1) else 0 := by
  have hv : ∀ (y : Fin (2*(k+1)+3) → Bool) (a : Fin (2*(k+1)+3)), a ≠ i →
      Function.update (fun j => V.sign (y j)) i 0 a = V.sign (y a) := fun y a h => Function.update_of_ne h _ _
  split
  · rename_i hi
    let P : (Fin 5 → Bool) → Prop := fun z =>
      V.sign (z 0) + V.sign (z 1) + V.sign (z 2) + V.sign (z 3) + 2 * 0 = 0
    have hP : (univ.filter P).card = 12 := by
      have : univ.filter P = univ.filter fun z : Fin 5 → Bool =>
          (if z 0 then 1 else -1) + (if z 1 then 1 else -1) + (if z 2 then 1 else -1) +
            (if z 3 then 1 else -1) = (0:ℤ) := by
        refine filter_congr fun z _ => ?_
        have e : ∀ b : Bool, V.sign b = ((if b then 1 else -1 : ℤ) : ℝ) := by
          intro b
          cases b <;> simp [V.sign]
        simp only [P, e, mul_zero, add_zero]
        norm_cast
      rw [this]
      decide +kernel
    have h := count5 (k := k) P
    rw [hP] at h
    have e : (univ.filter fun y : Fin (2*(k+1)+3) → Bool =>
        V.Satisfies (V.five (k+1)) (Function.update (fun j => V.sign (y j)) i 0)) =
        univ.filter fun y => P (y ∘ head5) ∧ ∀ i : Fin k, y (low i) = y (high i) := by
      refine filter_congr fun y _ => ?_
      rw [five_iff]
      have hne : ∀ a : Fin 5, a.val ≠ 4 → head5 a ≠ i := fun a h e => h (by rw [← hi, ← e]; rfl)
      have h4 : head5 4 = i := Fin.ext hi.symm
      refine and_congr ?_ (forall_congr' fun a => ?_)
      · rw [hv y _ (hne 0 (by decide)), hv y _ (hne 1 (by decide)), hv y _ (hne 2 (by decide)),
          hv y _ (hne 3 (by decide)), h4, Function.update_self]
        rfl
      · rw [hv y _ (fun e => by have := congrArg Fin.val e; change 2*a.val+5 = _ at this; omega),
          hv y _ (fun e => by have := congrArg Fin.val e; change 2*a.val+6 = _ at this; omega)]
        exact ⟨sg_inj, congrArg _⟩
    have h' : ((univ.filter fun y : Fin (2*(k+1)+3) → Bool =>
        V.Satisfies (V.five (k+1)) (Function.update (fun j => V.sign (y j)) i 0)).card : ℝ) *
          2^k * 2^5 = 12 * 2^(2*(k+1)+3) := by
      rw [e]
      exact_mod_cast h
    rw [V.one, div_eq_iff (by positivity), one_div_pow, pow_succ, pow_succ]
    field_simp
    linarith
  · rename_i hi
    rw [V.one, filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_div]
    intro y _ hy
    rw [five_iff] at hy
    rcases label5 i with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · have h0 := hy.1
      have key : ∀ b : Fin 5, Function.update (fun j => V.sign (y j)) i 0 (head5 b) =
          if b = a then 0 else V.sign (y (head5 b)) := by
        intro b
        split
        · rename_i hb
          rw [hb, ha, Function.update_self]
        · rename_i hb
          exact hv y _ fun h => hb (head5_injective (h.trans ha.symm))
      simp only [key] at h0
      have s0 := sg_cases (y (head5 0))
      have s1 := sg_cases (y (head5 1))
      have s2 := sg_cases (y (head5 2))
      have s3 := sg_cases (y (head5 3))
      have s4 := sg_cases (y (head5 4))
      fin_cases a
      · rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
          rcases s4 with s4 | s4 <;> simp [s1, s2, s3, s4] at h0 <;> norm_num at h0
      · rcases s0 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
          rcases s4 with s4 | s4 <;> simp [s1, s2, s3, s4] at h0 <;> norm_num at h0
      · rcases s1 with s1 | s1 <;> rcases s0 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
          rcases s4 with s4 | s4 <;> simp [s1, s2, s3, s4] at h0 <;> norm_num at h0
      · rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s0 with s3 | s3 <;>
          rcases s4 with s4 | s4 <;> simp [s1, s2, s3, s4] at h0 <;> norm_num at h0
      · exact hi (by rw [← ha]; rfl)
    · have h := hy.2 a
      rw [hv y (high a) (fun e => by have := congrArg Fin.val (e.trans ha.symm); change 2*a.val+6 = 2*a.val+5 at this; omega),
        ha, Function.update_self] at h
      rcases sg_cases (y (high a)) with h' | h' <;> rw [h'] at h <;> norm_num at h
    · have h := hy.2 a
      rw [hv y (low a) (fun e => by have := congrArg Fin.val (e.trans ha.symm); change 2*a.val+5 = 2*a.val+6 at this; omega),
        ha, Function.update_self] at h
      rcases sg_cases (y (low a)) with h' | h' <;> rw [h'] at h <;> norm_num at h

theorem gain_single {H : V.Plane m} (ha : V.active H = univ) {i : Fin m} {q : ℝ}
    (hm : 0 < V.mass 0 0 H) (h : ∀ a, V.one H a = if a = i then q * V.mass 0 0 H else 0) : V.gain H = q := by
  rw [V.gain, ha, sum_eq_single_of_mem i (mem_univ i), h, ite_eq_left rfl, mul_div_cancel_right₀ _ hm.ne']
  intro a _ hne
  rw [h, ite_eq_right hne, zero_div]

theorem five_facts (hd : 1 ≤ d) : finrank ℝ (V.five d) = d ∧ V.mass 0 0 (V.five d) = (1/2)^(d+1) ∧
    V.active (V.five d) = univ ∧
    (∀ i, V.one (V.five d) i = if i.val = 4 then 3/2 * (1/2)^(d+1) else 0) ∧
    V.gain (V.five d) = 3/2 ∧ finrank ℝ (V.signSpan (V.five d)) = 2*d+3 - d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  refine ⟨five_finrank, five_mass, five_active, five_one, ?_, ?_⟩
  · refine gain_single five_active (i := head5 4) (by rw [five_mass]; positivity) fun a => ?_
    rw [five_one, five_mass]
    exact if_congr (Fin.ext_iff (b := head5 4)).symm rfl rfl
  · have hf : finrank ℝ (Supp.perp (V.five (k+1))) + (k+1) = 2*(k+1)+3 :=
      Supp.finrank_perp_iff.mpr five_finrank
    have hs : Core.signSpan (Supp.perp (V.five (k+1))) = Supp.perp (V.five (k+1)) := by
      by_contra hn
      have := Supp.active_unspanned hf ((fair_eq _).symm.trans five_mass) hn
      rw [← active_eq, five_active, card_univ, Fintype.card_fin] at this
      omega
    rw [signSpan_eq, hs]
    omega

end Five

end FiniteMath.Boundary.Expansion.SuppMore.B
end
