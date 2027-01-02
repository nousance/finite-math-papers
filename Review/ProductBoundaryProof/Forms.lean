module

public import Review.ProductBoundaryProof.Order
public import Review.BinaryProductProof.SpanningBorder
public import Review.BinaryProductProof.FrontSignRank

@[expose] public section

/-! # Tables of all stable sets as values of linear forms -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Spanning
open scoped Classical

variable {d a b q : ℕ} {G : SimpleGraph (Fin d)}

/-- The vector `(1, 1_D)`. -/
def indicator (D : Finset (Fin d)) : Fin (d+1) → ℝ := Fin.cons 1 fun i => if i ∈ D then 1 else 0

def form (C : Finset (Fin d)) : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u 0 - 2 * ∑ i ∈ C, u i.succ
  map_add' u v := by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' t u := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

theorem form_apply (C : Finset (Fin d)) (u : Fin (d+1) → ℝ) :
    form C u = u 0 - 2 * ∑ i ∈ C, u i.succ := rfl

theorem form_indicator (C D : Finset (Fin d)) :
    form C (indicator D) = 1 - 2 * ((C ∩ D).card : ℝ) := by
  rw [form_apply]
  simp only [indicator, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

abbrev Clique (G : SimpleGraph (Fin d)) : Finset (Finset (Fin d)) := cliqueSets G Finset.univ
abbrev Stables (G : SimpleGraph (Fin d)) : Finset (Finset (Fin d)) := cliqueSets Gᶜ Finset.univ

theorem form_sign {C D : Finset (Fin d)} (hC : C ∈ Clique G) (hD : D ∈ Stables G) :
    form C (indicator D) = sign (decide ((C ∩ D).Nonempty)) := by
  rw [form_indicator]
  convert sign_card hC hD

theorem form_zero {u : Fin (d+1) → ℝ} (h : ∀ C ∈ Clique G, form C u = 0) : u = 0 := by
  have z : u 0 = 0 := by simpa [form_apply] using h ∅ (empty_mem _ _)
  funext i
  refine Fin.cases z (fun i => ?_) i
  have := h {i} (single_mem _ (Finset.mem_univ i))
  rw [form_apply, Finset.sum_singleton, z] at this
  change u i.succ = 0
  linarith

/-- The complete list of sign vectors. -/
theorem complete {u : Fin (d+1) → ℝ} (h : ∀ C ∈ Clique G, form C u = 1 ∨ form C u = -1) :
    ∃ D ∈ Stables G, ∃ z : Bool, u = sign z • indicator D := by
  have h0 : u 0 = 1 ∨ u 0 = -1 := by simpa [form_apply] using h ∅ (empty_mem _ _)
  obtain ⟨z, hz⟩ : ∃ z : Bool, u 0 = sign z := by
    rcases h0 with k | k
    · exact ⟨false, by rw [k]; simp [sign]⟩
    · exact ⟨true, by rw [k]; simp [sign]⟩
  have sq : sign z * sign z = 1 := by cases z <;> norm_num [sign]
  have one (i : Fin d) : u i.succ = 0 ∨ u i.succ = sign z := by
    have := h {i} (single_mem _ (Finset.mem_univ i))
    rw [form_apply, Finset.sum_singleton, hz] at this
    cases z <;> simp only [sign, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
      rcases this with k | k
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  refine ⟨Finset.univ.filter fun i => u i.succ = sign z, mem_cliqueSets.2
    ⟨Finset.subset_univ _, fun i hi j hj ne => ⟨ne, fun adj => ?_⟩⟩, z, ?_⟩
  · have hi := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hj := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    have := h {i, j} (by convert pair_mem (Finset.mem_univ i) (Finset.mem_univ j) adj)
    rw [form_apply, Finset.sum_pair ne, hi, hj, hz] at this
    cases z <;> norm_num [sign] at this
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hz]; simp [indicator]
    · simp only [indicator, Pi.smul_apply, Fin.cons_succ, Finset.mem_filter, Finset.mem_univ,
        true_and, smul_eq_mul]
      rcases one i with k | k
      · have : ¬ (0 : ℝ) = sign z := by cases z <;> norm_num [sign]
        rw [k, if_neg this, mul_zero]
      · rw [k, if_pos rfl, mul_one]

theorem indicator_inj {D D' : Finset (Fin d)} {t : ℝ} (h : indicator D = t • indicator D') :
    t = 1 ∧ D = D' := by
  have h0 := congrFun h 0
  simp only [indicator, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
  refine ⟨h0.symm, ?_⟩
  rw [← h0, one_smul] at h
  ext i
  have := congrFun h i.succ
  simp only [indicator, Fin.cons_succ] at this
  by_cases a : i ∈ D <;> by_cases b : i ∈ D' <;> simp [a, b] at this ⊢

theorem form_inj {C C' : Finset (Fin d)} {t : ℝ} (h : ∀ u, form C u = t * form C' u) :
    t = 1 ∧ C = C' := by
  have h0 := h (indicator ∅)
  rw [form_indicator, form_indicator] at h0
  simp only [Finset.inter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, mul_one] at h0
  refine ⟨h0.symm, ?_⟩
  ext i
  have := h (indicator {i})
  rw [form_indicator, form_indicator, ← h0] at this
  by_cases a : i ∈ C <;> by_cases b : i ∈ C' <;>
    simp [a, b, Finset.inter_singleton_of_mem, Finset.inter_singleton_of_notMem] at this ⊢ <;>
    norm_num at this

/-- The data of a table: labels of the rows and columns, and signs. -/
abbrev Choice (a b d : ℕ) := Data (Fin a) (Fin b) (Fin d)

/-- All rows and a spanning set of columns. -/
def Full (G : SimpleGraph (Fin d)) (p : Choice a b d) : Prop :=
  BijOn p.1 univ (Clique G) ∧ (∀ y, p.2.1 y ∈ Stables G) ∧ Function.Injective p.2.1 ∧
    Submodule.span ℝ (range fun y => indicator (p.2.1 y)) = ⊤

/-- The table with these labels and signs. -/
def entries (p : Choice a b d) (x : Fin a) (y : Fin b) : ℝ :=
  sign (p.2.2.1 x ^^ p.2.2.2 y ^^ decide ((p.1 x ∩ p.2.1 y).Nonempty))

theorem isSign_sign (z : Bool) : IsSign (sign z) := sign_or z

/-- The values of the forms of all rows. -/
def valuesOf (p : Choice a b d) : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin a → ℝ) :=
  LinearMap.pi fun x => sign (p.2.2.1 x) • form (p.1 x)

theorem valuesOf_apply (p : Choice a b d) (u : Fin (d+1) → ℝ) (x : Fin a) :
    valuesOf p u x = sign (p.2.2.1 x) * form (p.1 x) u := rfl

theorem sign_sq (z : Bool) : sign z * sign z = 1 := by cases z <;> norm_num [sign]

theorem sign_ne (z : Bool) : sign z ≠ 0 := by cases z <;> norm_num [sign]

namespace Full
variable {p : Choice a b d}

theorem rows (h : Full G p) (x : Fin a) : p.1 x ∈ Clique G := h.1.mapsTo (mem_univ x)

theorem column (h : Full G p) (y : Fin b) :
    (fun x => entries p x y) = sign (p.2.2.2 y) • valuesOf p (indicator (p.2.1 y)) := by
  funext x
  rw [Pi.smul_apply, valuesOf_apply, form_sign (h.rows x) (h.2.1 y), entries, sign_xor, sign_xor,
    smul_eq_mul]
  ring

theorem injective (h : Full G p) : Function.Injective (valuesOf p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => form_zero (G := G) fun C hC => ?_
  obtain ⟨x, -, rfl⟩ := h.1.surjOn hC
  have := congrFun hu x
  rw [valuesOf_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (sign_ne _)

theorem columns_eq (h : Full G p) : columns (entries p) = LinearMap.range (valuesOf p) := by
  rw [LinearMap.range_eq_map, ← h.2.2.2, Submodule.map_span, ← range_comp, columns]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    change (fun x => entries p x y) ∈ _
    rw [h.column y]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    have : valuesOf p (indicator (p.2.1 y)) = sign (p.2.2.2 y) • fun x => entries p x y := by
      rw [h.column y, smul_smul, sign_sq, one_smul]
    change valuesOf p (indicator (p.2.1 y)) ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

/-- The sign vectors in the span of the columns. -/
theorem vectors (h : Full G p) {v : Fin a → ℝ} (hs : ∀ x, IsSign (v x))
    (hv : v ∈ columns (entries p)) :
    ∃ D ∈ Stables G, ∃ z : Bool, v = sign z • valuesOf p (indicator D) := by
  rw [h.columns_eq] at hv
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨D, hD, z, rfl⟩ := complete (G := G) (u := u) fun C hC => by
    obtain ⟨x, -, rfl⟩ := h.1.surjOn hC
    have := hs x
    rw [valuesOf_apply] at this
    rcases this with k | k <;> cases e : p.2.2.1 x <;> rw [e] at k <;>
      simp only [sign, Bool.false_eq_true, if_false, if_true] at k
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  exact ⟨D, hD, z, map_smul _ _ _⟩

theorem vector_mem (h : Full G p) {D : Finset (Fin d)} (hD : D ∈ Stables G) (z : Bool) :
    (∀ x, IsSign ((sign z • valuesOf p (indicator D)) x)) ∧
      sign z • valuesOf p (indicator D) ∈ columns (entries p) := by
  constructor
  · intro x
    rw [Pi.smul_apply, valuesOf_apply, form_sign (h.rows x) hD, ← sign_xor, smul_eq_mul, ← sign_xor]
    exact isSign_sign _
  · rw [h.columns_eq, ← map_smul]; exact ⟨_, rfl⟩

theorem vector_inj (h : Full G p) {D D' : Finset (Fin d)} {z z' : Bool}
    (e : sign z • valuesOf p (indicator D) = sign z' • valuesOf p (indicator D')) :
    z = z' ∧ D = D' := by
  rw [← map_smul, ← map_smul] at e
  have e := h.injective e
  have k : indicator D = (sign z * sign z') • indicator D' := by
    rw [mul_smul, ← e, smul_smul, sign_sq, one_smul]
  obtain ⟨k1, k2⟩ := indicator_inj k
  refine ⟨sign_inj ?_, k2⟩
  calc sign z = sign z * (sign z' * sign z') := by rw [sign_sq, mul_one]
    _ = sign z' := by rw [← mul_assoc, k1, one_mul]

/-- The table is reduced, of rank `d + 1`, with as many sign vectors as stable sets. -/
theorem mem_tables (h : Full G p) : entries p ∈ tables (d+1) a b (Stables G).card := by
  refine ⟨fun x y => isSign_sign _, fun x x' ne => ?_, fun y y' ne => ?_, ?_, ?_⟩
  · have key : ∀ t : ℝ, entries p x ≠ t • entries p x' := by
      intro t e
      have all : ∀ u, sign (p.2.2.1 x) * form (p.1 x) u =
          t * (sign (p.2.2.1 x') * form (p.1 x') u) := by
        intro u
        have hu : u ∈ Submodule.span ℝ (range fun y => indicator (p.2.1 y)) := by
          rw [h.2.2.2]; trivial
        induction hu using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨y, rfl⟩ := hu
          have := congrFun e y
          have c1 := congrFun (h.column y) x
          have c2 := congrFun (h.column y) x'
          simp only [Pi.smul_apply, valuesOf_apply, smul_eq_mul] at c1 c2 this
          rw [c1, c2] at this
          have k := sign_ne (p.2.2.2 y)
          apply mul_left_cancel₀ k
          rw [this]; ring
        | zero => simp
        | add u v _ _ a b => rw [map_add, map_add, mul_add, a, b]; ring
        | smul s u _ a => rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, a]; ring
      have := form_inj (t := sign (p.2.2.1 x) * t * sign (p.2.2.1 x')) fun u => by
        have := all u
        calc form (p.1 x) u = sign (p.2.2.1 x) * (sign (p.2.2.1 x) * form (p.1 x) u) := by
              rw [← mul_assoc, sign_sq, one_mul]
          _ = _ := by rw [this]; ring
      exact ne (h.1.injOn (mem_univ x) (mem_univ x') this.2)
    exact ⟨fun e => key 1 (by rw [one_smul]; exact e),
      fun e => key (-1) (by rw [neg_one_smul]; exact e)⟩
  · have key : ∀ z : Bool, (fun x => entries p x y) ≠ sign z • fun x => entries p x y' := by
      intro z e
      rw [h.column, h.column, smul_smul, ← sign_xor] at e
      exact ne (h.2.2.1 (h.vector_inj e).2)
    refine ⟨fun e => key false ?_, fun e => key true ?_⟩
    · rw [show sign false = 1 by simp [sign], one_smul]; exact e
    · rw [show sign true = -1 by simp [sign], neg_one_smul]; exact e
  · rw [h.columns_eq, LinearMap.finrank_range_of_inj h.injective]; simp
  · have eq : {v : Fin a → ℝ | (∀ x, IsSign (v x)) ∧ v ∈ columns (entries p)} =
        (fun t : Bool × Finset (Fin d) => sign t.1 • valuesOf p (indicator t.2)) ''
          ((Finset.univ : Finset Bool) ×ˢ Stables G : Finset (Bool × Finset (Fin d))) := by
      ext v
      constructor
      · rintro ⟨hs, hv⟩
        obtain ⟨D, hD, z, rfl⟩ := h.vectors hs hv
        exact ⟨(z, D), by simpa using hD, rfl⟩
      · rintro ⟨⟨z, D⟩, hD, rfl⟩
        exact h.vector_mem (by simpa using hD) z
    rw [cap, eq, InjOn.ncard_image, ncard_coe_finset, Finset.card_product]
    · simp
    · rintro ⟨z, D⟩ - ⟨z', D'⟩ - e
      obtain ⟨rfl, rfl⟩ := h.vector_inj e
      rfl

end Full
end SignProjection.Boundary
