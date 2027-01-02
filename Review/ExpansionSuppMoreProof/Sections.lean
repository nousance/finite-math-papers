module

public import Review.ExpansionSuppMoreProof.SpacesDefs
public import Review.ExpansionSuppProof.Perp

@[expose] public section

/-! # Sign sections and binary sections -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore

open Module Finset FiniteMath.Verification.ExpansionSuppSpaces
open scoped Classical

variable {m k d : ℕ}

theorem mem_solutions {H : Plane m} {x : Fin m → ℝ} : x ∈ solutions H ↔ Satisfies H x := Iff.rfl

theorem solutions_eq (H : Plane m) : solutions H = Supp.perp H := by
  ext x
  rw [mem_solutions, Supp.mem_perp]
  rfl

theorem mem_signs {V : Submodule ℝ (Fin m → ℝ)} {x : Fin m → Bool} :
    x ∈ signs V ↔ (fun i => sign (x i)) ∈ V := by simp [signs]

theorem mem_bits {V : Submodule ℝ (Fin m → ℝ)} {x : Fin m → Bool} :
    x ∈ bits V ↔ (fun i => bit (x i)) ∈ V := by simp [bits]

theorem mass_signs (H : Plane m) : mass H = (signs (solutions H)).card / 2 ^ m := rfl

theorem fraction (H : Plane m) : finrank ℝ (solutions H) + finrank ℝ H = m ∧
    beta H = (signs (solutions H)).card / 2 ^ finrank ℝ (solutions H) := by
  have h : finrank ℝ (solutions H) + finrank ℝ H = m := by
    rw [solutions_eq]
    exact Supp.finrank_perp H
  refine ⟨h, ?_⟩
  have h2 : (2:ℝ) ^ m = 2 ^ finrank ℝ (solutions H) * 2 ^ finrank ℝ H := by rw [← pow_add, h]
  rw [beta, mass_signs, h2]
  field_simp

theorem successful (H : Plane m) (hH : 1/2 < beta H) : (signs (solutions H)).Nonempty := by
  by_contra h
  rw [beta, mass_signs, not_nonempty_iff_eq_empty.mp h] at hH
  norm_num at hH

theorem sign_mul (a b : Bool) : sign a * sign b = sign (a == b) := by
  cases a <;> cases b <;> simp [sign]

theorem sign_sq (a : Bool) : sign a * sign a = 1 := by cases a <;> simp [sign]

/-- Reversal of coordinates as a linear equivalence. -/
def turn (e : Fin m → Bool) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x i => sign (e i) * x i
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun c x => by funext i; simp [mul_left_comm] }
    fun x => by
      funext i
      change sign (e i) * (sign (e i) * x i) = x i
      rw [← mul_assoc, sign_sq, one_mul]

theorem flip_eq (e : Fin m → Bool) (V : Submodule ℝ (Fin m → ℝ)) :
    flip e V = V.comap (turn e : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := rfl

theorem finrank_flip (e : Fin m → Bool) (V : Submodule ℝ (Fin m → ℝ)) :
    finrank ℝ (flip e V) = finrank ℝ V := by
  rw [flip_eq, Submodule.comap_equiv_eq_map_symm]
  exact LinearEquiv.finrank_map_eq _ _

theorem flips (V : Submodule ℝ (Fin m → ℝ)) (e : Fin m → Bool) (he : e ∈ signs V) :
    1 ∈ flip e V ∧ finrank ℝ (flip e V) = finrank ℝ V ∧
      (signs (flip e V)).card = (signs V).card := by
  refine ⟨?_, finrank_flip e V, ?_⟩
  · change (fun i => sign (e i) * (1 : Fin m → ℝ) i) ∈ V
    simpa using mem_signs.mp he
  · have key : ∀ x : Fin m → Bool, x ∈ signs (flip e V) ↔ (fun i => e i == x i) ∈ signs V := by
      intro x
      rw [mem_signs, mem_signs]
      change (fun i => sign (e i) * sign (x i)) ∈ V ↔ _
      simp only [sign_mul]
    have inv : ∀ x : Fin m → Bool, (fun i => e i == (e i == x i)) = x := by
      intro x
      funext i
      cases e i <;> cases x i <;> rfl
    refine card_nbij' (fun x i => e i == x i) (fun x i => e i == x i) ?_ ?_ ?_ ?_
    · exact fun x hx => mem_coe.mpr ((key x).mp (mem_coe.mp hx))
    · exact fun x hx => mem_coe.mpr ((key _).mpr (by rw [inv x]; exact hx))
    · exact fun x _ => inv x
    · exact fun x _ => inv x

theorem half_sign (b : Bool) : (1 + sign b) / 2 = bit b := by cases b <;> norm_num [sign, bit]

theorem sign_mem_iff {V : Submodule ℝ (Fin m → ℝ)} (h1 : 1 ∈ V) (x : Fin m → Bool) :
    x ∈ signs V ↔ x ∈ bits V := by
  rw [mem_signs, mem_bits]
  constructor
  · intro h
    have := V.smul_mem (1/2) (V.add_mem h1 h)
    convert this using 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, ← half_sign]
    ring
  · intro h
    have := V.sub_mem (V.smul_mem 2 h) h1
    convert this using 1
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, ← half_sign]
    ring

theorem not_mem_iff {V : Submodule ℝ (Fin m → ℝ)} (h1 : 1 ∈ V) (x : Fin m → Bool) :
    (fun i => !x i) ∈ bits V ↔ x ∈ bits V := by
  have key : ∀ x : Fin m → Bool, x ∈ bits V → (fun i => !x i) ∈ bits V := by
    intro x h
    rw [mem_bits] at h ⊢
    convert V.sub_mem h1 h using 1
    funext i
    simp only [Pi.sub_apply, Pi.one_apply]
    cases x i <;> simp [bit]
  refine ⟨fun h => ?_, key x⟩
  simpa using key _ h

theorem halves (V : Submodule ℝ (Fin m → ℝ)) (h1 : 1 ∈ V) (x : Fin m → Bool) :
    (fun i => (1 + sign (x i)) / 2) = (fun i => bit (x i)) ∧ (x ∈ signs V ↔ x ∈ bits V) ∧
      ((fun i => !x i) ∈ bits V ↔ x ∈ bits V) :=
  ⟨funext fun i => half_sign (x i), sign_mem_iff h1 x, not_mem_iff h1 x⟩

/-! ## Slices -/

theorem mem_slice {V : Submodule ℝ (Fin (m+1) → ℝ)} {y : Fin m → ℝ} : y ∈ slice V ↔ pad y ∈ V := Iff.rfl

def padLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ) where
  toFun := pad
  map_add' x y := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]
  map_smul' c x := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]

theorem pad_last (y : Fin m → ℝ) : pad y (Fin.last m) = 0 := by simp [pad]

theorem pad_injective : Function.Injective (pad (m := m)) := fun x y h => by
  funext i
  have := congrFun h i.castSucc
  simpa [pad] using this

theorem pad_init {x : Fin (m+1) → ℝ} (h : x (Fin.last m) = 0) : pad (Fin.init x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pad_last, h]
  · simp [pad, Fin.init]

theorem lift_eq (W : Submodule ℝ (Fin m → ℝ)) :
    lift W = Submodule.span ℝ {1} ⊔ W.map (padLinear m) := by
  rw [lift, Set.insert_eq, Submodule.span_union]
  congr 1
  exact Submodule.span_eq (W.map (padLinear m))

theorem mem_lift {W : Submodule ℝ (Fin m → ℝ)} {x : Fin (m+1) → ℝ} :
    x ∈ lift W ↔ ∃ (c : ℝ) (y : _) (_ : y ∈ W), x = c • 1 + pad y := by
  rw [lift_eq, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨c, y, hy, rfl⟩
  · rintro ⟨c, y, hy, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem slice_lift (W : Submodule ℝ (Fin m → ℝ)) : slice (lift W) = W := by
  ext y
  rw [mem_slice, mem_lift]
  constructor
  · rintro ⟨c, z, hz, h⟩
    have hc := congrFun h (Fin.last m)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, pad_last, smul_eq_mul, mul_one, add_zero] at hc
    rw [← hc, zero_smul, zero_add] at h
    exact pad_injective h ▸ hz
  · exact fun h => ⟨0, y, h, by rw [zero_smul, zero_add]⟩

theorem lift_slice {V : Submodule ℝ (Fin (m+1) → ℝ)} (h1 : 1 ∈ V) : lift (slice V) = V := by
  ext x
  rw [mem_lift]
  constructor
  · rintro ⟨c, y, hy, rfl⟩
    exact V.add_mem (V.smul_mem c h1) hy
  · intro hx
    have h : x - x (Fin.last m) • 1 ∈ V := V.sub_mem hx (V.smul_mem _ h1)
    have h0 : (x - x (Fin.last m) • (1 : Fin (m+1) → ℝ)) (Fin.last m) = 0 := by simp
    refine ⟨x (Fin.last m), Fin.init (x - x (Fin.last m) • 1), ?_, ?_⟩
    · rw [mem_slice, pad_init h0]
      exact h
    · rw [pad_init h0]
      abel

theorem one_mem_lift (W : Submodule ℝ (Fin m → ℝ)) : 1 ∈ lift W :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem lifts : (∀ W : Submodule ℝ (Fin m → ℝ), 1 ∈ lift W ∧ slice (lift W) = W) ∧
    ∀ V : Submodule ℝ (Fin (m+1) → ℝ), 1 ∈ V → lift (slice V) = V :=
  ⟨fun W => ⟨one_mem_lift W, slice_lift W⟩, fun _ => lift_slice⟩

theorem finrank_lift (W : Submodule ℝ (Fin m → ℝ)) : finrank ℝ (lift W) = finrank ℝ W + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {(1 : Fin (m+1) → ℝ)})
    (W.map (padLinear m))
  have h0 : Submodule.span ℝ {(1 : Fin (m+1) → ℝ)} ⊓ W.map (padLinear m) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, y, -, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have := congrFun hc (Fin.last m)
    change c * 1 = pad y (Fin.last m) at this
    rw [pad_last, mul_one] at this
    rw [← hc, this, zero_smul]
  have h1 : finrank ℝ (Submodule.span ℝ {(1 : Fin (m+1) → ℝ)}) = 1 :=
    finrank_span_singleton (by intro h; simpa using congrFun h (Fin.last m))
  have h2 : finrank ℝ (W.map (padLinear m)) = finrank ℝ W :=
    (Submodule.equivMapOfInjective (padLinear m) pad_injective W).finrank_eq.symm
  rw [h0, finrank_bot, h1, h2, add_zero] at h
  rw [lift_eq, h, add_comm]

theorem bit_snoc (y : Fin m → Bool) :
    (fun i => bit ((Fin.snoc y false : Fin (m+1) → Bool) i)) = pad fun i => bit (y i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad, bit]

theorem snoc_mem {V : Submodule ℝ (Fin (m+1) → ℝ)} (y : Fin m → Bool) :
    (Fin.snoc y false : Fin (m+1) → Bool) ∈ bits V ↔ y ∈ bits (slice V) := by
  rw [mem_bits, mem_bits, bit_snoc, mem_slice]

theorem card_bits {V : Submodule ℝ (Fin (m+1) → ℝ)} (h1 : 1 ∈ V) :
    (bits V).card = 2 * (bits (slice V)).card := by
  have h0 : ((bits V).filter fun x => x (Fin.last m) = false).card = (bits (slice V)).card := by
    refine card_nbij' (fun x => Fin.init x) (fun y => (Fin.snoc y false : Fin (m+1) → Bool)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp (mem_coe.mp hx)
      rw [mem_coe, ← snoc_mem, ← h, Fin.snoc_init_self]
      exact hx
    · intro y hy
      exact mem_coe.mpr (mem_filter.mpr ⟨(snoc_mem y).mpr hy, by simp⟩)
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp (mem_coe.mp hx)
      change (Fin.snoc (Fin.init x) false : Fin (m+1) → Bool) = x
      rw [← h, Fin.snoc_init_self]
    · intro y _
      change Fin.init (Fin.snoc y false : Fin (m+1) → Bool) = y
      exact Fin.init_snoc _ _
  have h2 : ((bits V).filter fun x => ¬ x (Fin.last m) = false).card =
      ((bits V).filter fun x => x (Fin.last m) = false).card := by
    refine card_nbij' (fun x i => !x i) (fun x i => !x i) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_filter.mpr ⟨(not_mem_iff h1 x).mpr hx, by simpa using h⟩)
    · intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_filter.mpr ⟨(not_mem_iff h1 x).mpr hx, by simp [h]⟩)
    · intro x _; simp
    · intro x _; simp
  rw [← card_filter_add_card_filter_not (s := bits V) (fun x => x (Fin.last m) = false), h2, h0, two_mul]

theorem signs_eq_bits {V : Submodule ℝ (Fin m → ℝ)} (h1 : 1 ∈ V) : signs V = bits V :=
  Finset.ext (sign_mem_iff h1)

theorem sections (V : Submodule ℝ (Fin (m+1) → ℝ)) (h1 : 1 ∈ V) :
    (∀ y : Fin m → Bool, Fin.snoc y false ∈ bits V ↔ y ∈ bits (slice V)) ∧
      finrank ℝ (slice V) + 1 = finrank ℝ V ∧ (signs V).card = 2 * (bits (slice V)).card ∧
      ((signs V).card : ℝ) / 2 ^ finrank ℝ V = (bits (slice V)).card / 2 ^ finrank ℝ (slice V) := by
  have hd : finrank ℝ (slice V) + 1 = finrank ℝ V := by rw [← finrank_lift, lift_slice h1]
  have hc : (signs V).card = 2 * (bits (slice V)).card := by rw [signs_eq_bits h1, card_bits h1]
  refine ⟨snoc_mem, hd, hc, ?_⟩
  rw [hc, ← hd, pow_succ]
  push_cast
  field_simp

theorem sizes (m k : ℕ) :
    {c | ∃ V : Submodule ℝ (Fin (m+1) → ℝ), finrank ℝ V = k + 1 ∧ (signs V).Nonempty ∧
      c = (signs V).card} =
    {c | ∃ W : Submodule ℝ (Fin m → ℝ), finrank ℝ W = k ∧ c = 2 * (bits W).card} := by
  ext c
  constructor
  · rintro ⟨V, hd, ⟨e, he⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := flips V e he
    obtain ⟨-, h4, h5, -⟩ := sections _ h1
    exact ⟨slice (flip e V), by omega, by rw [← h3, h5]⟩
  · rintro ⟨W, hd, rfl⟩
    have h1 := one_mem_lift W
    refine ⟨lift W, by rw [finrank_lift, hd], ⟨fun _ => true, mem_signs.mpr ?_⟩, ?_⟩
    · convert h1 using 1
      funext i
      simp [sign]
    · rw [(sections _ h1).2.2.1, slice_lift]

theorem correspondence (H : Plane (m+1)) (hH : 1/2 < beta H) :
    ∃ (e : Fin (m+1) → Bool) (W : Submodule ℝ (Fin m → ℝ)), flip e (solutions H) = lift W ∧
      finrank ℝ W + 1 + finrank ℝ H = m + 1 ∧ beta H = (bits W).card / 2 ^ finrank ℝ W := by
  obtain ⟨e, he⟩ := successful H hH
  obtain ⟨h1, h2, h3⟩ := flips _ e he
  obtain ⟨-, h4, -, h5⟩ := sections _ h1
  obtain ⟨h6, h7⟩ := fraction H
  refine ⟨e, slice (flip e (solutions H)), (lift_slice h1).symm, by omega, ?_⟩
  rw [h7, ← h5, h2, h3]

end FiniteMath.Boundary.Expansion.SuppMore
end
