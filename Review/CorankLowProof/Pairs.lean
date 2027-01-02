module

public import Review.CorankLowProof.FourFamily

@[expose] public section

/-! # Opposite pairs of rows -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {h m n c : ℕ}

/-- The pairs, with an order within each, and the signs that make the exceptional column
constant. -/
abbrev Pairing (h : ℕ) := (Fin h × Bool ≃ Fin (2*h)) × Col (2*h)

theorem pairing_card (h : ℕ) :
    #(univ : Finset (Pairing h)) = (2*h).factorial * 2^(2*h) := by
  have e : Fin h × Bool ≃ Fin (2*h) := Fintype.equivFinOfCardEq (by simp [mul_comm])
  rw [card_univ, Fintype.card_prod, Fintype.card_equiv e]
  simp [mul_comm]

/-- The ordinary column with the given signs. -/
def word (τ : Pairing h) (z : Col h) : Col (2*h) :=
  fun a => xor (τ.2 a) (xor (z (τ.1.symm a).1) (τ.1.symm a).2)

def Ord (τ : Pairing h) : Finset (Col (2*h)) := univ.image (word τ)

def Exc (τ : Pairing h) : Finset (Col (2*h)) := {τ.2, fun a => !(τ.2 a)}

def All (τ : Pairing h) : Finset (Col (2*h)) := Ord τ ∪ Exc τ

theorem word_at (τ : Pairing h) (z : Col h) (i : Fin h) (b : Bool) :
    word τ z (τ.1 (i, b)) = xor (τ.2 (τ.1 (i, b))) (xor (z i) b) := by
  simp [word]

theorem word_inj (τ : Pairing h) : Function.Injective (word τ) := by
  intro z y e
  funext i
  have := congrFun e (τ.1 (i, false))
  rw [word_at, word_at] at this
  simpa using this

theorem Ord_card (τ : Pairing h) : #(Ord τ) = 2^h := by
  rw [Ord, card_image_of_injective _ (word_inj τ)]; simp

theorem mem_Exc {τ : Pairing h} {v : Col (2*h)} : v ∈ Exc τ ↔ ∃ e : Bool, v = fun a => xor e (τ.2 a) := by
  rw [Exc, mem_insert, mem_singleton]
  constructor
  · rintro (h | h)
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  · rintro ⟨e, h⟩
    cases e
    · left; simp [h]
    · right; simp [h]

/-- Membership in terms of the two entries of each pair. -/
theorem mem_Ord {τ : Pairing h} {v : Col (2*h)} : v ∈ Ord τ ↔ ∀ i,
    xor (τ.2 (τ.1 (i, true))) (v (τ.1 (i, true))) = !(xor (τ.2 (τ.1 (i, false))) (v (τ.1 (i, false)))) := by
  constructor
  · intro hv i
    obtain ⟨z, -, rfl⟩ := mem_image.1 hv
    rw [word_at, word_at]
    cases τ.2 (τ.1 (i, true)) <;> cases τ.2 (τ.1 (i, false)) <;> cases z i <;> rfl
  · intro hv
    refine mem_image.2 ⟨fun i => xor (τ.2 (τ.1 (i, false))) (v (τ.1 (i, false))), mem_univ _, ?_⟩
    funext a
    obtain ⟨⟨i, b⟩, rfl⟩ := τ.1.surjective a
    rw [word_at]
    have := hv i
    cases b
    · simp
    · revert this
      cases τ.2 (τ.1 (i, true)) <;> cases τ.2 (τ.1 (i, false)) <;>
        cases v (τ.1 (i, true)) <;> cases v (τ.1 (i, false)) <;> decide

theorem Exc_not_Ord (hh : 0 < h) {τ : Pairing h} {v : Col (2*h)} (hv : v ∈ Exc τ) : v ∉ Ord τ := by
  intro ho
  obtain ⟨e, rfl⟩ := mem_Exc.1 hv
  have := mem_Ord.1 ho ⟨0, hh⟩
  revert this
  cases e <;> simp

theorem Exc_card (hh : 0 < h) (τ : Pairing h) : #(Exc τ) = 2 := by
  refine card_pair fun e => ?_
  have := congrFun e ⟨0, by omega⟩
  simp at this

theorem All_card (hh : 0 < h) (τ : Pairing h) : #(All τ) = 2^h + 2 := by
  rw [All, card_union_of_disjoint, Ord_card, Exc_card hh]
  rw [disjoint_right]
  exact fun v hv => Exc_not_Ord hh hv

/-- The linear form of `word`. -/
def lift (τ : Pairing h) : (Fin h → ℝ) →ₗ[ℝ] (Fin (2*h) → ℝ) where
  toFun z := fun a => sg (τ.2 a) * (sg (τ.1.symm a).2 * z (τ.1.symm a).1)
  map_add' a b := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c a := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem lift_vec (τ : Pairing h) (z : Col h) : lift τ (vec z) = vec (word τ z) := by
  funext a
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, vec, word, sg_xor]
  ring

theorem lift_at (τ : Pairing h) (z : Fin h → ℝ) (i : Fin h) (b : Bool) :
    lift τ z (τ.1 (i, b)) = sg (τ.2 (τ.1 (i, b))) * (sg b * z i) := by
  simp [lift]

theorem lift_inj (τ : Pairing h) : Function.Injective (lift τ) := by
  intro z y e
  funext i
  have := congrFun e (τ.1 (i, false))
  rw [lift_at, lift_at] at this
  have := mul_left_cancel₀ (sg_ne _) this
  simpa using this

/-- The sign vectors span the whole space. -/
theorem span_cube (k : ℕ) : Submodule.span ℝ (Set.range (vec : Col k → Fin k → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin k)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have e : Pi.basisFun ℝ (Fin k) i = (1/2 : ℝ) • vec (fun _ => false) -
      (1/2 : ℝ) • vec (fun j : Fin k => decide (j = i)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [vec]; norm_num
    · simp [vec, hj]
  rw [SetLike.mem_coe, e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

theorem span_Ord (τ : Pairing h) : spanOf (Ord τ) = LinearMap.range (lift τ) := by
  rw [LinearMap.range_eq_map, ← span_cube, Submodule.map_span, spanOf]
  congr 1
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨z, -, rfl⟩ := mem_image.1 (mem_coe.1 hu)
    exact ⟨_, ⟨z, rfl⟩, lift_vec τ z⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨word τ z, mem_coe.2 (mem_image_of_mem _ (mem_univ _)), (lift_vec τ z).symm⟩

theorem Ord_finrank (τ : Pairing h) : Module.finrank ℝ (spanOf (Ord τ)) = h := by
  rw [span_Ord, LinearMap.finrank_range_of_inj (lift_inj τ), Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

theorem span_All (τ : Pairing h) : spanOf (All τ) = spanOf (Ord τ) ⊔ Submodule.span ℝ {vec τ.2} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (spanOf_mono subset_union_left)
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_spanOf (mem_union_right _
      (mem_insert_self _ _))))))
  rintro _ ⟨v, hv, rfl⟩
  rcases mem_union.1 (mem_coe.1 hv) with h | h
  · exact Submodule.mem_sup_left (mem_spanOf h)
  · obtain ⟨e, rfl⟩ := mem_Exc.1 h
    rw [SetLike.mem_coe, sg_smul]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem All_finrank (hh : 0 < h) (τ : Pairing h) : Module.finrank ℝ (spanOf (All τ)) = h + 1 := by
  have nz : vec τ.2 ≠ 0 := fun e => sg_ne _ (congrFun e ⟨0, by omega⟩)
  have dis : spanOf (Ord τ) ⊓ Submodule.span ℝ {vec τ.2} = ⊥ := by
    rw [← disjoint_iff, Submodule.disjoint_span_singleton' nz, span_Ord]
    rintro ⟨z, hz⟩
    have a := congrFun hz (τ.1 (⟨0, hh⟩, false))
    have b := congrFun hz (τ.1 (⟨0, hh⟩, true))
    rw [lift_at] at a b
    change _ = sg _ at a
    change _ = sg _ at b
    have a := mul_left_cancel₀ (sg_ne _) (a.trans (mul_one _).symm)
    have b := mul_left_cancel₀ (sg_ne _) (b.trans (mul_one _).symm)
    rw [sg_false] at a
    rw [sg_true] at b
    linarith
  have := Submodule.finrank_sup_add_finrank_inf_eq (spanOf (Ord τ)) (Submodule.span ℝ {vec τ.2})
  rw [dis, finrank_bot, Ord_finrank, finrank_span_singleton nz, ← span_All] at this
  omega

/-- The allowed columns are all sign vectors in their span. -/
theorem complete (hh : 0 < h) (τ : Pairing h) {v : Col (2*h)} (hv : vec v ∈ spanOf (All τ)) :
    v ∈ All τ := by
  rw [span_All, span_Ord] at hv
  obtain ⟨_, ⟨z, rfl⟩, _, hy, e⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have val (i b) : sg (xor (τ.2 (τ.1 (i, b))) (v (τ.1 (i, b)))) = sg b * z i + t := by
    have := congrFun e (τ.1 (i, b))
    rw [Pi.add_apply, lift_at, Pi.smul_apply, smul_eq_mul] at this
    change _ + t * sg _ = sg _ at this
    rw [sg_xor, ← this]
    linear_combination (sg b * z i + t) * sg_sq (τ.2 (τ.1 (i, b)))
  by_cases ht : t = 0
  · refine mem_union_left _ (mem_Ord.2 fun i => sg_inj ?_)
    rw [val, sg_not, val, ht, sg_true, sg_false]
    ring
  · have zz (i) : z i = 0 := by
      have a := val i false
      have b := val i true
      rw [sg_false] at a
      rw [sg_true] at b
      rcases sg_or (xor (τ.2 (τ.1 (i, false))) (v (τ.1 (i, false)))) with x | x <;>
        rcases sg_or (xor (τ.2 (τ.1 (i, true))) (v (τ.1 (i, true)))) with y | y <;>
        rw [x] at a <;> rw [y] at b
      · linarith
      · exact absurd (by linarith) ht
      · exact absurd (by linarith) ht
      · linarith
    refine mem_union_right _ (mem_Exc.2 ⟨bitOf t, funext fun a => sg_inj ?_⟩)
    have tt : t = 1 ∨ t = -1 := by
      have := val ⟨0, hh⟩ false
      rw [zz, mul_zero, zero_add] at this
      exact this ▸ sg_or _
    obtain ⟨⟨i, b⟩, rfl⟩ := τ.1.surjective a
    have := val i b
    rw [zz, mul_zero, zero_add, sg_xor] at this
    rw [sg_xor, sg_bitOf tt, ← this]
    linear_combination -sg (v (τ.1 (i, b))) * sg_sq (τ.2 (τ.1 (i, b)))

/-- An exchange of the pairs and of the members of each pair. -/
def swap (α : Equiv.Perm (Fin h)) (κ : Fin h → Bool) : Fin h × Bool ≃ Fin h × Bool where
  toFun x := (α x.1, xor (κ x.1) x.2)
  invFun x := (α.symm x.1, xor (κ (α.symm x.1)) x.2)
  left_inv x := by simp
  right_inv x := by simp

def turn (τ : Pairing h) (g : Equiv.Perm (Fin h) × (Fin h → Bool) × Bool) : Pairing h :=
  ((swap g.1 g.2.1).trans τ.1, fun a => xor g.2.2 (τ.2 a))

theorem turn_inj (hh : 0 < h) (τ : Pairing h) : Function.Injective (turn τ) := by
  rintro ⟨α, κ, e⟩ ⟨β, l, d⟩ he
  have h1 : ∀ x : Fin h × Bool, τ.1 (α x.1, xor (κ x.1) x.2) = τ.1 (β x.1, xor (l x.1) x.2) := fun x =>
    congrArg (fun σ : Pairing h => σ.1 x) he
  have h2 : ∀ a, xor e (τ.2 a) = xor d (τ.2 a) := fun a =>
    congrArg (fun σ : Pairing h => σ.2 a) he
  have h3 (i : Fin h) := Prod.ext_iff.1 (τ.1.injective (h1 (i, false)))
  have a : α = β := Equiv.ext fun i => (h3 i).1
  have b : κ = l := funext fun i => by simpa using (h3 i).2
  have c : e = d := by simpa using h2 ⟨0, by omega⟩
  rw [a, b, c]

theorem turn_card (h : ℕ) : #(univ : Finset (Equiv.Perm (Fin h) × (Fin h → Bool) × Bool)) =
    h.factorial * 2^(h+1) := by
  simp [Fintype.card_perm, pow_succ]

theorem turn_Ord (τ : Pairing h) (g) : Ord (turn τ g) = Ord τ := by
  ext v
  rw [mem_Ord, mem_Ord]
  have key (i) : (xor ((turn τ g).2 ((turn τ g).1 (i, true))) (v ((turn τ g).1 (i, true))) =
      !(xor ((turn τ g).2 ((turn τ g).1 (i, false))) (v ((turn τ g).1 (i, false))))) ↔
      (xor (τ.2 (τ.1 (g.1 i, true))) (v (τ.1 (g.1 i, true))) =
        !(xor (τ.2 (τ.1 (g.1 i, false))) (v (τ.1 (g.1 i, false))))) := by
    change (xor (xor g.2.2 (τ.2 (τ.1 (g.1 i, xor (g.2.1 i) true)))) (v (τ.1 (g.1 i, xor (g.2.1 i) true))) =
      !(xor (xor g.2.2 (τ.2 (τ.1 (g.1 i, xor (g.2.1 i) false)))) (v (τ.1 (g.1 i, xor (g.2.1 i) false))))) ↔ _
    generalize g.2.2 = e
    cases g.2.1 i
    · change (xor (xor e (τ.2 (τ.1 (g.1 i, true)))) (v (τ.1 (g.1 i, true))) =
        !(xor (xor e (τ.2 (τ.1 (g.1 i, false)))) (v (τ.1 (g.1 i, false))))) ↔ _
      cases e <;> cases τ.2 (τ.1 (g.1 i, true)) <;> cases τ.2 (τ.1 (g.1 i, false)) <;>
        cases v (τ.1 (g.1 i, true)) <;> cases v (τ.1 (g.1 i, false)) <;> decide
    · change (xor (xor e (τ.2 (τ.1 (g.1 i, false)))) (v (τ.1 (g.1 i, false))) =
        !(xor (xor e (τ.2 (τ.1 (g.1 i, true)))) (v (τ.1 (g.1 i, true))))) ↔ _
      cases e <;> cases τ.2 (τ.1 (g.1 i, true)) <;> cases τ.2 (τ.1 (g.1 i, false)) <;>
        cases v (τ.1 (g.1 i, true)) <;> cases v (τ.1 (g.1 i, false)) <;> decide
  constructor
  · intro k i
    obtain ⟨i, rfl⟩ := g.1.surjective i
    exact (key i).1 (k i)
  · exact fun k i => (key i).2 (k _)

theorem turn_Exc (τ : Pairing h) (g) : Exc (turn τ g) = Exc τ := by
  ext v
  rw [mem_Exc, mem_Exc]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨xor e g.2.2, funext fun a => (Bool.xor_assoc _ _ _).symm⟩
  · rintro ⟨e, rfl⟩
    refine ⟨xor e g.2.2, funext fun a => ?_⟩
    change _ = xor (xor e g.2.2) (xor g.2.2 (τ.2 a))
    cases e <;> cases g.2.2 <;> simp

end CorankLow
