module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Review.SymmPrimeProof.Pieces
public import Review.SymmCountEncodingProof.Cube

@[expose] public section

/-! # The two-sets inequality over a prime field -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount FiniteMath.SymmPrime Finset Module Matrix
open scoped Classical

/-- A binary word read in the field of order `q`. -/
def word (q : ℕ) {m : ℕ} (x : Fin m → Bool) : Fin m → ZMod q := fun i => if x i then 1 else 0

/-- `C₀` works in the two-sets inequality for `q`, `η` and `γ`. -/
def TwoSets (q : ℕ) (η γ C₀ : ℝ) : Prop :=
  1 ≤ C₀ ∧ ∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (ZMod q)), IsUnit W.det →
    ∀ X Y : Finset (Fin m → Bool), X.Nonempty → Y.Nonempty →
      η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t =>
        word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0 ∨ word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card : ℝ) →
      (X.card : ℝ) * Y.card ≤ C₀ * (2:ℝ)^((1+γ)*m)

variable {q : ℕ} [Fact q.Prime]

theorem word_inj {m : ℕ} {x y : Fin m → Bool} (h : word q x = word q y) : x = y := by
  funext i
  have := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [word]

theorem word_binary {m : ℕ} (x : Fin m → Bool) (i : Fin m) : word q x i = 0 ∨ word q x i = 1 := by
  unfold word; split_ifs <;> simp

/-- The form `y ⬝ W x`. -/
def form {m : ℕ} (W : Matrix (Fin m) (Fin m) (ZMod q)) :
    (Fin m → ZMod q) →+ (Fin m → ZMod q) →+ ZMod q :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => y ⬝ᵥ W.mulVec x)
    (fun a b => add_dotProduct _ _ _)) (fun a b => by ext w; simp [mulVec_add, dotProduct_add])

theorem form_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) (ZMod q)) (x y : Fin m → ZMod q) :
    form W x y = y ⬝ᵥ W.mulVec x := rfl

/-- An invertible form has a large image on two large subspaces. -/
theorem form_image {m : ℕ} (W : Matrix (Fin m) (Fin m) (ZMod q)) (hW : IsUnit W.det)
    (H L : AddSubgroup (Fin m → ZMod q)) :
    2^(finrank (ZMod q) (AddSubgroup.toZModSubmodule q H) +
      finrank (ZMod q) (AddSubgroup.toZModSubmodule q L)) ≤
      2^m * Nat.card (restrict (form W) H L).range := by
  set H' := AddSubgroup.toZModSubmodule q H with hH'
  set L' := AddSubgroup.toZModSubmodule q L with hL'
  set R := Nat.card (restrict (form W) H L).range with hR
  let A : Submodule (ZMod q) (Fin m → ZMod q) :=
    AddSubgroup.toZModSubmodule q ((restrict (form W) H L).ker.map H.subtype)
  have cV : ∀ B : Submodule (ZMod q) (Fin m → ZMod q), Nat.card B = q ^ finrank (ZMod q) B :=
    fun B => by rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]
  have cA : Nat.card A * R = Nat.card H' := by
    have h1 : Nat.card A = Nat.card (restrict (form W) H L).ker :=
      Nat.card_congr ((restrict (form W) H L).ker.equivMapOfInjective _ Subtype.val_injective).symm.toEquiv
    rw [h1, hR, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]; rfl
  -- the kernel annihilates `L`
  have hA : finrank (ZMod q) A + finrank (ZMod q) L' ≤ m := by
    let φ : A →ₗ[ZMod q] L'.dualAnnihilator :=
      { toFun := fun x => ⟨
          { toFun := fun y => y ⬝ᵥ W.mulVec x.1
            map_add' := fun a b => add_dotProduct _ _ _
            map_smul' := fun a b => smul_dotProduct _ _ _ }, by
          rw [Submodule.mem_dualAnnihilator]
          intro y hy
          obtain ⟨h, hh, e⟩ := x.2
          have := DFunLike.congr_fun ((AddMonoidHom.mem_ker).1 hh) ⟨y, hy⟩
          rw [restrict_apply, form_apply] at this
          change y ⬝ᵥ W.mulVec x.1 = 0
          rw [← e]; exact this⟩
        map_add' := fun a b => by
          refine Subtype.ext (LinearMap.ext fun y => ?_)
          change y ⬝ᵥ W.mulVec (a.1 + b.1) = y ⬝ᵥ W.mulVec a.1 + y ⬝ᵥ W.mulVec b.1
          rw [mulVec_add, dotProduct_add]
        map_smul' := fun a b => by
          refine Subtype.ext (LinearMap.ext fun y => ?_)
          change y ⬝ᵥ W.mulVec (a • b.1) = a • (y ⬝ᵥ W.mulVec b.1)
          rw [mulVec_smul, dotProduct_smul] }
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : ∀ y : Fin m → ZMod q, y ⬝ᵥ W.mulVec x.1 = 0 := fun y =>
        LinearMap.congr_fun (congrArg Subtype.val hx) y
      have h2 : W.mulVec x.1 = 0 := dotProduct_eq_zero _ (fun y => by rw [dotProduct_comm]; exact h1 y)
      refine Subtype.ext ?_
      have := congrArg (W⁻¹.mulVec) h2
      rwa [mulVec_mulVec, nonsing_inv_mul _ hW, one_mulVec, mulVec_zero] at this
    have h1 := LinearMap.finrank_le_finrank_of_injective hφ
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq L'
    rw [Module.finrank_fin_fun] at h2
    omega
  rw [cV, cV] at cA
  have q2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h1 : finrank (ZMod q) A ≤ finrank (ZMod q) H' :=
    Nat.le_of_not_lt fun h => by
      have R1 : 1 ≤ R := Nat.card_pos
      have h2 := Nat.pow_lt_pow_right (by omega : 1 < q) h
      have h3 := Nat.le_mul_of_pos_right (q ^ finrank (ZMod q) A) R1
      rw [cA] at h3
      exact absurd h3 (not_le.2 h2)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  rw [hk, pow_add] at cA
  have hR' : R = q^k := Nat.eq_of_mul_eq_mul_left (by positivity) cA
  rw [hR', hk]
  calc 2^(finrank (ZMod q) A + k + finrank (ZMod q) L') =
        2^(finrank (ZMod q) A + finrank (ZMod q) L') * 2^k := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hA) (Nat.pow_le_pow_left q2 k)

theorem piece_card {m : ℕ} (P : Finset (Fin m → Bool)) (H : AddSubgroup (Fin m → ZMod q))
    (a : Fin m → ZMod q) (ha : ∀ x ∈ P, word q x - a ∈ H) :
    P.card ≤ 2 ^ finrank (ZMod q) (AddSubgroup.toZModSubmodule q H) :=
  binary_le _ P (word q) (fun _ _ _ _ h => word_inj h) (fun x _ => word_binary x)
    (fun x hx y hy => by
      have := H.sub_mem (ha x hx) (ha y hy)
      rwa [sub_sub_sub_cancel_right] at this)

theorem two_sets (C : ℕ) (hFR : FreimanRuzsa q C) (η γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1)
    (hη : 2/(q:ℝ) < η) (hη1 : η ≤ 1) : ∃ C₀, TwoSets q η γ C₀ := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  obtain ⟨c, hc⟩ := collision_growth q C hFR
  obtain ⟨j, -, hj⟩ := hc (2/γ) (1/4) (by rw [le_div_iff₀ h0]; linarith) (by norm_num) (by norm_num)
  have hm : GrowthAt q (2/γ) (2^j) := by
    intro W _ _ _ μ h1 h2
    refine (hj W μ h1 h2).trans (le_of_eq ?_)
    push_cast; rfl
  set z : ℝ := (η/2 - 1/q)/4 with hz
  have z0 : 0 < z := by
    have : 2/(q:ℝ) = 2*(1/q) := by ring
    rw [this] at hη; rw [hz]; linarith
  set ρ := η/2 - 2*z with hρ
  have hqρ : 1 < q*ρ := by
    have : ρ = 1/q + 2*z := by rw [hρ, hz]; ring
    rw [this, mul_add, mul_one_div_cancel q0.ne']; have := mul_pos q0 z0; linarith
  set D := cost (2^j) ((q*ρ-1)/q) with hD
  refine ⟨max 1 ((2:ℝ)^D / z^2), le_max_left _ _, fun m W hW X Y hX hY hd => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : ZMod q, η/2 * (X.card * Y.card) ≤
      (((X ×ˢ Y).filter fun t => form W (word q t.1) (word q t.2) = v).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have e0 : (((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0).card : ℝ) <
      η/2 * (X.card * Y.card) := by
      refine lt_of_le_of_lt (le_of_eq ?_) (hcon 0)
      congr 2
    have e1 : (((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card : ℝ) <
      η/2 * (X.card * Y.card) := by
      refine lt_of_le_of_lt (le_of_eq ?_) (hcon 1)
      congr 2
    have : (((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0 ∨
          word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card : ℝ) ≤
        ((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0).card +
        ((X ×ˢ Y).filter fun t => word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card := by
      rw [filter_or]; exact_mod_cast card_union_le _ _
    linarith
  let E : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    univ.filter fun t => form W (word q t.1) (word q t.2) = v
  have mE : ∀ S T, marks E S T = ((S ×ˢ T).filter fun t => form W (word q t.1) (word q t.2) = v).card := by
    intro S T
    unfold marks
    congr 1
    ext t; simp only [E, mem_filter, mem_univ, true_and, mem_product]; tauto
  set b : ℝ := z * (2:ℝ)^(-(γ*m/2)) with hb
  have cV : Real.logb q (Fintype.card (Fin m → ZMod q)) = m := by
    have q1 : (1:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one q1, mul_one]
  have g : ∀ S : Finset (Fin m → Bool), S.Nonempty →
      ∀ S' ⊆ S, z * S.card ≤ S'.card → ∃ P ⊆ S', P.Nonempty ∧
        Piece q (2/γ) (word q) (b * S.card) P := by
    intro S hS S' _ hS'
    have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hne : S'.Nonempty := card_pos.1 (by
      have : (0:ℝ) < S'.card := lt_of_lt_of_le (by positivity) hS'
      exact_mod_cast this)
    obtain ⟨P, hP, h1, h2, h3⟩ := spread_piece q (2/γ) (by positivity) (word q) S' hne
    refine ⟨P, hP, h1, ?_, h3⟩
    rw [cV] at h2
    refine le_trans ?_ h2
    have : -(m:ℝ)/(2/γ) = -(γ*m/2) := by field_simp
    rw [this, hb, mul_right_comm]; gcongr
  have z1 : 2*z ≤ η/2 := by
    have : 0 < 1/(q:ℝ) := by positivity
    rw [hz]; linarith
  obtain ⟨P, hPX, Q, hQY, hP, hQ, ⟨lP, H, a, ha, sH⟩, ⟨lQ, L, b', hb', sL⟩, dPQ⟩ :=
    pick_pair E X Y hX hY (η/2) z z0 z1 (by unfold SymmCount.Dense; rw [mE]; exact hv) _ _ (g X hX) (g Y hY)
  have key := pieces_image hm (form W) (word q) (word q) P Q hP hQ H a ha sH L b' hb' sL v ρ hqρ
    (by unfold SymmCount.Dense at dPQ; rw [mE] at dPQ; exact dPQ)
  have cP := piece_card P H a ha
  have cQ := piece_card Q L b' hb'
  have R0 : (0:ℝ) < Nat.card (restrict (form W) H L).range := by exact_mod_cast Nat.card_pos
  rw [Real.logb_le_iff_le_rpow one_lt_two R0] at key
  have hPQ : (P.card : ℝ) * Q.card ≤ 2^m * (2:ℝ)^D := by
    calc (P.card : ℝ) * Q.card ≤ ((2^m * Nat.card (restrict (form W) H L).range : ℕ) : ℝ) := by
          refine le_trans ?_ (Nat.cast_le.2 (form_image W hW H L))
          rw [pow_add]; exact_mod_cast Nat.mul_le_mul cP cQ
      _ ≤ _ := by push_cast; gcongr
  have b0 : 0 < b := by positivity
  have hb2 : b * b = z^2 * (2:ℝ)^(-(γ*m)) := by
    rw [hb]
    calc _ = z^2 * ((2:ℝ)^(-(γ*m/2)) * (2:ℝ)^(-(γ*m/2))) := by ring
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 2; ring
  have h5 : b*b*(X.card * Y.card : ℝ) ≤ 2^m * (2:ℝ)^D := by
    refine le_trans ?_ hPQ
    calc _ = (b * X.card) * (b * Y.card) := by ring
      _ ≤ _ := by gcongr
  rw [hb2, Real.rpow_neg two_pos.le] at h5
  have t0 : (0:ℝ) < (2:ℝ)^(γ*m) := by positivity
  have h6 : (X.card : ℝ) * Y.card ≤ (2:ℝ)^D/z^2 * (2:ℝ)^((1+γ)*m) := by
    have : (2:ℝ)^((1+γ)*m) = 2^m * (2:ℝ)^(γ*m) := by
      rw [add_mul, one_mul, Real.rpow_add two_pos, Real.rpow_natCast]
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_right h5 t0.le
    calc (X.card : ℝ) * Y.card * z^2 = z^2 * ((2:ℝ)^(γ*m))⁻¹ * (X.card * Y.card) * (2:ℝ)^(γ*m) := by
          field_simp
      _ ≤ _ := h7
      _ = _ := by ring
  refine h6.trans ?_
  gcongr
  exact le_max_right _ _

end FiniteMath.SymmFirst
