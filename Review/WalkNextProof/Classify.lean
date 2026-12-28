module

public import Review.WalkNextProof.Words

@[expose] public section

/-!
# The largest fair mass forces pins and signed blocks

Add one coordinate for the target. The solutions of A x = b become the points of a linear
space whose new coordinate is one. This space has the largest possible number of sign
vectors, so its coordinates agree up to signs in blocks. The block of the new coordinate
consists of the pins.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Module
open scoped Classical
open LazyWalk
open WalkExtra (unit unit_sq unit_ne unit_beq unit_injective)

variable {I N : Type} [Fintype I] {n : ℕ}

/-- The matrix [−b | A], with the columns of A listed by E. -/
def border (A : Matrix N I ℚ) (b : N → ℚ) (E : I ≃ Fin n) : Matrix N (Fin (n+1)) ℚ :=
  Matrix.of fun j => Fin.cons (-(b j)) fun i => A j (E.symm i)

theorem border_solves (A : Matrix N I ℚ) (b : N → ℚ) (E : I ≃ Fin n) (z : Fin (n+1) → ℝ) :
    Solves (border A b E) 0 z ↔ ∀ j, ∑ i, (A j i : ℝ) * z (E i).succ = z 0 * b j := by
  refine forall_congr' fun j => ?_
  rw [Fin.sum_univ_succ, ← E.sum_comp]
  simp only [border, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply,
    Pi.zero_apply, Rat.cast_neg]
  constructor <;> intro h <;> linarith

theorem border_mulVec (A : Matrix N I ℚ) (b : N → ℚ) (E : I ≃ Fin n) (z : Fin (n+1) → ℚ) :
    (border A b E).mulVec z = A.mulVec (fun i => z (E i).succ) - z 0 • b := by
  funext j
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ← E.sum_comp]
  simp only [border, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem border_rank [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ) (E : I ≃ Fin n)
    (hb : b ∈ A.mulVecLin.range) : (border A b E).rank = A.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  have : LinearMap.range (border A b E).mulVecLin = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, border_mulVec]
      exact Submodule.sub_mem _ ⟨_, rfl⟩ (Submodule.smul_mem _ _ hb)
    · rintro _ ⟨x, rfl⟩
      refine ⟨Fin.cons 0 fun i => x (E.symm i), ?_⟩
      rw [Matrix.mulVecLin_apply, border_mulVec]
      simp
  exact congrArg (fun S : Submodule ℚ (N → ℚ) => finrank ℚ S) this

theorem solves_neg (A : Matrix N I ℚ) (b : N → ℝ) (x : I → ℝ) :
    Solves A (fun j => -(b j)) x ↔ Solves A b (fun i => -(x i)) := by
  refine forall_congr' fun j => ?_
  simp only [mul_neg, sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Twice the number of sign solutions of A x = b. -/
theorem border_count (A : Matrix N I ℚ) (b : N → ℚ) (E : I ≃ Fin n) :
    ((univ.filter fun y : Fin (n+1) → Bool => Solves (border A b E) 0 (WalkExtra.signs y)).card : ℝ)
      = 2 * ∑ x : I → Bit, if Solves A (fun j => (b j : ℝ)) (signs x) then (1:ℝ) else 0 := by
  let g : Bool ≃ Bit :=
    { toFun := fun s => if s then 1 else 0
      invFun := fun x => decide (x = 1)
      left_inv := by decide
      right_inv := by decide }
  have hg (s : Bool) : (sign (g s) : ℝ) = unit s := by
    have h0 : sign 0 = -1 := by decide
    have h1 : sign 1 = 1 := by decide
    cases s <;> simp [g, h0, h1, unit]
  let P (y : Fin n → Bool) : Prop :=
    Solves A (fun j => (b j : ℝ)) (fun i => unit (y (E i)))
  have h1 : (∑ x : I → Bit, if Solves A (fun j => (b j : ℝ)) (signs x) then (1:ℝ) else 0) =
      ∑ y : Fin n → Bool, if P y then 1 else 0 := by
    let G : (Fin n → Bool) ≃ (I → Bit) := Equiv.arrowCongr E.symm g
    rw [← G.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    have : signs (G y) = fun i => unit (y (E i)) := by
      funext i
      simp [signs, G, hg]
    rw [this]
  have hneg (s : Bool) : unit (!s) = -unit s := by cases s <;> simp [unit]
  have h2 : (∑ y : Fin n → Bool, if P (fun i => !(y i)) then (1:ℝ) else 0) =
      ∑ y : Fin n → Bool, if P y then 1 else 0 := by
    let F : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun y i => !(y i)
        invFun := fun y i => !(y i)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    exact F.sum_comp fun y => if P y then (1:ℝ) else 0
  rw [h1, card_filter]
  push_cast
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [border_solves]
    simp only [WalkExtra.signs, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, P,
      Solves, unit, ite_true, one_mul]
  · rw [← h2]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [border_solves]
    simp only [WalkExtra.signs, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, P,
      Solves, hneg, mul_neg, sum_neg_distrib, eq_iff_iff]
    refine forall_congr' fun j => ?_
    simp only [unit, Bool.false_eq_true, ite_false]
    constructor <;> intro h <;> linarith

theorem blocks_of_full [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ)
    (h : 2^A.rank * signMass A b = 1) :
    ∃ (B : Type) (_ : Fintype B) (f : I → Option B) (e : I → Bool), Fills f ∧
      ∀ x, Solves A (fun j => (b j : ℝ)) x ↔ Obeys f e x := by
  let E : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let V : Submodule ℝ (Fin (Fintype.card I + 1) → ℝ) :=
    LinearMap.ker ((border A b E).map (algebraMap ℚ ℝ)).mulVecLin
  have hV (z) : z ∈ V ↔ Solves (border A b E) 0 z := by
    rw [solves_mulVec, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hm : 0 < signMass A b := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^A.rank) hle
    linarith
  have hrank := border_rank A b E (Merge.hits_range hm)
  have hk : A.rank ≤ Fintype.card I := A.rank_le_card_width
  have hdim : finrank ℝ V + A.rank = Fintype.card I + 1 := by
    have := kernel_dim (border A b E)
    rwa [hrank, Fintype.card_fin] at this
  have hcard : ((univ.filter fun y : Fin (Fintype.card I + 1) → Bool =>
      WalkExtra.signs y ∈ V).card : ℝ) = 2^(Fintype.card I + 1 - A.rank) := by
    simp only [hV]
    rw [border_count]
    have h1 := h
    rw [← fairMass_cast, fairMass, ← mul_div_assoc, div_eq_one_iff_eq (by positivity)] at h1
    have h2 : (2:ℝ)^A.rank * 2^(Fintype.card I + 1 - A.rank) = 2 * 2^Fintype.card I := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have h3 : (0:ℝ) < 2^A.rank := by positivity
    apply mul_left_cancel₀ h3.ne'
    rw [h2, ← h1]
    ring
  obtain ⟨f, e, hf, hVf⟩ := WalkExtra.maximal_glue (V := V) (k := A.rank)
    ⟨hdim, by exact_mod_cast hcard⟩
  let c₀ := f 0
  let F : I → Option {c // c ≠ c₀} := fun i =>
    if hi : f (E i).succ = c₀ then none else some ⟨_, hi⟩
  have hF0 (i) : F i = none ↔ f (E i).succ = c₀ := by
    simp only [F]; split <;> simp_all
  have hFs (i) (c) : F i = some c ↔ f (E i).succ = c.1 := by
    simp only [F]
    split
    · next hi =>
      simp only [reduceCtorEq, false_iff]
      exact fun h => c.2 (h.symm.trans hi)
    · rw [Option.some.injEq, Subtype.ext_iff]
  refine ⟨{c // c ≠ c₀}, inferInstance, F, fun i => e (E i).succ == e 0, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨j, rfl⟩ := hf c
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 from fun hj => hc (hj ▸ rfl))
    exact ⟨E.symm j', (hFs _ _).mpr (by simp)⟩
  · intro x
    let z : Fin (Fintype.card I + 1) → ℝ := Fin.cons 1 fun i => x (E.symm i)
    have hz0 : z 0 = 1 := rfl
    have hzs (i) : z (E i).succ = x i := by simp [z]
    have h1 : Solves A (fun j => (b j : ℝ)) x ↔ z ∈ V := by
      rw [hV, border_solves]
      refine forall_congr' fun j => ?_
      simp only [hz0, hzs, one_mul]
    rw [h1, hVf, WalkExtra.mem_glue]
    constructor
    · intro hz
      constructor
      · intro i hi
        have h2 := hz (E i).succ 0 ((hF0 i).mp hi)
        rw [hzs, hz0, mul_one] at h2
        calc
          x i = unit (e (E i).succ) * (unit (e (E i).succ) * x i) := by
            rw [← mul_assoc, unit_sq, one_mul]
          _ = _ := by rw [h2, unit_beq]
      · intro i j hij hi
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hi
        have h2 := hz (E i).succ (E j).succ
          (((hFs i c).mp hc).trans ((hFs j c).mp (hij ▸ hc)).symm)
        rw [hzs, hzs] at h2
        rw [unit_beq, unit_beq, mul_right_comm, h2, mul_right_comm]
    · rintro ⟨hp, hc⟩
      have hx (i : I) (hi : f (E i).succ = c₀) :
          unit (e (E i).succ) * x i = unit (e 0) := by
        rw [hp i ((hF0 i).mpr hi), unit_beq, ← mul_assoc, unit_sq, one_mul]
      have key : ∀ i j : I, f (E i).succ = f (E j).succ →
          unit (e (E i).succ) * x i = unit (e (E j).succ) * x j := by
        intro i j hij
        by_cases hi : f (E i).succ = c₀
        · rw [hx i hi, hx j (hij ▸ hi)]
        · have hFi : F i ≠ none := fun h => hi ((hF0 i).mp h)
          obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hFi
          have h2 := hc i j (hc'.trans ((hFs j c).mpr (hij ▸ (hFs i c).mp hc')).symm) hFi
          rw [unit_beq, unit_beq, mul_right_comm, mul_right_comm _ _ (x j)] at h2
          exact mul_right_cancel₀ (unit_ne (e 0)) h2
      intro a a' haa
      cases a using Fin.cases with
      | zero =>
        cases a' using Fin.cases with
        | zero => rfl
        | succ j =>
          obtain ⟨j, rfl⟩ := E.surjective j
          rw [hz0, mul_one, hzs, hx j haa.symm]
      | succ i =>
        obtain ⟨i, rfl⟩ := E.surjective i
        cases a' using Fin.cases with
        | zero => rw [hz0, mul_one, hzs, hx i haa]
        | succ j =>
          obtain ⟨j, rfl⟩ := E.surjective j
          rw [hzs, hzs]
          exact key i j haa

/-- With target zero there are no pins. -/
theorem no_pins {B : Type} {A : Matrix N I ℚ} {f : I → Option B} {e : I → Bool}
    (h : ∀ x, Solves A 0 x ↔ Obeys f e x) (i : I) : f i ≠ none := by
  intro hi
  have h0 : Solves A 0 (fun _ => 0) := fun j => by simp
  exact unit_ne (e i) (((h _).mp h0).1 i hi).symm

end FiniteMath.WalkNext
