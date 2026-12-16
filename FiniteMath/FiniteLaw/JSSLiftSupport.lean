module

public import FiniteMath.FiniteLaw.JSSPivotDefs
public import FiniteMath.FiniteLaw.JSSReduce

@[expose] public section

/-!
# Low-order character support

For every nontrivial character, the columns on which it is nontrivial
contain the support of a nonzero kernel vector modulo the prime. To
recover that vector, divide the natural representatives by their common
prime power before reducing to the residue field.
-/

noncomputable section
namespace JSS
open Matrix Finset
open scoped Classical

variable {q m n r L J W : ℕ} [Fact q.Prime]

/-- A nonzero solution modulo a prime power need not be primitive. Its first
nonzero digit across all coordinates still gives a nonzero field solution. -/
theorem first_kernel_digit (M : Fin m → Fin n → ℕ) (v : Fin n → D q L)
    (hv : v ≠ 0) (hk : ∀ i, ∑ j, M i j • v j = 0) :
    ∃ u : Fin n → ZMod q, u ≠ 0 ∧
      (∀ i, ∑ j, (M i j : ZMod q) * u j = 0) ∧ (∀ j, v j = 0 → u j = 0) := by
  let P (k : ℕ) := ∃ j, ¬ q^k ∣ (v j).val
  have hL : P L := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, fun h => (ZMod.val_lt (v i)).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hi)) h)⟩
  have hex : ∃ k, P k := ⟨L, hL⟩
  have hne : Nat.find hex ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := Nat.find_spec hex
    exact hi (by rw [h, pow_zero]; exact one_dvd _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hdL : d+1 ≤ L := by
    have h := Nat.find_min' hex hL
    omega
  let w j := (v j).val / q^d
  have hw (j) : q^d * w j = (v j).val := by
    apply Nat.mul_div_cancel'
    by_contra hf
    exact Nat.find_min hex (show d < Nat.find hex by omega) ⟨j, hf⟩
  refine ⟨fun j => (w j : ZMod q), ?_, ?_, ?_⟩
  · intro he
    obtain ⟨j, hj⟩ := Nat.find_spec hex
    apply hj
    rw [hd, pow_succ, ← hw j]
    exact mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).mp (congrFun he j))
  · intro i
    have hsum : q^L ∣ ∑ j, M i j * (v j).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hk i
    have eq : (∑ j, M i j * (v j).val) = q^d * ∑ j, M i j * w j := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← hw j, mul_left_comm]
    have hdiv := dvd_trans (pow_dvd_pow q hdL) hsum
    rw [pow_succ, eq] at hdiv
    have h := (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : q.Prime).pos d)).mp hdiv
    simpa only [Nat.cast_sum, Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  · intro j hj
    simp [w, hj]

private theorem dual_nonzero_pivot (z : G q L r →+ D q L) (hz : z ≠ 0) :
    ∃ i, z (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply hz
  apply AddMonoidHom.ext
  intro v
  have he : v = ∑ i, (v i).val • (Pi.single i 1 : G q L r) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  conv_lhs => rw [he]
  simp only [map_sum, map_nsmul, h, smul_zero, sum_const_zero, AddMonoidHom.zero_apply]

/-- The support bound holds for each character of every lower-precision
projection of a full annihilated graph with the indicated pivots. -/
theorem nonzero_character_columns (X : Matrix (Fin m) (Fin n) ℤ_[q])
    (hright : NoShortRight W (X.map PadicInt.toZMod))
    (I : Fin r ↪ Fin n) (V : Fin n → G q J r)
    (hI : ∀ i, V (I i) = Pi.single i 1)
    (hV : ∀ i, ∑ j, (PadicInt.toZModPow J (X i j)).val • V j = 0)
    (hL : 0 < L) (hLJ : L ≤ J) (χ : AddChar (G q L r) ℂ) (hχ : χ ≠ 0) :
    W < #{j | χ (reduce hLJ (V j)) ≠ 1} := by
  obtain ⟨z, hz, he⟩ := char_to_dual χ hχ
  let f := z.comp (reduce hLJ)
  let v (j) := f (V j)
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := dual_nonzero_pivot z hz
    intro h
    apply hi
    have hh : z (reduce hLJ (V (I i))) = 0 := congrFun h (I i)
    rwa [hI, reduce_single, map_one] at hh
  let M i j := (PadicInt.toZModPow J (X i j)).val
  have hk (i) : ∑ j, M i j • v j = 0 := by
    simpa only [map_sum, map_nsmul, map_zero] using congrArg f (hV i)
  obtain ⟨u, hu, hker, hsupp⟩ := first_kernel_digit M v hv hk
  have huX : X.map PadicInt.toZMod *ᵥ u = 0 := by
    funext i
    change (∑ j, PadicInt.toZMod (X i j) * u j) = 0
    have heq (j) : (M i j : ZMod q) = PadicInt.toZMod (X i j) :=
      (modQ_val (hL.trans_le hLJ) _).trans (modQ_toZModPow _ _)
    simpa only [heq] using hker i
  apply lt_of_lt_of_le (hright u hu huX)
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, fun h =>
    (mem_filter.mp hj).2 (hsupp j ((he _).mpr h))⟩

end JSS
