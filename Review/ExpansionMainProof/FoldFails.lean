module

public import Review.ExpansionMainProof.FullNormal

@[expose] public section

/-! # The folded atom exceeds the original one -/

noncomputable section
namespace FiniteMath.Boundary.Objection

open Filter Finset Known Topology
open scoped Classical

def Obstructed (n : ℕ) (x : Fin (n-1) → Signs n) : Prop :=
  ∃ v : Fin n → ℝ, ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
    (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (x k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
    0 < atom v ∧ atom v ≤ 0.55^n ∧ atom v < (1/2)^(7*n/10-1) ∧
    ∀ k, (1/2)^(7*n/10-1) ≤ atom (fold (7*n/10) (relative (7*n/10) (x k)) v)

theorem small_power (n : ℕ) (hn : 1 ≤ n) : (0.55:ℝ)^n < (1/2)^(7*n/10-1) := by
  refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
  calc ((0.55:ℝ)^n)^10 = (0.55^10)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ < ((1/2)^7)^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    _ = (1/2)^(7*n) := by rw [← pow_mul]
    _ ≤ (1/2)^((7*n/10-1)*10) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by rw [← pow_mul]

theorem obstructed_of_good {m : ℕ} (hm : 1 ≤ m) {x : SignArray m (m+1)} (hx : Regular x)
    (hc : (closing x : ℝ) ≤ 0.55^(m+1) * 2^(m+1)) : Obstructed (m+1) x := by
  obtain ⟨v, h1, h2, h3⟩ := exists_normal hx
  have hv : ∀ k, ∑ i, sign (x k) i * v i = 0 := (h3 v).mpr ⟨1, (one_smul ℝ v).symm⟩
  have h0 : v ≠ 0 := fun h => h2 0 (congrFun h 0)
  have ha : atom v ≤ 0.55^(m+1) :=
    le_of_mul_le_mul_right ((atom_le h0 hv).trans hc) (by positivity)
  exact ⟨v, h1, h2, h3, atom_pos (hv ⟨0, hm⟩), ha, ha.trans_lt (small_power _ (by omega)),
    fun k => fold_prefix _ (by omega) (by omega) v (x k) (hv k)⟩

theorem fold_obstruction :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - κ^n ≤ ((univ.filter (Obstructed n)).card : ℝ) / 2^((n-1)*n) := by
  refine ⟨0.95, by norm_num, by norm_num, ?_⟩
  filter_upwards [good_share, eventually_ge_atTop 2] with n hn h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  refine (hn m rfl).trans (share_mono (Q := Obstructed (m+1)) fun x hx => ?_)
  exact obstructed_of_good (by omega) hx.1 hx.2

theorem first_inequality_fails :
    ∀ᶠ n : ℕ in atTop, ∃ (A : Fin n → Signs n) (v : Fin n → ℝ),
      ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
      (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (A k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
      atom v ≤ (0.51:ℝ)^((n:ℝ)/2) ∧ ∃ b, atom v < atom (fold (7*n/10) b v) := by
  obtain ⟨κ, h0, h1, h⟩ := fold_obstruction
  filter_upwards [h, eventually_ge_atTop 2] with n hn h2
  have hp : κ^n < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have hc : 0 < ((univ.filter (Obstructed n)).card : ℝ) / 2^((n-1)*n) := by linarith
  obtain ⟨x, hx⟩ : (univ.filter (Obstructed n)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    rw [he, card_empty, Nat.cast_zero, zero_div] at hc
    exact lt_irrefl _ hc
  obtain ⟨v, hv1, hv2, hv3, -, ha, hlt, hf⟩ := (mem_filter.mp hx).2
  let e : Fin n → Fin (n-1) := fun k => ⟨k.val - 1, by omega⟩
  have he : Function.Surjective e := fun k => ⟨⟨k.val+1, by omega⟩, Fin.ext (Nat.add_sub_cancel ..)⟩
  refine ⟨fun k => x (e k), v, hv1, hv2, fun u => ?_, ?_, ?_⟩
  · rw [← hv3 u]
    exact ⟨fun hu k => by obtain ⟨l, rfl⟩ := he k; exact hu l, fun hu k => hu (e k)⟩
  · refine ha.trans ?_
    rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num)) n
  · exact ⟨_, hlt.trans_le (hf ⟨0, by omega⟩)⟩

end FiniteMath.Boundary.Objection
end
