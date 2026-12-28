module

public import Review.ExpansionProof.ConverseLower
public import Review.ExpansionProof.ConverseRates

@[expose] public section

/-! # Recovering the strict square gap from the unlisted mass -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter
open scoped Topology

variable {a b : ℕ} {D : Bool} {T c : ℝ} {ρ δ : ℕ → ℝ}

/-- Choose the per-entry lower bound after seeing the saving in the
unlisted mass. The argument includes zero additional positions. -/
theorem copy_factor (k : ℕ) (hc : c < (1/2 : ℝ)^(k+1)) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ c < d^k * (1/2) := by
  rw [pow_succ] at hc
  have hcont : Continuous (fun x : ℝ => x^k * (1/2)) := (continuous_pow k).mul continuous_const
  have hpos : ∀ᶠ x in 𝓝[<] (1/2 : ℝ), 0 < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hlt : ∀ᶠ x in 𝓝[<] (1/2 : ℝ), x < 1/2 := self_mem_nhdsWithin
  have he : ∀ᶠ x in 𝓝[<] (1/2 : ℝ), c < x^k * (1/2) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hc
  exact (hpos.and (hlt.and he)).exists

theorem square_of_outside (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b)
    (h : Below ((1/2 : ℝ)^(a+b-1))
      (fun t => outside D (a+b-1) a b t (ρ t) (δ t))) :
    Below (1/2) (fun t => sigma (t+1) (ρ t) (δ t)) := by
  obtain ⟨c, hc, hcB, hbound⟩ := h
  let k := (a-1)+(b-1)
  have hck : c < (1/2 : ℝ)^(k+1) := by
    rwa [show k+1 = a+b-1 by unfold k; omega]
  obtain ⟨d, hd, hd', hcost⟩ := copy_factor k hck
  obtain ⟨q, hq, hq'⟩ := exists_between ((div_lt_iff₀' (pow_pos hd _)).mpr hcost)
  have hgap := (div_lt_iff₀' (pow_pos hd _)).mp hq
  have hq₀ : 0 < q := (div_pos hc (pow_pos hd _)).trans hq
  let e : ℝ := 7/16
  have he : 0 < e := by norm_num [e]
  have he' : e < 1/2 := by norm_num [e]
  have hshort : Below (1/2) (fun t => e^(t+1)) :=
    ⟨e, he, he', Eventually.of_forall fun t =>
      pow_le_pow_of_le_one he.le (by norm_num [e]) (Nat.le_succ _)⟩
  have hrest : Below (1/2) (fun t => sigma (t+1) (ρ t) (δ t) - e^(t+1)) := by
    refine ⟨q, hq₀, hq', ?_⟩
    filter_upwards [hbound, adaptive_lower H (a+b-1) ha hb hd.le hd' (show 3/8 < e by norm_num [e]),
      Square.eventually_poly_mul_pow hc.le hgap ((d^(added a b 0))⁻¹) 0]
      with t ht hl hrate
    rw [pow_zero, mul_one, inv_mul_lt_iff₀ (pow_pos hd _), mul_pow] at hrate
    have hmain := hl.trans (ht.trans hrate.le)
    rw [added_linear, pow_add, pow_mul, mul_comm ((d^((a-1)+(b-1)))^t), mul_assoc] at hmain
    exact (le_of_mul_le_mul_left
      (le_of_mul_le_mul_left hmain (pow_pos hd _)) (pow_pos (pow_pos hd _) _))
  refine (hrest.add hshort).mono ?_
  exact Eventually.of_forall fun t => (sub_add_cancel _ _).symm.le

theorem sigma_base_iff (H : Admissible D T ρ δ) (j : ℕ) :
    expBase j (fun t => sigma (t+1) (ρ t) (δ t)) < 1/2 ↔
      Below (1/2) (fun t => sigma (t+1) (ρ t) (δ t)) := by
  refine expBase_lt_iff (C := 1) j (by norm_num) (by norm_num) ?_ ?_
  · filter_upwards [H.law] with t ht
    exact prob_nonneg ht.1 ht.2.1 ht.2.2.1 _
  · filter_upwards [H.law] with t ht
    exact prob_le_one ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 _

end FiniteMath.Boundary.Converse
end
