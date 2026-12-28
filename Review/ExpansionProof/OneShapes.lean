module

public import Review.ExpansionProof.OneBothFixed
public import Review.ExpansionProof.OneUniform

@[expose] public section

/-! # One expansion over all shapes and both rank events -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter Expansion
open scoped Classical

variable {D through : Bool} {θ T z ρ δ : ℝ} {m n t a b : ℕ}

/-- The strict interior uses only long relations. Equality is available
when the pair-free square gap is supplied. -/
def rangeOK (through : Bool) (θ : ℝ) (a b : ℕ) : Prop :=
  if through then (1/2:ℝ)^(a+b-1) ≤ θ else (1/2:ℝ)^(a+b-1) < θ

def bothFormulas (D : Bool) (θ : ℝ) (m n t : ℕ) (ρ δ z : ℝ) : Prop :=
  let a := m-t
  let b := n-t
  let Z₀ := sides D θ m n a b ρ δ
  let Z₁ := sides D θ m n (a+1) (b+1) ρ δ
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) - Z₀| ≤ z ∧
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) - (Z₀-Z₁)| ≤ z

theorem bothFormulas.flip (h : bothFormulas D θ m n t ρ δ z) :
    bothFormulas D θ n m t ρ δ z := by
  have hp (P : ℕ → Prop) :
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n m => P (realMat x).rank) =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) := by
    rw [← prob_transpose (fun x : Sample m n => P (realMat x).rank)]
    simp only [realMat_transpose, Matrix.rank_transpose]
  have he (a b : ℕ) : sides D θ n m a b ρ δ = sides D θ m n b a ρ δ := add_comm _ _
  unfold bothFormulas
  dsimp only
  rw [hp (· ≤ t), hp (· = t), he, he]
  exact h

theorem bothFormulas_of_empty (hθ : (1/2:ℝ)^(n-t) < θ)
    (h : rowFormulas D θ m n t ρ δ z) : bothFormulas D θ m n t ρ δ z := by
  have hθ' : (1/2:ℝ)^(n-t+1) < θ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans_lt hθ
  simpa only [bothFormulas, rowFormulas, sides, Z_above_pivot hθ, Z_above_pivot hθ', add_zero]
    using h

private theorem fixed_range (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hgap : through = true → SquareGap) (T : ℝ) (D : Bool) :
    Uniform D θ T (fun n ρ δ z => rangeOK through θ a b →
      ∀ t : ℕ, n = t+b → bothFormulas D θ (t+a) n t ρ δ z) := by
  by_cases h : rangeOK through θ a b
  case neg =>
    obtain ⟨c,hc,hcθ⟩ := exists_between hθ
    exact ⟨c,1,hc,hcθ,zero_lt_one,le_rfl,
      Eventually.of_forall fun _ _ _ _ _ _ _ _ _ he => (h he).elim⟩
  have hq : (1/2:ℝ)^(a+b-1) ≤ θ := by
    unfold rangeOK at h
    split at h
    · exact h
    · exact h.le
  have he (heq : (1/2:ℝ)^(a+b-1) = θ) : SquareGap := by
    apply hgap
    by_contra hn
    rw [rangeOK, ite_eq_right hn] at h
    exact h.ne heq
  obtain ⟨γ, ε, hγ, hγθ, hε, hw⟩ := both_fixed a b ha hb T D hq he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨γ, min ε 1, hγ, hγθ, lt_min hε zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (N+b)] with n hn ρ δ hρ hρε hδ hD z hz _ t rfl
  have hd : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t b)) (sq_nonneg δ)).trans hδ
  have hx := hN t (by omega) ρ δ hρ (hρε.trans (min_le_left _ _)) hd hD
  unfold bothFormulas
  dsimp only
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact ⟨hx.1.trans hz, hx.2.trans hz⟩

/-- For bounded deficits use a finite maximum. For every other shape,
one orientation vanishes and the uniform row theorem applies. -/
private theorem wide_both (hθ : 0 < θ) (hgap : through = true → SquareGap)
    (T : ℝ) (D : Bool) :
    Uniform D θ T (fun n ρ δ z => ∀ m t : ℕ, m ≤ n → t < m →
      rangeOK through θ (m-t) (n-t) → bothFormulas D θ m n t ρ δ z) := by
  obtain ⟨u, _, hu, _⟩ := first_defect hθ
  let P := fun a b n ρ δ z => rangeOK through θ a b →
    ∀ t : ℕ, n = t+b → bothFormulas D θ (t+a) n t ρ δ z
  have h (a : ℕ) (ha : 0 < a) (_ : a ≤ u) :
      Uniform D θ T (fun n ρ δ z => ∀ b, 0 < b → b ≤ u → P a b n ρ δ z) :=
    Uniform.finite (P := P a) hθ u fun _ hb _ => fixed_range ha hb hθ hgap T D
  obtain ⟨c,v,hc,hcθ,hv,hv',hf⟩ := Uniform.finite
    (P := fun a n ρ δ z => ∀ b, 0 < b → b ≤ u → P a b n ρ δ z) hθ u h
  obtain ⟨d,w,hd,hdθ,hw,_,hl⟩ := uniform_rows D T hθ
  refine ⟨max c d, min v w, hc.trans_le (le_max_left _ _), max_lt hcθ hdθ,
    lt_min hv hw, (min_le_left _ _).trans hv', ?_⟩
  filter_upwards [hf,hl] with n hn ht ρ δ hρ hρε hδ hD z hz m t hmn htm hcut
  obtain ⟨hρv,hρw⟩ := le_min_iff.mp hρε
  by_cases hbig : u ≤ n-t
  · have hq := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hbig).trans_lt hu
    exact bothFormulas_of_empty hq
      (ht ρ δ hρ hρw hδ hD z ((pow_le_pow_left₀ hd.le (le_max_right _ _) _).trans hz)
        m t htm (htm.trans_le hmn) hq)
  have hsmall := hn ρ δ hρ hρv hδ hD z ((pow_le_pow_left₀ hc.le (le_max_left _ _) _).trans hz)
    (m-t) (by omega) (by omega) (n-t) (by omega) (by omega) hcut t (by omega)
  rwa [Nat.add_sub_of_le htm.le] at hsmall

/-- One threshold in the larger dimension, simultaneous over both
orientations and every positive pair of defects in the specified range. -/
theorem uniform_shapes (through : Bool) (hgap : through = true → SquareGap) (D : Bool)
    (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Uniform D θ T (fun N ρ δ z => ∀ m n t : ℕ, max m n = N → t < m → t < n →
      rangeOK through θ (m-t) (n-t) → bothFormulas D θ m n t ρ δ z) := by
  obtain ⟨γ, ε, hγ, hγθ, hε, hε', he⟩ := wide_both hθ hgap T D
  refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
  filter_upwards [he] with N hN ρ δ hρ hρε hδ hD z hz m n t hmn hm hn hcut
  have h := hN ρ δ hρ hρε hδ hD z hz
  rcases le_total m n with hle | hle
  · rw [max_eq_right hle] at hmn
    subst N
    exact h m t hle hm hcut
  · rw [max_eq_left hle] at hmn
    subst N
    rw [rangeOK, Nat.add_comm (m-t)] at hcut
    exact (h n t hle hn hcut).flip

end FiniteMath.Boundary.OneSide
end
