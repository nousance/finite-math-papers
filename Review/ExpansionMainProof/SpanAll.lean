module

public import Review.ExpansionMainProof.Dependence

@[expose] public section

/-! # Fewer than `n` random sign vectors span no further sign vector -/

noncomputable section
namespace FiniteMath.Boundary.Known

open Filter Finset Topology
open scoped Classical

variable {m r n : ℕ}

def Exact (v : Fin r → Fin n → ℝ) : Prop :=
  LinearIndependent ℝ v ∧
    {z : Fin n → ℝ | z ∈ Submodule.span ℝ (Set.range v) ∧ ∀ j, z j = 1 ∨ z j = -1} =
      {z | ∃ i, z = v i ∨ z = -v i}

def vert (b : Fin n → Bool) : Fin n → ℝ := fun j => if b j then 1 else -1

theorem vert_not (b : Fin n → Bool) : vert (fun j => !b j) = -vert b := by
  funext j
  change (if (!b j) = true then (1:ℝ) else -1) = -(if b j then 1 else -1)
  cases b j <;> norm_num

theorem exists_vert {z : Fin n → ℝ} (hz : ∀ j, z j = 1 ∨ z j = -1) : ∃ b, vert b = z := by
  refine ⟨fun j => decide (z j = 1), ?_⟩
  funext j
  change (if decide (z j = 1) = true then (1:ℝ) else -1) = z j
  rcases hz j with h | h <;> rw [h] <;> norm_num

theorem rows_sign (x : SignArray m n) (i : Fin m) (j : Fin n) : rows x i j = 1 ∨ rows x i j = -1 := by
  unfold rows
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem eq_of_smul {v : Fin m → Fin n → ℝ} (h : LinearIndependent ℝ v) {i k : Fin m} {a : ℝ}
    (ha : a • v k = v i) : i = k := by
  by_contra hik
  apply h.notMem_span_image (s := {k}) (x := i) hik
  rw [Set.image_singleton, Submodule.mem_span_singleton]
  exact ⟨a, ha⟩

theorem exact_of_section {x : SignArray m n} (hi : LinearIndependent ℝ (rows x))
    (hs : Cube.booleanSection x = 2*m) : Exact (rows x) := by
  refine ⟨hi, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨b, rfl⟩ := exists_vert hz'
    let g : Fin m × Bool → (Fin n → Bool) := fun p => if p.2 then x p.1 else fun j => !x p.1 j
    have hv (p : Fin m × Bool) : vert (g p) = if p.2 then rows x p.1 else -rows x p.1 := by
      obtain ⟨i, s⟩ := p
      cases s
      · exact vert_not (x i)
      · rfl
    have hg : Function.Injective g := by
      rintro ⟨i, s⟩ ⟨k, t⟩ h
      have he := (hv (i, s)).symm.trans ((congrArg vert h).trans (hv (k, t)))
      have hik : i = k := by
        cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true] at he
        · exact eq_of_smul hi (a := 1) (by rw [one_smul, neg_injective he])
        · exact eq_of_smul hi (a := -1) (by rw [neg_one_smul, ← he, neg_neg])
        · exact eq_of_smul hi (a := -1) (by rw [neg_one_smul, he])
        · exact eq_of_smul hi (a := 1) (by rw [one_smul, he])
      subst k
      have h0 := hi.ne_zero i
      cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true] at he
      · rfl
      · exact (h0 (self_eq_neg.mp he.symm)).elim
      · exact (h0 (self_eq_neg.mp he)).elim
      · rfl
    let S := univ.filter fun b : Fin n → Bool => vert b ∈ Submodule.span ℝ (Set.range (rows x))
    have hS : S.card = 2*m := by
      rw [← hs]
      unfold Cube.booleanSection
      congr 1
    have hc : univ.image g = S := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro c hc
        obtain ⟨p, -, rfl⟩ := mem_image.mp hc
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hv]
        have := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := rows x) p.1)
        split
        · exact this
        · exact neg_mem this
      · rw [hS, card_image_of_injective _ hg, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, Nat.mul_comm]
    obtain ⟨⟨i, s⟩, -, h⟩ := mem_image.mp (hc.symm ▸ mem_filter.mpr ⟨mem_univ b, hz⟩ : b ∈ univ.image g)
    refine ⟨i, ?_⟩
    rw [← h, hv]
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro z ⟨i, hz⟩
    have := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := rows x) i)
    rcases hz with rfl | rfl
    · exact ⟨this, rows_sign x i⟩
    · refine ⟨neg_mem this, fun j => ?_⟩
      rcases rows_sign x i j with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg 1))

theorem exact_restrict {v : Fin m → Fin n → ℝ} {f : Fin r → Fin m}
    (hf : Function.Injective f) (h : Exact v) : Exact (v ∘ f) := by
  refine ⟨h.1.comp f hf, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hs⟩
    have hz' := Submodule.span_mono (Set.range_comp_subset_range f v) hz
    obtain ⟨i, hi⟩ := (h.2 ▸ (⟨hz', hs⟩ : z ∈ {z : Fin n → ℝ |
      z ∈ Submodule.span ℝ (Set.range v) ∧ ∀ j, z j = 1 ∨ z j = -1}) : z ∈ {z | ∃ i, z = v i ∨ z = -v i})
    have hv : v i ∈ Submodule.span ℝ (v '' Set.range f) := by
      rw [← Set.range_comp]
      rcases hi with rfl | rfl
      · exact hz
      · exact neg_mem_iff.mp hz
    by_cases hr : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hr
      exact ⟨k, hi⟩
    · exact (h.1.notMem_span_image hr hv).elim
  · rintro z ⟨i, hz⟩
    have hs : z ∈ {z : Fin n → ℝ | z ∈ Submodule.span ℝ (Set.range v) ∧ ∀ j, z j = 1 ∨ z j = -1} := by
      rw [h.2]
      exact ⟨f i, hz⟩
    have := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := v ∘ f) i)
    refine ⟨?_, hs.2⟩
    rcases hz with rfl | rfl
    · exact this
    · exact neg_mem this

theorem absorb {q s : ℝ} (hq : 0 ≤ q) (hs : q < s) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)^2 + K) * q^n ≤ s^n := by
  have h0 : 0 < s := hq.trans_lt hs
  have ht : |q/s| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one h0]
    exact hs
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 ht
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 ht).const_mul K
  have h := h1.add h2
  rw [mul_zero, add_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with n hn
  rw [pow_zero, one_mul, ← add_mul, div_pow, ← mul_div_assoc, div_le_one (by positivity)] at hn
  exact hn

theorem span_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ n-1 →
      1 - Real.exp (-(c*n)) ≤ share r n (fun x => Exact (rows x)) := by
  obtain ⟨c, hc, h⟩ := Cube.fair_bound
  obtain ⟨γ, hγ, hγ', hd⟩ := dependence_bound
  let q := max (Real.exp (-c)) (1/2)
  have hq : q < 1 := max_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hc)) (by norm_num)
  have hq0 : 0 < q := (Real.exp_pos _).trans_le (le_max_left _ _)
  obtain ⟨s, hqs, hs⟩ := exists_between hq
  have hs0 : 0 < s := hq0.trans hqs
  refine ⟨-Real.log s, by linarith [Real.log_neg hs0 hs], ?_⟩
  filter_upwards [h, hd, absorb hq0.le hqs 2, eventually_ge_atTop 2] with n hn hdn ha h2 r h1 hr
  have hexp : Real.exp (-(-Real.log s * n)) = s^n := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hs0]
  rw [hexp]
  have hL := (abs_le.mp (hdn (n-1) (by omega) le_rfl)).2
  have hS : share (n-1) n (fun x => Cube.booleanSection x ≠ 2*(n-1)) ≤ q^n := by
    have he : Real.exp (-(c*n)) = Real.exp (-c) ^ n := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    have h1 := hn.1
    rw [he] at h1
    refine le_trans (le_of_eq ?_) (h1.trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) n))
    unfold share
    refine congrArg (fun k : ℕ => (k:ℝ) / 2^((n-1)*n)) (congrArg card ?_)
    ext x
    simp only [mem_filter]
  have hC : 2 * ((n-1).choose 2 : ℝ) ≤ (n:ℝ)^2 := by
    have := Nat.choose_two_right (n-1)
    have h3 : 2 * (n-1).choose 2 ≤ n^2 := by
      rw [this]
      refine (Nat.mul_div_le _ _).trans ?_
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast h3
  have hhalf : (1/2:ℝ)^n ≤ q^n := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) n
  have hgam : γ^n ≤ q^n := pow_le_pow_left₀ hγ.le (hγ'.le.trans (le_max_right _ _)) n
  have hbad : share (n-1) n (fun x => ¬ Exact (rows x)) ≤ s^n := by
    calc _ ≤ share (n-1) n (fun x => Cube.booleanSection x ≠ 2*(n-1) ∨ ¬ LinearIndependent ℝ (rows x)) := by
          refine share_mono fun x hx => ?_
          by_contra! hx'
          exact hx (exact_of_section hx'.2 hx'.1)
      _ ≤ _ := share_or _ _
      _ ≤ q^n + (n^2 * q^n + q^n) := by
          have : 2 * ((n-1).choose 2 : ℝ) * (1/2)^n ≤ n^2 * q^n :=
            mul_le_mul hC hhalf (by positivity) (by positivity)
          linarith
      _ = ((n:ℝ)^2 + 2) * q^n := by ring
      _ ≤ _ := ha
  have hf : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  rw [share_restrict hf]
  calc 1 - s^n ≤ share (n-1) n (fun x => Exact (rows x)) := by
        rw [share_not]
        linarith
    _ ≤ _ := share_mono fun x hx => exact_restrict hf hx

theorem dependence_all :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n-1 →
      |share r n (fun x => ¬ LinearIndependent ℝ (rows x)) - 2 * (r.choose 2 : ℝ) * (1/2)^n| ≤
        C * ((1/2)^n * Real.exp (-(c*n))) := by
  obtain ⟨γ, hγ, hγ', h⟩ := dependence_bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h2 : 2*γ < 1 := by linarith
  have h20 : 0 < 2*γ := by linarith
  have he (n : ℕ) : (1/2)^n * Real.exp (-(-Real.log (2*γ) * n)) = γ^n := by
    rw [neg_mul, neg_neg, mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log h20, ← mul_pow]
    ring_nf
  refine ⟨-Real.log (2*γ), 1 + (1 + (N:ℝ)^2) / γ^N, by linarith [Real.log_neg h20 h2], by positivity, ?_⟩
  intro n r h1 hr
  rw [he]
  have hp := pow_pos hγ n
  by_cases hn : N ≤ n
  · refine (hN n hn r h1 hr).trans ?_
    refine le_mul_of_one_le_left hp.le ?_
    linarith [show 0 ≤ (1 + (N:ℝ)^2) / γ^N by positivity]
  · have h0 : 0 ≤ share r n (fun x => ¬ LinearIndependent ℝ (rows x)) := by unfold share; positivity
    have h3 : share r n (fun x => ¬ LinearIndependent ℝ (rows x)) ≤ 1 := by
      rw [share_not]
      have : 0 ≤ share r n (fun x => ¬ ¬ LinearIndependent ℝ (rows x)) := by unfold share; positivity
      linarith
    have hC : 2 * (r.choose 2 : ℝ) * (1/2)^n ≤ (N:ℝ)^2 := by
      have h3 : 2 * r.choose 2 ≤ N^2 := by
        rw [Nat.choose_two_right]
        refine (Nat.mul_div_le _ _).trans ?_
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      calc _ ≤ 2 * (r.choose 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact_mod_cast h3
    have hC0 : 0 ≤ 2 * (r.choose 2 : ℝ) * (1/2)^n := by positivity
    have hg : γ^N ≤ γ^n := pow_le_pow_of_le_one hγ.le (by linarith) (not_le.mp hn).le
    calc _ ≤ 1 + (N:ℝ)^2 := by
          rw [abs_le]
          constructor <;> linarith [sq_nonneg (N:ℝ)]
      _ = (1 + (N:ℝ)^2) / γ^N * γ^N := by rw [div_mul_cancel₀ _ (pow_pos hγ N).ne']
      _ ≤ (1 + (1 + (N:ℝ)^2) / γ^N) * γ^n := by
          refine mul_le_mul ?_ hg (by positivity) (by positivity)
          linarith

end FiniteMath.Boundary.Known
end
