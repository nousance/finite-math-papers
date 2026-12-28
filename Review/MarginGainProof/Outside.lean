module

public import Review.MarginGainProof.Integral
public import Review.MarginGoodProof.Dyadic

@[expose] public section

/-! # A relation that leaves a small set of rows

If U supports fewer than k independent relations, some relation of the whole table restricts
to a vector over O outside U with an entry 0 and an entry 1, and its image lies in the span of
the rows of U and the constants. -/

noncomputable section
namespace MarginGain
open Finset MarginGood MarginLowRank Module Matrix
open scoped Classical

/-- The rational relations with a constant image. -/
def rel {ι : Type*} [Fintype ι] {n : ℕ} (A : ι → Fin n → Bool) : Submodule ℚ (ι → ℚ) where
  carrier := {l | ∃ q, ∀ j, ∑ i, (if A i j then l i else 0) = q}
  zero_mem' := ⟨0, fun j => by simp⟩
  add_mem' := by
    rintro l l' ⟨q, h⟩ ⟨q', h'⟩
    refine ⟨q + q', fun j => ?_⟩
    rw [← h j, ← h' j, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; split_ifs <;> simp
  smul_mem' := by
    rintro x l ⟨q, h⟩
    refine ⟨x * q, fun j => ?_⟩
    rw [← h j, mul_sum]
    apply sum_congr rfl; intro i _; split_ifs <;> simp

/-- The span of the rows and the constants. -/
def rows {ι : Type*} {n : ℕ} (A : ι → Fin n → Bool) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range fun o : Option ι => o.elim (fun _ => 1) fun i j => if A i j then 1 else 0)

lemma one_rows {ι : Type*} {n : ℕ} (A : ι → Fin n → Bool) : (fun _ => 1) ∈ rows A :=
  Submodule.subset_span ⟨none, rfl⟩

lemma row_rows {ι : Type*} {n : ℕ} (A : ι → Fin n → Bool) (i : ι) : (fun j => if A i j then 1 else 0) ∈ rows A :=
  Submodule.subset_span ⟨some i, rfl⟩

lemma rows_rank {ι : Type*} [Fintype ι] {n : ℕ} (A : ι → Fin n → Bool) : finrank ℚ (rows A) ≤ Fintype.card ι + 1 := by
  have := finrank_range_le_card (R := ℚ) (fun o : Option ι => (o.elim (fun _ => 1) fun i j => if A i j then 1 else 0 : Fin n → ℚ))
  rw [Fintype.card_option] at this
  exact this

lemma comb_rows {ι : Type*} [Fintype ι] {n : ℕ} (A : ι → Fin n → Bool) (l : ι → ℚ) :
    (fun j => ∑ i, (if A i j then l i else 0)) ∈ rows A := by
  have : (fun j => ∑ i, (if A i j then l i else 0)) = ∑ i, l i • fun j => (if A i j then (1 : ℚ) else 0) := by
    funext j
    rw [Finset.sum_apply]
    apply sum_congr rfl; intro i _; simp
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row_rows A i)

lemma rel_rank {m n k c : ℕ} (hn : 0 < n) (hc : 0 < c) (X : Table m n) (col : ∀ j, #{i | X i j = true} = c)
    (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) : k + 1 ≤ finrank ℚ (rel X) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have dr := diff_rank hc X col hk hr
  have he := (diff ℚ X).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at he
  have e : LinearMap.ker (diff ℚ X).mulVecLin ≤ rel X := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    refine ⟨∑ i, tab ℚ X i 0 * v i, fun j => ?_⟩
    have := congrFun hv j
    rw [diff_mul, Pi.zero_apply, sub_eq_zero] at this
    rw [← this]
    apply sum_congr rfl; intro i _
    simp only [tab, Matrix.of_apply]
    split_ifs <;> simp
  have := Submodule.finrank_mono e
  omega

lemma one_rel {m n c : ℕ} (X : Table m n) (col : ∀ j, #{i | X i j = true} = c) : (fun _ => 1) ∈ rel X := by
  refine ⟨c, fun j => ?_⟩
  rw [← col j, card_filter]; push_cast; rfl

theorem outside {m n k c M : ℕ} (hn : 0 < n) (hc : 0 < c) (X : Table m n) (col : ∀ j, #{i | X i j = true} = c)
    (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) (U : Finset (Fin m)) (σ : Fin M ≃ {i // i ∉ U}) (M0 : 0 < M)
    (few : finrank ℚ (rel fun i : {i // i ∈ U} => X i) < k) :
    ∃ v : Fin M → OddQ, (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
      (fun j => ((∑ i, if X (σ i) j then v i else 0 : OddQ) : ℚ)) ∈ rows fun i : {i // i ∈ U} => X i := by
  have big := rel_rank hn hc X col hk hr
  have split : ∀ f : Fin m → ℚ, ∑ i, f i = ∑ i : {i // i ∈ U}, f i + ∑ i, f (σ i) := by
    intro f
    rw [σ.sum_comp fun i : {i // i ∉ U} => f i, ← Fintype.sum_subtype_add_sum_subtype (· ∈ U) f]
    congr 1
    exact sum_congr (by ext; simp) fun _ _ => rfl
  let ρ : (Fin m → ℚ) →ₗ[ℚ] (Fin M → ℚ) := LinearMap.funLeft ℚ ℚ fun i => (σ i : Fin m)
  let ρ' := ρ.domRestrict (rel X)
  have dim := ρ'.finrank_range_add_finrank_ker
  let κ : (Fin m → ℚ) →ₗ[ℚ] ({i // i ∈ U} → ℚ) := LinearMap.funLeft ℚ ℚ fun i => (i : Fin m)
  have ker : finrank ℚ (LinearMap.ker ρ') ≤ finrank ℚ (rel fun i : {i // i ∈ U} => X i) := by
    let f : LinearMap.ker ρ' →ₗ[ℚ] (rel fun i : {i // i ∈ U} => X i) :=
      LinearMap.codRestrict _ (κ ∘ₗ (rel X).subtype ∘ₗ (LinearMap.ker ρ').subtype) (by
        rintro ⟨⟨l, q, h⟩, h'⟩
        refine ⟨q, fun j => ?_⟩
        have z : ∀ i, l (σ i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 h') i
        refine Eq.trans ?_ (h j)
        rw [split fun i => if X i j then l i else 0]
        simp only [z, ite_self, sum_const_zero, add_zero]
        rfl)
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    rintro ⟨⟨l, hl⟩, h'⟩ ⟨⟨l', hl'⟩, h''⟩ h0
    have z : ∀ i, l (σ i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 h') i
    have y : ∀ i, l' (σ i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 h'') i
    have z' : ∀ i : {i // i ∈ U}, l i = l' i := fun i => congrFun (congrArg Subtype.val h0) i
    apply Subtype.ext; apply Subtype.ext
    funext i
    by_cases hi : i ∈ U
    · exact z' ⟨i, hi⟩
    · have h1 := z (σ.symm ⟨i, hi⟩)
      have h2 := y (σ.symm ⟨i, hi⟩)
      rw [Equiv.apply_symm_apply] at h1 h2
      exact h1.trans h2.symm
  have two : 2 ≤ finrank ℚ (LinearMap.range ρ') := by omega
  obtain ⟨u, ⟨⟨l, hl⟩, rfl⟩, hu⟩ : ∃ u ∈ LinearMap.range ρ', u ∉ Submodule.span ℚ {(fun _ => 1 : Fin M → ℚ)} := by
    by_contra h
    push Not at h
    have := Submodule.finrank_mono (show LinearMap.range ρ' ≤ _ from h)
    have := finrank_span_le_card (R := ℚ) ({(fun _ => 1 : Fin M → ℚ)} : Set (Fin M → ℚ))
    rw [Set.toFinset_singleton, card_singleton] at this
    omega
  let i₀ : Fin M := ⟨0, M0⟩
  let u' : Fin M → ℚ := fun i => l (σ i) - l (σ i₀)
  have u0 : u' ≠ 0 := by
    intro h
    apply hu
    rw [Submodule.mem_span_singleton]
    refine ⟨l (σ i₀), funext fun i => ?_⟩
    have := congrFun h i
    simp only [u', Pi.zero_apply, sub_eq_zero] at this
    simp [ρ', ρ, LinearMap.funLeft, this]
  obtain ⟨i₁, h1, h2⟩ := exists_top u0
  obtain ⟨y, hy⟩ : ∃ y : Fin m → ℚ, y = (u' i₁)⁻¹ • (l - l (σ i₀) • fun _ => (1 : ℚ)) := ⟨_, rfl⟩
  have mem : y ∈ rel X := hy ▸
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hl (Submodule.smul_mem _ _ (one_rel X col)))
  obtain ⟨q, hq⟩ := mem
  refine ⟨fun i => ⟨u' i / u' i₁, h2 i⟩, ⟨i₀, Subtype.ext (by simp [u'])⟩, ⟨i₁, Subtype.ext (by simp [h1])⟩, ?_⟩
  have e : (fun j => ((∑ i, if X (σ i) j then (⟨u' i / u' i₁, h2 i⟩ : OddQ) else 0 : OddQ) : ℚ)) =
      q • (fun _ => (1 : ℚ)) - fun j => ∑ i : {i // i ∈ U}, if X i j then y i else 0 := by
    funext j
    have := hq j
    rw [split] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← this]
    rw [add_sub_cancel_left]
    push_cast
    apply sum_congr rfl; intro i _
    split_ifs
    · rw [hy]; simp [u', div_eq_inv_mul]
    · simp
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_rows _)) (comb_rows _ _)

end MarginGain
