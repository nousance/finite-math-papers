module

public import Review.LawEveryProof.Rows
public import Review.LawEveryProof.Affine
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

/-!
# Exact corank for large `k`

The step of Section 16.1 for `k ≥ k₁`: the probability of rank exactly `n - k` is at least `M_k^n / 4`. The two cases of the
paper use one lemma, `dependent_mass`: random rows raise the dimension of a fixed subspace by their number, except with
probability at most a sum of powers of `p`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

section Dependent
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Split off the first row. -/
theorem mass_cons (w : ι → ℝ) {r : ℕ} (E : Matrix (Fin (r + 1)) J ι → Prop) :
    mass w E = ∑ y : J → ι, (∏ j, w (y j)) * mass w fun Y : Matrix (Fin r) J ι => E (Fin.cons y Y : Fin (r + 1) → J → ι) := by
  unfold mass
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (y : J → ι) (Y : Matrix (Fin r) J ι) => (∏ j, w (y j)) *
    if E (Fin.cons y Y : Fin (r + 1) → J → ι) then ∏ i, ∏ j, w (Y i j) else 0)]
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (r + 1) => J → ι) _ _ fun p => ?_).symm
  change _ = if E (Fin.cons p.1 p.2 : Fin (r + 1) → J → ι) then _ else _
  by_cases h : E (Fin.cons p.1 p.2 : Fin (r + 1) → J → ι)
  · rw [ite_eq_left h, ite_eq_left h, Fin.prod_univ_succ]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The rows of `Y` do not raise the dimension of `U` by their number. -/
def Dep (a : ι → F) (U : Submodule F (J → F)) {r : ℕ} (Y : Matrix (Fin r) J ι) : Prop :=
  Module.finrank F ↥(U ⊔ Submodule.span F (Set.range (Y.map a).row)) < Module.finrank F U + r

omit [Fintype ι] [DecidableEq J] in
theorem dep_cons (a : ι → F) (U : Submodule F (J → F)) {r : ℕ} (y : J → ι) (Y : Matrix (Fin r) J ι)
    (hy : (fun j => a (y j)) ∉ U) (h : Dep a U (Fin.cons y Y : Fin (r + 1) → J → ι)) :
    Dep a (U ⊔ Submodule.span F {fun j => a (y j)}) Y := by
  have h1 : Submodule.span F (Set.range (Matrix.map (Fin.cons y Y : Fin (r + 1) → J → ι) a).row) =
      Submodule.span F {fun j => a (y j)} ⊔ Submodule.span F (Set.range (Y.map a).row) := by
    rw [← Submodule.span_union]
    congr 1
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (h | ⟨i, rfl⟩)
      · exact ⟨0, h.symm⟩
      · exact ⟨i.succ, rfl⟩
  have h2 : Module.finrank F U < Module.finrank F ↥(U ⊔ Submodule.span F {fun j => a (y j)}) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h' => hy (by
      rw [h']; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  unfold Dep at h ⊢
  rw [h1, ← sup_assoc] at h
  omega

/-- Random rows are independent over a fixed subspace, except with this probability. -/
theorem dependent_mass (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (r : ℕ) : ∀ (U : Submodule F (J → F)) (d : ℕ), Module.finrank F U ≤ d →
    mass w (Dep a U (r := r)) ≤ ∑ i ∈ range r, largest w ^ (Fintype.card J - d - i) := by
  have hl := largest_nonneg w hw
  induction r with
  | zero =>
    intro U d _
    have h (Y : Matrix (Fin 0) J ι) : ¬Dep a U Y := fun h => absurd
      (Submodule.finrank_mono (le_sup_left : U ≤ U ⊔ Submodule.span F (Set.range (Y.map a).row))) (not_le.2 h)
    simp [mass, h]
  | succ r ih =>
    intro U d hd
    have h1 (y : J → ι) : (∏ j, w (y j)) * mass w (fun Y : Matrix (Fin r) J ι =>
        Dep a U (Fin.cons y Y : Fin (r + 1) → J → ι)) ≤
        (if (fun j => a (y j)) ∈ U then ∏ j, w (y j) else 0) +
          (∏ j, w (y j)) * ∑ i ∈ range r, largest w ^ (Fintype.card J - (d + 1) - i) := by
      have h0 : 0 ≤ ∏ j, w (y j) := prod_nonneg fun _ _ => hw _
      have h0' : 0 ≤ ∑ i ∈ range r, largest w ^ (Fintype.card J - (d + 1) - i) :=
        sum_nonneg fun _ _ => pow_nonneg hl _
      by_cases hy : (fun j => a (y j)) ∈ U
      · rw [ite_eq_left hy]
        have h2 := (mass_mono w hw (E := fun Y : Matrix (Fin r) J ι =>
          Dep a U (Fin.cons y Y : Fin (r + 1) → J → ι)) fun _ _ => trivial).trans_eq (mass_true w hs)
        nlinarith [mul_nonneg h0 h0', mul_le_mul_of_nonneg_left h2 h0]
      · rw [ite_eq_right hy, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ h0
        refine (mass_mono w hw fun Y hY => dep_cons a U y Y hy hY).trans (ih _ _ ?_)
        refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add hd ?_)
        exact (finrank_span_le_card _).trans (by simp)
    rw [mass_cons]
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [sum_add_distrib, ← sum_mul]
    have h2 : ∑ y : J → ι, ∏ j, w (y j) = 1 := by
      have := rowMass_true (J := J) w hs
      simpa only [rowMass, ite_true] using this
    rw [h2, one_mul, sum_range_succ', add_comm]
    refine add_le_add (le_of_eq ?_) ?_
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.sub_sub, Nat.sub_sub, Nat.add_assoc, Nat.add_comm 1 i]
    · rw [Nat.sub_zero]
      exact rowMass_subspace_le a ha w hw hs U d hd

/-- If the dimensions leave room for `k` more rows, the sum of powers is at most `p^(k+1) / (1-p)`. -/
theorem sum_powers_le (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) (N d r k : ℕ) (h : d + r + k ≤ N) :
    ∑ i ∈ range r, p ^ (N - d - i) ≤ p ^ (k + 1) / (1 - p) := by
  have h1 : ∑ i ∈ range r, p ^ (N - d - i) ≤ ∑ i ∈ range r, p ^ (k + 1) * p ^ (r - 1 - i) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← pow_add]
    exact pow_le_pow_of_le_one hp hp'.le (by omega)
  refine h1.trans ?_
  rw [← mul_sum, sum_range_reflect fun i => p ^ i, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp _)
  rw [← one_div, le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
  linarith [pow_nonneg hp r]

end Dependent

theorem mass_or_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (w : ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (E E₁ E₂ : Matrix I J ι → Prop) (h : ∀ X, E X → E₁ X ∨ E₂ X) :
    mass w E ≤ mass w E₁ + mass w E₂ := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hu : 0 ≤ ∏ i, ∏ j, w (X i j) := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
  by_cases h0 : E X
  · rcases h X h0 with h1 | h1 <;> by_cases h2 : E₁ X <;> by_cases h3 : E₂ X <;> simp_all
  · rw [ite_eq_right h0]
    exact add_nonneg (by split_ifs <;> simp [hu]) (by split_ifs <;> simp [hu])

theorem card_first (n c : ℕ) (h : c ≤ n) : (univ.filter fun i : Fin n => i.val < c).card = c := by
  rw [Fin.card_filter_val_lt]
  omega

/-- The rows from number `c` on. -/
def lower {n : ℕ} (c r : ℕ) (h : c + r = n) : Fin r ↪ Fin n :=
  ⟨fun i => ⟨c + i, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩

theorem lower_range {n : ℕ} (c r : ℕ) (h : c + r = n) (i : Fin n) (hi : i.val < c) : i ∉ Set.range (lower c r h) := by
  rintro ⟨j, rfl⟩
  have : c + j.val < c := hi
  omega

omit [Fintype ι] in
theorem span_lower_le (a : ι → F) {n : ℕ} (c r : ℕ) (h : c + r = n) (X : Matrix (Fin n) (Fin n) ι) :
    Submodule.span F (Set.range ((X.submatrix (lower c r h) id).map a).row) ≤
      Submodule.span F (Set.range (X.map a).row) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨lower c r h i, rfl⟩

/-- The first `k` rows are zero and the others are independent. -/
theorem exact_ge_zero (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp : largest w < 1) (n k : ℕ) (hk : k ≤ n) (h : largest w ^ (k + 1) / (1 - largest w) ≤ 1 / 2) :
    (zeroMass a w ^ k) ^ n / 2 ≤ exactMass a w n n k := by
  have hw' := fun s => (hw s).le
  have hl := largest_nonneg w hw'
  let S : Finset (Fin n) := univ.filter fun i => i.val < k
  have hS : S.card = k := card_first n k hk
  let A : Matrix (Fin n) (Fin n) ι → Prop := fun X => ∀ i ∈ S, ∀ j, a (X i j) = 0
  have hA : mass w A = (zeroMass a w ^ k) ^ n := by rw [mass_zero_rows a w hs S, hS, Fintype.card_fin]
  let e := lower k (n - k) (by omega : k + (n - k) = n)
  have h1 := mass_and_le w hw hs e A (fun _ => Dep a ⊥) (fun X Y hXY => forall₂_congr fun i hi => by
    rw [hXY i (lower_range _ _ _ i (mem_filter.1 hi).2)]) (fun _ _ _ _ => Iff.rfl) (1 / 2) fun _ =>
      ((dependent_mass a ha w hw' hs (n - k) ⊥ 0 (by simp)).trans
        (sum_powers_le _ hl hp _ _ _ k (by simp; omega))).trans h
  have h2 := mass_or_le w hw' A (fun X => A X ∧ Dep a ⊥ (X.submatrix e id)) (fun X => (X.map a).rank + k = n) fun X hX => by
    by_cases hd : Dep a ⊥ (X.submatrix e id)
    · exact Or.inl ⟨hX, hd⟩
    · refine Or.inr ?_
      have h3 := rank_of_zero_rows a X S hX
      have h4 := Submodule.finrank_mono (span_lower_le a k (n - k) (by omega) X)
      unfold Dep at hd
      rw [bot_sup_eq, finrank_bot, zero_add, not_lt] at hd
      have h5 := hd.trans h4
      rw [finrank_span_range_row] at h5
      omega
  rw [← exactMass_eq_mass, hA] at h2
  rw [hA] at h1
  linarith

/-- The first `k + 1` rows are equal and not zero, and the others are independent over them. -/
theorem exact_ge_equal (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp : largest w < 1) (n k : ℕ) (hk : k < n) (h : largest w ^ (k + 1) / (1 - largest w) ≤ 1 / 2)
    (hn : largest w ^ n ≤ 1 / 2) (hc : zeroMass a w ^ k ≤ ∑ s, w s ^ (k + 1)) :
    (∑ s, w s ^ (k + 1)) ^ n / 4 ≤ exactMass a w n n k := by
  have hw' := fun s => (hw s).le
  have hl := largest_nonneg w hw'
  have hz := zeroMass_nonneg a w hw'
  let i₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := univ.filter fun i => i.val < k + 1
  have hS : S.card = k + 1 := card_first n (k + 1) hk
  have hi : i₀ ∈ S := mem_filter.2 ⟨mem_univ _, Nat.succ_pos k⟩
  let A : Matrix (Fin n) (Fin n) ι → Prop := fun X => (∀ i ∈ S, X i = X i₀) ∧ ¬∀ j, a (X i₀ j) = 0
  have hA : (∑ s, w s ^ (k + 1)) ^ n / 2 ≤ mass w A := by
    have h1 := mass_equal_rows (J := Fin n) w hs S i₀ hi
    have h2 := mass_zero_rows (J := Fin n) a w hs S
    rw [hS, Fintype.card_fin] at h1 h2
    have h3 := mass_or_le w hw' (fun X : Matrix (Fin n) (Fin n) ι => ∀ i ∈ S, X i = X i₀) A
      (fun X => ∀ i ∈ S, ∀ j, a (X i j) = 0) fun X hX => by
        by_cases h0 : ∀ j, a (X i₀ j) = 0
        · exact Or.inr fun i hi j => by rw [hX i hi]; exact h0 j
        · exact Or.inl ⟨hX, h0⟩
    rw [h1, h2] at h3
    have h4 : (zeroMass a w ^ (k + 1)) ^ n ≤ (∑ s, w s ^ (k + 1)) ^ n * (1 / 2) := by
      rw [pow_succ, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hz k) hc n)
        ((pow_le_pow_left₀ hz (zeroMass_le a ha w hw') n).trans hn) (pow_nonneg hz n)
        (pow_nonneg ((pow_nonneg hz k).trans hc) n)
    linarith
  let e := lower (k + 1) (n - (k + 1)) (by omega : k + 1 + (n - (k + 1)) = n)
  let U : Matrix (Fin n) (Fin n) ι → Submodule F (Fin n → F) := fun X => Submodule.span F {fun j => a (X i₀ j)}
  have hU (X) : Module.finrank F (U X) ≤ 1 := (finrank_span_le_card _).trans (by simp)
  have hout : ∀ i ∈ S, i ∉ Set.range e := fun i hi => lower_range _ _ _ i (mem_filter.1 hi).2
  have h1 := mass_and_le w hw hs e A (fun X => Dep a (U X)) (fun X Y hXY => by
      have h0 := hXY i₀ (hout i₀ hi)
      refine and_congr (forall₂_congr fun i hi => ?_) (by rw [h0])
      rw [hXY i (hout i hi), h0]) (fun X Y hXY Z => by
      have h0 := hXY i₀ (hout i₀ hi)
      simp only [U, h0]) (1 / 2) fun X =>
      ((dependent_mass a ha w hw' hs _ (U X) 1 (hU X)).trans
        (sum_powers_le _ hl hp _ _ _ k (by simp; omega))).trans h
  have h2 := mass_or_le w hw' A (fun X => A X ∧ Dep a (U X) (X.submatrix e id)) (fun X => (X.map a).rank + k = n) fun X hX => by
    by_cases hd : Dep a (U X) (X.submatrix e id)
    · exact Or.inl ⟨hX, hd⟩
    · refine Or.inr ?_
      have h3 := rank_of_equal_rows a X S i₀ hi hX.1
      have h4 : U X ⊔ Submodule.span F (Set.range ((X.submatrix e id).map a).row) ≤
          Submodule.span F (Set.range (X.map a).row) := by
        refine sup_le (Submodule.span_le.2 ?_) (span_lower_le a _ _ _ X)
        rintro _ rfl
        exact Submodule.subset_span ⟨i₀, rfl⟩
      have h5 := Submodule.finrank_mono h4
      have h6 : Module.finrank F (U X) = 1 := finrank_span_singleton fun h0 => hX.2 (congrFun h0)
      unfold Dep at hd
      rw [not_lt, h6] at hd
      rw [finrank_span_range_row] at h5
      omega
  rw [← exactMass_eq_mass] at h2
  linarith

/-- The bound of Section 16.1 for `k ≥ k₁`. -/
theorem exact_ge (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp : largest w < 1) (n k : ℕ) (hk : k < n) (h : largest w ^ (k + 1) / (1 - largest w) ≤ 1 / 2)
    (hn : largest w ^ n ≤ 1 / 2) : base a w k ^ n / 4 ≤ exactMass a w n n k := by
  rcases max_cases (zeroMass a w ^ k) (∑ s, w s ^ (k + 1)) with h' | h'
  · rw [base, h'.1]
    refine le_trans ?_ (exact_ge_zero a ha w hw hs hp n k hk.le h)
    linarith [pow_nonneg (pow_nonneg (zeroMass_nonneg a w fun s => (hw s).le) k) n]
  · rw [base, h'.1]
    exact exact_ge_equal a ha w hw hs hp n k hk h hn h'.2.le

end FiniteMath.LawEvery
