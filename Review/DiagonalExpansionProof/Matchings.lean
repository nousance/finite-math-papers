module

public import Review.DiagonalExpansionProof.Hierarchy
public import Review.DiagonalIdentitiesProof.Permute
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! # The permanent and the functional

For V = rows + columns, L(∏ (1 + w_i)) is the generating function of the signed matchings, and
n^n per(J / n + z T) / n! = Σ_k n^k (n - k)! / n! p_k z^k. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset MvPolynomial
open Finsupp (single single_add)
open DiagonalIdentities (ext_card sum_ext injections)
open scoped Nat Classical

variable {n : ℕ}

/-- The symmetric block matrix of T. -/
def blk (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 T T.transpose 0

theorem blk_symm (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n ⊕ Fin n) : blk T i j = blk T j i := by
  rcases i with i | i <;> rcases j with j | j <;> simp [blk]

/-- Σ over injections of the rows in the list into J of the product of the entries. -/
def W (T : Matrix (Fin n) (Fin n) ℝ) : List (Fin n) → Finset (Fin n) → ℝ
  | [], _ => 1
  | i :: r, J => ∑ j ∈ J, T i j * W T r (J.erase j)

/-- The product over columns. -/
def cols (J : Finset (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℝ := ∏ j ∈ J, (1 + X (Sum.inr j))

/-- The product over a list of rows. -/
def rows (r : List (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℝ := (r.map fun i => X (Sum.inl i)).prod

theorem pd_inl_cols (i : Fin n) (J : Finset (Fin n)) : pderiv (Sum.inl i) (cols J) = 0 := by
  induction J using Finset.induction_on with
  | empty => simp [cols]
  | insert a s ha ih =>
    rw [cols, prod_insert ha, ← cols, Derivation.leibniz, ih, map_add, pderiv_one, pderiv_X_of_ne (by simp)]; simp

theorem pd_inr_cols (j : Fin n) (J : Finset (Fin n)) : pderiv (Sum.inr j) (cols J) = if j ∈ J then cols (J.erase j) else 0 := by
  have h0 : ∀ J : Finset (Fin n), j ∉ J → pderiv (Sum.inr j) (cols J) = 0 := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp [cols]
    | insert a s ha ih =>
      intro h
      rw [cols, prod_insert ha, ← cols, Derivation.leibniz, ih (fun h' => h (mem_insert_of_mem h')), map_add, pderiv_one,
        pderiv_X_of_ne (fun e => h (by rw [← Sum.inr_injective e]; exact mem_insert_self _ _))]
      simp
  split_ifs with h
  · rw [cols, ← mul_prod_erase J _ h, ← cols, Derivation.leibniz, h0 _ (notMem_erase _ _), map_add, pderiv_one, pderiv_X_self]
    simp
  · exact h0 J h

theorem pd_inr_rows (j : Fin n) (r : List (Fin n)) : pderiv (Sum.inr j) (rows r) = 0 := by
  induction r with
  | nil => simp [rows]
  | cons i r ih =>
    have : rows (i :: r) = X (Sum.inl i) * rows r := by simp [rows]
    rw [this, Derivation.leibniz, ih, pderiv_X_of_ne (by simp)]; simp

theorem L_cols (T : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n)) : L (blk T) (cols J) = 1 := by
  have h : lap (blk T) (cols J) = 0 := by
    rw [lap_apply, sum_eq_zero, smul_zero]
    intro a _
    refine sum_eq_zero fun b _ => ?_
    rcases a with a | a
    · rw [pd_comm, pd_inl_cols, map_zero, smul_zero]
    · rcases b with b | b
      · rw [pd_inl_cols, map_zero, smul_zero]
      · simp [blk]
  ext k
  rw [coeff_L]
  cases k with
  | zero => simp [cols, map_prod]
  | succ k => rw [pow_succ, Module.End.mul_apply, h, map_zero]; simp [PowerSeries.coeff_one]

theorem L_rows (T : Matrix (Fin n) (Fin n) ℝ) (r : List (Fin n)) : ∀ J : Finset (Fin n),
    L (blk T) (rows r * cols J) = W T r J • PowerSeries.X ^ r.length := by
  induction r with
  | nil => intro J; simp [rows, L_cols, W]
  | cons i r ih =>
    intro J
    have : rows (i :: r) = X (Sum.inl i) * rows r := by simp [rows]
    rw [this, mul_assoc, stein _ (blk_symm T), Fintype.sum_sum_type]
    have h1 : ∑ a, blk T (Sum.inl i) (Sum.inl a) • L (blk T) (pderiv (Sum.inl a) (rows r * cols J)) = 0 :=
      sum_eq_zero fun a _ => by simp [blk]
    have h2 : ∀ j, blk T (Sum.inl i) (Sum.inr j) • L (blk T) (pderiv (Sum.inr j) (rows r * cols J)) =
        if j ∈ J then (T i j * W T r (J.erase j)) • PowerSeries.X ^ r.length else 0 := by
      intro j
      rw [Derivation.leibniz, pd_inr_rows, pd_inr_cols]
      split_ifs with h
      · rw [smul_zero, add_zero, smul_eq_mul, ih, smul_smul]; rfl
      · simp [L_zero]
    rw [h1, zero_add, sum_congr rfl fun j _ => h2 j, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_smul, W,
      List.length_cons, pow_succ', mul_smul_comm]

theorem card_ext {m : ℕ} {π f : Fin m → Fin n} (hπ : Function.Injective π) (hf : Function.Injective f) : #(DiagonalIdentities.ext π f) = (n - m)! := by
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective π hπ
  have h1 := sum_ext hπ fun _ => True
  simp only [and_true, filter_true, card_univ, Fintype.card_perm, Fintype.card_fin, injections] at h1
  rw [ext_card (π := π) hf hπ]
  have h2 := Nat.factorial_mul_descFactorial hm
  have h3 : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr hm
  rw [← h2, mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left h3 h1).symm

theorem sum_perm (T : Matrix (Fin n) (Fin n) ℝ) (r : List (Fin n)) : ∀ {m : ℕ} (π f : Fin m → Fin n), Function.Injective π →
    Function.Injective f → r.Nodup → (∀ i ∈ r, i ∉ Set.range π) →
    ∑ s ∈ DiagonalIdentities.ext π f, (r.map fun i => T i (s i)).prod = ((n - m - r.length)! : ℝ) * W T r (univ.filter fun j => j ∉ Set.range f) := by
  induction r with
  | nil => intro m π f hπ hf _ _; simp [W, card_ext hπ hf]
  | cons i r ih =>
    intro m π f hπ hf hr hi
    obtain ⟨hir, hr'⟩ := List.nodup_cons.mp hr
    have hiπ : i ∉ Set.range π := hi i (by simp)
    rw [← sum_fiberwise_of_maps_to (s := DiagonalIdentities.ext π f) (t := univ.filter fun j => j ∉ Set.range f) (g := fun s => s i)
      (fun s hs => by
        simp only [DiagonalIdentities.ext, mem_filter, mem_univ, true_and] at hs ⊢
        rintro ⟨a, ha⟩
        exact hiπ ⟨a, s.injective (by rw [hs a, ha])⟩)]
    rw [W, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjf : j ∉ Set.range f := by simpa using hj
    have e1 : (DiagonalIdentities.ext π f).filter (fun s => s i = j) = DiagonalIdentities.ext (Fin.cons i π : Fin (m + 1) → Fin n) (Fin.cons j f) := by
      ext s
      simp only [DiagonalIdentities.ext, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact and_comm
    have e2 : ∀ s ∈ (DiagonalIdentities.ext π f).filter (fun s => s i = j), ((i :: r).map fun i => T i (s i)).prod =
        T i j * (r.map fun i => T i (s i)).prod := by
      intro s hs; rw [List.map_cons, List.prod_cons, (mem_filter.mp hs).2]
    rw [sum_congr rfl e2, ← mul_sum, e1, ih _ _ (Fin.cons_injective_iff.mpr ⟨hiπ, hπ⟩) (Fin.cons_injective_iff.mpr ⟨hjf, hf⟩) hr'
      (by
        intro a ha
        rw [Fin.range_cons, Set.mem_insert_iff]
        rintro (h | h)
        · exact hir (h ▸ ha)
        · exact hi a (List.mem_cons_of_mem _ ha) h)]
    have e3 : (univ.filter fun b => b ∉ Set.range (Fin.cons j f : Fin (m + 1) → Fin n)) = (univ.filter fun b => b ∉ Set.range f).erase j := by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_erase, Fin.range_cons, Set.mem_insert_iff, not_or, ne_eq]
    rw [e3, List.length_cons, show n - (m + 1) - r.length = n - m - (r.length + 1) by omega]
    ring

/-- Σ_σ ∏_{i ∈ I} T_{i σ(i)} = (n - |I|)! W(I). -/
theorem sum_perm_set (T : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) :
    ∑ s : Equiv.Perm (Fin n), ∏ i ∈ I, T i (s i) = ((n - #I)! : ℝ) * W T I.toList univ := by
  have h := sum_perm T I.toList (m := 0) Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) I.nodup_toList (by simp)
  have e : DiagonalIdentities.ext (Fin.elim0 : Fin 0 → Fin n) Fin.elim0 = univ := by ext s; simp [DiagonalIdentities.ext]
  rw [e] at h
  simp only [Set.range_eq_empty, Set.mem_empty_iff_false, not_false_eq_true, filter_true, length_toList, Nat.sub_zero] at h
  rw [← h]
  exact sum_congr rfl fun s _ => (prod_map_toList _ _).symm

/-- The coefficients p_k. -/
def pk (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := PowerSeries.coeff k (M (blk T) 0)

theorem pk_eq (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : pk T k = ∑ I ∈ powersetCard k univ, W T I.toList univ := by
  have h1 : (mon 0 * P1 : MvPolynomial (Fin n ⊕ Fin n) ℝ) = ∑ I ∈ (univ : Finset (Fin n)).powerset, rows I.toList * cols univ := by
    have : (mon 0 : MvPolynomial (Fin n ⊕ Fin n) ℝ) = 1 := by simp [mon]
    rw [this, one_mul, P1, Fintype.prod_sum_type, prod_one_add, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    rw [rows, prod_map_toList]; rfl
  rw [pk, M, h1, L_sum, map_sum, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  rw [L_rows, map_smul, PowerSeries.coeff_X_pow, length_toList]
  by_cases h : #I = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- ω_k = n^k (n - k)! / n!. -/
def om (n k : ℕ) : ℝ := (n : ℝ) ^ k * (n - k)! / n !

/-- The normalized permanent as a polynomial, over any field containing ℝ. -/
theorem permanent {F : Type*} [Field F] (ψ : ℝ →+* F) (hn : 1 ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) (z : F) :
    ψ ((n : ℝ) ^ n / n !) * ∑ s : Equiv.Perm (Fin n), ∏ i, (ψ (1 / n) + z * ψ (T i (s i))) =
      ∑ k ∈ range (n + 1), ψ (om n k * pk T k) * z ^ k := by
  have h1 : ∀ s : Equiv.Perm (Fin n), ∏ i, (ψ (1 / n) + z * ψ (T i (s i))) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, ψ (1 / n) ^ (n - #I) * z ^ #I * ψ (∏ i ∈ I, T i (s i)) := by
    intro s
    simp only [add_comm (ψ (1 / n))]
    rw [prod_add]
    refine sum_congr rfl fun I _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, map_prod]
    ring
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  simp only [← mul_sum, ← map_sum, sum_perm_set]
  rw [mul_sum, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [pk_eq, om, mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun I hI => ?_
  rw [(mem_powersetCard.mp hI).2]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (n : ℝ) ^ n / n ! * ((1 / (n : ℝ)) ^ (n - k) * ((n - k)! * W T I.toList univ)) =
      (n : ℝ) ^ k * (n - k)! / n ! * W T I.toList univ := by
    have : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [this, one_div, inv_pow]; field_simp
  rw [← e]
  simp only [map_mul, map_pow]
  ring

end DiagonalExpansion
