module

public import Review.MarginMatchProof.Rows
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # Vanishing minors and sparse vectors at deficiency one -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer
open scoped Classical

variable {n : ℕ}

abbrev tr (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := MarginGain.Answer.transposed X

lemma tr_reg {a : ℕ} {X : Fin n → Fin n → Bool} (h : Regular a a X) : Regular a a (tr X) := ⟨h.2, h.1⟩

lemma tr_deficiency (X : Fin n → Fin n → Bool) : deficiency (tr X) = deficiency X := by
  unfold deficiency
  rw [← Matrix.rank_transpose (Matrix.of fun i j => if X i j then (1 : ℝ) else 0)]
  rfl

/-- Some minor of order n-2 of the centered table vanishes. -/
def Minor (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

lemma minor_tr {p : ℝ} {X : Fin n → Fin n → Bool} (h : Minor p (tr X)) : Minor p X := by
  obtain ⟨r, c, h⟩ := h
  refine ⟨c, r, ?_⟩
  rw [← Matrix.det_transpose]; exact h

lemma sparse_tr {τ p : ℝ} {X : Fin n → Fin n → Bool} (h : MarginGain.Answer.Sparse τ p (tr X)) :
    MarginGain.Answer.Sparse τ p X := by
  obtain ⟨w, w0, w1, w2, h | h⟩ := h
  · exact ⟨w, w0, w1, w2, Or.inr h⟩
  · exact ⟨w, w0, w1, w2, Or.inl h⟩

/-- The difference of two unit vectors. -/
def dif (s t : Fin n) : Fin n → ℝ := fun i => if i = s then 1 else if i = t then -1 else 0

lemma dif_dot {s t : Fin n} (h : s ≠ t) (y : Fin n → ℝ) : ∑ i, dif s t i * y i = y s - y t := by
  have : ∀ i, dif s t i * y i = (if i = s then y i else 0) - if i = t then y i else 0 := by
    intro i; unfold dif
    by_cases h1 : i = s
    · subst h1; simp [h]
    · by_cases h2 : i = t
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp [this, sum_sub_distrib]

lemma dif_sparse {τ p : ℝ} {X : Fin n → Fin n → Bool} (two : 2 ≤ τ * n) {s t : Fin n} (h : s ≠ t)
    (hw : dif s t ∈ Submodule.span ℝ (Set.range fun i j => (if X i j then (1 : ℝ) else 0) - p) ∨
      dif s t ∈ Submodule.span ℝ (Set.range fun j i => (if X i j then (1 : ℝ) else 0) - p)) :
    MarginGain.Answer.Sparse τ p X := by
  refine ⟨dif s t, ?_, ?_, ?_, hw⟩
  · intro e; have := congrFun e s; simp [dif] at this
  · intro i; unfold dif; split_ifs <;> simp
  · refine le_trans ?_ two
    have : (univ.filter fun i => dif s t i ≠ 0) ⊆ {s, t} := by
      intro i hi
      have := (mem_filter.1 hi).2
      by_contra h'
      simp only [mem_insert, mem_singleton, not_or] at h'
      simp [dif, h'.1, h'.2] at this
    have := (card_le_card this).trans card_le_two
    exact_mod_cast this

/-- At deficiency at most one, a vector of the kernel that vanishes at s and t puts e_s - e_t into
the row space. -/
lemma dif_row {a : ℕ} {p : ℝ} (ha : (a : ℝ) = p * n) {X : Fin n → Fin n → Bool} (hX : Regular a a X)
    (hD : deficiency X ≤ 1) {y : Fin n → ℝ} (y0 : y ≠ 0) (hy : ∀ i, ∑ j, cen p X i j * y j = 0)
    {s t : Fin n} (h : s ≠ t) (ys : y s = 0) (yt : y t = 0) :
    dif s t ∈ Submodule.span ℝ (Set.range fun i j => (if X i j then (1 : ℝ) else 0) - p) := by
  by_contra hw
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_notMem hw
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, ∀ v, f v = ∑ j, v j * x j := by
    refine ⟨fun j => f (Pi.single j 1), fun v => ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have kx : ∀ i, ∑ j, cen p X i j * x j = 0 := by
    intro i
    rw [← hx]
    exact hf (Submodule.subset_span ⟨i, rfl⟩)
  let K := (cen p X).mulVecLin.ker
  have mK : ∀ v : Fin n → ℝ, (∀ i, ∑ j, cen p X i j * v j = 0) → v ∈ K := fun v h => LinearMap.mem_ker.2 (funext h)
  have dK : Module.finrank ℝ K ≤ 2 := by
    have h1 := (cen p X).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    have h2 := rank_one p X
    have h3 : n - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank ≤ 1 := hD
    show Module.finrank ℝ (cen p X).mulVecLin.ker ≤ 2
    omega
  have li : LinearIndependent ℝ ![(fun _ => 1 : Fin n → ℝ), y] := by
    rw [LinearIndependent.pair_iff]
    intro u v e
    have h1 := congrFun e s
    simp [ys] at h1
    subst h1
    refine ⟨rfl, ?_⟩
    simp only [zero_smul, zero_add] at e
    exact (smul_eq_zero.1 e).resolve_right y0
  have sp : Submodule.span ℝ (Set.range ![(fun _ => 1 : Fin n → ℝ), y]) = K := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact mK _ fun i => by simpa using cen_row hX ha i
      · exact mK _ hy
    · rw [finrank_span_eq_card li]; simpa using dK
  have xK := mK x kx
  rw [← sp] at xK
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 xK
  apply f0
  rw [hx, dif_dot h, ← hc]
  simp [Fin.sum_univ_two, ys, yt]

lemma comp_two {r : Fin (n - 2) ↪ Fin n} (hn : 2 ≤ n) : ∃ s t, s ≠ t ∧ s ∉ Set.range r ∧ t ∉ Set.range r ∧
    ∀ i, i ∉ Set.range r → i = s ∨ i = t := by
  have : #(univ.map r)ᶜ = 2 := by
    rw [card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨s, t, h, e⟩ := card_eq_two.1 this
  have m : ∀ i, i ∉ Set.range r ↔ i = s ∨ i = t := by
    intro i
    have := Finset.ext_iff.1 e i
    simp only [mem_compl, mem_map, mem_univ, true_and, mem_insert, mem_singleton] at this
    exact this
  exact ⟨s, t, h, (m s).2 (Or.inl rfl), (m t).2 (Or.inr rfl), fun i h => (m i).1 h⟩

/-- At deficiency one a vanishing minor of order n-2 gives a sparse vector. -/
lemma minor_sparse {a : ℕ} {p τ : ℝ} (hn : 2 ≤ n) (two : 2 ≤ τ * n) (ha : (a : ℝ) = p * n) {X : Fin n → Fin n → Bool}
    (hX : Regular a a X) (hD : deficiency X ≤ 1) (h : Minor p X) : MarginGain.Answer.Sparse τ p X := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  let y : Fin n → ℝ := Function.extend c v 0
  have yc : ∀ j, y (c j) = v j := fun j => c.injective.extend_apply _ _ _
  have yo : ∀ j, j ∉ Set.range c → y j = 0 := fun j hj => Function.extend_apply' _ _ _ (by simpa using hj)
  have y0 : y ≠ 0 := by
    intro e; apply v0; funext j; rw [← yc, e]; rfl
  let u : Fin n → ℝ := fun i => ∑ j, cen p X i j * y j
  have ur : ∀ i, u (r i) = 0 := by
    intro i
    have h1 : u (r i) = ∑ j, cen p X (r i) (c j) * v j := by
      show ∑ j, cen p X (r i) j * y j = _
      rw [← sum_subset (subset_univ (univ.map c))]
      · rw [sum_map]; exact sum_congr rfl fun j _ => by rw [yc]
      · intro j _ hj
        rw [yo j (by simpa using hj), mul_zero]
    rw [h1]; exact congrFun hv i
  obtain ⟨s, t, st, sr, tr', rest⟩ := comp_two (r := r) hn
  by_cases u0 : u = 0
  · obtain ⟨s', t', st', sc, tc, -⟩ := comp_two (r := c) hn
    exact dif_sparse two st' (Or.inl (dif_row ha hX hD y0 (fun i => congrFun u0 i) st' (yo _ sc) (yo _ tc)))
  · have us : u s + u t = 0 := by
      have h1 : ∑ i, u i = 0 := by
        show ∑ i, ∑ j, cen p X i j * y j = 0
        rw [sum_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [← sum_mul, cen_col hX ha, zero_mul]
      rw [← sum_subset (subset_univ {s, t}), sum_pair st] at h1
      · exact h1
      · intro i _ hi
        have : i ∈ Set.range r := by
          by_contra h'; exact hi (by simpa using rest i h')
        obtain ⟨i', rfl⟩ := this
        exact ur i'
    have ue : u = u s • dif s t := by
      funext i
      by_cases h1 : i = s
      · subst h1; simp [dif]
      · by_cases h2 : i = t
        · subst h2; simp [dif, h1]; linarith
        · have : i ∈ Set.range r := by
            by_contra h'; exact (rest i h').elim h1 h2
          obtain ⟨i', rfl⟩ := this
          rw [ur]; simp [dif, h1, h2]
    have us0 : u s ≠ 0 := by
      intro e; apply u0; rw [ue, e, zero_smul]
    apply dif_sparse two st
    right
    have mem : u ∈ Submodule.span ℝ (Set.range fun j i => (if X i j then (1 : ℝ) else 0) - p) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨y, ?_⟩
      funext i
      rw [Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have := Submodule.smul_mem _ (u s)⁻¹ mem
    rw [ue] at this
    have e : (u s)⁻¹ • (u s • dif s t) = dif s t := by rw [smul_smul, inv_mul_cancel₀ us0, one_smul]
    have e2 : (u s • dif s t) s = u s := by simp [dif]
    rw [e2] at this
    rwa [e] at this

/-- One link makes a minor vanish. -/
lemma link_minor {p : ℝ} (hn : 4 ≤ n) {X : Fin n → Fin n → Bool} {i i' : Fin n} (ne : i ≠ i') (h : Linked p X i i') :
    Minor p X := by
  obtain ⟨σ, -, hσ⟩ := link_sign h
  obtain ⟨U, sU, -, cU⟩ := exists_subsuperset_card_eq (n := n - 2) (subset_univ ({i, i'} : Finset (Fin n)))
    (by rw [card_pair ne]; omega) (by rw [card_univ, Fintype.card_fin]; omega)
  let e : Fin (n - 2) ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cU])).symm
  let r : Fin (n - 2) ↪ Fin n := ⟨fun i => e i, fun i j h => e.injective (Subtype.ext h)⟩
  have hr : ∀ u ∈ U, ∃ x, r x = u := fun u hu => ⟨e.symm ⟨u, hu⟩, by
    show ((e (e.symm ⟨u, hu⟩) : U) : Fin n) = u
    rw [Equiv.apply_symm_apply]⟩
  obtain ⟨x, hx⟩ := hr i (sU (by simp))
  obtain ⟨x', hx'⟩ := hr i' (sU (by simp))
  have xx : x ≠ x' := by rintro rfl; exact ne (hx.symm.trans hx')
  refine ⟨r, r, Matrix.exists_vecMul_eq_zero_iff.1 ⟨Pi.single x 1 - σ • Pi.single x' 1, ?_, ?_⟩⟩
  · intro e; have := congrFun e x; simp [xx] at this
  · rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    funext j
    have := hσ (r j)
    simp only [cen, Matrix.of_apply] at this
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.row, Matrix.of_apply, hx, hx', this, smul_eq_mul, sub_self, Pi.zero_apply]

/-- At deficiency at most one a link gives a sparse vector. -/
lemma link_sparse {a : ℕ} {p τ : ℝ} (hn : 4 ≤ n) (two : 2 ≤ τ * n) (ha : (a : ℝ) = p * n) {X : Fin n → Fin n → Bool}
    (hX : Regular a a X) (hD : deficiency X ≤ 1) {i i' : Fin n} (ne : i ≠ i') (h : Linked p X i i') :
    MarginGain.Answer.Sparse τ p X := by
  obtain ⟨σ, -, hσ⟩ := link_sign h
  have : 1 < #({i, i'} : Finset (Fin n))ᶜ := by
    rw [card_compl, card_pair ne, Fintype.card_fin]; omega
  obtain ⟨s, hs, t, ht, st⟩ := one_lt_card.1 this
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hs ht
  apply sparse_tr
  refine dif_sparse two st (Or.inl (dif_row ha (tr_reg hX) (by rw [tr_deficiency]; exact hD)
    (y := fun u => (if u = i then 1 else 0) - if u = i' then σ else 0) ?_ ?_ st ?_ ?_))
  · intro e; have := congrFun e i; simp [ne] at this
  · intro j
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    have := hσ j
    show cen p X i j - cen p X i' j * σ = 0
    rw [this]; ring
  · simp [hs.1, hs.2]
  · simp [ht.1, ht.2]

end MarginMatch
