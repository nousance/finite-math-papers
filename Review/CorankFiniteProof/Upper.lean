module

public import Review.CorankFiniteProof.Lower

@[expose] public section

/-! # The upper bound -/

noncomputable section
namespace CorankFinite

open Finset Matrix
open scoped Classical

variable {M N j i : ℕ}

/-- Tables of rank `i` modulo two. -/
def Em (M N i : ℕ) : Finset (Tab M N) := univ.filter fun x => (Matrix.of x).rank = i

/-- Factorizations through dimension `i`. -/
theorem factor_card (M N i : ℕ) : #(Em M N i) * ∏ k ∈ range i, (2^i - 2^k) ≤
    (∏ k ∈ range i, (2^M - 2^k)) * ∏ k ∈ range i, (2^N - 2^k) := by
  have gl : ∏ k ∈ range i, (2^i - 2^k) = #(univ : Finset (GL (Fin i) (ZMod 2))) := by
    have := Matrix.card_GL_field (𝔽 := ZMod 2) i
    rw [ZMod.card] at this
    rw [← Fin.prod_univ_eq_prod_range (fun k => 2^i - 2^k), ← this, Nat.card_eq_fintype_card,
      card_univ]
  rw [gl, ← LIs_card M i, ← LIs_card N i, ← card_product (LIs M i) (LIs N i)]
  let π : Tab i M × Tab i N → Tab M N := fun z => (Matrix.of z.1).transpose * Matrix.of z.2
  have key : ∀ x ∈ Em M N i, #(univ : Finset (GL (Fin i) (ZMod 2))) ≤
      #((LIs M i ×ˢ LIs N i).filter fun z => π z = x) := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    obtain ⟨B, mem, sp, li⟩ : ∃ B : Tab i N, (∀ a, B a ∈ Set.range x) ∧
        Submodule.span (ZMod 2) (Set.range B) = Submodule.span (ZMod 2) (Set.range x) ∧
        LinearIndependent (ZMod 2) B := by
      have e : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = i :=
        (Matrix.finrank_span_range_row (Matrix.of x)).trans hx
      have h := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (Set.range x)
      rw [e] at h
      exact h
    have co (m : Fin M) : ∃ c : Fin i → ZMod 2, ∑ a, c a • B a = x m :=
      (Submodule.mem_span_range_iff_exists_fun _).1 (by
        rw [sp]; exact Submodule.subset_span ⟨m, rfl⟩)
    choose c hc using co
    let A : Tab i M := fun a m => c m a
    have prod : (Matrix.of A).transpose * Matrix.of B = Matrix.of x := by
      ext m k
      have := congrFun (hc m) k
      rw [Finset.sum_apply] at this
      exact this
    have rA : (Matrix.of A).rank = i := by
      refine le_antisymm (by simpa using (Matrix.of A).rank_le_card_height) ?_
      have := Matrix.rank_mul_le_left (Matrix.of A).transpose (Matrix.of B)
      rwa [prod, hx, Matrix.rank_transpose] at this
    have rB : (Matrix.of B).rank = i := li_rank.1 li
    obtain ⟨R, hR⟩ := right_inverse li
    let act : GL (Fin i) (ZMod 2) → Tab i M × Tab i N := fun g =>
      ((g⁻¹).1.transpose * Matrix.of A, g.1 * Matrix.of B)
    have inj : Function.Injective act := fun g h e => by
      have e2 : g.1 * Matrix.of B = h.1 * Matrix.of B := congrArg Prod.snd e
      have := congrArg (· * R) e2
      simp only [Matrix.mul_assoc, hR, Matrix.mul_one] at this
      exact Units.ext this
    rw [← card_image_of_injective _ inj]
    refine card_le_card fun z hz => ?_
    obtain ⟨g, -, rfl⟩ := mem_image.1 hz
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_LIs.2 (li_rank.2 ?_), mem_LIs.2 (li_rank.2 ?_)⟩, ?_⟩
    · change ((g⁻¹).1.transpose * Matrix.of A).rank = i
      rw [Matrix.rank_mul_eq_right_of_isUnit_det, rA]
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (g⁻¹).isUnit
    · change (g.1 * Matrix.of B).rank = i
      rw [Matrix.rank_mul_eq_right_of_isUnit_det, rB]
      exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    · change ((g⁻¹).1.transpose * Matrix.of A).transpose * (g.1 * Matrix.of B) = Matrix.of x
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (g⁻¹).1, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        prod]
  calc #(Em M N i) * #(univ : Finset (GL (Fin i) (ZMod 2)))
      ≤ ∑ x ∈ Em M N i, #((LIs M i ×ˢ LIs N i).filter fun z => π z = x) := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ key
    _ = #((LIs M i ×ˢ LIs N i).filter fun z => π z ∈ Em M N i) :=
        (card_eq_sum_card_fiberwise (f := π) (s := (LIs M i ×ˢ LIs N i).filter fun z => π z ∈ Em M N i)
          (t := Em M N i) fun z hz => (mem_filter.1 hz).2).trans (sum_congr rfl fun x hx => by
            congr 1; ext z
            simp only [mem_filter]
            constructor
            · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
            · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hx⟩, b⟩) |>.symm
    _ ≤ _ := card_filter_le _ _

theorem T_pos (i : ℕ) : 0 < ∏ k ∈ range i, (2^i - 2^k) :=
  prod_pos fun _ hk => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (mem_range.1 hk))

theorem upper (M N j : ℕ) : (#(univ.filter fun x : Tab M N => (re x).rank ≤ j) : ℝ) ≤
    ∑ i ∈ range (j+1), ((∏ k ∈ range i, (2^M - 2^k) : ℕ) * (∏ k ∈ range i, (2^N - 2^k) : ℕ) : ℝ) /
      (∏ k ∈ range i, (2^i - 2^k) : ℕ) := by
  have sub : (univ.filter fun x : Tab M N => (re x).rank ≤ j) ⊆ (range (j+1)).biUnion (Em M N) := by
    intro x hx
    refine mem_biUnion.2 ⟨(Matrix.of x).rank, mem_range.2 ?_, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have := mod_le x
    have := (mem_filter.1 hx).2
    omega
  refine (Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  have p : (0:ℝ) < (∏ k ∈ range i, (2^i - 2^k) : ℕ) := by exact_mod_cast T_pos i
  rw [le_div_iff₀ p]
  exact_mod_cast factor_card M N i

end CorankFinite
