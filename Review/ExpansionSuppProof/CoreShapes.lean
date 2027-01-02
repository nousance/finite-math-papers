module

public import Review.ExpansionSuppProof.CoreBridge

@[expose] public section

/-! # The named equations of each row -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.C

open Module Finset Core Correction Classes
open scoped Classical

variable {m : ℕ}

theorem sum_circuit (A : Finset (Fin m)) (b : Fin m → Bool) (x : Fin m → ℝ) :
    ∑ i, circuit A b i * x i = ∑ i ∈ A, sign (b i) * x i := by
  simp only [circuit, ite_mul, zero_mul, sum_ite_mem, univ_inter]

theorem satisfies_span {A : Set (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ perp (Submodule.span ℝ A) ↔ ∀ u ∈ A, ∑ i, u i * x i = 0 := by
  rw [mem_perp]
  constructor
  · exact fun h u hu => h u (Submodule.subset_span hu)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu => exact h u hu
    | zero => simp
    | add u v _ _ hu hv => simp only [Pi.add_apply, add_mul, sum_add_distrib, hu, hv, add_zero]
    | smul a u _ hu => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hu, mul_zero]

theorem perp_circuit (b : Fin m → Bool) :
    perp (Submodule.span ℝ {circuit univ b}) = circuitSpace b := by
  ext x
  rw [satisfies_span, mem_circuitSpace]
  simp only [Set.mem_singleton_iff, forall_eq, sum_circuit]
  rfl

theorem perp_two (A B : Finset (Fin m)) (b : Fin m → Bool) {x : Fin m → ℝ} :
    x ∈ perp (Submodule.span ℝ {circuit A b, circuit B b}) ↔
      ∑ i ∈ A, sign (b i) * x i = 0 ∧ ∑ i ∈ B, sign (b i) * x i = 0 := by
  rw [satisfies_span]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, sum_circuit]

theorem perp_pairs {f : Fin m → Fin m} (hf : Matching f) (b : Fin m → Bool) :
    perp (Submodule.span ℝ (Set.range fun p : Fin m × Fin m =>
      circuit {p.1, f p.1} b - circuit {p.2, f p.2} b)) = pairSpace f b := by
  ext x
  rw [satisfies_span, mem_pairSpace]
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_mul, sum_sub_distrib,
    sum_circuit, sub_eq_zero]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [sum_pair (hf i).2.symm, sum_pair (hf j).2.symm]
  rfl

theorem apart_plane {A : Finset (Fin m)} (b : Fin m → Bool) :
    perp (Submodule.span ℝ {circuit A b, circuit Aᶜ b}) =
      plane (fun i => if i ∈ A then 0 else 1) b := by
  have h0 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 0 = A := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  have h1 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 1 = Aᶜ := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  have h2 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 2 = ∅ := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  ext x
  rw [perp_two, mem_plane, total, total, total, h0, h1, h2, sum_empty]
  rfl

theorem block_other {f : Fin m → Fin 3} (h : (block f 2).card = 0) :
    block f 1 = (block f 0)ᶜ := by
  ext i
  have h2 : f i ≠ 2 := fun hi => by
    have : i ∈ block f 2 := mem_block.mpr hi
    rw [card_eq_zero.mp h] at this
    exact absurd this (notMem_empty _)
  rw [mem_block, mem_compl, mem_block]
  revert h2
  generalize f i = d
  fin_cases d <;> decide

def turned (f : Fin m → Fin 3) (b : Fin m → Bool) : Fin m → Bool :=
  fun i => if f i = 0 then !b i else b i

/-- Two circuits which share exactly their first block. -/
theorem meeting_plane {f : Fin m → Fin 3} {b : Fin m → Bool} :
    perp (Submodule.span ℝ {circuit (block f 0 ∪ block f 1) (turned f b),
      circuit (block f 0 ∪ block f 2) (turned f b)}) = plane f b := by
  have hd (d e : Fin 3) (h : d ≠ e) : Disjoint (block f d) (block f e) := by
    rw [disjoint_left]
    intro i hi hj
    exact h ((mem_block.mp hi).symm.trans (mem_block.mp hj))
  have hn (b : Bool) : sign (!b) = -Core.sign b := by
    cases b <;> norm_num [sign, Core.sign, FiniteMath.Review.ExpansionGeometry.sign]
  have h0 (x : Fin m → ℝ) : ∑ i ∈ block f 0, sign (turned f b i) * x i =
      -total f b 0 x := by
    rw [total, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [turned, ite_eq_left (mem_block.mp hi), hn, neg_mul]
  have h1 (d : Fin 3) (h : d ≠ 0) (x : Fin m → ℝ) :
      ∑ i ∈ block f d, sign (turned f b i) * x i = total f b d x := by
    rw [total]
    refine sum_congr rfl fun i hi => ?_
    rw [turned, ite_eq_right (by rw [mem_block.mp hi]; exact h)]
    rfl
  ext x
  rw [perp_two, sum_union (hd 0 1 (by decide)), sum_union (hd 0 2 (by decide)), h0,
    h1 1 (by decide), h1 2 (by decide), mem_plane]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem empty_iff (H : Plane 0) : H = ⊥ ↔ perp H ∈ cores 0 0 := by
  have h : (cores 0 0).card = 1 := card_cores .empty
  obtain ⟨V, hV⟩ := card_eq_one.mp h
  rw [hV, mem_singleton]
  exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem circuit_iff (h : Fin 3) (H : Plane (2 * (h.val + 2))) :
    (∃ b, H = Submodule.span ℝ {circuit univ b}) ↔ perp H ∈ cores (2 * (h.val + 2)) 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [perp_circuit]
    exact circuit_core h b
  · intro hH
    obtain ⟨-, b, hb⟩ := core_one hH
    exact ⟨b, perp_injective (hb.trans (perp_circuit b).symm)⟩

theorem apart_iff (H : Plane 8) :
    (∃ A b, A.card = 4 ∧ H = Submodule.span ℝ {circuit A b, circuit Aᶜ b}) ↔
      perp H ∈ cores 8 2 := by
  constructor
  · rintro ⟨A, b, hA, rfl⟩
    have hB : Aᶜ.card = 4 := by
      rw [card_compl, hA]
      rfl
    rw [apart_plane]
    have h0 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 0 = A := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    have h1 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 1 = Aᶜ := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    have h2 : block (fun i => if i ∈ A then (0 : Fin 3) else 1) 2 = ∅ := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    exact (core_plane ⟨by rw [h0, ← card_pos, hA]; decide, by rw [h1, ← card_pos, hB]; decide⟩
      (Or.inl ⟨by rw [h0, hA], by rw [h1, hB], by rw [h2]; rfl⟩)).1
  · intro hH
    obtain ⟨hs, hr⟩ := (mem_cores_strict _).mp hH
    have hf := ((cores_two hH).resolve_left (by decide)).2
    obtain ⟨f, b, -, he, hb⟩ := two_shape hs (eq_univ_of_forall hr.1) hf
    have hsum := sum_card_block f
    obtain ⟨h0, h1, h2⟩ := hb.resolve_right (by omega)
    refine ⟨block f 0, b, h0, perp_injective ?_⟩
    rw [apart_plane, ← he]
    congr 1
    funext i
    have hi : f i ≠ 2 := fun hi => by
      have : i ∈ block f 2 := mem_block.mpr hi
      rw [card_eq_zero.mp h2] at this
      exact absurd this (notMem_empty _)
    simp only [mem_block]
    revert hi
    generalize f i = d
    fin_cases d <;> simp

theorem meeting_iff (H : Plane 7) : (∃ A B b, A.card = 4 ∧ B.card = 4 ∧ (A ∩ B).card = 1 ∧
    H = Submodule.span ℝ {circuit A b, circuit B b}) ↔ perp H ∈ cores 7 2 := by
  constructor
  · rintro ⟨A, B, b, hA, hB, hAB, rfl⟩
    let f : Fin 7 → Fin 3 := fun i => if i ∈ A ∩ B then 0 else if i ∈ A then 1 else 2
    have hU : A ∪ B = univ := eq_univ_of_card _ (by
      have := card_union_add_card_inter A B
      rw [Fintype.card_fin]
      omega)
    have h0 : block f 0 = A ∩ B := by
      ext i
      by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [f, h1, h2]
    have h1 : block f 1 = A \ B := by
      ext i
      by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [f, h1, h2]
    have h2 : block f 2 = B \ A := by
      ext i
      have h3 : i ∈ A ∪ B := hU ▸ mem_univ i
      rw [mem_union] at h3
      by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [f, h1, h2] at h3 ⊢
    have hA' : block f 0 ∪ block f 1 = A := by
      rw [h0, h1]
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hB' : block f 0 ∪ block f 2 = B := by
      rw [h0, h2]
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    let c : Fin 7 → Bool := turned f b
    have hc : turned f c = b := by
      funext i
      by_cases hi : f i = 0 <;> simp [c, turned, hi]
    have h := meeting_plane (f := f) (b := c)
    rw [hA', hB', hc] at h
    rw [h]
    have c1 : (A \ B).card = 3 := by
      have := card_sdiff_add_card_inter A B
      omega
    have c2 : (B \ A).card = 3 := by
      have := card_sdiff_add_card_inter B A
      rw [inter_comm] at this
      omega
    exact (core_plane ⟨by rw [h0, ← card_pos, hAB]; decide, by rw [h1, ← card_pos, c1]; decide⟩
      (Or.inr ⟨by rw [h0, hAB], by rw [h1, c1], by rw [h2, c2]⟩)).1
  · intro hH
    obtain ⟨hs, hr⟩ := (mem_cores_strict _).mp hH
    have hf := ((cores_two hH).resolve_left (by decide)).2
    obtain ⟨f, b, -, he, hb⟩ := two_shape hs (eq_univ_of_forall hr.1) hf
    have hsum := sum_card_block f
    obtain ⟨h0, h1, h2⟩ := hb.resolve_left (by omega)
    have hd (d e : Fin 3) (h : d ≠ e) : Disjoint (block f d) (block f e) := by
      rw [disjoint_left]
      intro i hi hj
      exact h ((mem_block.mp hi).symm.trans (mem_block.mp hj))
    refine ⟨block f 0 ∪ block f 1, block f 0 ∪ block f 2, _, ?_, ?_, ?_,
      perp_injective (he.symm.trans meeting_plane.symm)⟩
    · rw [card_union_of_disjoint (hd 0 1 (by decide)), h0, h1]
    · rw [card_union_of_disjoint (hd 0 2 (by decide)), h0, h2]
    · rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp (hd 1 2 (by decide)),
        union_empty, h0]

theorem pairs_iff (t : ℕ) (H : Plane (2 * (t + 3))) :
    (∃ (f : Fin (2 * (t + 3)) → Fin (2 * (t + 3))) (b : _ → Bool),
      Matching f ∧ H = Submodule.span ℝ (Set.range fun p : _ × _ =>
        circuit {p.1, f p.1} b - circuit {p.2, f p.2} b)) ↔
      perp H ∈ cores (2 * (t + 3)) (t + 2) := by
  constructor
  · rintro ⟨f, b, hf, rfl⟩
    rw [perp_pairs hf]
    exact pairs_core hf t rfl
  · intro hH
    obtain ⟨f, b, hf, h⟩ := core_pairs hH (by omega) (by omega)
    exact ⟨f, b, hf, perp_injective (h.trans (perp_pairs hf b).symm)⟩

theorem shape_iff (R : Row) (H : Plane R.size) : Shape R H ↔ perp H ∈ cores R.size R.rank := by
  cases R with
  | empty => exact empty_iff H
  | circuit h => exact circuit_iff h H
  | apart => exact apart_iff H
  | meeting => exact meeting_iff H
  | pairs t => exact pairs_iff t H

end FiniteMath.Boundary.Expansion.Supp.C
end
