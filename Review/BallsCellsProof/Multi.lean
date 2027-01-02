module

public import Review.BallsCellsProof.Ratio

@[expose] public section

/-! Outcomes of independent trials in classes with given counts. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal
open scoped Classical

variable {J G ι : Type} [Fintype J] [Fintype G] [Fintype ι]

lemma exists_outcome (cl : J → G) (kd : ι → G) (k : ι → ℕ) (h : ∀ g, ∑ i with kd i = g, k i = #{j | cl j = g}) :
    ∃ ω : J → ι, times ω = k ∧ ∀ j, kd (ω j) = cl j := by
  have e : ∀ g, Nonempty ({j // cl j = g} ≃ Σ i : {i // kd i = g}, Fin (k i)) := fun g => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_sigma, ← h g]
    simp only [Fintype.card_fin]
    exact sum_subtype _ (by simp) _)⟩
  let ω : J → ι := fun j => (((e (cl j)).some ⟨j, rfl⟩).1).1
  have hω : ∀ g (j : {j // cl j = g}), ω j.1 = ((e g).some j).1.1 := by rintro g ⟨j, rfl⟩; rfl
  have hk : ∀ j, kd (ω j) = cl j := fun j => ((e (cl j)).some ⟨j, rfl⟩).1.2
  refine ⟨ω, funext fun i => ?_, hk⟩
  have e1 : {j // ω j = i} ≃ {j : {j // cl j = kd i} // ω j.1 = i} :=
    { toFun := fun j => ⟨⟨j.1, by rw [← hk, j.2]⟩, j.2⟩
      invFun := fun j => ⟨j.1.1, j.2⟩
      left_inv := fun j => rfl
      right_inv := fun j => rfl }
  have e2 : {j : {j // cl j = kd i} // ω j.1 = i} ≃ {x : Σ i' : {i' // kd i' = kd i}, Fin (k i') // x.1 = ⟨i, rfl⟩} :=
    (e (kd i)).some.subtypeEquiv fun j => by rw [hω (kd i) j, Subtype.ext_iff]
  have e3 : {x : Σ i' : {i' // kd i' = kd i}, Fin (k i') // x.1 = ⟨i, rfl⟩} ≃ Fin (k i) :=
    { toFun := fun y => Fin.cast (by rw [y.2]) y.1.2
      invFun := fun x => ⟨⟨⟨i, rfl⟩, x⟩, rfl⟩
      left_inv := by rintro ⟨⟨a, x⟩, h⟩; simp only at h; subst h; rfl
      right_inv := fun x => rfl }
  rw [← times_card, Fintype.card_congr (e1.trans (e2.trans e3)), Fintype.card_fin]

/-- The number of outcomes with counts k, times the product of the factorials, does not depend on k. -/
theorem count_outcomes (cl : J → G) (kd : ι → G) (k : ι → ℕ) (h : ∀ g, ∑ i with kd i = g, k i = #{j | cl j = g}) :
    #{ω : J → ι | times ω = k ∧ ∀ j, kd (ω j) = cl j} * ∏ i, (k i).factorial = #{σ : Equiv.Perm J | ∀ j, cl (σ j) = cl j} := by
  obtain ⟨f, hf, hc⟩ := exists_outcome cl kd k h
  rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm J => f ∘ σ) (t := {ω : J → ι | times ω = k ∧ ∀ j, kd (ω j) = cl j})]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    obtain ⟨hg, hgc⟩ := (mem_filter.1 hg).2
    obtain ⟨σ, hσ⟩ := orbit f g (hf.trans hg.symm)
    have st := DomMulAct.stabilizer_card f
    have : ∏ x, (k x).factorial = ∏ x, (Fintype.card {a // f a = x}).factorial :=
      prod_congr rfl fun x _ => by rw [times_card, hf]
    rw [this, ← st, Fintype.card_subtype]
    refine card_nbij' (fun τ => τ * σ) (fun τ => τ * σ⁻¹) ?_ ?_ ?_ ?_
    · intro τ hτ
      have h1 : f ∘ τ = f := (mem_filter.1 (mem_coe.1 hτ)).2
      have h2 : f ∘ (τ * σ : Equiv.Perm J) = g := by
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h1, hσ]
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun j => ?_⟩, h2⟩)
      rw [← hc, ← hgc]; exact congrArg kd (congrFun h2 j)
    · intro τ hτ
      have : f ∘ τ = g := (mem_filter.1 (mem_coe.1 hτ)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, this, ← hσ, Function.comp_assoc, ← Equiv.Perm.coe_mul]
      simp
    · intro τ _; simp
    · intro τ _; simp
  · intro σ hσ
    have hσ := (mem_filter.1 (mem_coe.1 hσ)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, fun j => (hc _).trans (hσ j)⟩)
    rw [← hf]
    funext x
    rw [← times_card, ← times_card]
    exact Fintype.card_congr (σ.subtypeEquiv fun j => Iff.rfl)

/-- The probability of one outcome. -/
def chance (cl : J → G) (kd : ι → G) (q : ι → ℝ) (ω : J → ι) : ℝ := if ∀ j, kd (ω j) = cl j then ∏ j, q (ω j) else 0

/-- The total probability of the outcomes with counts k. -/
theorem chance_counts (cl : J → G) (kd : ι → G) {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hcl : ∀ i, 0 < #{j | cl j = kd i}) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ι → ℕ, (∀ g, ∑ i with kd i = g, k i = #{j | cl j = g}) →
      ∑ ω : J → ι with times ω = k, chance cl kd q ω = C * Real.exp (∑ i, lw (#{j | cl j = kd i} * q i) (k i)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = #{σ : Equiv.Perm J | ∀ j, cl (σ j) = cl j} := ⟨_, rfl⟩
  have A0 : 0 < A := by
    rw [hA]; exact_mod_cast card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, fun j => rfl⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ g, (#{j | cl j = g} : ℝ) * Real.log #{j | cl j = g} := ⟨_, rfl⟩
  refine ⟨A * Real.exp (-D), by positivity, fun k hk => ?_⟩
  have h1 : ∑ ω : J → ι with times ω = k, chance cl kd q ω = #{ω : J → ι | times ω = k ∧ ∀ j, kd (ω j) = cl j} * ∏ i, q i ^ k i := by
    unfold chance
    rw [← sum_filter, filter_filter, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun ω hω => ?_
    have hω := (mem_filter.1 hω).2.1
    rw [← prod_fiberwise (g := ω)]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_congr rfl (fun j hj => by rw [(mem_filter.1 hj).2]), prod_const, ← hω]; rfl
  have h2 := count_outcomes cl kd k hk
  have h2' : (#{ω : J → ι | times ω = k ∧ ∀ j, kd (ω j) = cl j} : ℝ) * ∏ i, ((k i).factorial : ℝ) = A := by rw [hA]; exact_mod_cast h2
  have F0 : (0 : ℝ) < ∏ i, ((k i).factorial : ℝ) := prod_pos fun i _ => by exact_mod_cast (k i).factorial_pos
  have h3 : Real.exp (∑ i, lw (#{j | cl j = kd i} * q i) (k i)) = Real.exp D * (∏ i, q i ^ k i) / ∏ i, ((k i).factorial : ℝ) := by
    have e : ∑ i, lw (#{j | cl j = kd i} * q i) (k i) = D + ∑ i, k i * Real.log (q i) - ∑ i, Real.log (k i).factorial := by
      have e1 : D = ∑ i, (k i : ℝ) * Real.log #{j | cl j = kd i} := by
        rw [hD, ← sum_fiberwise (s := (univ : Finset ι)) (g := kd)]
        refine sum_congr rfl fun g _ => ?_
        rw [← hk g]; push_cast; rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.1 hi).2, ← hk g]; push_cast; rfl
      rw [e1, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold lw
      rw [Real.log_mul (by exact_mod_cast (hcl i).ne') (hq i).ne']; ring
    rw [e, Real.exp_sub, Real.exp_add, Real.exp_sum, Real.exp_sum]
    congr 1
    · congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hq i)]
    · refine prod_congr rfl fun i _ => ?_
      have : (0 : ℝ) < (k i).factorial := by exact_mod_cast (k i).factorial_pos
      rw [Real.exp_log this]
  rw [h1, h3, ← h2', Real.exp_neg]
  field_simp

end BallsCell
