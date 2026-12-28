module

public import Review.ExpansionProof.ReducedBasic

@[expose] public section

/-!
# A reduced half-success system cannot split into independent parts

When the supports of two subsystems are disjoint one may exchange
the second set of inputs between two words. This gives a product count
without reindexing either subcube. At exactly half success the product
is a power of two, so one subsystem must succeed everywhere. A pivot
in such a subsystem would be a signed copy.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m k : ℕ} {V : Space m}

private def splice (T : Finset (Fin k)) (x y : Fin k → Bool) : Fin k → Bool :=
  fun j => if j ∈ T then x j else y j

private theorem splice_count (T : Finset (Fin k)) (A B : Finset (Fin k → Bool))
    (hA : ∀ x y, splice T x y ∈ A ↔ x ∈ A) (hB : ∀ x y, splice T x y ∈ B ↔ y ∈ B) :
    A.card * B.card = (A ∩ B).card * 2 ^ k := by
  let mix := fun z : (Fin k → Bool) × (Fin k → Bool) =>
    (splice T z.1 z.2, splice T z.2 z.1)
  have hmix : Involutive mix := by
    intro z
    ext j <;> by_cases hj : j ∈ T <;> simp [mix,splice,hj]
  have he : (A ×ˢ B).card = ((A ∩ B) ×ˢ (univ : Finset (Fin k → Bool))).card := by
    apply card_equiv (Involutive.toPerm mix hmix)
    intro z
    rw [mem_product,mem_product,mem_inter,show Involutive.toPerm mix hmix z = mix z from rfl]
    simp only [mix,hA,hB,mem_univ,and_true]
  simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using he

private theorem half_product_impossible {a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (he : 2 * (a * b) = 2 ^ k * 2 ^ k) : False := by
  have hd : a ∣ 2 ^ (k+k) := by
    rw [pow_add,← he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨n,-,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hn] at ha
  have hnk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha
  have hle : 2 * a ≤ 2 ^ k := by
    rw [hn,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hnk
  apply he.not_lt
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hle).trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity))

variable (P : Chart V k)

private theorem subsystem_congr {A : Finset (Fin m)} {x y : Fin k → Bool}
    (hxy : ∀ i ∈ A, ∀ j ∈ support (P.form i), x j = y j) :
    x ∈ P.subsystem A ↔ y ∈ P.subsystem A := by
  have he (i) (hi : i ∈ A) : P.form i (signs x) = P.form i (signs y) := by
    rw [form_sum,form_sum _ (signs y)]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ support (P.form i)
    · simp only [signs,comp_apply,hxy i hi j hj]
    · have hz : coeff (P.form i) j = 0 := by simpa using hj
      unfold coeff at hz
      rw [hz,mul_zero,mul_zero]
  simp only [P.mem_subsystem,mem_valid]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]

private theorem subsystem_strict (hr : Reduced V) {A : Finset (Fin m)}
    (ha : A.Nonempty) (hp : A ⊆ P.pivots) : (P.subsystem A).card < 2 ^ k := by
  obtain ⟨p,hp'⟩ := ha
  by_cases h : ∀ x, x ∈ P.subsystem A
  · obtain ⟨j,b,hb⟩ := form_copy (P.form p)
      (fun x => mem_valid.mp (P.mem_subsystem.mp (h x) p hp'))
    have hcopy : CopyAt V p (P.idx j) := by
      refine ⟨b,fun x hx => ?_⟩
      simpa only [P.form_apply,LinearEquiv.symm_apply_apply,P.read_apply] using hb (P.read ⟨x,hx⟩)
    exact (P.mem_pivots.mp (hp hp') j (hr.2 _ _ hcopy).symm).elim
  push Not at h
  obtain ⟨x,hx⟩ := h
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using card_lt_univ_of_notMem hx

/-- Every partition of the outputs into two nonempty parts has a shared input. -/
theorem no_independent_parts (hr : Reduced V) (hc : 2 * (accepted V).card = 2 ^ k)
    {A B : Finset (Fin m)} (ha : A.Nonempty) (hb : B.Nonempty) (hp : A ∪ B = P.pivots)
    (hd : ∀ p ∈ A, ∀ q ∈ B, Disjoint (support (P.form p)) (support (P.form q))) :
    False := by
  let T := A.biUnion fun p => support (P.form p)
  have he := splice_count T (P.subsystem A) (P.subsystem B) (by
    intro x y
    apply P.subsystem_congr
    intro i hi j hj
    have h : j ∈ T := mem_biUnion.mpr ⟨i,hi,hj⟩
    simp [splice,h]) (by
    intro x y
    apply P.subsystem_congr
    intro i hi j hj
    have h : j ∉ T := by
      intro h'
      obtain ⟨a,ha',hj'⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (hd a ha' i hi) hj' hj
    simp [splice,h])
  have hs : P.subsystem A ∩ P.subsystem B = P.inputs := by
    rw [← P.subsystem_pivots,← hp]
    ext x
    simp only [mem_inter,P.mem_subsystem,mem_union]
    exact ⟨fun ⟨h,g⟩ i hi => hi.elim (h i) (g i),
      fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩⟩
  apply half_product_impossible (P.subsystem_strict hr ha (by rw [← hp]; exact subset_union_left))
    (P.subsystem_strict hr hb (by rw [← hp]; exact subset_union_right))
  rw [he,hs,P.card_inputs,← mul_assoc,hc]

end FiniteMath.Boundary.Core.Chart
end
