module

public import Review.BinaryProductProof.DenseEnvelope

@[expose] public section

/-!
# A closest pair among dependent sign columns

Testing a dependence against a column with maximal absolute coefficient
shows that some off-diagonal entry of the Gram matrix has magnitude at
least its diagonal divided by the number of other columns.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

lemma gram_estimate (v : J → I → ℝ) (dep : ¬LinearIndependent ℝ v)
    (diag : ∀ i, v i ⬝ᵥ v i = (Fintype.card I : ℝ))
    {m : ℝ} (limit : ∀ i j, i ≠ j → |v i ⬝ᵥ v j| ≤ m) :
    (Fintype.card I : ℝ) ≤ ((Fintype.card J-1 : ℕ) : ℝ)*m := by
  obtain ⟨c,rel,i,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨j,hj,max⟩ := exists_max_image univ (fun k => |c k|) ⟨i,mem_univ i⟩
  have pos := (abs_pos.mpr ne).trans_le (max _ (mem_univ i))
  have test := congrArg (fun y => v j ⬝ᵥ y) rel
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at test
  rw [← sum_erase_add _ _ hj, diag] at test
  have estimate : |∑ k ∈ univ.erase j, c k * (v j ⬝ᵥ v k)| ≤
      (Fintype.card J-1 : ℕ) • (|c j| * m) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← card_univ,← card_erase_of_mem hj]
    apply sum_le_card_nsmul
    intro k hk
    rw [abs_mul]
    exact mul_le_mul (max k (mem_univ k)) (limit j k (mem_erase.mp hk).1.symm)
      (abs_nonneg _) (abs_nonneg _)
  rw [eq_neg_of_add_eq_zero_left test, abs_neg, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ _), nsmul_eq_mul] at estimate
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [estimate]

lemma dot_sign (x y : I → ℝ) (u : ∀ i, IsSign (x i)) (v : ∀ i, IsSign (y i)) :
    x ⬝ᵥ y = (Fintype.card I : ℝ)-2*#(disagreements x y) := by
  have eq (i : I) : x i * y i = 1-2*(if x i ≠ y i then 1 else 0) := by
    rcases u i with e|e <;> rcases v i with f|f <;> norm_num [e,f]
  rw [dotProduct]
  simp only [eq, sum_sub_distrib, ← Finset.mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,
    mul_one,disagreements]

lemma System.orient (S : System) :
    ∃ C : Finset (S.I → ℝ), C ⊆ S.B ∧ #C = S.b ∧ ∀ f ∈ C, -f ∉ C := by
  let i := Classical.arbitrary S.I
  let C := S.B.filter fun f => f i = 1
  have sub : C ⊆ S.B := filter_subset _ _
  have opposite : ∀ f ∈ C, -f ∉ C := by
    intro f hf h
    have eq := (mem_filter.mp h).2
    rw [Pi.neg_apply, (mem_filter.mp hf).2] at eq
    norm_num at eq
  refine ⟨C,sub,?_,opposite⟩
  have union : S.B = C ∪ C.image Neg.neg := by
    ext f
    constructor
    · intro hf
      rcases S.signs _ hf i with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,e⟩)
      exact mem_union_right _ (mem_image.mpr
        ⟨-f,mem_filter.mpr ⟨S.closed f hf,by simp [e]⟩,neg_neg _⟩)
    · intro h
      rcases mem_union.mp h with hf|hf
      · exact sub hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact S.closed _ (sub hg)
  have disjoint : Disjoint C (C.image Neg.neg) := by
    apply disjoint_left.mpr
    intro f hf nh
    obtain ⟨g,hg,rfl⟩ := mem_image.mp nh
    exact opposite g hg hf
  have count := S.card_b
  rw [union,card_union_of_disjoint disjoint,card_image_of_injective _ neg_injective] at count
  omega

theorem Cut.gram (D : Cut) (dep : D.S.rank < D.S.b) :
    D.S.b*D.S.a ≤ 2*(D.S.b-1)*D.a₀ := by
  obtain ⟨C,sub,len,opp⟩ := D.S.orient
  let v (c : C) : D.S.I → ℝ := c.val
  have not_indep : ¬ LinearIndependent ℝ v := by
    intro lin
    have le : Submodule.span ℝ (Set.range v) ≤ space D.S.B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact Submodule.subset_span (sub c.property)
    have b : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ D.S.rank := Submodule.finrank_mono le
    rw [finrank_span_eq_card lin,Fintype.card_coe,len] at b
    omega
  have signs (c : C) := D.S.signs _ (sub c.property)
  have diag (i : C) : v i ⬝ᵥ v i = (Fintype.card D.S.I : ℝ) := by
    rw [dot_sign _ _ (signs i) (signs i)]
    simp [disagreements]
  let m : ℝ := Fintype.card D.S.I - 2*(#D.s : ℝ)
  have off {f g : D.S.I → ℝ} (hf : f ∈ D.S.B) (hg : g ∈ D.S.B) (ne : f ≠ g) :
      f ⬝ᵥ g ≤ m := by
    rw [dot_sign _ _ (D.S.signs _ hf) (D.S.signs _ hg)]
    have l : (#D.s : ℝ) ≤ #(disagreements f g) :=
      Nat.cast_le.mpr (D.minimal.least _ hf _ hg ne)
    unfold m
    linarith
  have bound := gram_estimate v not_indep diag (m:=m) (by
    intro i j ne
    apply abs_le.mpr
    have hi := sub i.property
    have hj := sub j.property
    refine ⟨?_,off hi hj (fun e => ne (Subtype.ext e))⟩
    have neq : v i ≠ -v j := fun e => opp _ j.property (e ▸ i.property)
    have l := off hi (D.S.closed _ hj) neq
    rw [dotProduct_neg] at l
    exact neg_le.mp l)
  unfold m at bound
  rw [D.S.card_a,D.a₁_count,Fintype.card_coe,len] at bound
  have bp := D.S.b_pos
  rw [Nat.cast_sub bp] at bound
  push_cast at bound
  have eq : (D.S.a : ℝ) = D.a₀ + (D.a₁ : ℝ) := by exact_mod_cast D.a_eq
  have p : (D.S.b : ℝ)*D.S.a ≤ 2*((D.S.b-1 : ℕ) : ℝ)*D.a₀ := by
    rw [Nat.cast_sub bp,Nat.cast_one]
    nlinarith only [bound,congrArg (fun x : ℝ => ((D.S.b : ℝ)-1)*x) eq]
  exact_mod_cast p

end SignProjection
