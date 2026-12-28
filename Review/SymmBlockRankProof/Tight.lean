module

public import Review.SymmBlockRankProof.Project

@[expose] public section

/-! # Appendix A.4: the frames of a pair of orthogonal sets -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

theorem pivot_facts {U : Board s} (hU : U ∈ pivots s) : (∀ i j, U i j = U j i) ∧
    rational U * (rational U)⁻¹ = 1 ∧ (rational U)⁻¹ * rational U = 1 ∧ ((rational U)⁻¹)ᵀ = (rational U)⁻¹ := by
  obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hU
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  exact ⟨hgood.1, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd,
    by rw [Matrix.transpose_nonsing_inv, rational_symm hgood.1]⟩

/-- Orthogonality of difference spaces under the inverse of the pivot. -/
def Orth (U : Board s) (P₁ P₂ : Finset (Cube s)) : Prop :=
  ∀ u ∈ diffs P₁, ∀ v ∈ diffs P₂, u ⬝ᵥ (rational U)⁻¹ *ᵥ v = 0

theorem Orth.symm {U : Board s} (hU : U ∈ pivots s) {P₁ P₂ : Finset (Cube s)} (h : Orth U P₁ P₂) :
    Orth U P₂ P₁ := by
  intro u hu v hv
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, (pivot_facts hU).2.2.2]
  exact h v hv u hu

theorem size_le (P : Finset (Cube s)) {w : ℝ} (h : (2:ℝ)^w ≤ P.card) : w ≤ finrank ℚ (diffs P) := by
  have h1 : (2:ℝ)^w ≤ (2:ℝ)^(finrank ℚ (diffs P):ℝ) :=
    h.trans (by rw [Real.rpow_natCast]; exact_mod_cast card_le_diffs P)
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h1

theorem image_perp {U : Board s} (hU : U ∈ pivots s) {P₁ P₂ : Finset (Cube s)} (h : Orth U P₁ P₂) :
    (diffs P₂).map (rational U)⁻¹.mulVecLin ≤ perp (diffs P₁) ∧
      finrank ℚ ((diffs P₂).map (rational U)⁻¹.mulVecLin) = finrank ℚ (diffs P₂) := by
  obtain ⟨-, h1, h2, h3⟩ := pivot_facts hU
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    refine mem_perp.2 fun u hu => ?_
    rw [dotProduct_comm]; exact h u hu v hv
  · have inj : Function.Injective (rational U)⁻¹.mulVecLin := by
      intro x y e
      have := congrArg (fun v => rational U *ᵥ v) e
      simpa only [mulVecLin_apply, mulVec_mulVec, h1, one_mulVec] using this
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj _)).symm

theorem pair_frames {U : Board s} (hU : U ∈ pivots s) {P₁ P₂ : Finset (Cube s)} (n₁ : P₁.Nonempty)
    (n₂ : P₂.Nonempty) (ho : Orth U P₁ P₂) {z : ℝ} (h₁ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₁.card)
    (h₂ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₂.card) : ∃ f₁ f₂ : Frame s,
      ((s:ℝ)/2 - z ≤ (inside f₁).card ∧ ((inside f₁).card : ℝ) ≤ s/2 + z) ∧
      ((s:ℝ)/2 - z ≤ (inside f₂).card ∧ ((inside f₂).card : ℝ) ≤ s/2 + z) ∧
      ((inside f₁).card : ℝ) ≤ finrank ℚ (space f₁ ⊓ perp (diffs P₁) : Vec s) + 92*z ∧
      Near (rational U) (space f₁) (space f₂) (186*z) := by
  obtain ⟨sym, i1, i2, i3⟩ := pivot_facts hU
  obtain ⟨f₁, a1, a2⟩ := frame_of_set P₁ n₁ _ h₁
  obtain ⟨f₂, b1, b2⟩ := frame_of_set P₂ n₂ _ h₂
  have d1 := size_le P₁ h₁
  have d2 := size_le P₂ h₂
  obtain ⟨v1, v2⟩ := image_perp hU ho
  have p1 := finrank_perp (diffs P₁)
  rw [Fintype.card_fin] at p1
  have dsum : finrank ℚ (diffs P₁) + finrank ℚ (diffs P₂) ≤ s := by
    have := Submodule.finrank_mono v1
    rw [v2] at this; omega
  have dsum' : (finrank ℚ (diffs P₁) : ℝ) + finrank ℚ (diffs P₂) ≤ s := by exact_mod_cast dsum
  have a1' : ((inside f₁).card : ℝ) + finrank ℚ (diffs P₁) = s := by exact_mod_cast a1
  have b1' : ((inside f₂).card : ℝ) + finrank ℚ (diffs P₂) = s := by exact_mod_cast b1
  have p1' : (finrank ℚ (diffs P₁) : ℝ) + finrank ℚ (perp (diffs P₁)) = s := by exact_mod_cast p1
  refine ⟨f₁, f₂, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  refine Near.symm (rational_symm sym) ⟨space f₂ ⊓ perp (diffs P₂), inf_le_left,
    space f₁ ⊓ (diffs P₂).map (rational U)⁻¹.mulVecLin, inf_le_left, ?_, ?_⟩
  · have h := inf_dim (inf_le_right : space f₁ ⊓ perp (diffs P₁) ≤ perp (diffs P₁)) v1
    have h' : finrank ℚ ((space f₁ ⊓ perp (diffs P₁)) ⊓ (diffs P₂).map (rational U)⁻¹.mulVecLin : Vec s) ≤
        finrank ℚ (space f₁ ⊓ (diffs P₂).map (rational U)⁻¹.mulVecLin : Vec s) :=
      Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
    rw [v2] at h
    have h2 : (finrank ℚ (space f₁ ⊓ perp (diffs P₁) : Vec s) : ℝ) + finrank ℚ (diffs P₂) ≤
        finrank ℚ (space f₁ ⊓ (diffs P₂).map (rational U)⁻¹.mulVecLin : Vec s) + finrank ℚ (perp (diffs P₁)) := by
      exact_mod_cast h.trans (Nat.add_le_add_right h' _)
    rw [space_finrank, space_finrank]
    linarith
  · rintro a ha _ ⟨-, v, hv, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, i1, one_mulVec]
    exact mem_perp.1 ha.2 v hv

theorem meet_lower {s l c z : ℝ} (s0 : 0 < s) (l0 : 0 ≤ l) (c0 : 0 ≤ c) (z0 : 0 ≤ z)
    (h : s^2/4 - c*(s*z) ≤ l^2) : s/2 - 2*c*z ≤ l := by
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ 2*c*z := by positivity
  have a1 : l*l ≤ l*(s/2) := mul_le_mul_of_nonneg_left (by linarith) l0
  have a2 : l*(s/2) < (s/2 - 2*c*z)*(s/2) := mul_lt_mul_of_pos_right hcon (by linarith)
  nlinarith

/-- What the first frame has to satisfy at loss `z`. -/
def Tight (U : Board s) (z : ℝ) (g : Frame s) : Prop :=
  (s:ℝ)/2 - z ≤ (inside g).card ∧ ((inside g).card : ℝ) ≤ s/2 + z ∧ ((prod g g U).rank : ℝ) ≤ 7633*z

theorem Tight.mono {U : Board s} {z z' : ℝ} {g : Frame s} (h : Tight U z g) (hz : z ≤ z') : Tight U z' g :=
  ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

theorem tight_pair (hs : 1 ≤ s) {U : Board s} (hU : U ∈ pivots s) {e : ℝ} (hr : Restricted e U)
    {P₁ P₂ : Finset (Cube s)} (n₁ : P₁.Nonempty)
    (n₂ : P₂.Nonempty) (ho : Orth U P₁ P₂) {z : ℝ} (z0 : 0 ≤ z) (he : e ≤ s*z)
    (h₁ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₁.card) (h₂ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₂.card) :
    ∃ f, Tight U z f ∧ ((inside f).card : ℝ) ≤ finrank ℚ (space f ⊓ perp (diffs P₁) : Vec s) + 92*z := by
  obtain ⟨f₁, f₂, ⟨a1, a2⟩, ⟨b1, b2⟩, c, n⟩ := pair_frames hU n₁ n₂ ho h₁ h₂
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have r := n.rank_le
  have R := (hr f₁ f₂).1
  have l0 : (0:ℝ) ≤ meet f₁ f₂ := Nat.cast_nonneg _
  have c1 : (0:ℝ) ≤ (inside f₁).card := Nat.cast_nonneg _
  have c2 : (0:ℝ) ≤ (inside f₂).card := Nat.cast_nonneg _
  have pr : (s:ℝ)^2/4 - s*z ≤ ((inside f₁).card:ℝ)*(inside f₂).card := by
    by_cases h : z ≤ s/2
    · have : ((s:ℝ)/2-z)*(s/2-z) ≤ ((inside f₁).card:ℝ)*(inside f₂).card :=
        mul_le_mul a1 b1 (by linarith) c1
      nlinarith
    · push Not at h
      have : 0 ≤ ((inside f₁).card:ℝ)*(inside f₂).card := by positivity
      nlinarith
  have r' : 20*(s:ℝ)*(prod f₁ f₂ U).rank ≤ 20*s*(186*z) := by gcongr
  have ml := meet_lower (c := 3723) s0 l0 (by norm_num) z0 (by nlinarith)
  refine ⟨f₁, ⟨a1, a2, ?_⟩, c⟩
  have := n.self.rank_le
  rw [space_finrank] at this
  change _ ≤ 186*z + _ - (meet f₁ f₂ : ℝ) at this
  linarith

/-- One frame controls the projection of every other set. -/
theorem project_all (hs : 1 ≤ s) {U : Board s} (hU : U ∈ pivots s) {e : ℝ} (hr : Restricted e U)
    {P₁ P₂ : Finset (Cube s)} (n₁ : P₁.Nonempty)
    (n₂ : P₂.Nonempty) (ho : Orth U P₁ P₂) {z : ℝ} (z0 : 0 ≤ z) (he : e ≤ s*z)
    (h₁ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₁.card) (h₂ : (2:ℝ)^((s:ℝ)/2-z) ≤ P₂.card) (g : Frame s) (hg : Tight U z g) :
    ((P₁.image fun x => (mat g)ᵀ *ᵥ value x).card : ℝ) ≤ (2:ℝ)^(1300000*z) := by
  obtain ⟨f, ⟨t1, t2, t3⟩, hf⟩ := tight_pair hs hU hr n₁ n₂ ho z0 he h₁ h₂
  obtain ⟨g1, g2, g3⟩ := hg
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have R := (hr g f).2.1
  have l0 : (0:ℝ) ≤ meet g f := Nat.cast_nonneg _
  have sq : ∀ c : ℝ, 0 ≤ c → (s:ℝ)/2 - z ≤ c → (s:ℝ)^2/4 - s*z ≤ c^2 := by
    intro c c0 h
    by_cases h' : z ≤ s/2
    · have : ((s:ℝ)/2-z)*(s/2-z) ≤ c*c := mul_le_mul h h (by linarith) c0
      nlinarith
    · push Not at h'
      nlinarith [sq_nonneg c]
  have q1 := sq _ (Nat.cast_nonneg _) t1
  have q2 := sq _ (Nat.cast_nonneg _) g1
  have r' : 20*(s:ℝ)*((prod g g U).rank + (prod f f U).rank) ≤ 20*s*(7633*z+7633*z) := by gcongr
  have ml := meet_lower (c := 305323) s0 l0 (by norm_num) z0 (by nlinarith)
  obtain ⟨m, m1, m2⟩ := project_card g P₁
  have d := inf_dim (inf_le_right : space g ⊓ space f ≤ space f) (inf_le_left : space f ⊓ perp (diffs P₁) ≤ space f)
  have d' : finrank ℚ ((space g ⊓ space f) ⊓ (space f ⊓ perp (diffs P₁)) : Vec s) ≤
      finrank ℚ (space g ⊓ perp (diffs P₁) : Vec s) :=
    Submodule.finrank_mono fun x hx => ⟨hx.1.1, hx.2.2⟩
  rw [space_finrank] at d
  have d2 : (meet g f : ℝ) + finrank ℚ (space f ⊓ perp (diffs P₁) : Vec s) ≤
      finrank ℚ (space g ⊓ perp (diffs P₁) : Vec s) + (inside f).card := by
    exact_mod_cast d.trans (Nat.add_le_add_right d' _)
  have m2' : (m:ℝ) + finrank ℚ (space g ⊓ perp (diffs P₁) : Vec s) ≤ (inside g).card := by exact_mod_cast m2
  have m3 : (m:ℝ) ≤ 610740*z := by linarith
  calc _ ≤ ((4^m : ℕ) : ℝ) := Nat.cast_le.2 m1
    _ = (2:ℝ)^(2*(m:ℝ)) := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; push_cast; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end FiniteMath.SymmBlockRank
