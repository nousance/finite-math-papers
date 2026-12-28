module

public import Review.SymmSharpProof.Entropy
public import Review.SymmSharpProof.Upper

@[expose] public section

/-! # An economical catalogue for small projections

Each catalogue is a list of kernels. Its successful member contains
the true difference space and gives the local rank estimate on every
short coordinate set. This proves the low endpoint. The upper
endpoint uses the same list and a separate geometric argument.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Module FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s k m A p B n : ℕ} {κ α : ℝ}

def fromSample (B k : ℕ) (z : Cube s × (Fin n → Cube s)) :=
  kernelOf ((shortWords s B k).filter fun w => ∀ i, w ⬝ᵥ (intPt (z.2 i) - intPt z.1) = 0)

def kernels (s B k n : ℕ) : Finset (Space s) :=
  (univ : Finset (Cube s × (Fin n → Cube s))).image (fromSample B k)

theorem kernels_card : ((kernels s B k n).card:ℝ) ≤ (2:ℝ)^(((n:ℝ)+1)*s) := by
  rw [show ((n:ℝ)+1)*s = (↑(s+s*n:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  have sz : (kernels s B k n).card ≤ 2^(s+s*n) := by
    refine card_image_le.trans ?_
    simp [Cube,pow_add,pow_mul]
  exact_mod_cast sz

theorem bounded_word (hs : 1 ≤ s) (a1 : α ≤ 1) {w : Fin s → ℤ}
    (hw : w ∈ shortWords s ⌈(s:ℝ)^α⌉₊ k) (i : Fin s) : |w i| ≤ s := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have a : (s:ℝ)^α ≤ s := by simpa using Real.rpow_le_rpow_of_exponent_le s1 a1
  have B1 : 1 ≤ ⌈(s:ℝ)^α⌉₊ := Nat.ceil_pos.2 (by positivity)
  have e := mem_words.1 (shortWords_sub B1 hw) i
  have b : ⌈(s:ℝ)^α⌉₊ ≤ s := Nat.ceil_le.mpr a
  omega

theorem controlled_kernel (hs : 1 ≤ s) (a1 : α ≤ 1) {V : Space s}
    (v : V ∈ kernels s ⌈(s:ℝ)^α⌉₊ k n) : Controlled V := by
  obtain ⟨z,-,rfl⟩ := mem_image.1 v
  exact controlled_of_name (kernelOf_isName fun _ hw i => bounded_word hs a1 (mem_filter.1 hw).1 i)

theorem recover_hull [Fact p.Prime] {c : ℕ} (hc : CharBound p c) (a1 : α ≤ 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (k n : ℕ),
      (Real.logb 2 (shortWords s ⌈(s:ℝ)^α⌉₊ k).card + 2) /
        (heavyExp c * Real.logb 2 s) ≤ n → (s:ℝ)/scaleT s^6 ≤ n →
      ∀ X : Finset (Cube s), Spread p X →
        hull ⌈(s:ℝ)^α⌉₊ k X ∈ kernels s ⌈(s:ℝ)^α⌉₊ k n := by
  obtain ⟨s₀,h₀,recov⟩ := recover_cube_cubic hc 2 (by norm_num)
  refine ⟨s₀,fun s hs k n n₁ n₂ X hx => ?_⟩
  obtain ⟨x₀,hx₀⟩ := hx.1
  let Z := X.image intPt
  let z₀ : Z := ⟨intPt x₀, mem_image_of_mem _ hx₀⟩
  have cube : IsCube Z := fun _ hz i => by
    obtain ⟨x,-,rfl⟩ := mem_image.1 hz
    exact intPt_cube x i
  have s1 := h₀.trans hs
  have s' : (1:ℝ) ≤ s := by exact_mod_cast s1
  have B1 : 1 ≤ ⌈(s:ℝ)^α⌉₊ := Nat.ceil_pos.2 (by positivity)
  have T1 := one_le_logT s
  have log3 : 0 < logT s ^ 3 := by positivity
  obtain ⟨ys,hys⟩ := recov s hs Z cube z₀ (logT s^3) (by positivity) (by linarith)
    (unifSpread_of_lat z₀ (hx.2 _ z₀.2))
    (shortWords s ⌈(s:ℝ)^α⌉₊ k) (shortWords_ne B1)
    (fun w hw i => by
      rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, ← Int.cast_abs]
      exact_mod_cast bounded_word s1 a1 hw i) n n₁ n₂
  have pre : ∀ i, ∃ x ∈ X, intPt x = (ys i).1 := fun i => mem_image.1 (ys i).2
  choose z _ hz using pre
  refine mem_image.2 ⟨(x₀,z), mem_univ _, ?_⟩
  unfold fromSample hull
  congr 1
  refine filter_congr fun w hw => ?_
  simp only [hz,diffs_eq,diffSpan_toRat]
  exact hys w hw

/-- Local rank control, uniform over a range of dimensions. -/
theorem projected_catalogue [Fact p.Prime] (c : ℕ) (hFR : FreimanRuzsa p c) (A : ℕ)
    (κ0 : 0 < κ) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 ≤ C ∧ 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → ∀ m ≤ s,
      ∃ L : Finset (Space s), (∀ V ∈ L, Controlled V) ∧
        (L.card : ℝ) ≤ (2:ℝ)^(κ*(m*s/600) + C*((s:ℝ)^2/scaleT s)) ∧
        ∀ X : Finset (Cube s), Spread p X →
          ∃ V ∈ L, diffs X ≤ V ∧ Local (diffs X) V A (width s m) := by
  obtain ⟨b,hc⟩ := character_bias_sample p c hFR
  have β0 := heavyExp_pos b
  let β := heavyExp b
  let α := min 1 (β*κ/600/(A+1))
  have a0 : 0 < α := by unfold α β; positivity
  have a1 : α ≤ 1 := min_le_left _ _
  have small : α*A ≤ β*κ/600 := by
    have a : α ≤ β*κ/600/(A+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at a; linarith
  obtain ⟨s₁,h₁⟩ := recover_hull hc a1
  obtain ⟨s₂,h₂⟩ := hull_local c hFR a0 A
  refine ⟨sampleCost A β κ, max 2 (max s₁ s₂), by unfold sampleCost β; positivity,
    le_max_left _ _, fun s hs m hm => ?_⟩
  obtain ⟨n,n₁,n₂,n₃⟩ := sample_budget A a0 β0 κ0 small (by omega : 2 ≤ s) hm
  refine ⟨kernels s ⌈(s:ℝ)^α⌉₊ (A*width s m) n, fun V hv => controlled_kernel (by omega) a1 hv,
    kernels_card.trans (Real.rpow_le_rpow_of_exponent_le one_le_two n₃),fun X hx => ?_⟩
  exact ⟨_, h₁ s (by omega) _ _ n₁ n₂ X hx, le_hull X,
    h₂ s (by omega) _ ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))) X hx⟩


theorem width_pos (hs : 2 ≤ s) (m : ℕ) : 1 ≤ width s m := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  exact le_trans (Nat.ceil_pos.2 (by positivity)) (le_max_right _ _)

theorem low_local {D V : Space s} (a : 2 ≤ A) (m1 : 1 ≤ m)
    (dm : finrank ℚ D ≤ m) (h : Local D V A m) :
    (finrank ℚ V:ℝ) ≤ finrank ℚ D + m/600 := by
  let r := rankFn V
  obtain ⟨I,-,c₁,c₂,-,-⟩ := extend _ r ∅ ∅ (by rw [r.empty]; simp) (by rw [r.empty]; simp)
  rw [card_empty,zero_add,lrank_univ] at c₁
  rw [empty_union,lrank_univ,← c₁] at c₂
  obtain ⟨J,ji,jc⟩ := exists_subset_card_eq (show min I.card (2*m) ≤ I.card from min_le_left _ _)
  have jv := r.indep_subset ji c₂
  have jc' : J.card ≤ A*m := (jc.le.trans (min_le_right _ _)).trans (Nat.mul_le_mul_right m a)
  have b := h J jc' jv
  have jd := (rankFn D).mono _ _ (subset_univ J)
  rw [lrank_univ] at jd
  have b' : (min (finrank ℚ V) (2*m):ℕ) ≤ (finrank ℚ D : ℝ) + m/1200 := by
    rw [← c₁, ← jc]
    linarith [Nat.cast_le (α := ℝ) |>.mpr jd]
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat] at b'
  rcases min_le_iff.1 b' with h' | h'
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  · have d' := Nat.cast_le (α := ℝ) |>.mpr dm
    have mp : 0 < (m:ℝ) := by positivity
    linarith

/-- The upper endpoint needs an additional geometric implication for
sets of small deficiency. The input refers to no catalogues. -/
def HighLocal (κ : ℝ) (f : Bool → ℝ) (A : ℕ) : Prop :=
  ∀ (s m : ℕ), 1 ≤ m → ∀ X : Finset (Cube s),
    (2:ℝ)^(κ*((dim X:ℝ)-m)) ≤ mass (wgt (fun _ : Fin s => f)) X →
    ∀ V : Space s, diffs X ≤ V → Local (diffs X) V A m →
    (finrank ℚ V:ℝ) ≤ dim X + m/600

theorem endpoints_of_local [Fact p.Prime] (c : ℕ) (hFR : FreimanRuzsa p c)
    {f : Bool → ℝ} (κ0 : 0 < κ) (a : 2 ≤ A) (geom : HighLocal κ f A) :
    Endpoints p κ f := by
  obtain ⟨C,s₀,C0,s₂,cat⟩ := projected_catalogue c hFR A κ0
  refine ⟨C,s₀,C0,fun s hs => ?_⟩
  suffices ∀ high, EndCatalogue p κ C (fun _ : Fin s => f) high from ⟨this false,this true⟩
  intro high m hm
  obtain ⟨L,ctrl,sz,cover⟩ := cat s hs m hm
  refine ⟨L,ctrl,sz,fun X hX h => ?_⟩
  obtain ⟨V,hv,dv,loc⟩ := cover X hX
  refine ⟨V,hv,dv,?_⟩
  have k := width_pos (s₂.trans hs) m
  have mk : m ≤ width s m := le_max_left _ _
  have b : (finrank ℚ V:ℝ) ≤ dim X + width s m / 600 := by
    cases high
    · exact low_local a k (Nat.le_trans h mk) loc
    · refine geom s _ k X ((Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans h) V dv loc
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.2 mk) _) κ0.le
  have t := (width_le (s₂.trans hs) hm).2
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  linarith [show 0 ≤ (s:ℝ)/scaleT s by positivity]

end FiniteMath.SymmWeight.Sharp
