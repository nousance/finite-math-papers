module

public import Review.CubeSectionStrictProof.Examples

@[expose] public section
/-! # The statements in the form of the statement file -/

noncomputable section
namespace CubeStrict
open Finset FiniteMath.Verification
open scoped Classical

variable {α : ℝ}

theorem same_comparison (h₀ : 0 < α) (h₁ : α ≤ 1) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) :
    ∃ S : Finset (Fin m), #S ≤ 2^controls α * (stop α + 2^controls α + 1) ∧
      ((CubeSectionThresholds.systemCount a b S : ℝ) / 2^k < α ↔ (CubeSectionThresholds.systemCount a b univ : ℝ) / 2^k < α) ∧
      ((CubeSectionThresholds.systemCount a b S : ℝ) / 2^k = α ↔ (CubeSectionThresholds.systemCount a b univ : ℝ) / 2^k = α) ∧
      (α < (CubeSectionThresholds.systemCount a b S : ℝ) / 2^k ↔ α < (CubeSectionThresholds.systemCount a b univ : ℝ) / 2^k) := by
  obtain ⟨S, hS, h1, h2⟩ := subsystem (a := a) (b := b) h₀ (controls_spec h₀) (cut_stop h₀ h₁)
  rw [Fintype.card_fin, ← systemCount_sols, ← systemCount_sols] at h1 h2
  have hp : (0:ℝ) < 2^k := by positivity
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hp, div_lt_iff₀ hp]; exact h1
  · rw [div_eq_iff hp.ne', div_eq_iff hp.ne']; exact h2
  · rw [lt_div_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> intro h
    · by_contra hc
      rcases (not_lt.mp hc).lt_or_eq with h3 | h3
      · linarith [h1.mpr h3]
      · linarith [h2.mpr h3]
    · by_contra hc
      rcases (not_lt.mp hc).lt_or_eq with h3 | h3
      · linarith [h1.mp h3]
      · linarith [h2.mp h3]

lemma mem_vec {k m : ℕ} {a : Fin m → Fin k → ℝ} {b : Fin m → ℝ} (x : Fin k → Bool) :
    (univ.filter fun i => x i = true) ∈ sols a b univ ↔
      ∀ j ∈ (univ : Finset (Fin m)), b j + ∑ i, a j i * ((x i).toNat : ℝ) = 0 ∨ b j + ∑ i, a j i * ((x i).toNat : ℝ) = 1 := by
  rw [mem_sols]
  refine forall₂_congr fun j _ => ?_
  have e : ∑ i ∈ univ.filter (fun i => x i = true), a j i = ∑ i, a j i * ((x i).toNat : ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by cases x i <;> simp
  unfold pass; rw [e]

theorem few_inputs (h₀ : 0 < α) (h₁ : α ≤ 1) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ)
    (h : (CubeSectionThresholds.systemCount a b univ : ℝ) / 2^k = α) :
    ∃ W : Finset (Fin k), #W ≤ controls α + 2^controls α * (stop α + 2^controls α + 1 - 1) ∧
      ∀ x y : Fin k → Bool, (∀ i ∈ W, x i = y i) →
        ((∀ j ∈ (univ : Finset (Fin m)), b j + ∑ i, a j i * ((x i).toNat : ℝ) = 0 ∨ b j + ∑ i, a j i * ((x i).toNat : ℝ) = 1) ↔
          ∀ j ∈ (univ : Finset (Fin m)), b j + ∑ i, a j i * ((y i).toNat : ℝ) = 0 ∨ b j + ∑ i, a j i * ((y i).toNat : ℝ) = 1) := by
  have hp : (0:ℝ) < 2^k := by positivity
  rw [div_eq_iff hp.ne', systemCount_sols] at h
  obtain ⟨W, hW, hd⟩ := determined h₀ (controls_spec h₀) (cut_stop h₀ h₁) univ (by rw [Fintype.card_fin]; exact h)
  refine ⟨W, hW, fun x y hxy => ?_⟩
  rw [← mem_vec, ← mem_vec]
  apply hd
  ext i
  simp only [mem_inter, mem_filter, mem_univ, true_and]
  exact and_congr_left fun hi => by rw [hxy i hi]

/-- `N`. -/
def dim (α : ℝ) : ℕ := controls α + 2^controls α * (stop α + 2^controls α + 1 - 1)

lemma dim_pos (α : ℝ) : 1 ≤ dim α := by
  have h := Nat.one_le_two_pow (n := controls α)
  unfold dim
  have : 1 * 1 ≤ 2^controls α * (stop α + 2^controls α + 1 - 1) := Nat.mul_le_mul h (by omega)
  omega

theorem sections_iff (h₀ : 0 < α) (h₁ : α ≤ 1) :
    (α ∈ {y : ℝ | ∃ k, 1 ≤ k ∧ ∃ a ∈ CubeSections.linearSizes k, y = a / 2^k} ∪ {0} ↔
      ∃ a ∈ CubeSections.linearSizes (dim α), α = a / 2^dim α) := by
  constructor
  · rintro (⟨k, _, a, ha, h⟩ | h)
    · obtain ⟨q, hq, hq'⟩ := sections_at h₀ (controls_spec h₀) (cut_stop h₀ h₁) ha
        (by rw [h]; field_simp) (N := dim α) le_rfl
      exact ⟨q, hq, by rw [hq']; field_simp⟩
    · exact absurd h h₀.ne'
  · rintro ⟨a, ha, h⟩
    exact Or.inl ⟨_, dim_pos α, a, ha, h⟩

lemma indep_ncard {k : ℕ} (G : SimpleGraph (Fin k)) :
    {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard = #(indep G) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [mem_indep]

theorem graphs_iff (h₀ : 0 < α) (h₁ : α ≤ 1) :
    (α ∈ {y : ℝ | ∃ k, ∃ a ∈ {q : ℕ | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard},
        y = a / 2^k} ↔
      ∃ a ∈ {q : ℕ | ∃ G : SimpleGraph (Fin (dim α)), q = {S : Finset (Fin (dim α)) | G.IsIndepSet (S : Set (Fin (dim α)))}.ncard},
        α = a / 2^dim α) := by
  constructor
  · rintro ⟨k, a, ⟨G, rfl⟩, h⟩
    rw [indep_ncard] at h
    obtain ⟨G', hG'⟩ := graphs_at h₀ (controls_spec h₀) (cut_stop h₀ h₁) G (by rw [h]; field_simp)
      (N := dim α) le_rfl
    exact ⟨_, ⟨G', rfl⟩, by rw [indep_ncard, hG']; field_simp⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, a, ha, h⟩

theorem stars (n : ℕ) :
    let a : Fin n → Fin (n+1) → ℝ := fun j i => if i = 0 ∨ i = j.succ then 1 else 0
    let P : (Fin (n+1) → Bool) → Prop := fun x => ∀ j ∈ (univ : Finset (Fin n)),
      (0 : Fin n → ℝ) j + ∑ i, a j i * ((x i).toNat : ℝ) = 0 ∨ (0 : Fin n → ℝ) j + ∑ i, a j i * ((x i).toNat : ℝ) = 1
    (∀ A : Finset (Fin (n+1) → Bool), (∀ x, x ∈ A ↔ P x) → (#A : ℝ) / 2^(n+1) = 1/2 + (1/2)^(n+1)) ∧
    (1 ≤ n → ∀ W : Finset (Fin (n+1)),
      (∀ x y : Fin (n+1) → Bool, (∀ i ∈ W, x i = y i) → (P x ↔ P y)) → W = univ) := by
  intro a P
  have hP : ∀ x, P x ↔ ∀ j : Fin n, ¬ (x 0 = true ∧ x j.succ = true) := fun x =>
    ⟨fun h j => (star_pass j x).mp (h j (mem_univ j)), fun h j _ => (star_pass j x).mpr (h j)⟩
  exact ⟨fun A hA => star_count A fun x => by rw [hA, hP],
    fun hn W hW => star_inputs hn P hP W hW⟩

/-- The text of `solutionCount` and `Encodes` of the statement file. -/
def solCount {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : ℕ :=
  CubeSectionThresholds.Thr.solCount z
def Enc {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : Prop := CubeSectionThresholds.Encodes z

theorem circuits (h₀ : 0 < α) (h₁ : α ≤ 1) :
    ∃ h e : ℕ, ∀ k m L : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ L →
      (∃ C : CubeSectionThresholds.Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Enc z ∧ (solCount z : ℝ) / 2^k < α) ∧
      (∃ C : CubeSectionThresholds.Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Enc z ∧ (solCount z : ℝ) / 2^k = α) ∧
      ∃ C : CubeSectionThresholds.Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Enc z ∧ α < (solCount z : ℝ) / 2^k := by
  refine ⟨depthBound (controls α), sizeBound (controls α) (subBound (controls α) (stop α)), fun k m L hk hm hL => ?_⟩
  have hp : (0:ℝ) < 2^k := by positivity
  obtain ⟨h1, h2, h3⟩ := compare_decides h₀ h₁ (controls_spec h₀) (cut_stop h₀ h₁) hk hm hL
  exact ⟨h1.congr fun z => by rw [div_lt_iff₀ hp]; rfl, h2.congr fun z => by rw [div_eq_iff hp.ne']; rfl,
    h3.congr fun z => by rw [lt_div_iff₀ hp]; rfl⟩

end CubeStrict
