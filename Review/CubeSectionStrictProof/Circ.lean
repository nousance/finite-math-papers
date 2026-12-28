module

public import Review.CubeSectionStrictProof.Main
public import Review.CubeSectionStrictProof.Digits
public import Review.CubeSectionThresholdProof.Circuits

@[expose] public section
/-! # Circuits for the three comparisons -/

noncomputable section
namespace CubeStrict
open Finset FiniteMath.Verification.CubeSectionThresholds FiniteMath.Verification.CubeSectionThresholds.Thr
open scoped Classical

/-- Bit vectors and sets. -/
lemma systemCount_sols {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (T : Finset (Fin m)) :
    systemCount a b T = #(sols a b T) := by
  unfold systemCount
  refine card_nbij' (fun x => univ.filter fun i => x i = true) (fun S i => decide (i ∈ S)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_sols]
    intro j hj
    have h := hx.2 j hj
    have e : ∑ i ∈ univ.filter (fun i => x i = true), a j i = ∑ i, a j i * ((x i).toNat : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by cases x i <;> simp
    unfold CubeStrict.pass; rw [e]; exact h
  · intro S hS
    rw [mem_coe, mem_sols] at hS
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    have e : ∑ i, a j i * ((decide (i ∈ S)).toNat : ℝ) = ∑ i ∈ S, a j i := by
      rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [hi])]
      exact sum_congr rfl fun i hi => by simp [hi]
    rw [e]; exact hS j hj
  · intro x _; funext i; simp
  · intro S _; ext i; simp

/-- The size of the subsystems. -/
def subBound (H E : ℕ) : ℕ := 2^H * (E + 2^H + 1)

section
variable {α : ℝ} (h₀ : 0 < α) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1))) (hE : Cut α E (2^H₀))
include h₀ hα

lemma wide_gen {ι J : Type*} [Fintype ι] (a : J → ι → ℝ) (b : J → ℝ) (j : J) (h : H₀ < #(supp a j))
    (h2 : 2 ≤ #(supp a j)) : (#(sols a b {j}) : ℝ) < α * 2^Fintype.card ι := by
  have h1 := (Stage.zero a b).step (j := j) (by rwa [sdiff_empty])
  have h3 := stage_lt h1.1 h₀ hα (by rwa [empty_union])
  rwa [insert_empty_eq] at h3

/-- One test of width more than `H + 1` has density below `α`. -/
lemma wide {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) (h : H₀ + 1 < #(univ.filter fun i => c i ≠ 0)) :
    (passCount c₀ c : ℝ) < α * 2^r := by
  have h2 := wide_gen h₀ hα (fun _ : Fin 1 => c) (fun _ => c₀) 0
    (by change H₀ < #(univ.filter fun i => c i ≠ 0); omega) (by change 2 ≤ #(univ.filter fun i => c i ≠ 0); omega)
  rw [Fintype.card_fin] at h2
  have h3 := systemCount_sols (fun _ : Fin 1 => c) (fun _ => c₀) {0}
  have h4 : passCount c₀ c = systemCount (fun _ : Fin 1 => c) (fun _ => c₀) {0} := by
    unfold passCount systemCount; congr 1; ext x; simp
  rw [h4, h3]
  exact h2

include hE
lemma strict_local {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) :
    (α * 2^k ≤ systemCount a b univ ↔
      ∀ T : Finset (Fin m), #T ≤ subBound H₀ E → α * 2^k ≤ systemCount a b T) ∧
    (α * 2^k < systemCount a b univ ↔
      ∀ T : Finset (Fin m), #T ≤ subBound H₀ E → α * 2^k < systemCount a b T) := by
  obtain ⟨S, hS, h1, h2⟩ := subsystem (a := a) (b := b) h₀ hα hE
  rw [Fintype.card_fin, ← systemCount_sols, ← systemCount_sols] at h1 h2
  have hanti : ∀ T, (systemCount a b univ : ℝ) ≤ systemCount a b T := fun T => by
    exact_mod_cast systemCount_anti a b (subset_univ T)
  refine ⟨⟨fun h T _ => h.trans (hanti T), fun h => ?_⟩, ⟨fun h T _ => h.trans_le (hanti T), fun h => ?_⟩⟩
  · by_contra hc
    exact absurd (h S hS) (not_le.mpr (h1.mpr (not_le.mp hc)))
  · have h3 := h S hS
    rcases lt_trichotomy (systemCount a b univ : ℝ) (α * 2^k) with h4 | h4 | h4
    · linarith [h1.mpr h4]
    · linarith [h2.mpr h4]
    · exact h4

end

/-- The correctness of the circuit condition for a threshold `β` at the given `k`. -/
theorem acc_iff' {β : ℝ} {k m L w s : ℕ} (_h₀ : 0 < β) (h₁ : β ≤ 1)
    (hw : ∀ (c₀ : ℝ) (c : Fin k → ℝ), w < #(univ.filter fun i => c i ≠ 0) → (passCount c₀ c : ℝ) < β * 2^k)
    (hl : ∀ (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ), β * 2^k ≤ systemCount a b univ ↔
      ∀ T : Finset (Fin m), #T ≤ s → β * 2^k ≤ systemCount a b T)
    (z : Fin (m * (k+2) * L) → Bool) :
    Acc β w s z ↔ Encodes z ∧ β * 2^k ≤ solCount z := by
  constructor
  · rintro ⟨hz, h2, h3⟩
    refine ⟨hz, ?_⟩
    rw [solCount_eq hz]
    refine (hl (ra z) (rb z)).mpr fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have e : systemCount (ra z) (rb z) ∅ = 2 ^ k := by simp [systemCount]
      rw [e]
      push_cast
      have : (0:ℝ) < 2 ^ k := by positivity
      nlinarith
    · obtain ⟨jt, himage⟩ := exists_tuple hT hne
      have hS : ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Thr.supp z (jt l)) :=
        fun l _ => supp_supp z (jt l)
      have hYt : (fun l => Thr.supp z (jt l)) ∈ Fintype.piFinset fun _ : Fin s => smallSets k w := by
        refine Fintype.mem_piFinset.mpr fun l => ?_
        obtain ⟨Y, hY, hSY⟩ := h2 (jt l) (mem_univ _)
        rw [← eq_supp hSY]
        exact hY
      rcases h3 jt (mem_univ _) _ hYt with h | h
      · exact absurd hS h
      · rw [psi_table hz (fun l => hS l (mem_univ l)), himage] at h
        exact h
  · rintro ⟨hz, hge⟩
    rw [solCount_eq hz] at hge
    refine ⟨hz, fun j _ => ⟨Thr.supp z j, ?_, supp_supp z j⟩, fun jt _ Yt _ => ?_⟩
    · simp only [smallSets, mem_filter, mem_univ, true_and]
      by_contra hlt
      push Not at hlt
      have hcard : #(univ.filter fun i => ra z j i ≠ 0) = #(Thr.supp z j) := by
        unfold Thr.supp
        refine congrArg card (filter_congr fun i _ => ?_)
        simp only [ra, var, ne_eq, div_eq_zero_iff, Int.cast_eq_zero, hz j, or_false]
      have h1 := hw (rb z j) (ra z j) (by rw [hcard]; exact hlt)
      have h2 : systemCount (ra z) (rb z) univ ≤ systemCount (ra z) (rb z) {j} :=
        systemCount_anti _ _ (subset_univ _)
      rw [systemCount_single] at h2
      have : (systemCount (ra z) (rb z) univ : ℝ) ≤ passCount (rb z j) (ra z j) := by
        exact_mod_cast h2
      linarith
    · by_cases hS : ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)
      · right
        rw [psi_table hz (fun l => hS l (mem_univ l))]
        exact hge.trans (by exact_mod_cast systemCount_anti _ _ (subset_univ _))
      · left
        exact hS

/-- The bounds on depth and exponent in terms of the width and the number of tests. -/
def depthBound (H : ℕ) : ℕ := 8 * (H+1) + 24
def sizeBound (H s : ℕ) : ℕ := eT (H+1) + 2 * (s * 2^(H+1)) + s + 2 * (H+1) * s + s + 2 * (H+1) + 27

theorem compare_decides {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1)))
    (hE : Cut α E (2^H₀)) {k m L : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    let D := fun P => Decides (m * (k+2) * L) (depthBound H₀) (sizeBound H₀ (subBound H₀ E)) P
    D (fun z : Fin (m * (k+2) * L) → Bool => Encodes z ∧ (solCount z : ℝ) < α * 2^k) ∧
    D (fun z : Fin (m * (k+2) * L) → Bool => Encodes z ∧ (solCount z : ℝ) = α * 2^k) ∧
    D (fun z : Fin (m * (k+2) * L) → Bool => Encodes z ∧ α * 2^k < (solCount z : ℝ)) := by
  intro D
  set s := subBound H₀ E
  set N := m * (k+2) * L with hN'
  have hp : (0:ℝ) < 2^k := by positivity
  have hN : 2 ≤ N := by
    have h1 : k + 2 ≤ m * (k + 2) := Nat.le_mul_of_pos_left _ hm
    have h2 : m * (k + 2) ≤ m * (k + 2) * L := Nat.le_mul_of_pos_right _ hL
    omega
  have hN1 : 1 ≤ N := by omega
  have ge := (decides_acc α (H₀+1) s hk hm hL).congr fun z =>
    acc_iff' h₀ h₁ (fun c₀ c h => wide h₀ hα c₀ c h) (fun a b => (strict_local h₀ hα hE a b).1) z
  have enc : Decides N 2 4 (fun z : Fin (m * (k+2) * L) → Bool => Encodes z) := by
    have h3 : m ≤ N := by
      rw [hN', mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : L ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
    have := decides_all hN (c := 1) (univ : Finset (Fin m)) (by simpa using h3)
      (P := fun j z => coeff z j (Fin.last (k+1)) ≠ 0) fun j _ => decides_ne_zero hN hL h4 j _
    exact (this.mono hN1 (by omega) (by omega)).congr fun z => by simp [Encodes]
  -- the strict comparison is a comparison with the next integer
  have gt : Decides N (8 * (H₀+1) + 22)
      (eT (H₀+1) + 2 * (s * 2^(H₀+1)) + s + 2 * (H₀+1) * s + s + 2 * (H₀+1) + 23)
      (fun z : Fin (m * (k+2) * L) → Bool => Encodes z ∧ α * 2^k < (solCount z : ℝ)) := by
    set β : ℝ := (⌊α * 2^k⌋₊ + 1) / 2^k with hβ
    have hβk : β * 2^k = ⌊α * 2^k⌋₊ + 1 := by rw [hβ]; field_simp
    have hcmp : ∀ n : ℕ, β * 2^k ≤ (n:ℝ) ↔ α * 2^k < n := by
      intro n
      rw [hβk, ← Nat.floor_lt (by positivity)]
      norm_cast
    by_cases hβ1 : β ≤ 1
    · refine (decides_acc β (H₀+1) s hk hm hL).congr fun z => ?_
      rw [acc_iff' (by positivity) hβ1 (fun c₀ c h => ?_) (fun a b => ?_) z, hcmp]
      · have h1 := wide h₀ hα c₀ c h
        have h2 := Nat.lt_floor_add_one (α * 2^k)
        rw [hβk]; linarith
      · simp only [hcmp]; exact (strict_local h₀ hα hE a b).2
    · -- then `α = 1` and no count exceeds `2^k`
      have hno : ∀ z : Fin (m * (k+2) * L) → Bool, ¬ α * 2^k < (solCount z : ℝ) := by
        intro z hz
        rw [← hcmp] at hz
        have h1 : solCount z ≤ 2^k := by
          unfold solCount
          exact (card_le_univ _).trans (by simp)
        have h2 : (solCount z : ℝ) ≤ 2^k := by exact_mod_cast h1
        push Not at hβ1
        nlinarith
      exact ((decides_false hN1).mono hN1 (by omega) (by omega)).congr fun z =>
        ⟨False.elim, fun h => hno z h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (((enc.mono hN1 (by omega) (by omega)).and hN (ge.not hN)).mono hN1 ?_ ?_).congr fun z => ?_
    · unfold depthBound; omega
    · change _ ≤ sizeBound H₀ s; unfold sizeBound; omega
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, not_le.mp fun h => h2 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => absurd h.2 (not_le.mpr h2)⟩
  · refine (((ge.mono hN1 (by omega) (by omega)).and hN (gt.not hN)).mono hN1 ?_ ?_).congr fun z => ?_
    · unfold depthBound; omega
    · change _ ≤ sizeBound H₀ s; unfold sizeBound; omega
    · constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_antisymm (not_lt.mp fun h => h3 ⟨h1, h⟩) h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.ge⟩, fun h => absurd h.2 (not_lt.mpr h2.le)⟩
  · refine gt.mono hN1 ?_ ?_
    · unfold depthBound; omega
    · change _ ≤ sizeBound H₀ s; unfold sizeBound; omega

end CubeStrict
