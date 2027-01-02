module

public import Review.ExpansionProof.LinkEvent
public import Review.ExpansionProof.LinkSplit
public import Review.ExpansionProof.LinkWindowShare

@[expose] public section

/-! # The two competing events at deficiency two

The finite error estimates hold for the actual joint events. Counting
two configurations that can occur together does not justify adding
their probabilities without controlling the intersection.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter Topology Finset Expansion
open scoped Classical

namespace Crossover

variable {n : ℕ} {γ y t : ℝ} {ρ δ : ℕ → ℝ}

/-- A triple has three active labels, two disjoint pairs have four. -/
def support (s : ℕ) {n : ℕ} (x : Sample n n) : Prop :=
  seen ((Partition.family n 2).filter (fun V => (active V).card = s)) x

def total (point : Bool) (n : ℕ) (r d : ℝ) : ℝ :=
  prob r (pos r d) (neg r d) (rankEvent (m := n) (n := n) point 2)

def joint (point : Bool) (r d : ℝ) (E : Sample n n → Prop) : ℝ :=
  prob r (pos r d) (neg r d) (fun x => rankEvent point 2 x ∧ E x)

theorem all_support (x : Sample n n) :
    seen (Partition.family n 2) x ↔ support 3 x ∨ support 4 x := by
  constructor
  · rintro ⟨V,hV,h⟩
    rcases family_two_support hV with ht|hp
    · exact Or.inl ⟨V,mem_filter.mpr ⟨hV,ht⟩,h⟩
    · exact Or.inr ⟨V,mem_filter.mpr ⟨hV,hp⟩,h⟩
  · rintro (⟨V,hV,h⟩|⟨V,hV,h⟩) <;> exact ⟨V,(mem_filter.mp hV).1,h⟩

theorem inclusion (point : Bool) (r d : ℝ) (P Q : Sample n n → Prop) :
    joint point r d (fun x => P x ∨ Q x) + joint point r d (fun x => P x ∧ Q x) =
      joint point r d P + joint point r d Q := by
  have h := prob_union_inter r (pos r d) (neg r d) (fun x => rankEvent point 2 x ∧ P x)
    (fun x => rankEvent point 2 x ∧ Q x)
  simpa only [joint, ← and_or_left, and_and_and_comm (a := rankEvent point 2 _) (c := rankEvent point 2 _),
    and_self] using h

theorem support_error (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ r d : ℝ, 0 ≤ r → r ≤ ε → (n : ℝ)*d^2 ≤ T → ∀ point : Bool,
      |total point n r d - (tripleTerm n r d + pairsTerm n r d)| ≤ γ^n ∧
      |joint point r d (n := n) (support 3) - tripleTerm n r d| ≤ γ^n ∧
      |joint point r d (n := n) (support 4) - pairsTerm n r d| ≤ γ^n ∧
      |joint point r d (n := n) (fun x => support 3 x ∨ support 4 x) -
        (tripleTerm n r d + pairsTerm n r d)| ≤ γ^n := by
  obtain ⟨γ,ε,hγ,hγ',hε,h⟩ := event_errors 2 le_rfl T
  refine ⟨γ,ε,hγ,by norm_num at hγ'; exact hγ',hε,?_⟩
  filter_upwards [h] with n hn r d hr hre hd point
  obtain ⟨hR,hJ⟩ := hn r d hr hre hd point
  have hA := hJ _ (Subset.refl (Partition.family n 2))
  have hE := quarter_square n r d
  rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, Z_family] at hE
  rw [hE] at hA hR
  refine ⟨hR,?_,?_,?_⟩
  · rw [← triple_square]
    exact hJ _ (filter_subset _ _)
  · rw [← pairs_square]
    exact hJ _ (filter_subset _ _)
  · rw [show (fun x : Sample n n => support 3 x ∨ support 4 x) =
      seen (Partition.family n 2) from funext fun x => propext (all_support x).symm]
    exact hA

private theorem transfer {f g : ℕ → ℝ} {A : ℝ} (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h : ∀ᶠ n : ℕ in atTop, |f n - g n| ≤ γ^n)
    (hg : Tendsto (fun n => (4:ℝ)^n * g n) atTop (𝓝 A)) :
    Tendsto (fun n => (4:ℝ)^n * f n) atTop (𝓝 A) := by
  have hu : Tendsto (fun n => (4:ℝ)^n * (f n - g n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ 4 * γ by positivity) (by linarith))
    filter_upwards [h] with n hn
    rw [Function.comp_apply, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4^n), mul_pow]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  simpa only [mul_sub, sub_add_cancel, zero_add] using hu.add hg

theorem scaled (point : Bool)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (4:ℝ)^n * total point n (ρ n) (δ n)) atTop
      (𝓝 (tripleLimit y t + pairsLimit y t)) ∧
    Tendsto (fun n : ℕ => (4:ℝ)^n * joint point (ρ n) (δ n) (n := n) (support 3)) atTop
      (𝓝 (tripleLimit y t)) ∧
    Tendsto (fun n : ℕ => (4:ℝ)^n * joint point (ρ n) (δ n) (n := n) (support 4)) atTop
      (𝓝 (pairsLimit y t)) ∧
    Tendsto (fun n : ℕ => (4:ℝ)^n * joint point (ρ n) (δ n) (n := n)
      (fun x => support 3 x ∧ support 4 x)) atTop (𝓝 0) := by
  obtain ⟨γ,ε,hγ,hγ',hε,h⟩ := support_error (t+1)
  have he := h.and (window_near_fair hw ht hε (show t < t+1 by linarith))
  have hB := he.mono (fun n hn => hn.1 (ρ n) (δ n) hn.2.1 hn.2.2.1 hn.2.2.2 point)
  have hT := triple_limit hw ht
  have hP := pairs_limit hw ht
  have hS : Tendsto (fun n : ℕ => (4:ℝ)^n *
      (tripleTerm n (ρ n) (δ n) + pairsTerm n (ρ n) (δ n))) atTop
      (𝓝 (tripleLimit y t + pairsLimit y t)) := by simpa only [mul_add] using hT.add hP
  have ht' := transfer hγ hγ' (hB.mono fun _ hn => hn.2.1) hT
  have hp' := transfer hγ hγ' (hB.mono fun _ hn => hn.2.2.1) hP
  have hu' := transfer hγ hγ' (hB.mono fun _ hn => hn.2.2.2) hS
  refine ⟨transfer hγ hγ' (hB.mono fun _ hn => hn.1) hS, ht', hp', ?_⟩
  have h0 := (ht'.add hp').sub hu'
  rw [sub_self] at h0
  apply h0.congr'
  filter_upwards with n
  rw [← mul_add, ← inclusion, mul_add, add_sub_cancel_left]

end Crossover
end FiniteMath.Boundary.Links
end
