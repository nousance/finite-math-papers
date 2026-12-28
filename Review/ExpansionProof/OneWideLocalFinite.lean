module

public import Review.ExpansionProof.ExpansionPairs

@[expose] public section

/-! # Uniform local approximation with arbitrary dimensions -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Expansion
open scoped Classical

variable {m n k s u : ℕ} {D : Bool} {θ c r p q : ℝ}

namespace WideLocal

/-- The same exceptional event covers a missed local defect and the
failure of two listed spaces to have a listed common extension. -/
def budget (k s : ℕ) : ℕ := max (k*s) (s+s)

def factor (D : Bool) (θ : ℝ) (k s m : ℕ) : ℝ :=
  (1 + discrepancy D θ m k) * (Fintype.card (Supported D m (budget k s)) : ℝ)

def error (D : Bool) (θ : ℝ) (k s m n : ℕ) (ρ δ : ℝ) : ℝ :=
  |prob ρ (pos ρ δ) (neg ρ δ)
    (fun x : Sample m n => (realMat x).rank + k ≤ m ∧ rowLocal k s x) -
    Z D θ m k n ρ (pos ρ δ) (neg ρ δ)|

private theorem local_error (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : 0 < n) (hk : 0 < k) (hD : D = true ∨ r = 0)
    (hs : ∀ l (V : Core.Space l), θ ≤ fair V → (active V).card ≤ s) :
    |prob r p q (fun x : Sample m n => (realMat x).rank + k ≤ m ∧ rowLocal k s x) -
      prob r p q (witnessed D θ k (m := m) (l := n))| ≤
        prob r p q (missed D θ (budget k s) (m := m) (l := n)) := by
  let W := witnessed D θ k (m := m) (l := n)
  let M := missed D θ (budget k s) (m := m) (l := n)
  have hsub : prob r p q W ≤ prob r p q
      (fun x : Sample m n => (realMat x).rank + k ≤ m ∧ rowLocal k s x) :=
    prob_mono hr hp hq fun _ hw => ⟨rank_le_of_witnessed hw, witnessed_rowLocal hs hk hw⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hsub), sub_le_iff_le_add']
  refine le_trans ?_ (prob_or_le hr hp hq W M)
  exact prob_mono_ne hr hp hq fun _ hw h =>
    rowLocal_cases hn (grid_of_weight_ne hD hw) (le_max_left _ _) h.2

/-- Below the cutoff, every supported occurrence costs the full n trials.
No relationship between m and n enters this bound. -/
theorem missed_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hgap : ∀ V : Core.Space m, (active V).card ≤ u → fair V < θ → actual r p q V ≤ c) :
    prob r p q (missed D θ u (m := m) (l := n)) ≤
      (Fintype.card (Supported D m u) : ℝ) * c^n := by
  let P := fun (U : Supported D m u) (x : Sample m n) => fair U.val < θ ∧ occurs U.val x
  refine prob_exists_le_card hr hp hq P ?_
  intro U
  by_cases hf : fair U.val < θ
  · refine (prob_mono hr hp hq (F := occurs U.val) (fun _ hx => hx.2)).trans ?_
    rw [prob_occurs]
    exact pow_le_pow_left₀ (Strips.mass_nonneg hr hp hq U.val) (hgap _ U.property.2 hf) _
  · simp only [P, hf, false_and, prob_false]
    exact pow_nonneg hc _

theorem error_le {ρ δ : ℝ} (hr : 0 ≤ ρ) (hp : 0 ≤ pos ρ δ) (hq : 0 ≤ neg ρ δ)
    (hn : 0 < n) (hk : 0 < k) (hD : D = true ∨ ρ = 0)
    (hs : ∀ l (V : Core.Space l), θ ≤ fair V → (active V).card ≤ s)
    (hc : 0 ≤ c)
    (hgap : ∀ V : Core.Space m, (active V).card ≤ budget k s →
      fair V < θ → actual ρ (pos ρ δ) (neg ρ δ) V ≤ c) :
    error D θ k s m n ρ δ ≤ factor D θ k s m * c^n := by
  let W := witnessed D θ k (m := m) (l := n)
  let M := missed D θ (budget k s) (m := m) (l := n)
  let P := prob (m := m) (l := n) ρ (pos ρ δ) (neg ρ δ)
  have hm : P (missed D θ (s+s)) ≤ P M := by
    apply prob_mono hr hp hq
    rintro x ⟨U, hf, ho⟩
    exact ⟨⟨U.val, U.property.1, U.property.2.trans (le_max_right _ _)⟩, hf, ho⟩
  have hd : 0 ≤ discrepancy D θ m k := add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
  have hi := (incidence_one_le (k := k) hr hp hq hD hn hs).trans
    (mul_le_mul_of_nonneg_left hm hd)
  refine (abs_sub_le _ (P W) _).trans
    ((add_le_add (local_error hr hp hq hn hk hD hs) hi).trans ?_)
  rw [factor, mul_assoc, ← one_add_mul]
  exact mul_le_mul_of_nonneg_left (missed_le hr hp hq hc hgap) (add_nonneg zero_le_one hd)

end WideLocal

end FiniteMath.Boundary.OneSide
end
