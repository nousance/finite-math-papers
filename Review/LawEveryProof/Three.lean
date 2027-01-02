module

public import Review.LawEveryProof.Constants
public import Review.LawEveryProof.Mask
public import FiniteMath.FiniteLaw.JSSTails

@[expose] public section

/-!
# Small coranks: smoothing in three blocks

Lemma "Smoothing in three blocks", for the numbers of a `Scale`. The group `G` is killed by `q^J` and has at most
`q^(J k)` elements. For a uniformly random `v` in three blocks of sizes `n - k - 2 m`, `m`, `m`, the density of the
sum exceeds `1 + 2 e` somewhere while the middle block is quiet with probability at most `q^(-20 n k)`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ}

/-- The middle block is quiet: every nontrivial character of `G` has a small coefficient. -/
def SpecQuiet {G : Type*} [AddCommGroup G] {m : ℕ} (w : ι → ℝ) (c : ι → ℕ) (ρ : ℝ) (b : Fin m → G) : Prop :=
  ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖∑ x : Fin m → ι, (rowProduct w x : ℂ) * χ (wordSum c b x)‖ ≤ ρ

omit [Fintype ι] in
lemma rowProduct_le {p : ℝ} (hw : ∀ s, 0 < w s) (hp : ∀ s, w s ≤ p) {b : ℕ} (x : Fin b → ι) :
    rowProduct w x ≤ p ^ b := by
  refine (prod_le_prod₀ (fun i _ => (hw (x i)).le) (fun i _ => hp (x i))).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

/-- The smoothing estimate. -/
theorem smoothing {p η δ τ : ℝ} {n k : ℕ} (S : Scale q p η δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp0 : 0 < p) (hp : ∀ s, w s ≤ p) (hc : Function.Injective fun s => ((c s : ℕ) : ZMod q))
    {G : Type*} [AddCommGroup G] [Fintype G] (hG : ∀ y : G, (q ^ S.J : ℕ) • y = 0)
    (hg : Fintype.card G ≤ q ^ (S.J * k)) :
    pr (fun v : Smooth.Blocks G (n - k - 2 * S.m) S.m =>
      SpecQuiet w c (1 / (q : ℝ) ^ (S.A * k)) v.2.1 ∧ ∃ z, 1 + 2 * S.e < blockDensity w c v z) ≤
        1 / (q : ℝ) ^ (20 * (n * k)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hg0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hg' : (Fintype.card G : ℝ) ≤ (q : ℝ) ^ (S.J * k) := by exact_mod_cast hg
  have hU : (0 : ℝ) < (q : ℝ) ^ (S.C * k) := by positivity
  have he := S.he
  have hV : Weighted.Tail S.j ((q : ℝ) ^ (S.C * k) / Fintype.card G) (rowProduct w)
      (wordSum c : (Fin (n - k - 2 * S.m) → G) → _ → G) := by
    refine mask_tail hG hc (rowProduct_nonneg hw) (rowProduct_le hw hp) (rowProduct_sum hs).le
      (by positivity) ?_
    rw [le_div_iff₀ hg0]
    exact le_trans (by gcongr) S.first
  have hT : Weighted.Tail S.j (S.e / (q : ℝ) ^ (S.C * k)) (rowProduct w)
      (wordSum c : (Fin S.m → G) → _ → G) := by
    refine mask_tail hG hc (rowProduct_nonneg hw) (rowProduct_le hw hp) (rowProduct_sum hs).le
      (by positivity) ?_
    rw [le_div_iff₀ hU]
    exact S.last
  have h := Weighted.three_block (rowProduct_nonneg hw) (rowProduct_sum hs).le (rowProduct_nonneg hw)
    (rowProduct_sum hs) (rowProduct_nonneg hw) (rowProduct_sum hs) hU he hV hT
    (wordSum c : (Fin S.m → G) → (Fin S.m → ι) → G)
    (SpecQuiet w c (1 / (q : ℝ) ^ (S.A * k))) (fun b hb => hb)
  refine h.trans (le_trans ?_ S.tails)
  gcongr

end FiniteMath.LawEvery.Small
