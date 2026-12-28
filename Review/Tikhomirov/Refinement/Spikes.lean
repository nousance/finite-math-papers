module

public import Review.Tikhomirov.Refinement.Mixture
public import Review.Tikhomirov.Refinement.Product

@[expose] public section

/-!
# Proposition 4.10, first half: few spikes with high probability

TeX 1338-1398 of Tikhomirov, "Singularity of random Bernoulli matrices". For a
sequence of shifts `x : ℕ → ℤ` (`x k` is the paper's `X_{k+1}`):

* `FewAt … x j`: the event `ℰ_j` (TeX 1339-1341) for `g_j = iter p g x j`;
* `DropAt … x j`: the event `ℰ̃_{j+1}` (TeX 1343-1346),
  `‖g_{j+1}‖₂² ≤ ‖g_j‖₂² - dec`;
* `BadAt … x j`: the complement of `ℰ_j ∪ ℰ̃_{j+1}`.

Main statements.

* `cnt_badAt_update_le`: given the shifts other than the `j`-th, at most a
  proportion `1024 μ` of the values of the `j`-th shift in a union of intervals
  is bad (TeX 1351-1361, with Proposition 4.7 applied to `g_j`; register item
  T4).
* `exists_fewAt`: if at most `m / 2` of the indices `j < m` are bad and
  `2H < (m / 2) dec`, then `ℰ_j` holds for some `j < m`, because
  `‖g‖₂² ≤ 2H` (TeX 1368-1390).
* `prob_no_few_le`: hence
  `P{no ℰ_j, j < m} ≤ (m choose ⌈m/2⌉) (1024 μ)^⌈m/2⌉` (TeX 1362-1370, 1398).
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-- The event `ℰ_j` of TeX 1339-1341 for the sequence of shifts `x`. -/
def FewAt (p H μ : ℝ) (N : ℕ) (g : ℤ → ℝ) (x : ℕ → ℤ) (j : ℕ) : Prop :=
  Few H μ N (iter p g x j)

/-- `‖g_k‖₂²`. -/
def sqSum (p : ℝ) (g : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) : ℝ := ∑' t, iter p g x k t ^ 2

/-- The event `ℰ̃_{j+1}` of TeX 1343-1346: `‖g_{j+1}‖₂² ≤ ‖g_j‖₂² - dec`. -/
def DropAt (p μ ρ : ℝ) (N : ℕ) (g : ℤ → ℝ) (x : ℕ → ℤ) (j : ℕ) : Prop :=
  sqSum p g x (j + 1) ≤ sqSum p g x j - dec p μ ρ N

/-- The complement of `ℰ_j ∪ ℰ̃_{j+1}` (TeX 1360-1362). -/
def BadAt (p H μ ρ : ℝ) (N : ℕ) (g : ℤ → ℝ) (x : ℕ → ℤ) (j : ℕ) : Prop :=
  ¬FewAt p H μ N g x j ∧ ¬DropAt p μ ρ N g x j

section

variable {p H μ ρ : ℝ} {N : ℕ} {g : ℤ → ℝ}

theorem fewAt_congr {x x' : ℕ → ℤ} {j : ℕ} (h : ∀ l, l < j → x l = x' l) :
    FewAt p H μ N g x j ↔ FewAt p H μ N g x' j := by
  unfold FewAt
  rw [iter_congr p g j h]

theorem fewAt_update {x : ℕ → ℤ} {j l : ℕ} (h : l ≤ j) (a : ℤ) :
    FewAt p H μ N g (Function.update x j a) l ↔ FewAt p H μ N g x l := by
  unfold FewAt
  rw [iter_update_of_le p g x h]

/-- `BadAt … x j` depends only on `x 0, …, x j` (TeX 1349-1350). -/
theorem badAt_congr {x x' : ℕ → ℤ} {j : ℕ} (h : ∀ l, l ≤ j → x l = x' l) :
    BadAt p H μ ρ N g x j ↔ BadAt p H μ ρ N g x' j := by
  have e1 : iter p g x j = iter p g x' j := iter_congr p g j fun l hl => h l hl.le
  have e2 : iter p g x (j + 1) = iter p g x' (j + 1) :=
    iter_congr p g (j + 1) fun l hl => h l (Nat.lt_succ_iff.mp hl)
  unfold BadAt FewAt DropAt sqSum
  rw [e1, e2]

theorem badAt_update (x : ℕ → ℤ) (j : ℕ) (y : ℤ) :
    BadAt p H μ ρ N g (Function.update x j y) j ↔
      (¬Few H μ N (iter p g x j) ∧ ¬Drop p μ ρ N (iter p g x j) y) := by
  have e1 : iter p g (Function.update x j y) j = iter p g x j :=
    iter_update_of_le p g x le_rfl y
  have e2 : iter p g (Function.update x j y) (j + 1) = step p (iter p g x j) y :=
    iter_update_succ p g x j y
  unfold BadAt FewAt DropAt sqSum Drop
  rw [e1, e2]

/-- TeX 1351-1361: given the other shifts, the values `y` of the `j`-th shift
in a union `S` of intervals for which neither `ℰ_j` nor `ℰ̃_{j+1}` holds are at
most `1024 μ |S|`. Proposition 4.7 is applied to `g_j` (the paper prints `g_i`
at TeX 1354 where `g_{i-1}` is meant). -/
theorem cnt_badAt_update_le (hg : Hyp p μ H ρ N g) {S : Finset ℤ}
    (hS : Statements.IsIntervalUnion N S) (x : ℕ → ℤ) (j : ℕ) :
    cnt S (fun y => BadAt p H μ ρ N g (Function.update x j y) j) ≤ 1024 * μ * S.card :=
  (le_of_eq (cnt_congr fun y _ => badAt_update x j y)).trans (cnt_bad_le (hg.iter x j) hS)

/-- Telescoping: if `s` is non-increasing and drops by `D` at every index with
the property `d`, then `s m + D · #{k < m : d k} ≤ s 0`. -/
theorem drop_count {s : ℕ → ℝ} {D : ℝ} {d : ℕ → Prop} (hmono : ∀ k, s (k + 1) ≤ s k)
    (hd : ∀ k, d k → s (k + 1) ≤ s k - D) :
    ∀ m : ℕ, s m + D * cnt (Finset.range m) d ≤ s 0
  | 0 => by simp [cnt]
  | m + 1 => by
    have ih := drop_count hmono hd m
    have e : cnt (Finset.range (m + 1)) d = cnt (Finset.range m) d + ind (d m) :=
      Finset.sum_range_succ (fun k => ind (d k)) m
    rw [e]
    by_cases h : d m
    · rw [ind_of h]
      have := hd m h
      linarith
    · rw [ind_of_not h]
      have := hmono m
      linarith

/-- TeX 1368-1390: if at most half of the indices `k < m` are bad and
`2H < (m/2) dec`, some `ℰ_j` with `j < m` holds. Otherwise the `ℓ₂` norm would
drop at more than `m / 2` steps, by more than `‖g‖₂² ≤ ‖g‖₁ ‖g‖_∞ ≤ 2H` in
total. -/
theorem exists_fewAt (hg : Hyp p μ H ρ N g) (x : ℕ → ℤ) (m : ℕ)
    (hbud : 2 * H < (m : ℝ) / 2 * dec p μ ρ N)
    (hcnt : 2 * cnt (Finset.range m) (fun k => BadAt p H μ ρ N g x k) ≤ m) :
    ∃ j, j < m ∧ FewAt p H μ N g x j := by
  by_contra hno
  have hno' : ∀ j, j < m → ¬FewAt p H μ N g x j := fun j hj hf => hno ⟨j, hj, hf⟩
  have hD := dec_pos hg
  have hmono : ∀ k, sqSum p g x (k + 1) ≤ sqSum p g x k := fun k =>
    tsum_sq_step_le hg.p0.le hg.p_le_one (sq_summable (hg.iter x k).dens) (x k)
  have htel := drop_count (d := fun k => DropAt p μ ρ N g x k) hmono (fun k hk => hk) m
  have h0 : sqSum p g x 0 ≤ 2 * H := tsum_sq_le hg.dens hg.le
  have hm0 : 0 ≤ sqSum p g x m := tsum_nonneg fun t => sq_nonneg _
  have hbad : cnt (Finset.range m) (fun k => ¬DropAt p μ ρ N g x k) ≤
      cnt (Finset.range m) (fun k => BadAt p H μ ρ N g x k) :=
    cnt_mono fun k hk hd => ⟨hno' k (Finset.mem_range.mp hk), hd⟩
  have hsum := cnt_add_cnt_not (Finset.range m) (fun k => DropAt p μ ρ N g x k)
  rw [Finset.card_range] at hsum
  have hlt : cnt (Finset.range m) (fun k => DropAt p μ ρ N g x k) < (m : ℝ) / 2 := by
    refine lt_of_mul_lt_mul_left ?_ hD.le
    linarith
  linarith

/-- TeX 1362-1370 and 1398: the probability that no `ℰ_j`, `j < m`, holds is at
most `(m choose r) (1024 μ)^r` with `r = ⌈m/2⌉`. -/
theorem prob_no_few_le (hg : Hyp p μ H ρ N g) {K : ℕ} (B : Fin K → Finset ℤ)
    (hB : ∀ i, Statements.IsIntervalUnion N (B i)) (m : ℕ) (hm : m ≤ K)
    (hbud : 2 * H < (m : ℝ) / 2 * dec p μ ρ N) :
    prob (unifBox B) (fun ω => ¬∃ j, j < m ∧ FewAt p H μ N g (seqOf ω) j)
      ≤ (m.choose ((m + 1) / 2) : ℝ) * (1024 * μ) ^ ((m + 1) / 2) := by
  have hne : ∀ i, (B i).Nonempty := fun i => intervalUnion_nonempty (hB i) hg.N1
  have hlaw : ∀ i, IsLaw (unif ↥(B i)) := fun i => isLaw_unif_of_nonempty (hne i)
  have hq : (0 : ℝ) ≤ 1024 * μ := mul_nonneg (by norm_num) hg.μ0.le
  have key := prob_cnt_ge_le hlaw
    (fun (i : Fin K) (ω : ∀ i, ↥(B i)) => BadAt p H μ ρ N g (seqOf ω) i) hq (finIco K 0 m)
    (fun i _ ω ω' h => badAt_congr (seqOf_congr_le h))
    (fun i _ ω => cond_unif_le i (hne i) (fun x => BadAt p H μ ρ N g x i) ω
      (cnt_badAt_update_le hg (hB i) (seqOf ω) i))
    ((m + 1) / 2)
  rw [card_finIco hm, Nat.sub_zero] at key
  refine le_trans (prob_mono (piW_nonneg fun i => (hlaw i).nonneg) fun ω hω => ?_) key
  obtain ⟨c, hc⟩ := cnt_nat (finIco K 0 m) (fun i : Fin K => BadAt p H μ ρ N g (seqOf ω) i)
  rw [hc]
  by_contra hlt
  apply hω
  refine exists_fewAt hg (seqOf ω) m hbud ?_
  have e := cnt_finIco (a := 0) hm (fun k => BadAt p H μ ρ N g (seqOf ω) k)
  rw [Nat.Ico_zero_eq_range] at e
  rw [← e, hc]
  have h1 : c < (m + 1) / 2 := by
    by_contra h2
    exact hlt (by exact_mod_cast not_lt.mp h2)
  have h2 : 2 * c ≤ m := by omega
  exact_mod_cast h2

end

end

end Tikhomirov.Refinement
