module

public import Review.ExpansionProof.LinkMatch
public import Review.ExpansionProof.LinkSelection
public import Review.ExpansionProof.LinkSplitPlace
public import Review.ExpansionProof.LinkTopTriple

@[expose] public section

/-! # How often disjoint signed pairs fail to account for the deficiency -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter Expansion Finset
open scoped Classical Matrix

variable {m n k : ℕ} {p : ℝ}

/-- For a proper rectangle only row pairs are relevant. A square
also admits a matching on the column side. -/
def unpaired (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ¬ (matched k A ∨ (m = n ∧ matched k Aᵀ))

theorem noTop_iff (hp : 0 < p) (hp' : p ≤ 1/32) (k : ℕ) (x : Sample m n) :
    noTop k p x ↔ unpaired k (realMat x) := by
  rw [noTop, unpaired, countBoth, Nat.add_pos_iff_pos_or_pos, rowCount_pos, rowCount_pos,
    ← matched_realMat_iff hp hp', ← realMat_transpose]
  by_cases h : m = n
  · simp only [colTop, ite_true, matched_realMat_iff hp hp', h, true_and]
  · simp [colTop,h]

def missFraction (m k : ℕ) : ℝ :=
  1 - (m.descFactorial (2*k) : ℝ) /
    (k.factorial * (2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ))

theorem count_fraction (hkm : k ≤ m) (hp : 0 < p) (hp' : p ≤ 1/32) :
    1 - ((lazyTop m k p).card : ℝ) / (Partition.family m k).card = missFraction m k := by
  rw [missFraction, Partition.card_family, Partition.A, ite_eq_left hkm,
    ← card_lazyTop m k hp hp', Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm _ (k.factorial:ℝ), mul_assoc (k.factorial:ℝ) ((2:ℝ)^k)]
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h]

theorem miss_two (hm : 2 < m) : missFraction m 2 = 4 / (3 * (m:ℝ) - 5) := by
  let p : ℝ := 1/32
  have hp : 0 < p := by norm_num [p]
  have hf : (lazyRest m 2 p).filter (fun V => (active V).card = 2*2-1) =
      lazyRest m 2 p := by
    apply filter_true_of_mem
    intro V hV
    rw [lazyRest_eq m 2 hp le_rfl] at hV
    obtain ⟨hV,hne⟩ := mem_filter.mp hV
    exact (family_two_support hV).resolve_right hne
  have hr := card_lazyRest_next m (le_refl 2) hp le_rfl
  rw [hf] at hr
  have hr' : 3 * ((lazyRest m 2 p).card : ℝ) = 2 * m.descFactorial 3 := by
    change 3 * 1 * (lazyRest m 2 p).card = 2 * m.descFactorial 3 at hr
    rw [mul_one] at hr
    exact_mod_cast hr
  have ht : ((lazyTop m 2 p).card : ℝ) * 2 = (m-3 : ℝ) * m.descFactorial 3 := by
    have h := card_lazyTop m 2 hp le_rfl
    rw [show 2 * 2 = 3+1 by rfl, Nat.descFactorial_succ] at h
    have he : ((lazyTop m 2 p).card : ℝ) * 2 = ((m-3:ℕ):ℝ) * m.descFactorial 3 := by
      change (lazyTop m 2 p).card * 2 = (m - 3) * m.descFactorial 3 at h
      exact_mod_cast h
    rwa [Nat.cast_sub (show 3 ≤ m by omega), Nat.cast_ofNat] at he
  have he : ((lazyTop m 2 p).card:ℝ) + (lazyRest m 2 p).card =
      (Partition.family m 2).card := by exact_mod_cast card_lazyTop_add_lazyRest m 2 p
  have ha := zero_lt_one.trans_le (family_pos hm)
  have hb : 0 < 3 * (m:ℝ) - 5 := by
    have : (2:ℝ) < m := by exact_mod_cast hm
    linarith
  rw [← count_fraction hm.le hp le_rfl, one_sub_div ha.ne', ← he,add_sub_cancel_left,he,
    div_eq_div_iff ha.ne' hb.ne']
  linear_combination (m-3:ℝ)*hr' - 2*ht + 4*he

theorem unpaired_error (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool,
      |givenRowRank (m := m) (n := n) point k (fun x => unpaired k (realMat x)) -
        missFraction m k| ≤ r^n := by
  obtain ⟨r,hr,hr',h⟩ := noTop_estimate through hgap k hk
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [h] with n hn m hkm hmn hc point
  have he := hn m hkm hmn hc point (1/32)
  have hp : (0:ℝ) < 1/32 := by norm_num
  rw [count_fraction hkm.le hp le_rfl,
    show noTop (m := m) (n := n) k (1/32) = (fun x => unpaired k (realMat x)) from
      funext fun x => propext (noTop_iff hp le_rfl k x)] at he
  exact he

theorem unpaired_uniform (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool,
      |(m : ℝ) * givenRowRank (m := m) (n := n) point k
        (fun x => unpaired k (realMat x)) - 2 * k * ((k : ℝ)-1) / 3| < ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := noTop_uniform through hgap k hk ε hε
  refine ⟨M,fun m n hm hmn hc point => ?_⟩
  have hp : (0:ℝ) < 1/32 := by norm_num
  have he := hM m n hm hmn hc point (1/32) hp le_rfl
  rw [show noTop (m := m) (n := n) k (1/32) = (fun x => unpaired k (realMat x)) from
      funext fun x => propext (noTop_iff hp le_rfl k x)] at he
  exact he

end FiniteMath.Boundary.Links
end
