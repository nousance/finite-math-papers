module

public import Review.LawSplitProof.Coefficient
public import Review.LawProperProof.Explicit

/-! Limits of the block weights near the uniform law on some of the letters. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving
open scoped Classical

variable {T : Type*} {l : Filter T} {F : Type*} [Field F]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : κ → F} {emb : ι → κ}

/-- Multiplication by `g` permutes the old letters. -/
def Sym (A : κ → F) (emb : ι → κ) (g : F) : Prop := ∀ x, ∃ y, g * A (emb x) = A (emb y)

theorem exists_perm (hA : Function.Injective A) (h0 : ∀ y, A y ≠ 0) (he : Function.Injective emb) {g : F}
    (hg0 : g ≠ 0) (hg : Sym A emb g) : ∃ σ : Equiv.Perm ι, ∀ x, g * A (emb x) = A (emb (σ x)) := by
  choose f hf using hg
  have hi : Function.Injective f := fun x y h => by
    have := (hf x).trans ((congrArg (fun z => A (emb z)) h).trans (hf y).symm)
    exact he (hA (mul_left_cancel₀ hg0 this))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

/-- Laws near the uniform law on the old letters. The total mass of the new letters is `u`. -/
structure Near (A : κ → F) (emb : ι → κ) (l : Filter T) (n : T → ℕ) (w : T → κ → ℝ) (u : T → ℝ)
    (δ : T → ι → ℝ) (d : T → ℝ) : Prop where
  inj : Function.Injective A
  nonzero : ∀ y, A y ≠ 0
  emb_inj : Function.Injective emb
  nonneg : ∀ s y, 0 ≤ w s y
  total : ∀ s, ∑ y, w s y = 1
  old : ∀ᶠ s in l, ∀ x, w s (emb x) = (1 - u s) * (1/(Fintype.card ι : ℝ) + δ s x)
  rest : ∀ s, u s = 1 - ∑ x, w s (emb x)
  d_nonneg : ∀ s, 0 ≤ d s
  d_bound : ∀ᶠ s in l, ∀ x, |δ s x| ≤ d s
  d_zero : Tendsto d l (𝓝 0)
  d_three : Tendsto (fun s => n s * d s^3) l (𝓝 0)
  u_zero : Tendsto u l (𝓝 0)
  u_two : Tendsto (fun s => n s * u s^2) l (𝓝 0)

variable {n : T → ℕ} {w : T → κ → ℝ} {u : T → ℝ} {δ : T → ι → ℝ} {d : T → ℝ}

theorem split_sum (he : Function.Injective emb) (f : κ → ℝ) :
    ∑ y, f y = (∑ y with y ∉ Set.range emb, f y) + ∑ x, f (emb x) := by
  rw [← sum_filter_add_sum_filter_not univ (fun y => y ∉ Set.range emb)]
  congr 1
  rw [← sum_image (s := univ) (g := emb) (fun x _ y _ h => he h)]
  apply sum_congr _ fun _ _ => rfl
  ext y
  simp

namespace Near

theorem new (h : Near A emb l n w u δ d) (s : T) : u s = ∑ y with y ∉ Set.range emb, w s y := by
  have h1 := h.total s
  rw [split_sum h.emb_inj] at h1
  rw [h.rest s]
  linarith

theorem u_nonneg (h : Near A emb l n w u δ d) (s : T) : 0 ≤ u s := by
  rw [h.new s]; exact sum_nonneg fun y _ => h.nonneg s y

theorem new_le (h : Near A emb l n w u δ d) (s : T) {y : κ} (hy : y ∉ Set.range emb) : w s y ≤ u s := by
  rw [h.new s]
  exact single_le_sum (f := w s) (fun z _ => h.nonneg s z) (mem_filter.mpr ⟨mem_univ _,hy⟩)

theorem sum_zero [Nonempty ι] (h : Near A emb l n w u δ d) : ∀ᶠ s in l, ∑ x, δ s x = 0 := by
  filter_upwards [h.old,h.u_zero.eventually_lt_const one_pos] with s h1 h2
  have h3 := h.total s
  rw [split_sum h.emb_inj,← h.new s] at h3
  simp_rw [h1] at h3
  rw [← mul_sum,sum_add_distrib] at h3
  simp only [sum_const,card_univ,nsmul_eq_mul] at h3
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_one_div_cancel hc] at h3
  have h4 : (1 - u s) * ∑ x, δ s x = 0 := by linarith
  exact (mul_eq_zero.mp h4).resolve_left (by linarith)

/-- The limit of every weight. -/
theorem weight_limit (h : Near A emb l n w u δ d) (y : κ) :
    Tendsto (fun s => w s y) l (𝓝 (if y ∈ Set.range emb then 1/(Fintype.card ι : ℝ) else 0)) := by
  split
  · rename_i hy
    obtain ⟨x,rfl⟩ := hy
    have hδ : Tendsto (fun s => δ s x) l (𝓝 0) :=
      squeeze_zero_norm' (h.d_bound.mono fun s hs => hs x) h.d_zero
    have := (h.u_zero.const_sub 1).mul (hδ.const_add (1/(Fintype.card ι : ℝ)))
    simp only [sub_zero,add_zero,one_mul] at this
    exact this.congr' (h.old.mono fun s hs => (hs x).symm)
  · rename_i hy
    exact squeeze_zero (fun s => h.nonneg s y) (fun s => h.new_le s hy) h.u_zero

end Near

theorem atom_tendsto {v : κ → ℝ} (h : ∀ y, Tendsto (fun s => w s y) l (𝓝 (v y))) (z : F) :
    Tendsto (fun s => atom A (w s) z) l (𝓝 (atom A v z)) := by
  unfold atom
  apply tendsto_finsetSum
  intro y _
  split
  · exact h y
  · exact tendsto_const_nhds

theorem pattern_tendsto {v : κ → ℝ} (h : ∀ y, Tendsto (fun s => w s y) l (𝓝 (v y))) {j : ℕ}
    (g : Fin j → ratios A) :
    Tendsto (fun s => pattern A (w s) g) l (𝓝 (pattern A v g)) := by
  unfold pattern
  exact tendsto_finsetSum _ fun y _ => (h y).mul (tendsto_finsetProd _ fun i _ => atom_tendsto h _)

/-- The factors of one column, the anchor first. -/
def shift (A : κ → F) (emb : ι → κ) {j : ℕ} (g : Fin j → ratios A) (δ : ι → ℝ) (i : Fin (j+1)) (x : ι) : ℝ :=
  atom (fun x => A (emb x)) δ ((Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i * A (emb x))

/-- A pattern that moves some old letter out of the old letters has a fixed loss. -/
theorem outside_loss [Nonempty ι] (hA : Function.Injective A) (he : Function.Injective emb) {j : ℕ}
    (g : Fin j → ratios A) (hg : ¬ ∀ i, Sym A emb (g i)) :
    (Fintype.card ι : ℝ)^j *
      pattern A (fun y => if y ∈ Set.range emb then 1/(Fintype.card ι : ℝ) else 0) g < 1 := by
  set a : ℝ := (Fintype.card ι : ℝ)
  have ha : 0 < a := by simp only [a]; exact_mod_cast Fintype.card_pos
  set v : κ → ℝ := fun y => if y ∈ Set.range emb then 1/a else 0
  have hv (z : F) : 0 ≤ atom A v z ∧ atom A v z ≤ 1/a := by
    by_cases hz : ∃ y, A y = z
    · obtain ⟨y,rfl⟩ := hz
      rw [JSS.Proper.atom_letter hA]
      simp only [v]
      split
      · exact ⟨by positivity,le_rfl⟩
      · exact ⟨le_rfl,by positivity⟩
    · have : atom A v z = 0 := sum_eq_zero fun y _ => ite_eq_right fun h => hz ⟨y,h⟩
      rw [this]
      exact ⟨le_rfl,by positivity⟩
  have hb (y : κ) : ∏ i, atom A v ((g i : F) * A y) ≤ (1/a)^j := by
    refine (prod_le_prod₀ (fun i _ => (hv _).1) fun i _ => (hv _).2).trans (le_of_eq (by simp))
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  unfold Sym at hi
  push Not at hi
  obtain ⟨x,hx⟩ := hi
  have zero : ∏ i, atom A v ((g i : F) * A (emb x)) = 0 := by
    apply prod_eq_zero (mem_univ i)
    apply sum_eq_zero
    intro y _
    split
    · rename_i h
      apply ite_eq_right
      rintro ⟨z,rfl⟩
      exact hx z h.symm
    · rfl
  have hsum : pattern A v g < (1/a)^j := by
    unfold pattern
    rw [split_sum he]
    have h1 : ∑ y with y ∉ Set.range emb, v y * ∏ i, atom A v ((g i : F) * A y) = 0 := by
      apply sum_eq_zero
      intro y hy
      rw [mem_filter] at hy
      simp only [v,ite_eq_right hy.2,zero_mul]
    rw [h1,zero_add]
    have hve (z : ι) : v (emb z) = 1/a := ite_eq_left ⟨z,rfl⟩
    simp_rw [hve]
    have h2 : ∑ _z : ι, 1/a * (1/a)^j = (1/a)^j := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_one_div_cancel ha.ne',one_mul]
    rw [← h2]
    apply sum_lt_sum
    · intro z _
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
    · refine ⟨x,mem_univ _,?_⟩
      rw [zero]
      simp only [mul_zero]
      positivity
  calc a^j * pattern A v g < a^j * (1/a)^j := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = 1 := by rw [← mul_pow,mul_one_div_cancel ha.ne',one_pow]

end JSS.Split
