module

public import Review.Tikhomirov.Averaging.Basic
public import Review.Tikhomirov.Averaging.Sequential

@[expose] public section

/-!
# Proof of Theorem 4.2: composition of averages and conditioning on a block

Tools for the step "applying Proposition 4.10 to the `j`-th subinterval gives
`P(ℰ_j | ℰ_{j-1}) ≥ 1 - exp(-2Mn)`" (TeX 1508-1515).

* `fAvg_add`: `f_{𝒜,p,i+r} = E_b f_{𝒜,p,i}(· + ∑_{k<r} b_k X_{i+k})`: the average
  along the first `i + r` coordinates is the Bernoulli average of `f_{𝒜,p,i}`
  along the next `r` coordinates (`blockIdx`).
* `linfNorm_fAvg_anti`: `‖f_{𝒜,p,j}‖_∞ ≤ ‖f_{𝒜,p,i}‖_∞` for `i ≤ j`.
* `overwrite e ω y`: the point of a product `∀ i, α i` obtained from `ω` by
  replacing the coordinates `e k` by `y k`, for an injective `e : κ → ι`.
* `sum_piW_overwrite`: Fubini for a product law and a set of coordinates:
  integrating `F` is the same as first resampling the coordinates `e k`
  independently and then integrating. This generalizes `sum_piW_update`.
* `prob_and_le_of_block`: if `G` does not depend on the coordinates `e k`, and
  for every `ω` in `G` the conditional probability of `Bad` given the
  coordinates outside the block is at most `c`, then `P(G ∧ Bad) ≤ c`. This is
  the rigorous form of "`P(Bad | G) ≤ c`" used in the paper.
* `prob_chain_le`: `q` such steps and a start give `P(Bad_q) ≤ (q+1) c`.
-/

namespace Tikhomirov.Theorem42

open Finset

noncomputable section

/-! ## Composition of Bernoulli averages -/

/-- The Bernoulli average along no coordinates is the identity. -/
theorem bernAvg_fin_zero (p : ℝ) (g : ℤ → ℝ) (x : Fin 0 → ℤ) : bernAvg p g x = g := by
  funext t
  simp [bernAvg, bernVec, piW]

/-- The index in `Fin n` of the `k`-th coordinate of the block of `r`
coordinates that starts after the first `i` coordinates. -/
def blockIdx {n : ℕ} (i r : ℕ) (h : i + r ≤ n) (k : Fin r) : Fin n :=
  ⟨i + k, lt_of_lt_of_le (Nat.add_lt_add_left k.2 i) h⟩

theorem blockIdx_injective {n i r : ℕ} {h : i + r ≤ n} :
    Function.Injective (blockIdx (n := n) i r h) := fun _ _ hkk =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val hkk))

/-- `f_{𝒜,p,i+r}` is the Bernoulli average of `f_{𝒜,p,i}` along the coordinates
`i+1, …, i+r` (in the paper's numbering). -/
theorem fAvg_add (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (i : ℕ) :
    ∀ (r : ℕ) (h : i + r ≤ n),
      fAvg p f x (i + r) h =
        bernAvg p (fAvg p f x i (le_trans (Nat.le_add_right i r) h))
          (fun k : Fin r => x (blockIdx i r h k)) := by
  intro r
  induction r with
  | zero =>
    intro h
    rw [bernAvg_fin_zero]
    rfl
  | succ r ih =>
    intro h
    funext t
    have h1 := Averaging.fAvg_succ p f x (i + r) h t
    have h2 := Averaging.bernAvg_succ p (fAvg p f x i (le_trans (Nat.le_add_right i (r + 1)) h))
      (fun k : Fin (r + 1) => x (blockIdx i (r + 1) h k)) t
    have h3 := ih (Nat.le_of_succ_le h)
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [h3]
    rfl

/-- `f_{𝒜,p,n}` is `bernAvg p f x`. -/
theorem fAvg_self (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) :
    fAvg p f x n le_rfl = bernAvg p f x := rfl

/-- Averaging along more coordinates does not increase the supremum norm. -/
theorem linfNorm_fAvg_anti {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (hf : IsL1Density f)
    {n : ℕ} (x : Fin n → ℤ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    linfNorm (fAvg p f x j hj) ≤ linfNorm (fAvg p f x i (hij.trans hj)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [fAvg_add p f x i r hj]
  exact Averaging.linfNorm_bernAvg_le h0 h1 (hf.fAvg h0 h1 x i _).bddAbove _

/-- `‖f_{𝒜,p,k}‖_∞`, as a total function of `k` (zero for `k > n`). It lets
the index be rewritten without transporting the proof of `k ≤ n`. -/
def supAt (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (k : ℕ) : ℝ :=
  if h : k ≤ n then linfNorm (fAvg p f x k h) else 0

theorem supAt_of_le (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) {k : ℕ} (h : k ≤ n) :
    supAt p f x k = linfNorm (fAvg p f x k h) := dite_eq_left h

/-! ## Replacing a block of coordinates -/

section Overwrite

variable {ι κ : Type*} {α : ι → Type*}

open Classical in
/-- The point obtained from `ω` by replacing, for every `k`, the coordinate
`e k` by `y k`. It is used with injective `e`. -/
def overwrite (e : κ → ι) (ω : ∀ i, α i) (y : ∀ k, α (e k)) : ∀ i, α i := fun i =>
  if h : ∃ k, e k = i then cast (congrArg α h.choose_spec) (y h.choose) else ω i

theorem overwrite_apply {e : κ → ι} (he : Function.Injective e) (ω : ∀ i, α i)
    (y : ∀ k, α (e k)) (k : κ) : overwrite e ω y (e k) = y k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  have aux : ∀ (k' : κ) (hk : e k' = e k), cast (congrArg α hk) (y k') = y k := by
    intro k' hk
    obtain rfl := he hk
    rfl
  unfold overwrite
  rw [dite_eq_left h]
  exact aux h.choose h.choose_spec

theorem overwrite_of_not {e : κ → ι} (ω : ∀ i, α i) (y : ∀ k, α (e k)) {i : ι}
    (hi : ¬∃ k, e k = i) : overwrite e ω y i = ω i := by
  unfold overwrite
  rw [dite_eq_right hi]

/-- Putting back the original coordinates. -/
theorem overwrite_overwrite_restrict {e : κ → ι} (he : Function.Injective e) (ω : ∀ i, α i)
    (y : ∀ k, α (e k)) : overwrite e (overwrite e ω y) (fun k => ω (e k)) = ω := by
  funext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    exact overwrite_apply he _ _ k
  · rw [overwrite_of_not _ _ h, overwrite_of_not _ _ h]

/-- Exchange of the coordinates `e k` with an independent copy of them. -/
def swapBlock (e : κ → ι) (he : Function.Injective e) :
    ((∀ i, α i) × (∀ k, α (e k))) ≃ ((∀ i, α i) × (∀ k, α (e k))) where
  toFun z := (overwrite e z.1 z.2, fun k => z.1 (e k))
  invFun z := (overwrite e z.1 z.2, fun k => z.1 (e k))
  left_inv z := Prod.ext (overwrite_overwrite_restrict he z.1 z.2)
    (funext fun k => overwrite_apply he z.1 z.2 k)
  right_inv z := Prod.ext (overwrite_overwrite_restrict he z.1 z.2)
    (funext fun k => overwrite_apply he z.1 z.2 k)

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The product weight splits into the coordinates `e k` and the others. -/
theorem piW_split (μ : ∀ i, α i → ℝ) {e : κ → ι} (he : Function.Injective e) (ω : ∀ i, α i) :
    piW μ ω = (∏ k, μ (e k) (ω (e k))) * ∏ i ∈ (univ.image e)ᶜ, μ i (ω i) := by
  unfold piW
  rw [← Finset.prod_mul_prod_compl (univ.image e) fun i => μ i (ω i),
    Finset.prod_image fun a _ b _ h => he h]

theorem piW_overwrite_mul (μ : ∀ i, α i → ℝ) {e : κ → ι} (he : Function.Injective e)
    (ω : ∀ i, α i) (y : ∀ k, α (e k)) :
    piW μ (overwrite e ω y) * piW (fun k => μ (e k)) (fun k => ω (e k)) =
      piW μ ω * piW (fun k => μ (e k)) y := by
  rw [piW_split μ he (overwrite e ω y), piW_split μ he ω]
  have h1 : ∏ k, μ (e k) (overwrite e ω y (e k)) = ∏ k, μ (e k) (y k) :=
    prod_congr rfl fun k _ => by rw [overwrite_apply he]
  have h2 : ∏ i ∈ (univ.image e)ᶜ, μ i (overwrite e ω y i) = ∏ i ∈ (univ.image e)ᶜ, μ i (ω i) :=
    prod_congr rfl fun i hi => by
      have hnot : ¬∃ k, e k = i := by
        rintro ⟨k, rfl⟩
        exact (mem_compl.mp hi) (mem_image_of_mem e (mem_univ k))
      rw [overwrite_of_not ω y hnot]
  rw [h1, h2]
  simp only [piW]
  ring

variable [DecidableEq κ] [∀ i, Fintype (α i)]

/-- **Fubini for a set of coordinates of a product law.** Integrating `F` is
the same as first resampling the coordinates `e k` from the product of their
weights and then integrating. Only the product weight of the resampled
coordinates has to have total mass one. -/
theorem sum_piW_overwrite {μ : ∀ i, α i → ℝ} {e : κ → ι} (he : Function.Injective e)
    (hk : ∑ y : ∀ k, α (e k), piW (fun k => μ (e k)) y = 1) (F : (∀ i, α i) → ℝ) :
    ∑ ω, piW μ ω * F ω =
      ∑ ω, piW μ ω * ∑ y : ∀ k, α (e k), piW (fun k => μ (e k)) y * F (overwrite e ω y) := by
  let G : (∀ i, α i) × (∀ k, α (e k)) → ℝ := fun z =>
    piW μ z.1 * piW (fun k => μ (e k)) z.2 * F (overwrite e z.1 z.2)
  have h := (swapBlock (α := α) e he).sum_comp G
  have hG : ∀ (ω : ∀ i, α i) (y : ∀ k, α (e k)),
      G (swapBlock e he (ω, y)) = piW μ ω * piW (fun k => μ (e k)) y * F ω := by
    intro ω y
    change piW μ (overwrite e ω y) * piW (fun k => μ (e k)) (fun k => ω (e k)) *
      F (overwrite e (overwrite e ω y) (fun k => ω (e k))) = _
    rw [piW_overwrite_mul μ he, overwrite_overwrite_restrict he]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [hG] at h
  have h2 : ∑ ω : ∀ i, α i, ∑ y : ∀ k, α (e k), piW μ ω * piW (fun k => μ (e k)) y * F ω =
      ∑ ω, piW μ ω * F ω :=
    sum_congr rfl fun ω _ => by
      rw [← sum_mul, ← mul_sum, hk, mul_one]
  rw [← h2, h]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp only [G]; ring

/-- **Conditioning on a block.** Let `G` be an event that does not depend on
the coordinates `e k`. If for every `ω ∈ G` the probability of `Bad`, over
the coordinates `e k` with the other coordinates of `ω` kept fixed, is at most
`c`, then `P(G ∧ Bad) ≤ c`. -/
theorem prob_and_le_of_block {μ : ∀ i, α i → ℝ} (hμ : ∀ i, IsLaw (μ i)) {e : κ → ι}
    (he : Function.Injective e) (G Bad : (∀ i, α i) → Prop)
    (hG : ∀ (ω : ∀ i, α i) (y : ∀ k, α (e k)), G (overwrite e ω y) ↔ G ω) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω, G ω → prob (piW fun k => μ (e k)) (fun y => Bad (overwrite e ω y)) ≤ c) :
    prob (piW μ) (fun ω => G ω ∧ Bad ω) ≤ c := by
  have hκ : IsLaw (piW fun k => μ (e k)) := IsLaw.pi fun k => hμ (e k)
  have hΩ : IsLaw (piW μ) := IsLaw.pi hμ
  have hinner : ∀ ω : ∀ i, α i,
      ∑ y : ∀ k, α (e k), piW (fun k => μ (e k)) y *
        ind (G (overwrite e ω y) ∧ Bad (overwrite e ω y)) ≤ c := by
    intro ω
    by_cases hω : G ω
    · have hle : ∑ y : ∀ k, α (e k), piW (fun k => μ (e k)) y *
            ind (G (overwrite e ω y) ∧ Bad (overwrite e ω y)) ≤
          prob (piW fun k => μ (e k)) (fun y => Bad (overwrite e ω y)) :=
        sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (ind_mono fun h => h.2) (hκ.nonneg y)
      exact hle.trans (hc ω hω)
    · have hz : ∀ y : ∀ k, α (e k), piW (fun k => μ (e k)) y *
          ind (G (overwrite e ω y) ∧ Bad (overwrite e ω y)) = 0 := fun y => by
        rw [ind_of_not fun h => hω ((hG ω y).mp h.1), mul_zero]
      rw [sum_congr rfl fun y _ => hz y, sum_const_zero]
      exact hc0
  calc prob (piW μ) (fun ω => G ω ∧ Bad ω)
      = ∑ ω, piW μ ω * ∑ y : ∀ k, α (e k), piW (fun k => μ (e k)) y *
          ind (G (overwrite e ω y) ∧ Bad (overwrite e ω y)) :=
        sum_piW_overwrite he hκ.sum_one fun ω => ind (G ω ∧ Bad ω)
    _ ≤ ∑ ω, piW μ ω * c :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hinner ω) (hΩ.nonneg ω)
    _ = c := by rw [← sum_mul, hΩ.sum_one, one_mul]

end Overwrite

/-! ## A chain of conditional steps -/

/-- If `P(T₀ < v₀) ≤ e` and `P(v_j ≤ T_j ∧ T_{j+1} < v_{j+1}) ≤ e` for `j < q`,
then `P(T_j < v_j) ≤ (j+1) e` for `j ≤ q` (TeX 1516-1518). -/
theorem prob_chain_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (v : ℕ → Ω → ℝ)
    (T : ℕ → ℝ) {e : ℝ} (q : ℕ) (h0 : prob μ (fun ω => T 0 < v 0 ω) ≤ e)
    (hstep : ∀ j, j < q → prob μ (fun ω => v j ω ≤ T j ∧ T (j + 1) < v (j + 1) ω) ≤ e) :
    ∀ j, j ≤ q → prob μ (fun ω => T j < v j ω) ≤ ((j : ℝ) + 1) * e := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.cast_zero, zero_add, one_mul]
    exact h0
  | succ j ih =>
    intro hj
    have h1 := ih (Nat.le_of_succ_le hj)
    have h2 := hstep j hj
    calc prob μ (fun ω => T (j + 1) < v (j + 1) ω)
        ≤ prob μ (fun ω => T j < v j ω ∨ (v j ω ≤ T j ∧ T (j + 1) < v (j + 1) ω)) :=
          prob_mono hμ fun ω h => by
            rcases lt_or_ge (T j) (v j ω) with hlt | hle
            · exact Or.inl hlt
            · exact Or.inr ⟨hle, h⟩
      _ ≤ prob μ (fun ω => T j < v j ω) +
            prob μ (fun ω => v j ω ≤ T j ∧ T (j + 1) < v (j + 1) ω) := prob_or_le hμ _ _
      _ ≤ ((j : ℝ) + 1) * e + e := add_le_add h1 h2
      _ = (((j + 1 : ℕ) : ℝ) + 1) * e := by push_cast; ring

end

end Tikhomirov.Theorem42
