module

public import Review.CubeSectionLanguageProof.NecessaryFormula
public import Review.CubeSectionLanguageProof.NecessaryDecode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Theorem 11.5: the count of the counts

The formulas of Step 3 for `ν^h` vectors `m`. The assignments `γ` of `B` with three elements contribute equal
numbers `2^e₀ ∏ (2^(m_l) + 1)`, the others zero or a power of two. For fixed values of the others, different
vectors give different counts by Step 4. So there are at least `ν^h / (k + b + 2)^(2^b)` counts, all
between `2^k` and `2^(k+b)`. With `h = 2^b + D` and `ν` of order `k` this exceeds a multiple of `k^D`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset Filter
open scoped Classical

/-! ## Zero or a power of two -/

/-- Zero or a power of two. -/
def ZP (n : ℕ) : Prop := n = 0 ∨ ∃ e, n = 2^e

theorem ZP.mul {a b : ℕ} (ha : ZP a) (hb : ZP b) : ZP (a * b) := by
  rcases ha with rfl | ⟨e, rfl⟩
  · left; simp
  rcases hb with rfl | ⟨f, rfl⟩
  · left; simp
  · exact Or.inr ⟨e + f, (pow_add 2 e f).symm⟩

theorem ZP.prod {ι : Type} {T : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ T, ZP (f i)) : ZP (∏ i ∈ T, f i) :=
  Finset.prod_induction _ ZP (fun _ _ => ZP.mul) (Or.inr ⟨0, rfl⟩) h

theorem ZP.factor {a b m : ℕ} (hm : 1 ≤ m) (ha : ZP a) (hb : ZP b) (h : a ≠ 0 → b ≠ 0 → a = b) :
    ZP (a^m + b^m) := by
  rcases ha with rfl | ⟨e, rfl⟩
  · rw [zero_pow (by omega), zero_add]
    rcases hb with rfl | ⟨f, rfl⟩
    · left; exact zero_pow (by omega)
    · exact Or.inr ⟨f * m, (pow_mul 2 f m).symm⟩
  · rcases hb with rfl | ⟨f, rfl⟩
    · rw [zero_pow (by omega), add_zero]
      exact Or.inr ⟨e * m, (pow_mul 2 e m).symm⟩
    · rw [← h (by positivity) (by positivity)]
      exact Or.inr ⟨e * m + 1, by rw [pow_succ, pow_mul]; ring⟩

/-- Two numbers that are zero or powers of two with sum three are one and two. -/
theorem ZP.three {a b m : ℕ} (ha : ZP a) (hb : ZP b) (h : a + b = 3) : a^m + b^m = 2^m + 1 := by
  have h3 : ¬ ZP 3 := by
    rintro (h | ⟨e, he⟩)
    · omega
    · rcases e with _ | _ | e
      · simp at he
      · simp at he
      · have : 2^(e+2) = 4 * 2^e := by ring
        omega
  have : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by
    have ha3 : a ≠ 3 := fun h => h3 (h ▸ ha)
    have hb3 : b ≠ 3 := fun h => h3 (h ▸ hb)
    omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_pow, add_comm]
  · rw [one_pow]

/-! ## Assignments of `B` -/

variable {s : ℕ}

theorem cyl_congr {Y : Type} {E : Finset Y} {γ γ' : Y → ZMod 2} (h : ∀ i ∈ E, γ i = γ' i) :
    cyl E γ = cyl E γ' := by
  ext x
  exact forall₂_congr fun i hi => by rw [h i hi]

theorem parts_ext (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (j : Fin s) (γ : Fin s → ZMod 2)
    (v : ZMod 2) : parts Q B j (ext B fun i => γ i.1) v = parts Q B j γ v := by
  unfold parts
  rw [cyl_congr]
  intro i hi
  by_cases hij : i = j
  · subst hij; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    have hb := (mem_insert.1 hi).resolve_left hij
    simp only [ext, dite_eq_left hb]

theorem parts_full {Q : Set (Fin s → ZMod 2)} {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B)
    {γ : Fin s → ZMod 2} (h : cyl B γ ⊆ Q) (v : ZMod 2) : parts Q B j γ v = 2^(s - #B - 1) := by
  unfold parts
  rw [Set.inter_eq_right.2 ((cyl_insert_sub hj γ v).trans h), ncard_cyl, Fintype.card_fin,
    card_insert_of_notMem hj, Nat.sub_add_eq]

/-! ## The vectors `m` -/

/-- The vector with `m_l = l ν + n_l + 1`, for `l` counted from zero. -/
def vec {h ν : ℕ} (n : Fin h → Fin ν) (l : Fin h) : ℕ := l * ν + n l + 1

theorem vec_strictMono {h ν : ℕ} (n : Fin h → Fin ν) : StrictMono (vec n) := by
  intro l l' hl
  have h1 : (l:ℕ) + 1 ≤ l' := hl
  have h2 := Nat.mul_le_mul_right ν h1
  rw [add_mul, one_mul] at h2
  have := (n l).2
  unfold vec
  omega

theorem vec_injective {h ν : ℕ} : Function.Injective (vec : (Fin h → Fin ν) → Fin h → ℕ) := by
  intro n n' hn
  funext l
  have := congrFun hn l
  unfold vec at this
  exact Fin.ext (by omega)

theorem sum_vec_le {h ν : ℕ} (n : Fin h → Fin ν) : ∑ l, vec n l ≤ h * (h * ν) := by
  calc ∑ l, vec n l ≤ ∑ _l : Fin h, h * ν := by
        refine sum_le_sum fun l _ => ?_
        have h1 : (l:ℕ) + 1 ≤ h := l.2
        have h2 := Nat.mul_le_mul_right ν h1
        rw [add_mul, one_mul] at h2
        have := (n l).2
        unfold vec
        omega
    _ = h * (h * ν) := by simp

/-! ## The pigeonhole -/

/-- At least `ν^h / (k + b + 2)^(2^b)` counts in `[2^k, 2^(k+b)]`, with `σ + 1` free coordinates. -/
theorem pigeonhole {L : Set Relation} {R : Relation} (hR : R ∈ L) {p : Fin R.arity → Fin s}
    {B : Finset (Fin s)} {j : Fin s} (hj : j ∉ B)
    (hfull : ∃ γ, cyl B γ ⊆ minor R p)
    (hthree : ∃ γ, parts (minor R p) B j γ 0 + parts (minor R p) B j γ 1 = 3)
    (hZ : ∀ γ v, ZP (parts (minor R p) B j γ v))
    (hrest : ∀ γ, parts (minor R p) B j γ 0 + parts (minor R p) B j γ 1 = 3 ∨
        (parts (minor R p) B j γ 0 ≠ 0 → parts (minor R p) B j γ 1 ≠ 0 →
          parts (minor R p) B j γ 0 = parts (minor R p) B j γ 1))
    {k h ν : ℕ} (hk : h + h * (h * ν) * (s - #B - 1) ≤ k) :
    ν^h ≤ (counts L (k + #B) ∩ Set.Icc (2^k) (2^(k + #B))).ncard * (k + #B + 2)^(2^#B) := by
  set σ := s - #B - 1 with hσ
  set d : (B → ZMod 2) → ZMod 2 → ℕ := fun γ v => parts (minor R p) B j (ext B γ) v with hd
  -- the parameters of a vector `n`
  let e₀ : (Fin h → Fin ν) → ℕ := fun n => k - h - (∑ l, vec n l) * σ
  have hk' : ∀ n : Fin h → Fin ν, h + ((∑ l, vec n l) * σ + e₀ n) = k := by
    intro n
    have := Nat.mul_le_mul_right σ (sum_vec_le n)
    simp only [e₀]
    omega
  let c : (Fin h → Fin ν) → (B → ZMod 2) → ℕ := fun n γ =>
    2^(e₀ n) * ∏ l, (d γ 0^(vec n l) + d γ 1^(vec n l))
  let C : (Fin h → Fin ν) → ℕ := fun n => ∑ γ, c n γ
  have hC : ∀ n, C n ∈ counts L (k + #B) := by
    intro n
    have := formula_count hR p hj (vec n) (e₀ n)
    rwa [← hσ, hk' n, add_comm] at this
  have hCle : ∀ n, C n ≤ 2^(k + #B) := fun n => count_le (hC n)
  have hCge : ∀ n, 2^k ≤ C n := by
    intro n
    obtain ⟨γ₀, h₀⟩ := hfull
    refine le_trans (le_of_eq ?_) (single_le_sum (f := c n) (fun _ _ => Nat.zero_le _)
      (mem_univ (fun i : B => γ₀ i.1)))
    have h1 : ∀ v, d (fun i : B => γ₀ i.1) v = 2^σ := fun v => by
      simp only [hd]; rw [parts_ext, parts_full hj h₀]
    have h2 : ∀ l, (2^σ)^(vec n l) + (2^σ)^(vec n l) = 2 * 2^(vec n l * σ) := by
      intro l; rw [← pow_mul, mul_comm σ]; ring
    simp only [c, h1, h2]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← sum_mul,
      ← pow_add, ← pow_add]
    congr 1
    have := hk' n
    omega
  -- the assignments with three elements, and the others
  let T : Finset (B → ZMod 2) := {γ | d γ 0 + d γ 1 = 3}
  let g : (Fin h → Fin ν) → ℕ := fun n => 2^(e₀ n) * ∏ l, (2^(vec n l) + 1)
  let D : (Fin h → Fin ν) → (B → ZMod 2) → ℕ := fun n γ => if γ ∈ T then 0 else c n γ
  have hT : 0 < #T := by
    obtain ⟨γ, hγ⟩ := hthree
    refine card_pos.2 ⟨fun i => γ i.1, ?_⟩
    simp only [T, mem_filter, mem_univ, true_and, hd]
    rw [parts_ext, parts_ext]; exact hγ
  have hcT : ∀ n, ∀ γ ∈ T, c n γ = g n := by
    intro n γ hγ
    have h3 : d γ 0 + d γ 1 = 3 := (mem_filter.1 hγ).2
    simp only [c, g]
    congr 1
    exact prod_congr rfl fun l _ => ZP.three (hZ _ _) (hZ _ _) h3
  have hsum : ∀ n, C n = #T * g n + ∑ γ, D n γ := by
    intro n
    have h1 : ∀ γ, c n γ = (if γ ∈ T then g n else 0) + D n γ := by
      intro γ
      by_cases hγ : γ ∈ T
      · simp only [D, ite_eq_left hγ, add_zero]; exact hcT n γ hγ
      · simp only [D, ite_eq_right hγ, zero_add]
    simp only [C]
    rw [sum_congr rfl fun γ _ => h1 γ, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    congr 3
    ext γ; simp
  let P : Finset ℕ := insert 0 ((range (k + #B + 1)).image (2 ^ ·))
  have hP : #P ≤ k + #B + 2 := by
    refine (card_insert_le _ _).trans ?_
    have := card_image_le (s := range (k + #B + 1)) (f := fun i => 2 ^ i)
    rw [card_range] at this
    omega
  have hDP : ∀ n γ, D n γ ∈ P := by
    intro n γ
    by_cases hγ : γ ∈ T
    · simp only [D, ite_eq_left hγ, P, mem_insert, true_or]
    · simp only [D, ite_eq_right hγ]
      have hz : ZP (c n γ) := by
        refine ZP.mul (Or.inr ⟨_, rfl⟩) (ZP.prod fun l _ => ?_)
        refine ZP.factor (by unfold vec; omega) (hZ _ _) (hZ _ _) ?_
        refine (hrest (ext B γ)).resolve_left fun h => hγ ?_
        simp only [T, mem_filter, mem_univ, true_and]; exact h
      rcases hz with h0 | ⟨f, hf⟩
      · rw [h0]; exact mem_insert_self _ _
      · rw [hf]
        refine mem_insert_of_mem (mem_image.2 ⟨f, mem_range.2 ?_, rfl⟩)
        have h1 : c n γ ≤ C n := single_le_sum (f := c n) (fun _ _ => Nat.zero_le _) (mem_univ γ)
        have h2 : 2^f ≤ 2^(k + #B) := hf ▸ h1.trans (hCle n)
        have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
        omega
  set N := counts L (k + #B) ∩ Set.Icc (2^k) (2^(k + #B)) with hN
  have hNf : N.Finite := (counts_finite L _).subset Set.inter_subset_left
  have hinj : Function.Injective fun n : Fin h → Fin ν => (C n, D n) := by
    intro n n' hn
    have h1 : C n = C n' := congrArg Prod.fst hn
    have h2 : D n = D n' := congrArg Prod.snd hn
    rw [hsum, hsum, h2] at h1
    have h3 : g n = g n' := Nat.eq_of_mul_eq_mul_left hT (Nat.add_right_cancel h1)
    exact vec_injective (decode (vec_strictMono n) (vec_strictMono n')
      (fun l => by unfold vec; omega) (fun l => by unfold vec; omega) h3).2
  calc ν^h = #(univ : Finset (Fin h → Fin ν)) := by simp
    _ ≤ #(hNf.toFinset ×ˢ Fintype.piFinset fun _ : B → ZMod 2 => P) := by
        refine card_le_card_of_injOn _ (fun n _ => ?_) hinj.injOn
        simp only [coe_product, Set.mem_prod, mem_coe, Set.Finite.mem_toFinset, Fintype.mem_piFinset]
        exact ⟨⟨hC n, hCge n, hCle n⟩, hDP n⟩
    _ = N.ncard * #P^(2^#B) := by
        rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_coe, Set.ncard_eq_toFinset_card _ hNf]
    _ ≤ N.ncard * (k + #B + 2)^(2^#B) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _)

/-! ## The asymptotics -/

/-- From `ν^h ≤ N(k) (k + b + 2)^E` for all `ν` with `h + h² ν σ ≤ k`, with `h = E + D`: `N(k) ≥ c k^D`. -/
theorem asymptotics (N : ℕ → ℕ) (b E σ : ℕ) (hE : 1 ≤ E) (hσ : 1 ≤ σ) (D : ℕ)
    (hN : ∀ k ν, (E + D) + (E + D) * ((E + D) * ν) * σ ≤ k → ν^(E + D) ≤ N k * (k + b + 2)^E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * k^D ≤ N k := by
  set h := E + D with hh
  set M := 2 * (h * h * σ) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨1 / ((2 * M)^h * 2^E), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M), eventually_ge_atTop (2 * h), eventually_ge_atTop (b + 2)]
    with k h1 h2 h3
  have hk0 : 0 < k := by omega
  have hν := hN k (k / M) (by
    have a := Nat.div_mul_le_self k M
    have e : h * (h * (k / M)) * σ * 2 = k / M * M := by rw [hM]; ring
    omega)
  -- `k / M ≥ k / (2 M)` as a real number
  have hq : (k:ℝ) / (2 * M) ≤ (k / M : ℕ) := by
    have a : k < k / M * M + M := by
      have := Nat.div_add_mod k M
      have := Nat.mod_lt k hM0
      rw [mul_comm]; omega
    have b' : k ≤ k / M * (2 * M) := by
      have : k / M * (2 * M) = 2 * (k / M * M) := by ring
      omega
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast b'
  have hν' : ((k / M : ℕ) : ℝ)^h ≤ N k * (2 * k)^E := by
    have a : (k / M)^h ≤ N k * (2 * k)^E :=
      hν.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    exact_mod_cast a
  have hk : (0:ℝ) < k := by exact_mod_cast hk0
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  have h4 : ((k:ℝ) / (2 * M))^h ≤ N k * (2 * k)^E :=
    (pow_le_pow_left₀ (by positivity) hq h).trans hν'
  rw [div_pow, div_le_iff₀ (by positivity)] at h4
  have h5 : (k:ℝ)^D * k^E ≤ N k * ((2 * M)^h * 2^E) * k^E := by
    calc (k:ℝ)^D * k^E = k^h := by rw [hh, pow_add]; ring
      _ ≤ N k * (2 * k)^E * (2 * M)^h := h4
      _ = N k * ((2 * M)^h * 2^E) * k^E := by rw [mul_pow]; ring
  have h6 := le_of_mul_le_mul_right h5 (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact h6

/-- Theorem 11.5 in the form of the statement. -/
theorem necessary_proof (L : Set Relation) (h : ¬ CA L) :
    ∃ b, 1 ≤ b ∧ (∀ r, (∀ R ∈ L, R.arity ≤ r) → b ≤ r - 2) ∧
      ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ k in atTop, c * k^D ≤ (counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  obtain ⟨R, hR, s, p, B, j, hp, hj, hB, h2, hfull, hthree, hZ, hrest⟩ := exists_choice h
  refine ⟨#B, card_pos.2 hB, fun r hr => ?_, fun D => ?_⟩
  · have h1 : s ≤ R.arity := by simpa using Fintype.card_le_of_surjective p hp
    have h3 := hr R hR
    omega
  · exact asymptotics (fun k => (counts L (k + #B) ∩ Set.Icc (2^k) (2^(k + #B))).ncard) #B (2^#B)
      (s - #B - 1) Nat.one_le_two_pow (by omega) D
      fun k ν hk => pigeonhole hR hj hfull hthree hZ hrest hk

end FiniteMath.Verification.CubeSectionLanguages.Lang
