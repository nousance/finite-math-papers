module

public import Review.MarginGoodProof.Datum
public import Review.MarginGoodProof.Pieces

@[expose] public section

/-! # Tables that meet a collection of arrays and target lists -/

noncomputable section
namespace MarginSingle
open Finset MarginCost MarginGood
open scoped Classical

variable {M n r : ℕ}

/-- The line sums, for a table stored by columns. -/
def margins (a : ℕ) (col : Fin n → ℕ) (Z : Fin n → Fin M → Bool) : Prop :=
  (∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j

/-- Tables with an array and its list of images in 𝒟. -/
def cls {t : Fin r → ℕ} (a : ℕ) (col : Fin n → ℕ) (𝒟 : Finset ((Fin M → Grp t) × (Fin n → Grp t))) :
    Finset (Fin n → Fin M → Bool) :=
  {Z | margins a col Z ∧ ∃ q ∈ 𝒟, ∀ j, pick q.1 (Z j) = q.2 j}

lemma cls_bound {t : Fin r → ℕ} {a : ℕ} {col : Fin n → ℕ} (𝒟 : Finset ((Fin M → Grp t) × (Fin n → Grp t)))
    {w Λ : ℝ} (w0 : 0 ≤ w)
    (one : ∀ q ∈ 𝒟, gr t ^ n * (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} * w) ≤ Λ * gr t) :
    gr t ^ n * (#(cls a col 𝒟) * w) ≤ #𝒟 * (Λ * gr t) := by
  have sub : cls a col 𝒟 ⊆ 𝒟.biUnion fun q => {Z | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} := by
    intro Z hZ
    obtain ⟨-, h1, q, hq, h2⟩ := mem_filter.1 hZ
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
  have c : (#(cls a col 𝒟) : ℝ) ≤ ∑ q ∈ 𝒟, (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have g0 := gr_pos (t := t)
  calc _ ≤ gr t ^ n * ((∑ q ∈ 𝒟, (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} : ℝ)) * w) := by gcongr
    _ = ∑ q ∈ 𝒟, gr t ^ n * (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} * w) := by
        rw [sum_mul, mul_sum]
    _ ≤ ∑ _q ∈ 𝒟, Λ * gr t := sum_le_sum one
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The number of pairs whose array lies in a class. -/
lemma pairs_count {t : Fin r → ℕ} (𝒟 : Finset ((Fin M → Grp t) × (Fin n → Grp t))) (A : (Fin M → Grp t) → Prop)
    {C : ℝ} (C0 : 0 ≤ C) (hM : 2 ≤ M) (hn : M ≤ n) (cnt : (#{u : Fin M → Grp t | A u} : ℝ) ≤ C * gr t ^ (M - 2))
    (lists : ∀ u, (#{ω | (u, ω) ∈ 𝒟} : ℝ) ≤ n * gr t ^ (n - M + 1)) :
    (#{q ∈ 𝒟 | A q.1} : ℝ) ≤ C * n * gr t ^ (n - 1) := by
  have g0 := gr_pos (t := t)
  have h : #{q ∈ 𝒟 | A q.1} = ∑ u ∈ ({u | A u} : Finset (Fin M → Grp t)), #{q ∈ {q ∈ 𝒟 | A q.1} | q.1 = u} :=
    card_eq_sum_card_fiberwise fun q hq => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hq)).2⟩)
  have h2 : ∀ u, #{q ∈ {q ∈ 𝒟 | A q.1} | q.1 = u} ≤ #{ω | (u, ω) ∈ 𝒟} := by
    intro u
    apply card_le_card_of_injOn (fun q => q.2)
    · intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hq)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← h2]; exact (mem_filter.1 h1).1
    · intro q hq q' hq' e
      exact Prod.ext ((mem_filter.1 (mem_coe.1 hq)).2.trans (mem_filter.1 (mem_coe.1 hq')).2.symm) e
  rw [h]; push_cast
  calc _ ≤ ∑ _u ∈ ({u | A u} : Finset (Fin M → Grp t)), (n : ℝ) * gr t ^ (n - M + 1) :=
        sum_le_sum fun u _ => le_trans (Nat.cast_le.2 (h2 u)) (lists u)
    _ = #{u : Fin M → Grp t | A u} * ((n : ℝ) * gr t ^ (n - M + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C * gr t ^ (M - 2) * ((n : ℝ) * gr t ^ (n - M + 1)) := by gcongr
    _ = C * n * (gr t ^ (M - 2) * gr t ^ (n - M + 1)) := by ring
    _ = _ := by rw [← pow_add]; congr 2; omega

/-- The two ways to finish: an exceptional class, or the last collection. -/
lemma cls_small {t : Fin r → ℕ} {a : ℕ} {col : Fin n → ℕ} (𝒟 : Finset ((Fin M → Grp t) × (Fin n → Grp t)))
    {w Λ C : ℝ} (w0 : 0 ≤ w) (Λ0 : 0 ≤ Λ) (hn : 1 ≤ n)
    (one : ∀ q ∈ 𝒟, gr t ^ n * (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick q.1 (Z j) = q.2 j} * w) ≤ Λ * gr t)
    (cnt : (#𝒟 : ℝ) ≤ C * gr t ^ (n - 1)) : #(cls a col 𝒟) * w ≤ Λ * C := by
  have g0 := gr_pos (t := t)
  have h := cls_bound 𝒟 w0 one
  apply le_of_mul_le_mul_left (a := gr t ^ n) _ (by positivity)
  calc _ ≤ _ := h
    _ ≤ C * gr t ^ (n - 1) * (Λ * gr t) := by gcongr
    _ = Λ * C * (gr t ^ (n - 1) * gr t) := by ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hn]; ring

section
variable (p : ℝ) (E : (Fin M → Bool) → Prop) (β S : ℝ) (R I : Finset (Fin M)) (pat : Fin M → Fin 1 → ℕ)

/-- The tables for one layout. -/
def one (a : ℕ) (col : Fin n → ℕ) (W T : ℕ)
    (𝒟 : ∀ t : Fin 1 → ℕ, Finset ((Fin M → Grp t) × (Fin n → Grp t))) : Finset (Fin n → Fin M → Bool) :=
  {Z | margins a col Z ∧ ∃ V : Fin M → Fin 1 → OddQ, (∀ i ∈ R, ∀ l, V i l = (pat i l : OddQ)) ∧
    (∀ z : Fin 1 → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) ∧
    ∀ t : Fin 1 → ℕ, t 0 ≤ T → (arr t V, fun j => pick (arr t V) (Z j)) ∈ 𝒟 t}

/-- The walk through the precisions with a single relation. -/
theorem one_bound (a : ℕ) (col : Fin n → ℕ) (W T L : ℕ) (hL : 0 < L) (hT : L < T)
    (𝒟 : ∀ t : Fin 1 → ℕ, Finset ((Fin M → Grp t) × (Fin n → Grp t)))
    (start : ∀ V : Fin M → Fin 1 → OddQ,
      (∀ z : Fin 1 → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) →
      Separated I S (arr (fun _ => L) V) ∧ Good p E β (arr (fun _ => L) V))
    {w B1 B2 : ℝ} (w0 : 0 ≤ w) (B0 : 0 ≤ B1)
    (b1 : ∀ t : Fin 1 → ℕ, L ≤ t 0 → t 0 < T → ∀ j,
      #(cls a col {q ∈ 𝒟 t | Case1 p E β S R I pat t j q.1}) * w ≤ B1)
    (b2 : #(cls a col {q ∈ 𝒟 (fun _ => T) | Case2 p E β S R pat (I := I) (fun _ => T) q.1}) * w ≤ B2)
    (b3 : ∀ t : Fin 1 → ℕ, L ≤ t 0 → t 0 < T →
      #(cls a col {q ∈ 𝒟 t | Case3 p E β S R I pat t q.1}) * w ≤ B1) :
    #(one R I pat a col W T 𝒟) * w ≤ T * (2 * B1) + B2 := by
  let Ts : Finset (Fin 1 → ℕ) := (Fintype.piFinset fun _ => range T).filter fun t => L ≤ t 0
  let C1 : (Fin 1 → ℕ) → Finset (Fin n → Fin M → Bool) := fun t => cls a col {q ∈ 𝒟 t | Case1 p E β S R I pat t 0 q.1}
  let C3 : (Fin 1 → ℕ) → Finset (Fin n → Fin M → Bool) := fun t => cls a col {q ∈ 𝒟 t | Case3 p E β S R I pat t q.1}
  let C2 := cls a col {q ∈ 𝒟 (fun _ => T) | Case2 p E β S R I pat (fun _ => T) q.1}
  have memT : ∀ t : Fin 1 → ℕ, L ≤ t 0 → t 0 < T → t ∈ Ts := by
    intro t h1 h2
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun l => ?_, h1⟩
    rw [Subsingleton.elim l 0]; exact mem_range.2 h2
  have sub : one R I pat a col W T 𝒟 ⊆ (Ts.biUnion fun t => C1 t ∪ C3 t) ∪ C2 := by
    intro Z hZ
    obtain ⟨-, hm, V, vR, both, hD⟩ := mem_filter.1 hZ
    obtain ⟨s0, g0⟩ := start V both
    have fixed : ∀ (t : Fin 1 → ℕ), ∀ i ∈ R, arr t V i = pt t pat i := by
      intro t i hi; funext l; simp [arr, pt, vR i hi]
    have inC : ∀ (t : Fin 1 → ℕ), t 0 ≤ T → ∀ (A : (Fin M → Grp t) → Prop), A (arr t V) →
        Z ∈ cls a col {q ∈ 𝒟 t | A q.1} := fun t ht A h =>
      mem_filter.2 ⟨mem_univ _, hm, _, mem_filter.2 ⟨hD t ht, h⟩, fun _ => rfl⟩
    rcases climb (fun t => Separated I S (arr t V)) (fun t => Good p E β (arr t V))
      L T s0 g0 (by simpa using hT) with ⟨t, j, low, sp, gd, sp', gd', hT⟩ | ⟨t, low, sp, gd, hT⟩ | ⟨t, low, sp, gd, hT, rej⟩
    · rw [Fin.sum_univ_one] at hT
      refine mem_union_left _ (mem_biUnion.2 ⟨t, memT t (low 0) hT, mem_union_left _ ?_⟩)
      have : j = 0 := Subsingleton.elim _ _
      subst this
      exact inC t hT.le _ ⟨⟨sp, gd⟩, arr (nxt t 0) V, ⟨fixed _, sp', gd'⟩, (lower_arr t 0 _).symm⟩
    · rw [Fin.sum_univ_one] at hT
      have e : t = fun _ => T := by funext l; rw [Subsingleton.elim l 0]; exact hT
      subst e
      exact mem_union_right _ (inC _ le_rfl _ ⟨⟨sp, gd⟩, fixed _⟩)
    · rw [Fin.sum_univ_one] at hT
      refine mem_union_left _ (mem_biUnion.2 ⟨t, memT t (low 0) hT, mem_union_right _ ?_⟩)
      exact inC t hT.le _ ⟨⟨sp, gd⟩, fixed _, fun j => rejected hL low _ sp j (rej j)⟩
  have cT : (#Ts : ℝ) ≤ T := by
    have : #Ts ≤ T := (card_filter_le _ _).trans (by rw [Fintype.card_piFinset]; simp)
    exact_mod_cast this
  have c : (#(one R I pat a col W T 𝒟) : ℝ) ≤ ∑ t ∈ Ts, ((#(C1 t) : ℝ) + #(C3 t)) + #C2 := by
    have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans
      (sum_le_sum fun t _ => card_union_le (C1 t) (C3 t))) _))
    exact_mod_cast this
  calc _ ≤ (∑ t ∈ Ts, ((#(C1 t) : ℝ) + #(C3 t)) + #C2) * w := by gcongr
    _ = ∑ t ∈ Ts, (#(C1 t) * w + #(C3 t) * w) + #C2 * w := by rw [add_mul, sum_mul]; simp only [add_mul]
    _ ≤ ∑ _t ∈ Ts, (B1 + B1) + B2 := by
        refine add_le_add (sum_le_sum fun t ht => ?_) b2
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        have h3 := mem_range.1 (Fintype.mem_piFinset.1 h1 0)
        exact add_le_add (b1 t h2 h3 0) (b3 t h2 h3)
    _ = #Ts * (2 * B1) + B2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr
end

end MarginSingle
