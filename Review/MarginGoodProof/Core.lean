module

public import Review.MarginGoodProof.Union
public import Review.MarginGoodProof.TestCount
public import Review.MarginGoodProof.Profile

@[expose] public section

/-! # The three cases of Section 7 for one choice of data and layout -/

noncomputable section
namespace MarginGood
open Finset MarginCost MarginLowRank
open scoped Classical

variable {m n k₁ r M : ℕ} {a c : ℕ}

lemma gr_pow (t : Fin r → ℕ) : gr t = 2 ^ ∑ l, t l := by
  unfold gr
  rw [Fintype.card_pi]
  have : ∀ l, Fintype.card (ZMod (2 ^ t l)) = 2 ^ t l := fun l => ZMod.card _
  simp only [this, prod_pow_eq_pow_sum]
  push_cast; rfl

/-- The prescribed rows at one precision. -/
def pt (t : Fin r → ℕ) (pat : Fin M → Fin r → ℕ) (i : Fin M) : Grp t := fun l => (pat i l : ZMod (2 ^ t l))

/-- Reduction of an array to a lower precision. -/
def lower {t t' : Fin r → ℕ} (u : Fin M → Grp t') (i : Fin M) : Grp t := fun l => ZMod.cast (u i l)

/-- The next profile. -/
def nxt (t : Fin r → ℕ) (j : Fin r) : Fin r → ℕ := Function.update t j (t j + 1)

lemma le_nxt (t : Fin r → ℕ) (j l : Fin r) : t l ≤ nxt t j l := by
  unfold nxt; rw [Function.update_apply]; split_ifs with h
  · rw [h]; omega
  · exact le_rfl

lemma sum_nxt (t : Fin r → ℕ) (j : Fin r) : ∑ l, nxt t j l = ∑ l, t l + 1 := by
  unfold nxt
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ t (mem_univ j), Function.update_self]
  have : ∑ x ∈ univ.erase j, Function.update t j (t j + 1) x = ∑ x ∈ univ.erase j, t x :=
    sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
  omega

lemma lower_arr (t : Fin r → ℕ) (j : Fin r) (V : Fin M → Fin r → OddQ) : lower (arr (nxt t j) V) = arr t V := by
  funext i l
  have h := red_cast (le_nxt t j l) (V i l)
  rw [ZMod.castHom_apply] at h
  exact h

section
variable (p : ℝ) (E : (Fin M → Bool) → Prop) (β S : ℝ) (R I : Finset (Fin M)) (pat : Fin M → Fin r → ℕ)

/-- Case 1: the array is separated and good, one more digit gives a separated array that is not good. -/
def Case1 (t : Fin r → ℕ) (j : Fin r) (u : Fin M → Grp t) : Prop :=
  (Separated I S u ∧ Good p E β u) ∧ ∃ u' : Fin M → Grp (nxt t j),
    ((∀ i ∈ R, u' i = pt _ pat i) ∧ Separated I S u' ∧ ¬ Good p E β u') ∧ u = lower u'

def Case2 (t : Fin r → ℕ) (u : Fin M → Grp t) : Prop :=
  (Separated I S u ∧ Good p E β u) ∧ ∀ i ∈ R, u i = pt _ pat i

def Case3 (t : Fin r → ℕ) (u : Fin M → Grp t) : Prop :=
  (Separated I S u ∧ Good p E β u) ∧ (∀ i ∈ R, u i = pt _ pat i) ∧ FailsAll I (4 * S) u

lemma case1_count (t : Fin r → ℕ) (j : Fin r) :
    #{u : Fin M → Grp t | Case1 p E β S R I pat t j u} ≤
      #{u : Fin M → Grp (nxt t j) | (∀ i ∈ R, u i = pt _ pat i) ∧ Separated I S u ∧ ¬ Good p E β u} := by
  refine (card_le_card (t := image (lower (t := t)) ({u : Fin M → Grp (nxt t j) | (∀ i ∈ R, u i = pt _ pat i) ∧ Separated I S u ∧ ¬ Good p E β u} : Finset _)) ?_).trans card_image_le
  intro u hu
  obtain ⟨-, -, u', h1, h2⟩ := mem_filter.1 hu
  exact mem_image.2 ⟨u', mem_filter.2 ⟨mem_univ _, h1⟩, h2.symm⟩

/-- The tables for one choice of data and one layout. -/
def datum (n a c : ℕ) {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (σ : Fin M ≃ {i // i ∉ U})
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) (W : ℕ) : Finset (Fin m → Fin n → Bool) :=
  {X | Reg a c X ∧ (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
    ∃ V : Fin m → Fin r → OddQ, (∀ b l, V (P b) l = 0) ∧ (∀ i ∈ R, ∀ l, V (σ i) l = (pat i l : OddQ)) ∧
      (∀ l, ∃ q, ∀ j, ∑ i, (if X i j then V i l else 0) = q) ∧
      ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V (σ i) l) * z l = u}}

/-- Every table of the datum falls under one of the three cases, and each case is small. -/
theorem datum_bound {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (σ : Fin M ≃ {i // i ∉ U})
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) (W L D : ℕ) (hL : 0 < L) (hD : r * L < D)
    (start : ∀ V : Fin M → Fin r → OddQ,
      (∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) →
      Separated I S (arr (fun _ => L) V) ∧ Good p E β (arr (fun _ => L) V))
    {B : ℝ} (B0 : 0 ≤ B)
    (b1 : ∀ t : Fin r → ℕ, (∀ l, L ≤ t l) → ∑ l, t l < D → ∀ j,
      (#(inClass (n := n) a c P σ w q (Case1 p E β S R I pat t j)) : ℝ) ≤ B)
    (b2 : ∀ t : Fin r → ℕ, (∀ l, L ≤ t l) → ∑ l, t l = D →
      (#(inClass (n := n) a c P σ w q (Case2 p E β S R I pat t)) : ℝ) ≤ B)
    (b3 : ∀ t : Fin r → ℕ, (∀ l, L ≤ t l) → ∑ l, t l < D →
      (#(inClass (n := n) a c P σ w q (Case3 p E β S R I pat t)) : ℝ) ≤ B) :
    (#(datum (r := r) R I pat n a c P σ w q W) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ r * ((r + 2) * B) := by
  let Ts : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => range (D + 1)
  let C1 : (Fin r → ℕ) → Fin r → Finset (Fin m → Fin n → Bool) := fun t j =>
    if (∀ l, L ≤ t l) ∧ ∑ l, t l < D then inClass (n := n) a c P σ w q (Case1 p E β S R I pat t j) else ∅
  let C2 : (Fin r → ℕ) → Finset (Fin m → Fin n → Bool) := fun t =>
    if (∀ l, L ≤ t l) ∧ ∑ l, t l = D then inClass (n := n) a c P σ w q (Case2 p E β S R I pat t) else ∅
  let C3 : (Fin r → ℕ) → Finset (Fin m → Fin n → Bool) := fun t =>
    if (∀ l, L ≤ t l) ∧ ∑ l, t l < D then inClass (n := n) a c P σ w q (Case3 p E β S R I pat t) else ∅
  have sub : datum (r := r) R I pat n a c P σ w q W ⊆
      Ts.biUnion fun t => (univ.biUnion (C1 t)) ∪ (C2 t ∪ C3 t) := by
    intro X hX
    obtain ⟨-, reg, sh, V, v0, vR, vc, both⟩ := mem_filter.1 hX
    obtain ⟨s0, g0⟩ := start (fun i => V (σ i)) both
    have memT : ∀ t : Fin r → ℕ, ∑ l, t l ≤ D → t ∈ Ts := by
      intro t ht
      rw [Fintype.mem_piFinset]; intro l
      have := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ l)
      rw [mem_range]; omega
    have vP : ∀ (t : Fin r → ℕ) b, arr t V (P b) = 0 := by
      intro t b; funext l; simp [arr, v0]
    have fixed : ∀ (t : Fin r → ℕ), ∀ i ∈ R, arr t V (σ i) = pt t pat i := by
      intro t i hi; funext l; simp [arr, pt, vR i hi]
    have inC : ∀ (t : Fin r → ℕ) (A : (Fin M → Grp t) → Prop), A (arr t fun i => V (σ i)) →
        X ∈ inClass (n := n) a c P σ w q A := fun t A h =>
      mem_filter.2 ⟨mem_univ _, reg, sh, arr t V, vP t, h, arr_constant t V X vc⟩
    rcases climb (fun t => Separated I S (arr t fun i => V (σ i))) (fun t => Good p E β (arr t fun i => V (σ i)))
      L D s0 g0 hD with ⟨t, j, low, sp, gd, sp', gd', hT⟩ | ⟨t, low, sp, gd, hT⟩ | ⟨t, low, sp, gd, hT, rej⟩
    · refine mem_biUnion.2 ⟨t, memT t hT.le, mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩)⟩
      simp only [C1]; rw [ite_eq_left ⟨low, hT⟩]
      exact inC t _ ⟨⟨sp, gd⟩, arr (nxt t j) (fun i => V (σ i)), ⟨fixed _, sp', gd'⟩, (lower_arr t j _).symm⟩
    · refine mem_biUnion.2 ⟨t, memT t hT.le, mem_union_right _ (mem_union_left _ ?_)⟩
      simp only [C2]; rw [ite_eq_left ⟨low, hT⟩]
      exact inC t _ ⟨⟨sp, gd⟩, fixed _⟩
    · refine mem_biUnion.2 ⟨t, memT t hT.le, mem_union_right _ (mem_union_right _ ?_)⟩
      simp only [C3]; rw [ite_eq_left ⟨low, hT⟩]
      exact inC t _ ⟨⟨sp, gd⟩, fixed _, fun j => rejected hL low _ sp j (rej j)⟩
  have c1 : ∀ t j, (#(C1 t j) : ℝ) ≤ B := by
    intro t j; simp only [C1]; split_ifs with h
    · exact b1 t h.1 h.2 j
    · simpa using B0
  have c2 : ∀ t, (#(C2 t) : ℝ) ≤ B := by
    intro t; simp only [C2]; split_ifs with h
    · exact b2 t h.1 h.2
    · simpa using B0
  have c3 : ∀ t, (#(C3 t) : ℝ) ≤ B := by
    intro t; simp only [C3]; split_ifs with h
    · exact b3 t h.1 h.2
    · simpa using B0
  have cT : (#Ts : ℝ) = ((D + 1 : ℕ) : ℝ) ^ r := by
    rw [Fintype.card_piFinset]; simp
  calc _ ≤ ∑ t ∈ Ts, (#((univ.biUnion (C1 t)) ∪ (C2 t ∪ C3 t)) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _t ∈ Ts, ((r : ℝ) + 2) * B := by
        apply sum_le_sum; intro t _
        have h1 : (#(univ.biUnion (C1 t)) : ℝ) ≤ r * B := by
          calc _ ≤ ∑ j, (#(C1 t j) : ℝ) := by exact_mod_cast card_biUnion_le
            _ ≤ ∑ _j : Fin r, B := sum_le_sum fun j _ => c1 t j
            _ = _ := by simp
        have h2 : (#((univ.biUnion (C1 t)) ∪ (C2 t ∪ C3 t)) : ℝ) ≤ #(univ.biUnion (C1 t)) + (#(C2 t) + #(C3 t)) := by
          exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
        have := c2 t
        have := c3 t
        linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul, cT]
end

/-- One class of arrays, with the count of arrays relative to all of them. -/
theorem case_bound {t : Fin r → ℕ} {k : ℕ} (hn : m ≤ n) (n0 : 0 < n) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U)
    (σ : Fin M ≃ {i // i ∉ U}) (hk : k₁ + r = k) (hm : M + #U = m) (hU : k₁ ≤ #U) (hM : r + 1 ≤ M)
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2)
    {Z : ℝ} (Z0 : 0 ≤ Z) (A : (Fin M → Grp t) → Prop)
    (one : ∀ (v : Fin m → Grp t) d, (∀ b, v (P b) = 0) → (A fun i => v (σ i)) →
      gr t ^ n * (#(oneSystem (n := n) a c w q v d) : ℝ) ≤ Z * gr t)
    {C : ℝ} (cnt : (#{u : Fin M → Grp t | A u} : ℝ) ≤ C * gr t ^ (M - (r + 1))) :
    (#(inClass (n := n) a c P σ w q A) : ℝ) ≤ Z * n ^ r * C / gr t ^ (n - m + k) := by
  have g0 := gr_pos (t := t)
  have h := class_bound n0 U P hP σ w q Z0 A one
  rw [le_div_iff₀ (by positivity)]
  have e : gr t ^ n = gr t ^ (n - m + k) * gr t ^ (m - k) := by rw [← pow_add]; congr 1; omega
  have e' : gr t ^ (m - k) = gr t * (gr t ^ (M - (r + 1)) * gr t ^ (#U - k₁)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  apply le_of_mul_le_mul_right (a := gr t ^ (m - k)) _ (by positivity)
  calc _ = gr t ^ n * (#(inClass (n := n) a c P σ w q A) : ℝ) := by rw [e]; ring
    _ ≤ _ := h
    _ ≤ Z * gr t * n ^ r * ((C * gr t ^ (M - (r + 1))) * gr t ^ (#U - k₁)) := by gcongr
    _ = _ := by rw [e']; ring

end MarginGood
