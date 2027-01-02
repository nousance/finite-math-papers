module

public import Review.BallsNormalProof.Normal
public import Review.BallsGumbelProof.Fields

@[expose] public section

/-! # Groups of rows and their environment -/

noncomputable section
namespace BallsGroup
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

set_option linter.unusedSectionVars false
variable {n h : ℕ} {G : Type} [Fintype G]

def total (ρ : Fin n → Option G) (X : Table n) (g : G) (j : Fin n) : ℕ := #{i | ρ i = some g ∧ X i j = true}
def size (ρ : Fin n → Option G) (g : G) : ℕ := #{i | ρ i = some g}
def Same (ρ : Fin n → Option G) (X Y : Table n) : Prop :=
  (∀ i, ρ i = none → X i = Y i) ∧ ∀ g j, total ρ X g j = total ρ Y g j
def env (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) : Finset (Table n) := {X ∈ BallsStrip.tables n d | Same ρ X₀ X}
def Grouped (K : ℕ) (ρ : Fin n → Option G) : Prop := ∀ g, size ρ g = K ∨ size ρ g = K + 1
def width (n : ℕ) : ℕ := ⌈Real.log n ^ (2 / 3 : ℝ)⌉₊
def places (ρ : Fin n → Option G) (h : ℕ) : Finset (Finset (Fin n)) := {I | #I = h ∧ ∀ i ∈ I, ρ i ≠ none}
def W (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : ℝ := ∑ j, BallsNormal.res h p f #{i ∈ I | X i j = true}
/-- I and J have the same number of rows in each group. -/
def Alike (ρ : Fin n → Option G) (I J : Finset (Fin n)) : Prop := ∀ o, #{i ∈ I | ρ i = o} = #{i ∈ J | ρ i = o}
def M (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ρ : Fin n → Option G) (X : Table n) (I : Finset (Fin n)) : ℝ :=
  (∑ J with Alike ρ I J, W h p f X J) / #{J | Alike ρ I J}
def Frequent (h : ℕ) (p : ℝ) (ρ : Fin n → Option G) (X : Table n) : Prop :=
  ∀ F : Finset G, #F ≤ 2 * h → ∀ t : G → ℕ,
    |(#{j | ∀ g ∈ F, total ρ X g j = t g} : ℝ) / n -
      ∏ g ∈ F, ((size ρ g).choose (t g) : ℝ) * p ^ t g * (1 - p) ^ (size ρ g - t g)| ≤ (n : ℝ) ^ (-(1 / 8) : ℝ)

/-- Two sets with equally many rows in each group differ by a permutation within the groups. -/
lemma move {ρ : Fin n → Option G} {I J : Finset (Fin n)} (e : Alike ρ I J) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, ρ (σ i) = ρ i) ∧ ∀ i, σ i ∈ J ↔ i ∈ I := by
  have c : ∀ c : Option G × Prop, Nonempty ({i // (ρ i, i ∈ I) = c} ≃ {i // (ρ i, i ∈ J) = c}) := by
    rintro ⟨o, b⟩
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := e o
    have s : ∀ I : Finset (Fin n), #{i ∈ I | ρ i = o} + #{i | ρ i = o ∧ i ∉ I} = #{i | ρ i = o} := by
      intro I
      rw [← card_union_of_disjoint]
      · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro i; simp only [mem_filter, mem_univ, true_and]; tauto
    by_cases hb : b
    · simp only [Prod.mk.injEq, hb, eq_iff_iff, iff_true]
      have t : ∀ I : Finset (Fin n), ({i | ρ i = o ∧ i ∈ I} : Finset (Fin n)) = {i ∈ I | ρ i = o} := fun I => by ext i; simp [and_comm]
      rw [t, t]; exact h1
    · simp only [Prod.mk.injEq, hb, eq_iff_iff, iff_false]
      have := s I; have := s J; omega
  let E := Equiv.ofFiberEquiv fun o => (c o).some
  have hE : ∀ i, (ρ (E i), E i ∈ J) = (ρ i, i ∈ I) := fun i =>
    Equiv.ofFiberEquiv_map (f := fun i => (ρ i, i ∈ I)) (g := fun i => (ρ i, i ∈ J)) (fun o => (c o).some) i
  refine ⟨E, fun i => (Prod.mk.inj (hE i)).1, fun i => by rw [(Prod.mk.inj (hE i)).2]⟩

/-- The permutations within the groups. -/
def inner (ρ : Fin n → Option G) : Finset (Equiv.Perm (Fin n)) := {σ | ∀ i, ρ (σ i) = ρ i}

lemma alike_map {ρ : Fin n → Option G} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ inner ρ) (I : Finset (Fin n)) : Alike ρ I (I.map σ.toEmbedding) := by
  intro o
  have hs : ∀ i, ρ (σ i) = ρ i := (mem_filter.1 hσ).2
  rw [filter_map, card_map]; congr 1; ext i; simp [hs]

lemma alike_symm {ρ : Fin n → Option G} {I J : Finset (Fin n)} (a : Alike ρ I J) : Alike ρ J I := fun o => (a o).symm
lemma alike_trans {ρ : Fin n → Option G} {I J L : Finset (Fin n)} (a : Alike ρ I J) (b : Alike ρ J L) : Alike ρ I L := fun o => (a o).trans (b o)

lemma move_map {ρ : Fin n → Option G} {I J : Finset (Fin n)} (e : Alike ρ I J) : ∃ σ ∈ inner ρ, I.map σ.toEmbedding = J := by
  obtain ⟨σ, h1, h2⟩ := move e
  refine ⟨σ, mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩
  ext i
  rw [mem_map_equiv, ← h2]; simp

lemma inner_mul {ρ : Fin n → Option G} {σ τ : Equiv.Perm (Fin n)} (a : σ ∈ inner ρ) (b : τ ∈ inner ρ) : σ * τ ∈ inner ρ := by
  simp only [inner, mem_filter, mem_univ, true_and] at *
  intro i; rw [Equiv.Perm.mul_apply, a, b]

lemma inner_inv {ρ : Fin n → Option G} {σ : Equiv.Perm (Fin n)} (a : σ ∈ inner ρ) : σ⁻¹ ∈ inner ρ := by
  simp only [inner, mem_filter, mem_univ, true_and] at *
  intro i; rw [← a (σ⁻¹ i)]; simp

/-- Averaging over the sets of one profile is averaging over the permutations. -/
lemma orbit {ρ : Fin n → Option G} (I : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    (#(inner ρ) : ℝ) * ∑ J with Alike ρ I J, F J = #{J | Alike ρ I J} * ∑ σ ∈ inner ρ, F (I.map σ.toEmbedding) := by
  have a : ∀ J, Alike ρ I J → ∑ σ ∈ inner ρ, F (J.map σ.toEmbedding) = ∑ σ ∈ inner ρ, F (I.map σ.toEmbedding) := by
    intro J hJ
    obtain ⟨τ, h1, h2⟩ := move_map hJ
    refine sum_bij' (fun σ _ => σ * τ) (fun σ _ => σ * τ⁻¹) (fun σ hs => inner_mul hs h1) (fun σ hs => inner_mul hs (inner_inv h1))
      (fun σ _ => by simp) (fun σ _ => by simp) fun σ _ => ?_
    rw [← h2, map_map]; rfl
  have b : ∀ σ ∈ inner ρ, ∑ J with Alike ρ I J, F (J.map σ.toEmbedding) = ∑ J with Alike ρ I J, F J := by
    intro σ hs
    refine sum_bij' (fun J _ => J.map σ.toEmbedding) (fun J _ => J.map (σ⁻¹).toEmbedding) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro J hJ; simp only [mem_filter, mem_univ, true_and] at *; exact alike_trans hJ (alike_map hs J)
    · intro J hJ; simp only [mem_filter, mem_univ, true_and] at *; exact alike_trans hJ (alike_map (inner_inv hs) J)
    · intro J _; ext i; simp [mem_map_equiv]
    · intro J _; ext i; simp [mem_map_equiv]
  calc _ = ∑ σ ∈ inner ρ, ∑ J with Alike ρ I J, F (J.map σ.toEmbedding) := by rw [sum_congr rfl b, sum_const, nsmul_eq_mul]
    _ = ∑ J with Alike ρ I J, ∑ σ ∈ inner ρ, F (J.map σ.toEmbedding) := sum_comm
    _ = _ := by rw [sum_congr rfl fun J hJ => a J (mem_filter.1 hJ).2, sum_const, nsmul_eq_mul]

lemma inner_pos (ρ : Fin n → Option G) : (0 : ℝ) < #(inner ρ) := by
  exact_mod_cast card_pos.2 ⟨1, by simp [inner]⟩
lemma alike_pos (ρ : Fin n → Option G) (I : Finset (Fin n)) : (0 : ℝ) < #{J | Alike ρ I J} := by
  exact_mod_cast card_pos.2 ⟨I, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩

lemma M_eq {p : ℝ} {f : ℕ → ℝ} {ρ : Fin n → Option G} (X : Table n) (I : Finset (Fin n)) :
    M h p f ρ X I = (∑ σ ∈ inner ρ, W h p f X (I.map σ.toEmbedding)) / #(inner ρ) := by
  unfold M
  rw [div_eq_div_iff (alike_pos ρ I).ne' (inner_pos ρ).ne']
  linarith [orbit (ρ := ρ) I (W h p f X)]

/-- M is determined by the environment. -/
lemma M_env {p : ℝ} {f : ℕ → ℝ} {ρ : Fin n → Option G} {X Y : Table n} (s : Same ρ X Y) (I : Finset (Fin n)) :
    M h p f ρ X I = M h p f ρ Y I := by
  unfold M W
  congr 1
  rw [sum_comm, sum_comm (s := univ.filter fun J => Alike ρ I J)]
  refine sum_congr rfl fun j _ => ?_
  have e : Alike ρ {i | X i j = true} {i | Y i j = true} := by
    rintro (_ | g)
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      exact and_congr_left fun h => by rw [s.1 i h]
    · have := s.2 g j
      unfold total at this
      simp only [filter_filter]; simpa only [and_comm] using this
  obtain ⟨σ, h1, h2⟩ := move e
  have h1' : σ ∈ inner ρ := mem_filter.2 ⟨mem_univ _, h1⟩
  refine sum_bij' (fun J _ => J.map σ.toEmbedding) (fun J _ => J.map (σ⁻¹).toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro J hJ; simp only [mem_filter, mem_univ, true_and] at *; exact alike_trans hJ (alike_map h1' J)
  · intro J hJ; simp only [mem_filter, mem_univ, true_and] at *; exact alike_trans hJ (alike_map (inner_inv h1') J)
  · intro J _; ext i; simp [mem_map_equiv]
  · intro J _; ext i; simp [mem_map_equiv]
  · intro J _
    rw [filter_map, card_map]
    congr 2; ext i
    have := h2 i
    simp only [mem_filter, mem_univ, true_and] at this ⊢
    simp [this]

/-- Permuting the rows within the groups. -/
lemma env_perm {ρ : Fin n → Option G} {σ : Equiv.Perm (Fin n)} (hs : σ ∈ inner ρ) (h0 : ∀ i, ρ i = none → σ i = i) {d : ℕ} {X₀ X : Table n}
    (hX : X ∈ env ρ d X₀) : (fun i => X (σ i)) ∈ env ρ d X₀ := by
  have s : ∀ i, ρ (σ i) = ρ i := (mem_filter.1 hs).2
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
  have r := (mem_filter.1 h1).2
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => r.1 (σ i), fun j => ?_⟩, fun i hi => ?_, fun g j => ?_⟩
  · rw [← r.2 j]; exact card_equiv σ (by simp)
  · rw [h2 i hi]; simp only [h0 i hi]
  · rw [h3 g j]; unfold total; symm; exact card_equiv σ (by simp [s])

/-- M is the conditional mean given the environment. -/
lemma M_mean {p : ℝ} {f : ℕ → ℝ} {ρ : Fin n → Option G} {d : ℕ} {X₀ : Table n} {I : Finset (Fin n)} (hI : ∀ i ∈ I, ρ i ≠ none) :
    ∑ X ∈ env ρ d X₀, W h p f X I = #(env ρ d X₀) * M h p f ρ X₀ I := by
  have a : ∀ J, Alike ρ I J → ∑ X ∈ env ρ d X₀, W h p f X J = ∑ X ∈ env ρ d X₀, W h p f X I := by
    intro J hJ
    have hJ' : ∀ i ∈ J, ρ i ≠ none := by
      intro i hi hn
      have c := hJ none
      rw [filter_false_of_mem hI, card_empty] at c
      have : i ∈ ({i ∈ J | ρ i = none} : Finset (Fin n)) := mem_filter.2 ⟨hi, hn⟩
      rw [card_eq_zero.1 c.symm] at this; simp at this
    obtain ⟨σ, h1, h2⟩ := move hJ
    -- the permutation fixing the rows set aside
    let τf : Fin n → Fin n := fun i => if ρ i = none then i else σ i
    have hin : Function.Injective τf := by
      intro a b hab
      simp only [τf] at hab
      split_ifs at hab with ha hb hb
      · exact hab
      · rw [hab, h1] at ha; exact absurd ha hb
      · rw [← hab, h1] at hb; exact absurd hb ha
      · exact σ.injective hab
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hin)
    have t0 : ∀ i, ρ i = none → τ i = i := fun i hi => by simp [τ, τf, hi]
    have t1 : ∀ i, ρ (τ i) = ρ i := fun i => by
      by_cases hi : ρ i = none
      · rw [t0 i hi]
      · simp [τ, τf, hi, h1]
    have t2 : ∀ i, τ i ∈ J ↔ i ∈ I := fun i => by
      by_cases hi : ρ i = none
      · rw [t0 i hi]; exact ⟨fun q => absurd hi (hJ' i q), fun q => absurd hi (hI i q)⟩
      · simp only [τ, Equiv.ofBijective_apply, τf, hi, if_false]; exact h2 i
    have ht : τ ∈ inner ρ := mem_filter.2 ⟨mem_univ _, t1⟩
    have t3 : ∀ i, ρ i = none → τ⁻¹ i = i := fun i hi => by
      rw [Equiv.Perm.inv_eq_iff_eq, t0 i hi]
    refine sum_bij' (fun X _ i => X (τ i)) (fun X _ i => X (τ⁻¹ i)) (fun X hX => env_perm ht t0 hX) (fun X hX => env_perm (inner_inv ht) t3 hX)
      (fun X _ => by simp) (fun X _ => by simp) fun X _ => ?_
    unfold W
    refine sum_congr rfl fun j _ => ?_
    congr 1; symm
    exact card_equiv τ (by simp [t2])
  have b : ∑ X ∈ env ρ d X₀, M h p f ρ X I = #(env ρ d X₀) * M h p f ρ X₀ I := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun X hX => (M_env (mem_filter.1 hX).2 I).symm
  rw [← b]
  unfold M
  rw [← sum_div, sum_comm, sum_congr rfl fun J hJ => a J (mem_filter.1 hJ).2, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (alike_pos ρ I).ne']

end BallsGroup
