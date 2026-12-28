module

public import Review.MarginTailProof.Tail

@[expose] public section

/-! # Affine independence of a family of words -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I B : Type} [Fintype I] [Fintype B]

def col (X : I → Word n) (j : Fin n) := fun i => X i j
def bit (x : Bool) : ℚ := if x then 1 else 0

/-- No rational linear combination of these words is constant except the trivial one. -/
def Free (X : I → Word n) : Prop :=
  ∀ μ : I → ℚ, ∀ q, (∀ j, (∑ i, if X i j then μ i else 0) = q) → μ = 0 ∧ q = 0

def Fits (X : I → Word n) (y : Word n) (μ : I → ℚ) (q : ℚ) : Prop :=
  ∀ j, val μ q (col X j) = bit (y j)

def InSpace (X : I → Word n) (y : Word n) : Prop :=
  ∃ μ q, Fits X y μ q

lemma val_sub (μ ν : I → ℚ) (q r : ℚ) (x : I → Bool) :
    val (μ - ν) (q - r) x = val μ q x - val ν r x := by
  have sub (P : Prop) [Decidable P] (a b : ℚ) :
      (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) := by
    split_ifs <;> simp
  simp only [MarginGain.val, Pi.sub_apply, sub, sum_sub_distrib]
  ring

lemma val_sum (μ : I ⊕ B → ℚ) (q : ℚ) (x : I → Bool) (y : B → Bool) :
    val μ q (Sum.elim x y) = val (μ ∘ Sum.inr) (val (μ ∘ Sum.inl) q x) y := by
  simp [MarginGain.val, Fintype.sum_sum_type, sub_sub]
  rfl

omit [Fintype I] [Fintype B] in
lemma col_sum (X : I → Word n) (Y : B → Word n) (j : Fin n) :
    col (Sum.elim X Y) j = Sum.elim (col X j) (col Y j) := by
  funext i; cases i <;> rfl

lemma free_empty (hn : 0 < n) (X : Fin 0 → Word n) : Free X := by
  intro μ q h
  exact ⟨Subsingleton.elim _ _, by simpa using (h ⟨0, hn⟩).symm⟩

lemma free_equiv {X : I → Word n} (hX : Free X) (e : B ≃ I) : Free (X ∘ e) := by
  intro μ q h
  obtain ⟨u, r⟩ := hX (μ ∘ e.symm) q (fun j => by
    rw [← Equiv.sum_comp e]
    simpa using h j)
  exact ⟨funext fun i => by simpa using congrFun u (e i), r⟩

lemma free_zero {X : I → Word n} (hX : Free X) (μ : I → ℚ) (q : ℚ)
    (h : ∀ j, val μ q (col X j) = 0) : μ = 0 ∧ q = 0 :=
  hX μ q fun j => (sub_eq_zero.1 (h j)).symm

lemma free_pivots (hn : 0 < n) (X : I → Word n) (hX : Free X) :
    ∃ g : Fin (Fintype.card I + 1) ↪ Fin n,
      ∀ t : Fin (Fintype.card I + 1) → ℚ, ∃ μ q, ∀ j, val μ q (col X (g j)) = t j := by
  obtain ⟨g, hg⟩ := few_columns hn X
  let F : ((I → ℚ) × ℚ) →ₗ[ℚ] (Fin (Fintype.card I + 1) → ℚ) := {
    toFun := fun a j => val a.1 a.2 (col X (g j))
    map_add' := by
      intro x y; funext j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, MarginGain.val, ite_add_zero, sum_add_distrib]
      ring
    map_smul' := by
      intro c x; funext j
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, MarginGain.val,
        mul_sub, mul_sum, mul_ite, mul_zero] }
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨μ, q⟩ h
    obtain ⟨u, r⟩ := hX μ q (hg μ q fun j => (sub_eq_zero.1 (congrFun h j)).symm)
    exact Prod.ext u r
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℚ ((I → ℚ) × ℚ) = Module.finrank ℚ (Fin (Fintype.card I + 1) → ℚ)
      by simp)).1 inj
  have realize (t : Fin (Fintype.card I + 1) → ℚ) :
      ∃ μ q, ∀ j, val μ q (col X (g j)) = t j := by
    obtain ⟨⟨μ,q⟩, h⟩ := sur t
    exact ⟨μ, q, congrFun h⟩
  have ginj : Function.Injective g := by
    intro i j e
    obtain ⟨μ,q,H⟩ := realize (fun k => if i = k then 1 else 0)
    have t := H i
    rw [e, H] at t
    by_contra h
    simp [h] at t
  exact ⟨⟨g, ginj⟩, realize⟩


lemma val_linear (μ ν : I → ℚ) (q r t : ℚ) (x : I → Bool) :
    val (fun i => t * μ i + ν i) (t * q + r) x = t * val μ q x + val ν r x := by
  simp only [MarginGain.val, ite_add_zero, sum_add_distrib, mul_sub, mul_sum, mul_ite, mul_zero]
  ring

lemma val_nil (q : ℚ) (x : I → Bool) : val 0 q x = q := by simp [MarginGain.val]

lemma bit_inj : Function.Injective bit := by intro x y; cases x <;> cases y <;> simp [bit]

/-- The affine span extended by one more word. -/
def line (X : I → Word n) (y : Word n) : Finset (Word n) :=
  {z | ∃ t μ q, ∀ j, bit (z j) = t * bit (y j) + val μ q (col X j)}

lemma line_self (X : I → Word n) (y : Word n) : y ∈ line X y := by
  exact mem_filter.2 ⟨mem_univ _, 1, 0, 0, fun j => by rw [val_nil]; ring⟩

lemma line_le {X : I → Word n} {y z : Word n} (hz : z ∈ line X y) :
    line X z ⊆ line X y := by
  obtain ⟨t, μ, q, e⟩ := (mem_filter.1 hz).2
  intro w hw
  obtain ⟨u, ν, r, f⟩ := (mem_filter.1 hw).2
  exact mem_filter.2 ⟨mem_univ _, u*t, fun i => u * μ i + ν i, u*q+r, fun j => by
    rw [f, e, val_linear]; ring⟩

lemma line_eq {X : I → Word n} {y z : Word n} (hz : z ∈ line X y)
    (h : ¬ InSpace X z) : line X z = line X y := by
  refine Subset.antisymm (line_le hz) (line_le ?_)
  obtain ⟨t, μ, q, e⟩ := (mem_filter.1 hz).2
  have ne : t ≠ 0 := by
    intro x; apply h
    exact ⟨μ, q, fun j => by rw [e, x, zero_mul, zero_add]⟩
  refine mem_filter.2 ⟨mem_univ _, t⁻¹, fun i => (-t⁻¹) * μ i + (0 : I → ℚ) i, (-t⁻¹)*q+0, fun j => ?_⟩
  rw [e, val_linear, val_nil]
  field_simp
  ring

lemma card_line (hn : 0 < n) (X : I → Word n) (y : Word n) :
    #(line X y) ≤ 2 ^ (Fintype.card I + 2) := by
  let Y : Option I → Word n := fun i => i.elim y X
  obtain ⟨g, hg⟩ := few_columns hn Y
  have fits (z : Word n) (h : z ∈ line X y) : InSpace Y z := by
    obtain ⟨t, μ, q, e⟩ := (mem_filter.1 h).2
    refine ⟨fun i => i.elim (-t) μ, q, fun j => ?_⟩
    rw [e]
    simp only [MarginGain.val, col, Fintype.sum_option, Y, Option.elim, bit]
    by_cases h : y j = true <;> simp [h] <;> ring_nf <;> rfl
  let f : Word n → Fin (Fintype.card (Option I) + 1) → Bool := fun z i => z (g i)
  have sz : #(univ : Finset (Fin (Fintype.card (Option I) + 1) → Bool)) =
      2 ^ (Fintype.card I + 2) := by simp
  rw [← sz]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro z hz w hw e
  obtain ⟨μ,q,hz'⟩ := fits z hz
  obtain ⟨ν,r,hw'⟩ := fits w hw
  have eq := hg (μ - ν) (q - r) (fun j => by
    apply Eq.symm
    apply sub_eq_zero.1
    change val (μ - ν) (q - r) (col Y (g j)) = 0
    rw [val_sub, hz' _, hw' _, show z (g j) = w (g j) from congrFun e j, sub_self])
  funext j
  apply bit_inj
  rw [← hz' j, ← hw' j, ← sub_eq_zero, ← val_sub]
  exact sub_eq_zero.2 (eq j).symm

end MarginPoly.Tail
