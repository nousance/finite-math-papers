module

public import Review.SymmBlockRankProof.Select
public import Review.SymmBlockRankProof.Fix

@[expose] public section

/-! # From a family of boards to one large block -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

/-- The board is determined by a pivot at the positions `f`. -/
def At {n : ℕ} (f : Fin s → Fin n) (X : Board n) : Prop :=
  (∀ i j, X i j = X j i) ∧ IsUnit ((rational X).submatrix f f) ∧
    rational X = (rational X).submatrix id f * ((rational X).submatrix f f)⁻¹ * (rational X).submatrix f id

def tup {n R : ℕ} (f : Fin s → Fin n) (c : Fin R → Fin n) (X : Board n) : Fin R → Cube s := fun i k => X (f k) (c i)

def blockAt {n : ℕ} (f : Fin s → Fin n) (X : Board n) : Board s := fun a b => X (f a) (f b)

theorem At.pivot {n : ℕ} {f : Fin s → Fin n} {X : Board n} (h : At f X) : blockAt f X ∈ pivots s :=
  mem_filter.2 ⟨mem_univ _, ⟨fun i j => h.1 _ _, by simp⟩, h.2.1⟩

theorem At.compat {n R : ℕ} {f : Fin s → Fin n} {X : Board n} (h : At f X) (c : Fin R → Fin n) (i j : Fin R) :
    Compatible (blockAt f X) (tup f c X i) (tup f c X j) := by
  have := entry_eq X h.1 f h.2.2 (c i) (c j)
  unfold Compatible
  change (value (fun k => X (f k) (c i)) ⬝ᵥ (rational (fun a b => X (f a) (f b)))⁻¹.mulVec (value fun k => X (f k) (c j)) = 0) ∨ _
  rw [← this]
  change _ ∨ (value (fun k => X (f k) (c i)) ⬝ᵥ (rational (fun a b => X (f a) (f b)))⁻¹.mulVec (value fun k => X (f k) (c j)) = 1)
  rw [← this]
  simp only [rational, Matrix.of_apply]
  split <;> simp

theorem At.inj {n R : ℕ} {f : Fin s → Fin n} {X Y : Board n} (hX : At f X) (hY : At f Y) (c : Fin R → Fin n)
    (cover : ∀ j, (∃ a, f a = j) ∨ ∃ b, c b = j) (h1 : blockAt f X = blockAt f Y) (h2 : tup f c X = tup f c Y) :
    X = Y := by
  have row : ∀ a j, X (f a) j = Y (f a) j := by
    intro a j
    rcases cover j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrFun (congrFun h1 a) b
    · exact congrFun (congrFun h2 b) a
  refine rational_inj ?_
  rw [hX.2.2, hY.2.2]
  have e1 : (rational X).submatrix f id = (rational Y).submatrix f id := by
    ext a j; simp only [submatrix_apply, rational, of_apply, id, row]
  have e2 : (rational X).submatrix id f = (rational Y).submatrix id f := by
    ext a j; simp only [submatrix_apply, rational, of_apply, id, hX.1 a, hY.1 a, row]
  have e3 : (rational X).submatrix f f = (rational Y).submatrix f f := by
    ext a j; simp only [submatrix_apply, rational, of_apply, row]
  rw [e1, e2, e3]

/-- One good pivot with many completions gives a block. -/
theorem use_pivot {β B K : ℝ} {L n R : ℕ} (hp : Params β B K s L) (hB : 0 ≤ B) (hRL : s + L < L*R)
    (f : Fin s → Fin n) (c : Fin R → Fin n) (fi : Function.Injective f) (ci : Function.Injective c)
    (hfc : ∀ a b, f a ≠ c b) (cover : ∀ j, (∃ a, f a = j) ∨ ∃ b, c b = j) {U : Board s} {w : ℝ} (w0 : 0 ≤ w)
    (hr : Restricted w U) (𝒳 : Finset (Board n)) (h𝒳 : ∀ X ∈ 𝒳, At f X ∧ blockAt f X = U) {e₁ : ℝ} (e10 : 0 ≤ e₁)
    (hc : (2:ℝ)^((R:ℝ)*(s/2) - e₁) ≤ 𝒳.card) {a e₂ z₀ : ℝ} (ha : a = B*(s:ℝ)^(1-β))
    (he₂ : e₂ = e₁ + R + s*((s:ℝ)/L) + R*(a + scaleT s)) (hz₀ : z₀ = e₂/R + a + w/s) :
    ∃ X ∈ 𝒳, ∃ T : Finset (Fin n), ∃ v k : ℕ, (s:ℝ)/2 - z₀ + R ≤ T.card ∧
      (v:ℝ)^2 ≤ 128*v*(7635*z₀) + 4096*(e₂ + 1300000*(R*(z₀+a) + e₂) + R*z₀) ∧
      (k:ℝ)^2 ≤ 5*w + 763305*(s*z₀) ∧
      ((dg T * rational X * dg T).rank : ℝ) ≤ 15268*z₀ + 4*k + 4*(2*v+1) := by
  have hs := hp.one
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have e20 : 0 ≤ e₂ := by rw [he₂]; positivity
  have z00 : 0 ≤ z₀ := by rw [hz₀]; positivity
  have ne𝒳 : 𝒳.Nonempty := by
    have : (0:ℝ) < 𝒳.card := lt_of_lt_of_le (by positivity) hc
    exact card_pos.1 (by exact_mod_cast this)
  have hU : U ∈ pivots s := by obtain ⟨X, hX⟩ := ne𝒳; rw [← (h𝒳 X hX).2]; exact (h𝒳 X hX).1.pivot
  have cim : (𝒳.image (tup f c)).card = 𝒳.card := card_image_of_injOn fun X hX Y hY h =>
    (h𝒳 X hX).1.inj (h𝒳 Y hY).1 c cover ((h𝒳 X hX).2.trans (h𝒳 Y hY).2.symm) h
  have comp : ∀ z ∈ 𝒳.image (tup f c), ∀ i j, i < j → Compatible U (z i) (z j) := by
    intro z hz i j _
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hz
    rw [← (h𝒳 X hX).2]; exact (h𝒳 X hX).1.compat c i j
  obtain ⟨g, W, hg, 𝒵, h1, h2, h3⟩ := fix_projection hs hp.L1 hRL hp.rect hp.heavy hB hU w0 hr (𝒳.image (tup f c))
    comp e10 (by rw [cim]; exact hc) ha he₂ hz₀
  have h3' : (2:ℝ)^((R:ℝ)*(s/2) - (e₂ + 1300000*(R*(z₀+a) + e₂))) ≤ 𝒵.card := by
    refine le_trans (le_of_eq ?_) h3; congr 1; ring
  obtain ⟨v, v1, v2⟩ := small_projection hU z00 hg W 𝒵 (fun z hz => comp z (h1 hz)) h2 (by positivity) h3'
  obtain ⟨z, hz⟩ : 𝒵.Nonempty := by
    have : (0:ℝ) < 𝒵.card := lt_of_lt_of_le (by positivity) h3
    exact card_pos.1 (by exact_mod_cast this)
  obtain ⟨X, hX, rfl⟩ := mem_image.1 (h1 hz)
  obtain ⟨hA, hXU⟩ := h𝒳 X hX
  have br := block_rank X hA.1 f c fi ci hfc hA.pivot hA.2.2 g W (h2 _ hz)
  change _ ≤ s + 2*(prod g g (blockAt f X)).rank + _ + _ at br
  rw [hXU] at br
  refine ⟨X, hX, (inside g).image f ∪ univ.image c, v, (hubs g).card, ?_, v2, ?_, ?_⟩
  · have : ((inside g).image f ∪ univ.image c).card = (inside g).card + R := by
      rw [card_union_of_disjoint, card_image_of_injective _ fi, card_image_of_injective _ ci, card_univ, Fintype.card_fin]
      refine disjoint_left.2 fun x h h' => ?_
      obtain ⟨a, -, rfl⟩ := mem_image.1 h
      obtain ⟨b, -, h⟩ := mem_image.1 h'
      exact hfc a b h.symm
    rw [this]; push_cast; linarith [hg.1]
  · have q := (hr g g).2.2
    have q1 : (s:ℝ)^2/4 - s*z₀ ≤ ((inside g).card:ℝ)^2 := by
      have c0 : (0:ℝ) ≤ (inside g).card := Nat.cast_nonneg _
      by_cases h' : z₀ ≤ s/2
      · have : ((s:ℝ)/2-z₀)*(s/2-z₀) ≤ ((inside g).card:ℝ)*(inside g).card := mul_le_mul hg.1 hg.1 (by linarith) c0
        nlinarith
      · push Not at h'
        nlinarith [sq_nonneg ((inside g).card:ℝ)]
    have q2 : 20*(s:ℝ)*(prod g g U).rank ≤ 20*s*(7633*z₀) := by gcongr; exact hg.2.2
    linarith
  · have br' : ((dg ((inside g).image f ∪ univ.image c) * rational X * dg ((inside g).image f ∪ univ.image c)).rank : ℝ) +
        2*(inside g).card ≤ s + 2*(prod g g U).rank + 4*(hubs g).card + 4*(Matrix.of W).rank := by exact_mod_cast br
    have v1' : ((Matrix.of W).rank : ℝ) ≤ 2*v+1 := by exact_mod_cast v1
    linarith [hg.1, hg.2.2]

/-- Fixing the pivot positions. -/
theorem positions {n : ℕ} (hsn : s ≤ n) (hollow : Bool) (𝓑 : Finset (Board n)) (ne : 𝓑.Nonempty)
    (h : 𝓑 ⊆ family n s hollow true) : ∃ (f : Fin s → Fin n) (c : Fin (n-s) → Fin n), Function.Injective f ∧
      Function.Injective c ∧ (∀ a b, f a ≠ c b) ∧ (∀ j, (∃ a, f a = j) ∨ ∃ b, c b = j) ∧ ∃ 𝓑' ⊆ 𝓑,
        (∀ X ∈ 𝓑', At f X) ∧ (𝓑.card : ℝ) ≤ (2:ℝ)^(n:ℝ) * 𝓑'.card := by
  have hI : ∀ X : Board n, ∃ I : Finset (Fin n), X ∈ 𝓑 → ∃ cI : I.card = s, At (I.orderEmbOfFin cI) X := by
    intro X
    by_cases hX : X ∈ 𝓑
    · have hf := (mem_filter.1 (h hX)).2
      simp only [ite_true] at hf
      obtain ⟨I, cI, h1, h2⟩ := exists_pivot X hf.1.1 hf.2
      exact ⟨I, fun _ => ⟨cI, hf.1.1, h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' hX⟩
  choose I hI using hI
  obtain ⟨I₀, -, 𝓑', b1, b2, ⟨X₀, hX₀⟩, b4⟩ := pigeon 𝓑 ne (univ : Finset (Finset (Fin n))) I (fun _ _ => mem_univ _)
    (N := (2:ℝ)^(n:ℝ)) (by rw [card_univ, Fintype.card_finset, Fintype.card_fin, Real.rpow_natCast]; push_cast; exact le_rfl)
  have cI : I₀.card = s := by
    obtain ⟨c, -⟩ := hI X₀ (b1 hX₀); rwa [b2 X₀ hX₀] at c
  have cc : I₀ᶜ.card = n - s := by rw [card_compl, cI, Fintype.card_fin]
  refine ⟨I₀.orderEmbOfFin cI, I₀ᶜ.orderEmbOfFin cc, (I₀.orderEmbOfFin cI).injective, (I₀ᶜ.orderEmbOfFin cc).injective,
    fun a b hab => ?_, fun j => ?_, 𝓑', b1, fun X hX => ?_, b4⟩
  · have h1 := orderEmbOfFin_mem I₀ cI a
    have h2 := orderEmbOfFin_mem I₀ᶜ cc b
    rw [hab] at h1; exact (mem_compl.1 h2) h1
  · by_cases hj : j ∈ I₀
    · left
      have : j ∈ Set.range (I₀.orderEmbOfFin cI) := by rw [range_orderEmbOfFin]; exact hj
      exact this
    · right
      have : j ∈ Set.range (I₀ᶜ.orderEmbOfFin cc) := by rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_compl.2 hj)
      exact this
  · obtain ⟨c, h'⟩ := hI X (b1 hX)
    have e := b2 X hX
    subst e
    exact h'

theorem fibre_lists {n R : ℕ} (f : Fin s → Fin n) (c : Fin R → Fin n)
    (cover : ∀ j, (∃ a, f a = j) ∨ ∃ b, c b = j) (𝓑 : Finset (Board n)) (h : ∀ X ∈ 𝓑, At f X) (U : Board s) :
    (𝓑.filter fun X => blockAt f X = U).card ≤ lists U R := by
  rw [lists, Fintype.card_subtype]
  refine card_le_card_of_injOn (tup f c) ?_ ?_
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hX)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i j _ => ?_⟩)
    rw [← h2]; exact (h X h1).compat c i j
  · intro X hX Y hY hh
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hX)
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hY)
    exact (h X h1).inj (h Y h3) c cover (h2.trans h4.symm) hh

end FiniteMath.SymmBlockRank
