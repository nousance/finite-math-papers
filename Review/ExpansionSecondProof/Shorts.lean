module

public import Review.ExpansionSecondProof.AtomBound

@[expose] public section

/-! # Integral relations of a square array and the short ones -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-- An integral relation among the columns of an array of rows. -/
def Rel (M : Fin n → Fin m → Fin 3) (z : Fin m → ℤ) : Prop := ∀ i, dot3 z (M i) = 0

/-- The number of nonzero coefficients. -/
def sz (z : Fin m → ℤ) : ℕ := (univ.filter fun j => z j ≠ 0).card

/-- The transposed array. -/
def flip3 (M : Fin n → Fin m → Fin 3) : Fin m → Fin n → Fin 3 := fun j i => M i j

/-- The integer matrix with the listed rows. -/
def rowMat (M : Fin n → Fin m → Fin 3) : Matrix (Fin n) (Fin m) ℤ := of fun i j => letter3 (M i j)

theorem rowMat_mulVec (M : Fin n → Fin m → Fin 3) (z : Fin m → ℤ) (i : Fin n) :
    (rowMat M *ᵥ z) i = dot3 z (M i) := by
  simp only [rowMat, mulVec, dotProduct, of_apply, dot3]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- A real relation of an integer matrix gives an integral one. -/
theorem int_kernel {ι : Type} [Fintype ι] (A : Matrix ι (Fin m) ℤ) {x : Fin m → ℝ} (hx : x ≠ 0)
    (hA : A.map (Int.castRingHom ℝ) *ᵥ x = 0) : ∃ z : Fin m → ℤ, z ≠ 0 ∧ A *ᵥ z = 0 := by
  by_contra! hcon
  let f := (A.map (Int.castRingHom ℚ)).mulVecLin
  have hf : Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun q hq => ?_
    by_contra hq₀
    obtain ⟨h, hh, hz⟩ := FiniteMath.Boundary.exists_common_denominator
      (fun (_ : Fin 1) (j : Fin m) => q j)
    choose z hz using hz 0
    have hz₀ : z ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hq₀
      intro h0
      have := hz j
      rw [h0, Pi.zero_apply, Int.cast_zero] at this
      rcases mul_eq_zero.mp this.symm with h1 | h1
      · exact absurd (by exact_mod_cast h1) hh.ne'
      · exact hj h1
    refine hcon z hz₀ (funext fun i => ?_)
    apply Int.cast_injective (α := ℚ)
    have := congrFun hq i
    simp only [f, mulVecLin_apply, mulVec, dotProduct, map_apply, eq_intCast, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, Pi.zero_apply]
    push_cast
    simp only [hz]
    calc ∑ j, (A i j : ℚ) * (h * q j) = h * ∑ j, (A i j : ℚ) * q j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  let L := LinearMap.toMatrix' g
  have hL : L * A.map (Int.castRingHom ℚ) = 1 := by
    have h₁ : LinearMap.toMatrix' f = A.map (Int.castRingHom ℚ) := Matrix.toMatrix'_mulVecLin _
    rw [← h₁, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hL' : L.map (Rat.castHom ℝ) * A.map (Int.castRingHom ℝ) = 1 := by
    have := congrArg (fun B => Matrix.map B (Rat.castHom ℝ)) hL
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_map] at this
    convert this using 2
    ext i j
    simp
  apply hx
  calc x = (L.map (Rat.castHom ℝ) * A.map (Int.castRingHom ℝ)) *ᵥ x := by rw [hL', one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hA, mulVec_zero]

/-- A real relation supported in S gives an integral relation supported in S. -/
theorem int_relation (M : Fin n → Fin m → Fin 3) (S : Finset (Fin m)) {x : Fin m → ℝ} (hx : x ≠ 0)
    (hS : ∀ j ∉ S, x j = 0) (hM : (rowMat M).map (Int.castRingHom ℝ) *ᵥ x = 0) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧ (∀ j ∉ S, z j = 0) ∧ Rel M z := by
  let A : Matrix (Fin n ⊕ {j // j ∉ S}) (Fin m) ℤ :=
    fromRows (rowMat M) (of fun j k => if (j : Fin m) = k then 1 else 0)
  obtain ⟨z, hz, hA⟩ := int_kernel A hx (by
    ext i
    rcases i with i | j
    · have := congrFun hM i
      simpa [A, mulVec, dotProduct] using this
    · have := hS j j.2
      simpa [A, mulVec, dotProduct] using this)
  refine ⟨z, hz, fun j hj => ?_, fun i => ?_⟩
  · have := congrFun hA (Sum.inr ⟨j, hj⟩)
    simpa [A, mulVec, dotProduct] using this
  · rw [← rowMat_mulVec]
    have := congrFun hA (Sum.inl i)
    simpa [A, mulVec, dotProduct] using this

theorem sz_le_of_support {z : Fin m → ℤ} {S : Finset (Fin m)} (h : ∀ j ∉ S, z j = 0) :
    sz z ≤ S.card :=
  card_le_card fun j hj => by
    by_contra h'
    exact (mem_filter.mp hj).2 (h j h')

/-- A relation of least support. -/
def MinRel (M : Fin n → Fin m → Fin 3) (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ Rel M z ∧ ∀ z', z' ≠ 0 → Rel M z' → sz z ≤ sz z'

theorem exists_minRel {M : Fin n → Fin m → Fin 3} {z : Fin m → ℤ} (hz : z ≠ 0) (h : Rel M z) :
    ∃ z', MinRel M z' ∧ sz z' ≤ sz z := by
  have hex : ∃ k, ∃ z', z' ≠ 0 ∧ Rel M z' ∧ sz z' = k := ⟨_, z, hz, h, rfl⟩
  obtain ⟨z', h₁, h₂, h₃⟩ := Nat.find_spec hex
  refine ⟨z', ⟨h₁, h₂, fun y hy hy' => ?_⟩, ?_⟩
  · rw [h₃]; exact Nat.find_min' hex ⟨y, hy, hy', rfl⟩
  · rw [h₃]; exact Nat.find_min' hex ⟨z, hz, h, rfl⟩

theorem dot3_combine (a b : ℤ) (z z' : Fin m → ℤ) (y : Fin m → Fin 3) :
    dot3 (fun j => a * z j - b * z' j) y = a * dot3 z y - b * dot3 z' y := by
  unfold dot3
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Relations on the same minimal support are proportional. -/
theorem MinRel.proportional {M : Fin n → Fin m → Fin 3} {z z' : Fin m → ℤ} (h : MinRel M z)
    (hr : Rel M z') (hs : ∀ j, z j = 0 → z' j = 0) {k : Fin m} (hk : z k ≠ 0) (j : Fin m) :
    z k * z' j = z' k * z j := by
  by_contra hne
  have h₁ : Rel M fun j => z k * z' j - z' k * z j := fun i => by
    rw [dot3_combine, hr i, h.2.1 i]; ring
  have h₂ : (fun j => z k * z' j - z' k * z j) ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.mp (congrFun h0 j))
  have h₃ := h.2.2 _ h₂ h₁
  refine absurd h₃ (not_le.mpr (card_lt_card ?_))
  rw [ssubset_iff_of_subset]
  · exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, fun hc => (mem_filter.mp hc).2 (by ring)⟩
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, fun h0 => (mem_filter.mp ha).2 ?_⟩
    dsimp only
    rw [h0, hs a h0]; ring

theorem exists_fun_image {α : Type*} [DecidableEq α] {L : ℕ} (S : Finset α) (h : S.card ≤ L)
    (hS : S.Nonempty) : ∃ f : Fin L → α, univ.image f = S := by
  obtain ⟨a₀, ha₀⟩ := hS
  refine ⟨fun k => S.toList.getD k a₀, ?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    simp only [List.getD_eq_getElem?_getD]
    by_cases hk : (k : ℕ) < S.toList.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some]
      exact mem_toList.mp (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (not_lt.mp hk)]; exact ha₀
  · intro ha
    obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem (mem_toList.mpr ha)
    have hkL : k < L := by rw [length_toList] at hk; omega
    refine mem_image.mpr ⟨⟨k, hkL⟩, mem_univ _, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hk', Option.getD_some]

/-- A nonzero vector on S killed by the rows in I. -/
def Test3 (S : Finset (Fin m)) (I : Finset (Fin n)) (M : Fin n → Fin m → Fin 3)
    (z : Fin m → ℤ) : Prop := z ≠ 0 ∧ (∀ j ∉ S, z j = 0) ∧ ∀ i ∈ I, dot3 z (M i) = 0

/-- The rational test functional of one row on vectors supported in S. -/
def rowFun3 (S : Finset (Fin m)) (y : Fin m → Fin 3) : Module.Dual ℚ (S → ℚ) where
  toFun z := ∑ j, z j * (letter3 (y j) : ℚ)
  map_add' a b := by simp [add_mul, sum_add_distrib]
  map_smul' a b := by simp [mul_sum, mul_assoc]

theorem rowFun3_apply (S : Finset (Fin m)) {z : Fin m → ℤ} (hz : ∀ j ∉ S, z j = 0)
    (y : Fin m → Fin 3) : rowFun3 S y (fun j => (z j : ℚ)) = (dot3 z y : ℚ) := by
  change ∑ j : S, (z j : ℚ) * (letter3 (y j) : ℚ) = _
  unfold dot3
  push_cast
  rw [← sum_subset (subset_univ S) fun j _ hj => by rw [hz j hj]; simp]
  exact (sum_coe_sort S fun j => (z j : ℚ) * (letter3 (y j) : ℚ))

/-- A minimal short relation is recovered from few rows, up to a factor. -/
theorem exists_exposed {M : Fin n → Fin m → Fin 3} {z : Fin m → ℤ} (hz : MinRel M z) {L : ℕ}
    (hL : sz z ≤ L) (hn : 0 < n) : ∃ (f : Fin L → Fin m) (g : Fin L → Fin n),
      ∃ h : ∃ z, Test3 (univ.image f) (univ.image g) M z, Rel M h.choose ∧
        ∀ k, z k ≠ 0 → h.choose k ≠ 0 ∧ ∀ j, z k * h.choose j = h.choose k * z j := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz.1
  obtain ⟨f, hf⟩ := exists_fun_image (univ.filter fun j => z j ≠ 0) hL
    ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
  have hdim : Module.finrank ℚ ({j // j ∈ univ.image f} → ℚ) ≤ L := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact card_image_le.trans (by simp)
  obtain ⟨I, hI, hspan⟩ := exists_spanning_functionals (fun i : Fin n => rowFun3 (univ.image f) (M i)) hdim
  obtain ⟨g, hg⟩ := exists_fun_superset I hI ⟨⟨0, hn⟩⟩
  have hex : ∃ z, Test3 (univ.image f) (univ.image g) M z :=
    ⟨z, hz.1, fun j hj => by
      by_contra h
      exact hj (hf ▸ mem_filter.mpr ⟨mem_univ _, h⟩), fun i _ => hz.2.1 i⟩
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
  have hrel : Rel M hex.choose := by
    intro i
    have := hspan (fun j => (hex.choose j : ℚ)) (fun i hi => by
      rw [rowFun3_apply _ h₂, h₃ i (hg hi)]; simp) i
    rw [rowFun3_apply _ h₂] at this
    exact_mod_cast this
  have hs (j) (hj : z j = 0) : hex.choose j = 0 := h₂ j fun hc => by
    rw [hf] at hc; exact (mem_filter.mp hc).2 hj
  refine ⟨f, g, hex, hrel, fun k hk => ?_⟩
  have hp := hz.proportional hrel hs hk
  refine ⟨fun h0 => h₁ (funext fun j => ?_), hp⟩
  have := hp j
  rw [h0, zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hk

theorem Test3_congr (S : Finset (Fin m)) (I : Finset (Fin n)) {A B : Fin n → Fin m → Fin 3}
    (h : ∀ i ∈ I, A i = B i) : Test3 S I A = Test3 S I B := by
  funext z
  unfold Test3
  have e : (∀ i ∈ I, dot3 z (A i) = 0) ↔ ∀ i ∈ I, dot3 z (B i) = 0 :=
    forall₂_congr fun i hi => by rw [h i hi]
  rw [e]

/-- Minimal short relations of a class with small point probability are unlikely. -/
theorem mass_minRel {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (L : ℕ)
    (hn : 0 < n) (P : (Fin m → ℤ) → Prop)
    (hP : ∀ z z' : Fin m → ℤ, P z → (∀ k, z k ≠ 0 → z' k ≠ 0 ∧ ∀ j, z k * z' j = z' k * z j) → P z')
    (h : ∀ z : Fin m → ℤ, z ≠ 0 → P z → mass (weight fun _ : Fin m => l) (fun y => dot3 z y = 0) ≤ c) :
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l)
      (fun M => ∃ z, MinRel M z ∧ sz z ≤ L ∧ P z) ≤ m ^ L * n ^ L * c ^ (n - L) := by
  have hlaw := Law.weight (ι := Fin n) (fun _ => Law.weight (ι := Fin m) fun _ => hl)
  let Ev (f : Fin L → Fin m) (g : Fin L → Fin n) (M : Fin n → Fin m → Fin 3) : Prop :=
    ∀ i, i ∉ univ.image g → ∃ h : ∃ z, Test3 (univ.image f) (univ.image g) M z,
      P h.choose ∧ dot3 h.choose (M i) = 0
  refine (mass_mono hlaw.nonneg (F := fun M => ∃ fg ∈ (univ : Finset ((Fin L → Fin m) ×
    (Fin L → Fin n))), Ev fg.1 fg.2 M) fun M hM => ?_).trans ?_
  · obtain ⟨z, hz, hL, hPz⟩ := hM
    obtain ⟨f, g, hex, hrel, hprop⟩ := exists_exposed hz hL hn
    exact ⟨(f, g), mem_univ _, fun i _ => ⟨hex, hP z _ hPz hprop, hrel i⟩⟩
  · refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := c ^ (n - L)) fun fg _ => ?_).trans_eq ?_
    · have h := expose_tests (fun _ : Fin n => weight fun _ : Fin m => l)
        (fun _ => Law.weight fun _ => hl)
        (univ.image fg.2) (fun M _ y => ∃ h : ∃ z, Test3 (univ.image fg.1) (univ.image fg.2) M z,
          P h.choose ∧ dot3 h.choose y = 0) (fun A B hAB => by
            rw [Test3_congr _ _ hAB]) hc₀ (fun M i _ => by
              by_cases hex : ∃ z, Test3 (univ.image fg.1) (univ.image fg.2) M z ∧ True
              · by_cases hPh : P (show ∃ z, Test3 (univ.image fg.1) (univ.image fg.2) M z from
                    hex.imp fun _ h => h.1).choose
                · refine (mass_mono (Law.weight fun _ => hl).nonneg fun y hy => ?_).trans
                    (h _ (show ∃ z, Test3 (univ.image fg.1) (univ.image fg.2) M z from
                      hex.imp fun _ h => h.1).choose_spec.1 hPh)
                  exact hy.choose_spec.2
                · refine le_trans (le_of_eq ?_) hc₀
                  exact sum_eq_zero fun y _ => ite_eq_right fun hy => hPh hy.choose_spec.1
              · refine le_trans (le_of_eq ?_) hc₀
                exact sum_eq_zero fun y _ => ite_eq_right fun hy =>
                  hex (hy.choose.imp fun _ h => ⟨h, trivial⟩))
      refine h.trans (pow_le_pow_of_le_one hc₀ hc₁ ?_)
      rw [card_compl, Fintype.card_fin]
      have : (univ.image fg.2).card ≤ L := card_image_le.trans (by simp)
      omega
    · rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
      simp

end FiniteMath.SecondTerm
end
