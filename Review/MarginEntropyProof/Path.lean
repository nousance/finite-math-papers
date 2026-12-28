module

public import Review.MarginEntropyProof.Grid

@[expose] public section

/-! # Summing along a path

Paper 8, Section 11.3, "Summing". -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- The two pivot strips and the block lists telescope. -/
lemma telescope {R R' Ra Rb x y t H n z : ℝ} (h0 : 0 ≤ H) (h1 : H ≤ 1) (xy : x ≤ y) (yn : y ≤ n) (y0 : 0 ≤ y)
    (ha : Ra ≤ R') (γ0 : 0 ≤ R' - Ra - Rb + R) :
    (R' - Rb) * y * H + (R' - Ra) * x * H + t * (R' * H + z) ≤
      ((y + t) * R' - y * R) * H + (R' - Ra - Rb + R) * n + t * z := by
  have a1 : (R' - Ra) * x * H ≤ (R' - Ra) * y * H := by
    have : 0 ≤ R' - Ra := by linarith
    gcongr
  have a2 : (R' - Ra - Rb + R) * (y * H) ≤ (R' - Ra - Rb + R) * n := by
    gcongr
    nlinarith
  nlinarith

lemma two_pow_le (a : ℕ) : (2 : ℝ) ^ a ≤ Real.exp a := by
  calc (2 : ℝ) ^ a ≤ Real.exp 1 ^ a := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_natCast_mul, mul_one]

/-- Enumerate the good groups. -/
lemma pick_good {u : ℕ} (P : Fin u → Prop) :
    ∃ u' ≤ u, ∃ er : Fin u' → Fin u, (∀ g, P (er g)) ∧ ∀ g, P g → ∃ g', er g' = g := by
  refine ⟨Fintype.card {g // P g}, (Fintype.card_subtype_le _).trans (by simp),
    fun g => ((Fintype.equivFin {g // P g}).symm g).1, fun g => ((Fintype.equivFin {g // P g}).symm g).2,
    fun g hg => ⟨Fintype.equivFin _ ⟨g, hg⟩, by simp⟩⟩

lemma cover_line {b J m' u' k' : ℕ} (b0 : 0 < b) (h : J * (u' * b) ≤ m') (hk' : k' < J) (i : Fin m')
    (hi : i ∈ (pre ((k' + 1) * (u' * b)) \ pre (k' * (u' * b)) : Finset (Fin m'))) :
    ∃ (g : Fin u') (l : Fin b), line h hk' g l = i ∧ i ∈ grp (m := m') b (k' * u' + g) := by
  obtain ⟨i1, i2⟩ := mem_sdiff.1 hi
  rw [mem_pre] at i1 i2
  have a1 : k' * u' ≤ i.1 / b := by rw [Nat.le_div_iff_mul_le b0]; nlinarith
  have a2 : i.1 / b < (k' + 1) * u' := by rw [Nat.div_lt_iff_lt_mul b0]; nlinarith
  have a3 : i.1 / b - k' * u' < u' := by
    have : (k' + 1) * u' = k' * u' + u' := by ring
    omega
  have a4 : k' * u' + (i.1 / b - k' * u') = i.1 / b := by omega
  refine ⟨⟨_, a3⟩, ⟨i.1 % b, Nat.mod_lt _ b0⟩, Fin.ext ?_, ?_⟩
  · simp only [line]; rw [a4, mul_comm]; exact Nat.div_add_mod _ _
  · exact mem_filter.2 ⟨mem_univ _, a4.symm⟩

lemma line_mem {b J m' u' k' : ℕ} (h : J * (u' * b) ≤ m') (hk' : k' < J) (g : Fin u') (l : Fin b) :
    line h hk' g l ∈ (pre ((k' + 1) * (u' * b)) : Finset (Fin m')) := by
  rw [mem_pre]; change (k' * u' + g) * b + l < _
  have h1 := l.2
  have h2 : k' * u' + (g : ℕ) + 1 ≤ (k' + 1) * u' := by have := g.2; nlinarith
  have h3 := Nat.mul_le_mul_right b h2
  nlinarith

/-- Collecting the exponents of one step. -/
lemma step_arith {n u v b s br bc m : ℕ} {R R' Ra Rb x y H c δ ζ w : ℝ} (h0 : 0 ≤ H) (h1 : H ≤ 1) (c0 : 0 ≤ c) (ζ0 : 0 ≤ ζ)
    (xy : x ≤ y) (yn : y ≤ n) (y0 : 0 ≤ y) (ha : Ra ≤ R') (r0 : 0 ≤ R')
    (γ0 : 0 ≤ R' - Ra - Rb + R) (hs : s ≤ v) :
    (2 : ℝ) ^ (m + n) * (2 ^ (u * b * (v * b)) * Real.exp ((R' - Rb) * y * H + c * δ) * Real.exp ((R' - Ra) * x * H + c * δ) *
      2 ^ (br * n) * 2 ^ (m * bc) * Real.exp (b * s * (R' * H + (2 * c + 1) * ζ * n) + w)) ≤
      Real.exp (((y + v * b) * R' - y * R) * H + (R' - Ra - Rb + R) * n +
        ((m + n) + (u * b) * (v * b) + 2 * (c * δ) + br * n + m * bc + (v * b) * ((2 * c + 1) * ζ * n) + w)) := by
  have T := telescope (x := x) (y := y) (t := v * b) (n := n) (z := (2 * c + 1) * ζ * n) h0 h1 xy yn y0 ha γ0
  have mx2 : (b : ℝ) * s * (R' * H + (2 * c + 1) * ζ * n) ≤ v * b * (R' * H + (2 * c + 1) * ζ * n) := by
    rw [mul_comm (b : ℝ)]; gcongr
  calc _ ≤ Real.exp ((m + n : ℕ)) * (Real.exp ((u * b * (v * b) : ℕ)) * Real.exp ((R' - Rb) * y * H + c * δ) *
        Real.exp ((R' - Ra) * x * H + c * δ) * Real.exp ((br * n : ℕ)) * Real.exp ((m * bc : ℕ)) *
        Real.exp (b * s * (R' * H + (2 * c + 1) * ζ * n) + w)) := by
        gcongr <;> exact two_pow_le _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.2
        push_cast
        linarith

lemma rect_mono_cols {F M N : Type*} [Field F] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (X : Finset M) {Y Y' : Finset N} (h : Y ⊆ Y') (A : Matrix M N F) : (rect X Y A).rank ≤ (rect X Y' A).rank := by
  rw [← rank_transpose (rect X Y A), ← rowPart_rectT X h, ← rank_transpose (rect X Y' A), rank_rowPart,
    ← finrank_span_range_row]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n b J u v : ℕ} {p ζ δ : ℝ} {ρ : ℕ → ℕ → ℕ}
  {badr : Finset (Fin m)} {badc : Finset (Fin n)}

/-- The error of one step. -/
def stepError (η ζ δ w : ℝ) (m n b u v : ℕ) (br bc : ℕ) : ℝ :=
  (m + n) + (u * b) * (v * b) + 2 * (Real.log (1 / η) * δ) + br * n + m * bc +
    (v * b) * ((2 * Real.log (1 / η) + 1) * ζ * n) + w

lemma mask_mask {M N : Type*} [DecidableEq M] [DecidableEq N] {X X' : Finset M} {Y Y' : Finset N} (hX : X ⊆ X') (hY : Y ⊆ Y') (B : M → N → Bool) :
    mask X Y (mask X' Y' B) = mask X Y B := by
  funext i j; unfold mask
  by_cases h : i ∈ X ∧ j ∈ Y
  · have : i ∈ X' ∧ j ∈ Y' := ⟨hX h.1, hY h.2⟩
    simp [h, this]
  · simp [h]

theorem path_step {η w : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) (b0 : 0 < b) (ζ0 : 0 ≤ ζ)
    (uv : u ≤ v) (hm : J * (u * b) ≤ m) (hn : J * (v * b) ≤ n) (mn : m ≤ n)
    (HL : ∀ R ≤ n, ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V → ∀ u' v' : ℕ, u' * b ≤ n → v' * b ≤ n →
      (#{L : (Fin u' → Fin b → Fin R → Bool) × (Fin v' → Fin R → Fin b → Bool) |
          (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
            ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤
        Real.exp (b * max u' v' * (R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * ζ * n) + w))
    (𝒞 : Finset (Fin m → Fin n → Bool)) (h𝒞 : ∀ B ∈ 𝒞, Ordered ℓ b J u v p ζ δ ρ badr badc B)
    {k d : ℕ} (hk : k + d < J) :
    (#(𝒞.image (mask (pre ((k + 1) * (u * b))) (pre ((k + 1 + d) * (v * b))))) : ℝ) ≤
      #(𝒞.image (mask (pre (k * (u * b))) (pre ((k + d) * (v * b))))) *
        Real.exp ((((k + 1 + d) * (v * b)) * ρ (k + 1) (k + 1 + d) - ((k + d) * (v * b)) * ρ k (k + d)) * Real.binEntropy p +
          ((ρ (k + 1) (k + 1 + d) : ℝ) - ρ (k + 1) (k + d) - ρ k (k + 1 + d) + ρ k (k + d)) * n +
          stepError η ζ δ w m n b u v #badr #badc) := by
  have hkJ : k < J := by omega
  set l := k + d with hl
  have e1 : k + 1 + d = l + 1 := by omega
  have e1r : ((k : ℝ) + 1 + d) = (l : ℝ) + 1 := by exact_mod_cast e1
  have e2r : ((k : ℝ) + d) = (l : ℝ) := by rw [hl]; push_cast; ring
  rw [e1, e1r, e2r]
  rcases 𝒞.eq_empty_or_nonempty with h0 | ⟨B₀, hB₀⟩
  · rw [h0]; simp
  set X : Finset (Fin m) := pre (k * (u * b)) with hX
  set X' : Finset (Fin m) := pre ((k + 1) * (u * b)) with hX'
  set Y : Finset (Fin n) := pre (l * (v * b)) with hY
  set Y' : Finset (Fin n) := pre ((l + 1) * (v * b)) with hY'
  have XX : X ⊆ X' := pre_mono (Nat.mul_le_mul_right _ (by omega))
  have YY : Y ⊆ Y' := pre_mono (Nat.mul_le_mul_right _ (by omega))
  have cle : (0 : ℝ) ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have H0 : 0 ≤ Real.binEntropy p := le_trans (by positivity) (entropy_lower hη h1 h2)
  have H1 : Real.binEntropy p ≤ 1 := entropy_le_one
  have xm : (k + 1) * (u * b) ≤ m := (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ J)).trans hm
  have yn : (l + 1) * (v * b) ≤ n := (Nat.mul_le_mul_right _ (by omega : l + 1 ≤ J)).trans hn
  have cX : #X = k * (u * b) := card_pre (le_trans (Nat.mul_le_mul_right _ (by omega)) xm)
  have cX' : #X' = (k + 1) * (u * b) := card_pre xm
  have cY : #Y = l * (v * b) := card_pre (le_trans (Nat.mul_le_mul_right _ (by omega)) yn)
  have cY' : #Y' = (l + 1) * (v * b) := card_pre yn
  have dX : #(X' \ X) = u * b := by rw [card_sdiff_of_subset XX, cX, cX', add_mul, one_mul]; omega
  have dY : #(Y' \ Y) = v * b := by rw [card_sdiff_of_subset YY, cY, cY', add_mul, one_mul]; omega
  -- ranks
  have O := h𝒞 B₀ hB₀
  have r11 := O.rk (k + 1) (by omega) (l + 1) (by omega)
  have r10 := O.rk (k + 1) (by omega) l (by omega)
  have r01 := O.rk k (by omega) (l + 1) (by omega)
  have r00 := O.rk k (by omega) l (by omega)
  have sup := rank_super XX YY (toMat ℓ B₀)
  rw [r11, r10, r01, r00] at sup
  have mono : ρ (k + 1) l ≤ ρ (k + 1) (l + 1) := by
    rw [← r11, ← r10]; exact rect_mono_cols _ YY _
  have Rn : ρ (k + 1) (l + 1) ≤ n := by
    rw [← r11]; simpa using rank_le_width (rect (pre ((k + 1) * (u * b))) (pre ((l + 1) * (v * b))) (toMat ℓ B₀))
  -- good groups
  obtain ⟨u', uu, er, her, cr⟩ := pick_good fun g : Fin u => ¬ grp (m := m) b (k * u + g) ⊆ badr
  obtain ⟨v', vv, ec, hec, cc⟩ := pick_good fun g : Fin v => ¬ grp (m := n) b (l * v + g) ⊆ badc
  have vb : v * b ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < J)) hn
  have ul : u' * b ≤ n := (Nat.mul_le_mul_right _ (uu.trans uv)).trans vb
  have vl : v' * b ≤ n := (Nat.mul_le_mul_right _ vv).trans vb
  have hlJ : l < J := by omega
  have maps : ∀ A ∈ 𝒞.image (mask X' Y'), mask X Y A ∈ 𝒞.image (mask X Y) := by
    intro A hA; obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    rw [mask_mask XX YY]; exact mem_image_of_mem _ hB
  rw [card_eq_sum_card_fiberwise maps]
  push_cast
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun A₀ _ => ?_
  have wpos : ∀ V, IsUnit V → _ := fun V hV => HL (ρ (k + 1) (l + 1)) Rn V hV u' v' ul vl
  have fib := step_bound (R' := ρ (k + 1) (l + 1)) (Ra := ρ (k + 1) l) (Rb := ρ k (l + 1)) (δ := δ)
    (gr := fun g => line hm hkJ (er g)) (gc := fun g => line hn hlJ (ec g)) (A₀ := A₀)
    hη hη1 h1 h2 (Real.exp_pos _).le wpos XX YY (fun g l' => line_mem hm hkJ (er g) l')
      (fun g l' => line_mem hn hlJ (ec g) l')
      (badr := badr) (badc := badc) (by
        intro i hi
        obtain ⟨g, l', a1, a2⟩ := cover_line b0 hm hkJ i hi
        by_cases hg : grp (m := m) b (k * u + g) ⊆ badr
        · exact Or.inl (hg a2)
        · obtain ⟨g', rfl⟩ := cr g hg
          exact Or.inr ⟨g', l', a1⟩) (by
        intro i hi
        obtain ⟨g, l', a1, a2⟩ := cover_line b0 hn hlJ i hi
        by_cases hg : grp (m := n) b (l * v + g) ⊆ badc
        · exact Or.inl (hg a2)
        · obtain ⟨g', rfl⟩ := cc g hg
          exact Or.inr ⟨g', l', a1⟩)
      ({A ∈ 𝒞.image (mask X' Y') | mask X Y A = A₀}) (by
        intro A hA
        obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hA1
        exact ordered_step b0 hm hn (h𝒞 B hB) hkJ hlJ er ec her hec hA2)
  rw [dX, dY, cX, cY, Fintype.card_fin, Fintype.card_fin] at fib
  refine fib.trans ?_
  have A := step_arith (n := n) (u := u) (v := v) (b := b) (s := max u' v') (br := #badr) (bc := #badc) (m := m)
    (R := ρ k l) (R' := ρ (k + 1) (l + 1)) (Ra := ρ (k + 1) l) (Rb := ρ k (l + 1)) (δ := δ) (w := w)
    (x := ((k * (u * b) : ℕ) : ℝ)) (y := ((l * (v * b) : ℕ) : ℝ)) H0 H1 cle ζ0
    (by
      have : k * (u * b) ≤ l * (v * b) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ uv)
      exact_mod_cast this)
    (by
      have : l * (v * b) ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) yn
      exact_mod_cast this) (by positivity) (by exact_mod_cast mono) (by positivity)
    (by
      have : (ρ k (l + 1) : ℝ) + ρ (k + 1) l ≤ ρ (k + 1) (l + 1) + ρ k l := by exact_mod_cast sup
      linarith) (max_le (uu.trans uv) vv)
  refine A.trans (le_of_eq ?_)
  unfold stepError
  congr 1
  push_cast
  ring

end
end MarginEntropy
