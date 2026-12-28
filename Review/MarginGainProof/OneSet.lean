module

public import Review.MarginGainProof.Shortage

@[expose] public section

/-! # The bound for one set U -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

/-- Tables with k given parity relations on U and fewer than k rational ones. -/
def Short1 {m n k : ℕ} (a c : ℕ) (U : Finset (Fin m)) (w : Fin k → Fin m → ZMod 2) (q : Fin k → ZMod 2) (X : Table m n) : Prop :=
  Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
    Module.finrank ℚ (rel (inner U X)) < k

/-- The parity relations as an event for the rows of U. -/
lemma parity_event {m n k a : ℕ} (U : Finset (Fin m)) (P : Fin k ↪ Fin m) (hP : ∀ b, P b ∈ U) (w : Fin k → Fin m → ZMod 2)
    (hw : ∀ b b', w b (P b') = if b = b' then 1 else 0) (sup : ∀ b, ∀ i ∉ U, w b i = 0) (q : Fin k → ZMod 2) :
    ∃ Ev : Finset ({i // i ∈ U} → Fin n → Bool), #Ev ≤ n.choose a ^ (#U - k) ∧
      ∀ X : Table m n, (∀ i, ∑ j, (X i j).toNat = a) → (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) → inner U X ∈ Ev := by
  obtain ⟨Ev, h1, h2⟩ := par_set (n := n) a (⟨fun b => ⟨P b, hP b⟩, fun b b' h => P.injective (congrArg Subtype.val h)⟩ : Fin k ↪ {i // i ∈ U})
    (fun b i => w b i) (fun b b' => hw b b') fun b _ => q b
  rw [Fintype.card_coe] at h2
  refine ⟨Ev, h2, fun X r h => (h1 _).2 ⟨fun i => r i, fun b j => ?_⟩⟩
  rw [← h b j, ← Fintype.sum_subtype_add_sum_subtype (· ∈ U) (fun i => if X i j then w b i else 0)]
  have : ∑ i : {i // ¬ i ∈ U}, (if X i j then w b i else 0) = 0 :=
    sum_eq_zero fun i _ => by rw [sup b i i.2, ite_self]
  rw [this, add_zero]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The two cases of the dichotomy. -/
def Case {M n : ℕ} (W : ℕ) (T : Submodule ℚ (Fin n → ℚ)) (Z : Fin n → Fin M → Bool) : Prop := Mixed T Z ∨ Odd2 W T Z

lemma or_count {α : Type*} [Fintype α] (A B C D : α → Prop) (h : ∀ x, D x → B x ∨ C x) :
    (#{x | A x ∧ D x} : ℝ) ≤ #{x | A x ∧ B x} + #{x | A x ∧ C x} := by
  have : (univ.filter fun x => A x ∧ D x) ⊆ (univ.filter fun x => A x ∧ B x) ∪ univ.filter fun x => A x ∧ C x := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    rcases h x h2 with h3 | h3
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h3⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h3⟩)
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

theorem one_set {η lam ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hl : 0 < lam) (hl1 : lam ≤ 1) (hε : 0 < ε) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ α > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n W : ℕ, m₀ ≤ m → m ≤ n → lam * n ≤ m → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ W → (W : ℝ) ≤ α * m / Real.log m →
        ∀ (U : Finset (Fin m)) (P : Fin k ↪ Fin m) (w : Fin k → Fin m → ZMod 2) (q : Fin k → ZMod 2), #U ≤ k * W →
          (∀ b, P b ∈ U) → (∀ b b', w b (P b') = if b = b' then 1 else 0) → (∀ b, ∀ i ∉ U, w b i = 0) →
            (#{X : Table m n | Short1 a c U w q X} : ℝ) ≤ (#{X : Table m n | Reg a c X} : ℝ) *
              Real.exp (-(k * n * Real.binEntropy p) - η * lam / 4 * n + 8 * ε * (k + 1) * n) := by
  obtain ⟨M₁, EX⟩ := expose hη hε
  obtain ⟨θ, θ0, M₂, MX⟩ := mixed_count hη hη1 (show (0 : ℝ) < 2 / lam by positivity) hε
  obtain ⟨M₃, OD⟩ := odd2_count hη hε
  obtain ⟨-, -, -, ν₀, ν00, few⟩ := small_entropy hε
  obtain ⟨ν, hν⟩ : ∃ x, x = min (ν₀ / 2) (min (θ / 2) (min (1 / 4) (ε / 2))) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ ν₀ / 2 := by rw [hν]; exact min_le_left _ _
  have ν2 : ν ≤ θ / 2 := by rw [hν]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ν3 : ν ≤ 1 / 4 := by rw [hν]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ν4 : ν ≤ ε / 2 := by rw [hν]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨α, α0, m₃, S1⟩ := scale_first hε ν0 one_pos (k + 1)
  obtain ⟨m₄, hl4⟩ := log_small (show 0 < ε / 4 by positivity)
  refine ⟨α, α0, max (max (2 * M₁) (2 * M₂)) (max (max (2 * M₃) m₃) (max m₄ (max 4 ⌈2 / ε⌉₊))), ?_⟩
  intro m n W hm mn lm p p1 p2 a c ha hc W1 W2 U P w q cU hP hw sup
  have m1 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := by linarith
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have εn : 2 ≤ ε * n := by
    have : (⌈2 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈2 / ε⌉₊ ≤ m)
    have := (Nat.le_ceil (2 / ε)).trans this
    rw [div_le_iff₀ hε] at this
    have : ε * m ≤ ε * n := by gcongr
    linarith
  obtain ⟨W₀, hW₀⟩ : ∃ x, x = ⌊α * m / Real.log m⌋₊ := ⟨_, rfl⟩
  have WW : W ≤ W₀ := by rw [hW₀]; exact Nat.le_floor W2
  have SS := fun s M (h : s ≤ (k + 1) * W₀) (h' : M + s = m) =>
    S1 m n (k + 1) (k + 1) s M W₀ (by omega) mn (by omega) le_rfl le_rfl hW₀ h h'
  obtain ⟨-, -, -, w4, -⟩ := SS 0 m (Nat.zero_le _) (by omega)
  have w4' : (((k + 1) * W : ℕ) : ℝ) ≤ ν * m := le_trans (by exact_mod_cast Nat.mul_le_mul_left _ WW) w4
  obtain ⟨e, he⟩ : ∃ x, x = #U := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ x, x = m - e := ⟨_, rfl⟩
  have eW : e + W ≤ (k + 1) * W := by rw [he, add_mul, one_mul]; omega
  have eWr : (e : ℝ) + W ≤ ν * m := le_trans (by exact_mod_cast eW) w4'
  have eW4 : 4 * (e + W) ≤ m := by
    have : ν * m ≤ 1 / 4 * m := by gcongr
    have : (4 : ℝ) * (e + W) ≤ m := by linarith
    exact_mod_cast this
  have Me : M + e = m := by omega
  have M2 : m ≤ 2 * M := by omega
  have M2r : (m : ℝ) ≤ 2 * M := by exact_mod_cast M2
  have Mm : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
  have M0 : 0 < M := by omega
  have cσ : Fintype.card {i : Fin m // i ∉ U} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
  let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cσ).symm
  obtain ⟨Ev, cEv, mEv⟩ := parity_event (n := n) (a := a) U P hP w hw sup q
  have ke : k ≤ e := by
    have : univ.map P ⊆ U := by intro i hi; obtain ⟨b, -, rfl⟩ := mem_map.1 hi; exact hP b
    have := card_le_card this
    rw [card_map, card_univ, Fintype.card_fin] at this; omega
  obtain ⟨H, hH⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have H0 : η ≤ H := hH ▸ entropy_lower hη p1 p2
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ωe : ω = Real.exp (-(n * H)) := by rw [hω, hH]; exact weight_exp p0 p1' ha
  have ω0 : 0 < ω := by rw [ωe]; positivity
  have rt := row_total p0.le p1'.le n a
  rw [← hω] at rt
  obtain ⟨E, hE⟩ : ∃ x, x = ε * n * (k + 1) := ⟨_, rfl⟩
  have En : ε * n ≤ E := by rw [hE]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  obtain ⟨c₁, hc₁⟩ : ∃ x, x = η * lam / 4 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have c11 : c₁ ≤ η := by
    rw [hc₁]; have : η * lam ≤ η * 1 := by gcongr
    linarith
  -- the other rows
  have shift : ∀ s ≤ e + W, ∀ M', M' + s = m → Real.exp (n * (s / M' : ℝ)) * (n : ℝ) ^ s ≤ Real.exp E := by
    intro s hs M' h
    obtain ⟨-, -, -, -, g⟩ := SS s M' (hs.trans (eW.trans (Nat.mul_le_mul_left _ WW))) h
    rw [hE]; exact_mod_cast g
  have hR : ∀ A ∈ Ev, (∀ j, ∑ i, (A i j).toNat ≤ c) →
      (#{Z : Fin n → Fin M → Bool | margins a (left (fun _ => c) A) Z ∧ Case W (rows A) Z} : ℝ) *
        MarginLower.rowWeight p n a ^ M ≤ norma p M n * (Real.exp (-(c₁ * n) + 6 * E)) := by
    intro A _ hA
    have rk := rows_rank A
    rw [Fintype.card_coe, ← he] at rk
    have h1 := MX M e n (by omega) (by omega) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]; linarith) p p1 p2 a ha (left (fun _ => c) A) (by
        intro j
        have x1 : ∑ i, (A i j).toNat ≤ e := by
          calc _ ≤ ∑ _i : {i // i ∈ U}, 1 := sum_le_sum fun i _ => Bool.toNat_le _
            _ = e := by simp [he]
        have x2 : ((left (fun _ => c) A j : ℕ) : ℝ) = c - ((∑ i, (A i j).toNat : ℕ) : ℝ) := by
          unfold left; rw [Nat.cast_sub (hA j)]
        obtain ⟨x, hx⟩ : ∃ x, x = ∑ i, (A i j).toNat := ⟨_, rfl⟩
        rw [x2, ← hx, hc]
        rw [← hx] at x1
        have x1' : (x : ℝ) ≤ e := by exact_mod_cast x1
        have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
        have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
        have mr : (m : ℝ) = M + e := by exact_mod_cast Me.symm
        have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
        have : (e : ℝ) ≤ θ * M := by
          calc (e : ℝ) ≤ ν * m := by linarith
            _ ≤ θ / 2 * (2 * M) := by gcongr
            _ = _ := by ring
        have pe : p * e ≤ 1 * e := by gcongr
        have pe0 : 0 ≤ p * e := by positivity
        rw [abs_le, mr]
        constructor <;> linarith) (rows A) rk (one_rows A)
    have h2 := OD M W (e + 1) n (by omega) (by omega) p p1 p2 a (left (fun _ => c) A) (rows A) rk (Real.exp E) (Real.exp E)
      ((few M W (by
        have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
        calc (W : ℝ) ≤ ν * m := by linarith
          _ ≤ ν₀ / 2 * (2 * M) := by gcongr
          _ = _ := by ring)).trans (Real.exp_le_exp.2 (le_trans (by gcongr; linarith) En)))
      (by
        intro f hf
        have g := shift (e + f) (by omega) (M - f) (by omega)
        refine le_trans ?_ g
        have : (1 : ℝ) ≤ n := by linarith
        gcongr
        · push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
        · omega)
    obtain ⟨a1, ha1⟩ : ∃ x, x = (#{Z : Fin n → Fin M → Bool | margins a (left (fun _ => c) A) Z ∧ Mixed (rows A) Z} : ℝ) := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ x, x = (#{Z : Fin n → Fin M → Bool | margins a (left (fun _ => c) A) Z ∧ Odd2 W (rows A) Z} : ℝ) := ⟨_, rfl⟩
    have un : (#{Z : Fin n → Fin M → Bool | margins a (left (fun _ => c) A) Z ∧ Case W (rows A) Z} : ℝ) ≤ a1 + a2 := by
      rw [ha1, ha2]; exact or_count _ _ _ _ fun _ h => h
    rw [← ha1, ← hω] at h1
    rw [← ha2, ← hω] at h2
    rw [← hω]
    have N0 := norma_nonneg p M n
    have b1 : Real.exp (ε * n) * ((M : ℝ) ^ 2 * n * (2 * Real.exp (-(η / (2 * (2 / lam)) * n))) + Real.exp (-n)) ≤
        Real.exp (-(c₁ * n) + 3 * E) := by
      have r1 : η / (2 * (2 / lam)) = c₁ := by rw [hc₁]; field_simp; ring
      rw [r1]
      have r2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(c₁ * n)) := by
        apply Real.exp_le_exp.2
        have : c₁ * n ≤ 1 * n := by gcongr; linarith
        linarith
      have r3 : (M : ℝ) ^ 2 * n * 2 ≤ Real.exp (ε * n) := by
        have l1 := hl4 n (by omega)
        calc (M : ℝ) ^ 2 * n * 2 ≤ (n : ℝ) ^ 2 * n * n := by gcongr <;> linarith
          _ = (n : ℝ) ^ 4 := by ring
          _ = Real.exp ((4 : ℕ) * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0]
          _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
      have r4 : (1 : ℝ) ≤ Real.exp (ε * n) := Real.one_le_exp (by positivity)
      have r5 : (2 : ℝ) ≤ Real.exp (ε * n) := by linarith [Real.add_one_le_exp (ε * n)]
      calc _ ≤ Real.exp (ε * n) * (Real.exp (ε * n) * Real.exp (-(c₁ * n)) + Real.exp (ε * n) * Real.exp (-(c₁ * n))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
            · calc _ = (M : ℝ) ^ 2 * n * 2 * Real.exp (-(c₁ * n)) := by ring
                _ ≤ _ := by gcongr
            · exact r2.trans (le_mul_of_one_le_left (Real.exp_pos _).le r4)
        _ = 2 * (Real.exp (ε * n) * (Real.exp (ε * n) * Real.exp (-(c₁ * n)))) := by ring
        _ ≤ Real.exp (ε * n) * (Real.exp (ε * n) * (Real.exp (ε * n) * Real.exp (-(c₁ * n)))) := by gcongr
        _ = Real.exp (-(c₁ * n) + 3 * (ε * n)) := by simp only [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by apply Real.exp_le_exp.2; linarith
    have b2 : Real.exp E * (2 ^ (e + 1) * (ω * (Real.exp (ε * n) * Real.exp E))) ≤ Real.exp (-(c₁ * n) + 4 * E) := by
      have r1 : (2 : ℝ) ^ (e + 1) ≤ Real.exp E := by
        refine (pow_two_exp _).trans (Real.exp_le_exp.2 ?_)
        push_cast
        have : ν * m ≤ ε / 2 * n := by gcongr
        have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
        linarith
      have r2 : ω ≤ Real.exp (-(c₁ * n)) := by
        rw [ωe]; apply Real.exp_le_exp.2
        have : c₁ * n ≤ H * n := by gcongr; linarith
        linarith
      calc _ ≤ Real.exp E * (Real.exp E * (Real.exp (-(c₁ * n)) * (Real.exp E * Real.exp E))) := by gcongr
        _ = _ := by simp only [← Real.exp_add]; congr 1; ring
    have r5 : (2 : ℝ) ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
    have E0 : 0 ≤ E := by linarith
    calc _ ≤ (a1 + a2) * ω ^ M := by gcongr
      _ = a1 * ω ^ M + a2 * ω ^ M := by ring
      _ ≤ norma p M n * Real.exp (-(c₁ * n) + 3 * E) + norma p M n * Real.exp (-(c₁ * n) + 4 * E) :=
          add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ ≤ norma p M n * Real.exp (-(c₁ * n) + 5 * E) + norma p M n * Real.exp (-(c₁ * n) + 5 * E) := by
          gcongr <;> linarith
      _ = norma p M n * (2 * Real.exp (-(c₁ * n) + 5 * E)) := by ring
      _ ≤ norma p M n * (Real.exp E * Real.exp (-(c₁ * n) + 5 * E)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have final := EX m M e n Me (by omega) mn p p1 p2 a c ha hc U σ Ev (fun A Z => Case W (rows A) Z)
    _ (Real.exp_pos _).le hR
  have c0 : 0 < c := by
    have : (0 : ℝ) < c := by rw [hc]; positivity
    exact_mod_cast this
  have sub : (#{X : Table m n | Short1 a c U w q X} : ℝ) ≤
      #{X : Table m n | Reg a c X ∧ inner U X ∈ Ev ∧ Case W (rows (inner U X)) (outer σ X)} := by
    refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
    obtain ⟨-, reg, def', par', few'⟩ := mem_filter.1 hX
    have rk : (tab ℝ X).rank ≤ m := (Matrix.rank_le_card_height _).trans (by simp)
    refine mem_filter.2 ⟨mem_univ _, reg, mEv X reg.1 par', ?_⟩
    refine dichotomy (by omega) c0 X reg (by omega) (by omega) U σ M0 (le_trans ?_ W1) few'
    exact Nat.floor_le_floor (by gcongr)
  refine sub.trans (final.trans ?_)
  rw [← hω, ← hH, ← hc₁]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have x1 : (#Ev : ℝ) * ω ^ e ≤ ω ^ k := by
    have : (#Ev : ℝ) ≤ (n.choose a : ℝ) ^ (e - k) := by rw [he]; exact_mod_cast cEv
    calc _ ≤ (n.choose a : ℝ) ^ (e - k) * ω ^ e := by gcongr
      _ = ((n.choose a : ℝ) * ω) ^ (e - k) * ω ^ k := by
          rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 1 * ω ^ k := by gcongr; exact pow_le_one₀ (by positivity) rt
      _ = _ := one_mul _
  have x2 : ω ^ k = Real.exp (-(k * n * H)) := by rw [ωe, ← Real.exp_natCast_mul]; congr 1; ring
  have x3 := shift e (by omega) M Me
  calc _ ≤ ω ^ k * Real.exp (-(c₁ * n) + 6 * E) * (Real.exp E * Real.exp E) := by gcongr
    _ = Real.exp (-(k * n * H) - c₁ * n + 8 * E) := by rw [x2]; simp only [← Real.exp_add]; congr 1; ring
    _ = _ := by rw [hE]; congr 1; ring

end MarginGain
