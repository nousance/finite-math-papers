module

public import Review.MarginGainProof.OneUse

@[expose] public section

/-! # One relation in a square table

The second use of Lemma B: M = n and constant target lists. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood MarginSingle
open scoped Classical

/-- A relation over O with an entry 0, an entry 1, many entries of both parities, a constant image and
a further property of its reductions. -/
def OneRel {n : ℕ} (Q : ∀ s : ℕ, (Fin n → ZMod (2 ^ s)) → Prop) (X : Table n n) : Prop :=
  ∃ v : Fin n → OddQ, (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
    (∀ u : ZMod 2, ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | par (v i) = u}) ∧
      (∃ q, ∀ j, ∑ i, (if X i j then v i else 0) = q) ∧ ∀ s, 1 ≤ s → Q s fun i => red s (v i)

/-- Only the final collection of arrays needs a size bound. -/
theorem square_top {η δ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) (r₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → r ≤ r₀ → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ Q : ∀ s : ℕ, (Fin n → ZMod (2 ^ s)) → Prop,
        (let s := MarginSingle.top δ p n
         1 ≤ s → #{u : Fin n → ZMod (2 ^ s) | Q s u} ≤ n ^ 2 * (2 ^ s) ^ (n - r - 1)) →
          (#{X : Table n n | Reg a a X ∧ OneRel Q X} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
            Real.exp (-((1 - δ) * r * n * Real.binEntropy p) + ε * n) := by
  obtain ⟨e, he⟩ : ∃ e, e = ε / 5 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  obtain ⟨θ, θ0, M₀, H⟩ := single_count hη hη1 one_pos hδ hδ1 e0 (show (0 : ℝ) < r₀ + 1 by positivity)
  obtain ⟨M₁, L⟩ := regular_lower hη e0
  obtain ⟨m₄, hl4⟩ := log_small (show 0 < e / 3 by positivity)
  refine ⟨max (max M₀ M₁) (max m₄ (max ⌈4 / η⌉₊ (max (r₀ + 2) ⌈(r₀ + 1) / e⌉₊))), ?_⟩
  intro n r hn hr p p1 p2 a ha Q cQ
  have n1 : 1 ≤ n := by omega
  have nr1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have n4 : 4 ≤ η * n := by
    have : (⌈4 / η⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ n)
    have := (Nat.le_ceil (4 / η)).trans this
    rw [div_le_iff₀ hη] at this; linarith
  have r0e : (r₀ : ℝ) + 1 ≤ e * n := by
    have : (⌈(r₀ + 1) / e⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(r₀ + 1) / e⌉₊ ≤ n)
    have := (Nat.le_ceil ((r₀ + 1) / e)).trans this
    rw [div_le_iff₀ e0] at this; linarith
  have rr : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have h0 : η ≤ h := hh ▸ entropy_lower hη p1 p2
  have h1 : h ≤ 1 := hh ▸ entropy_le_one p
  obtain ⟨tp, htp⟩ : ∃ x, x = MarginSingle.top δ p n := ⟨_, rfl⟩
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have T1 : (1 - δ) * n * h ≤ tp * Real.log 2 + 1 := by
    have := Nat.lt_floor_add_one ((1 - δ) * n * Real.binEntropy p / Real.log 2)
    rw [show ⌊(1 - δ) * n * Real.binEntropy p / Real.log 2⌋₊ = tp from htp.symm, div_lt_iff₀ (by linarith), ← hh] at this
    linarith
  have tp1 : 1 ≤ tp := by
    have : (1 / 2 : ℝ) * n * η ≤ (1 - δ) * n * h := by
      have : (0 : ℝ) ≤ 1 - δ := by linarith
      gcongr; linarith
    have : (0 : ℝ) < tp * Real.log 2 := by linarith
    have : tp ≠ 0 := by rintro rfl; simp at this
    omega
  let 𝒞 : ∀ s, Finset (Pair n n s) := fun s =>
    {q | (1 ≤ s → Q s q.1) ∧ ∃ d, q.2 = (fun _ => d) ∧ n • d = a • ∑ i, q.1 i}
  have lists : ∀ s u, #{ω | (u, ω) ∈ 𝒞 s} ≤ n := by
    intro s u
    have few := few_constants (r := 1) n1 (fun _ => s) (fun _ => a • ∑ i, u i)
    rw [pow_one] at few
    refine le_trans (card_le_card (t := image (fun (d : Grp fun _ : Fin 1 => s) (_ : Fin n) => d 0) ({d | n • d = fun _ => a • ∑ i, u i} : Finset _)) ?_)
      (card_image_le.trans few)
    intro ω hω
    obtain ⟨-, -, d, hd, hd'⟩ := mem_filter.1 (mem_filter.1 hω).2
    exact mem_image.2 ⟨fun _ => d, mem_filter.2 ⟨mem_univ _, funext fun _ => hd'⟩, hd.symm⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2 ^ tp := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_two_pow
  have last : #(𝒞 tp) ≤ n ^ 2 * G ^ (n - r - 1) * n := by
    have sub : 𝒞 tp ⊆ ((univ.filter fun u => Q tp u).sigma (fun u => univ.filter fun ω => (u, ω) ∈ 𝒞 tp)).image fun q => (q.1, q.2) := by
      rintro ⟨u, ω⟩ hq
      exact mem_image.2 ⟨⟨u, ω⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1 tp1⟩, mem_filter.2 ⟨mem_univ _, hq⟩⟩, rfl⟩
    calc _ ≤ _ := (card_le_card sub).trans card_image_le
      _ = ∑ u ∈ univ.filter (fun u => Q tp u), #{ω | (u, ω) ∈ 𝒞 tp} := card_sigma _ _
      _ ≤ ∑ _u ∈ univ.filter (fun u => Q tp u), n := sum_le_sum fun u _ => lists tp u
      _ = #(univ.filter fun u => Q tp u) * n := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by rw [hG]; rw [htp] at tp1 ⊢; exact Nat.mul_le_mul_right _ (cQ tp1)
  have R := H n n (by omega) le_rfl (by rw [one_mul]) p p1 p2 a ha (fun _ => a) (fun j => by rw [ha, sub_self, abs_zero]; positivity) 𝒞
    (fun s _ u => (lists s u).trans (Nat.le_mul_of_pos_right _ (by positivity))) (n ^ 2 * G ^ (n - r - 1) * n) (by rw [← htp]; exact last)
  rw [MarginSingle.prob_count, ← htp] at R
  have low := L n n (by omega) le_rfl p p1 p2 a a ha ha
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  rw [← hω] at R low
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  rw [← hT] at low ⊢
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at low
  have sub : (#{X : Table n n | Reg a a X ∧ OneRel Q X} : ℝ) ≤
      #{Z : Fin n → Fin n → Bool | margins a (fun _ => a) Z ∧ Witness tp 𝒞 fun i j => Z j i} := by
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun X j i => X i j) ?_ ?_)
    swap
    · intro X _ X' _ h; funext i j; exact congrFun (congrFun h j) i
    intro X hX
    obtain ⟨-, reg, v, ⟨i₀, h0⟩, ⟨i₁, h1⟩, both, ⟨q, hq⟩, vQ⟩ := mem_filter.1 (mem_coe.1 hX)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, reg, fun i => (v i : ℚ), fun i => (v i).2, ⟨i₀, congrArg Subtype.val h0⟩, ⟨i₁, congrArg Subtype.val h1⟩, ?_, ?_⟩)
    · intro u
      refine (both u).trans_le (le_of_eq ?_)
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, par_eq]
    · intro s _
      have e2 : ∀ j, (∑ i, if X i j then (v i : ℚ) else 0) = (q : ℚ) := by
        intro j; rw [← hq j]; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> rfl
      refine mem_filter.2 ⟨mem_univ _, fun hs => vQ s hs, red s q, funext fun j => ?_, ?_⟩
      · show reduce s (∑ i, if X i j then (v i : ℚ) else 0) = _
        rw [e2, reduce_red]
      · show n • red s q = a • ∑ i, red s (v i)
        rw [← map_sum, ← map_nsmul, ← map_nsmul]
        congr 1
        calc n • q = ∑ j : Fin n, ∑ i, (if X i j then v i else 0) := by simp [hq]
          _ = _ := by
            rw [sum_comm, smul_sum]
            apply sum_congr rfl; intro i _
            rw [← reg.1 i, sum_smul]
            apply sum_congr rfl; intro j _
            cases X i j <;> simp
  have Gr : (1 : ℝ) ≤ G := by exact_mod_cast G1
  have G0 : (0 : ℝ) < G := by linarith
  have gg : ((2 : ℝ) ^ tp) = G := by rw [hG]; push_cast; rfl
  have n3 : (n : ℝ) ^ 3 ≤ Real.exp (e * n) := by
    have l1 := hl4 n (by omega)
    calc (n : ℝ) ^ 3 = Real.exp ((3 : ℕ) * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0]
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  have Gi : (G : ℝ)⁻¹ ^ r ≤ Real.exp (-((1 - δ) * r * n * h) + e * n) := by
    have e1 : (G : ℝ)⁻¹ = Real.exp (-(tp * Real.log 2)) := by
      rw [← gg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [e1, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have : (r : ℝ) * ((1 - δ) * n * h) ≤ r * (tp * Real.log 2 + 1) := by gcongr
    linarith
  have big : ((n ^ 2 * G ^ (n - r - 1) * n : ℕ) : ℝ) * ((2 : ℝ) ^ tp) ^ (1 - n : ℤ) ≤ Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n)) := by
    rw [gg]; push_cast
    have : (G : ℝ) ^ (n - r - 1) * (G : ℝ) ^ (1 - n : ℤ) = (G : ℝ)⁻¹ ^ r := by
      rw [← zpow_natCast, ← zpow_add₀ G0.ne', inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    calc _ = (n : ℝ) ^ 3 * ((G : ℝ) ^ (n - r - 1) * (G : ℝ) ^ (1 - n : ℤ)) := by ring
      _ ≤ Real.exp (e * n) * Real.exp (-((1 - δ) * r * n * h) + e * n) := by rw [this]; gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have err : Real.exp (-((r₀ + 1 : ℝ) * n)) ≤ Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n)) := by
    apply Real.exp_le_exp.2
    have : (1 - δ) * r * n * h ≤ 1 * r₀ * n * 1 := by
      have : (0 : ℝ) ≤ 1 - δ := by linarith
      gcongr <;> linarith
    have : 0 ≤ e * n := by positivity
    linarith
  have two : (2 : ℝ) ≤ Real.exp (e * n) := by
    have : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    linarith [Real.add_one_le_exp (e * n)]
  have N0 := norma_nonneg p n n
  apply le_of_mul_le_mul_right (a := ω ^ n) _ (by positivity)
  calc _ ≤ _ := mul_le_mul_of_nonneg_right sub (by positivity)
    _ ≤ _ := R
    _ ≤ (Tt * ω ^ n * Real.exp (e * n)) * Real.exp (e * n) * (Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n)) + Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right low (Real.exp_pos _).le) (add_le_add big err) (by positivity) (by positivity)
    _ = (Tt * ω ^ n * Real.exp (e * n)) * Real.exp (e * n) * (2 * Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n))) := by ring
    _ ≤ (Tt * ω ^ n * Real.exp (e * n)) * Real.exp (e * n) * (Real.exp (e * n) * Real.exp (-((1 - δ) * r * n * h) + 2 * (e * n))) := by gcongr
    _ = Tt * Real.exp (e * n + e * n + e * n + (-((1 - δ) * r * n * h) + 2 * (e * n))) * ω ^ n := by simp only [Real.exp_add]; ring
    _ = _ := by rw [← hh, he]; congr 3; ring

theorem square_use {η δ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) (r₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n r : ℕ, n₀ ≤ n → r ≤ r₀ → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ Q : ∀ s : ℕ, (Fin n → ZMod (2 ^ s)) → Prop,
        (∀ s, 1 ≤ s → #{u : Fin n → ZMod (2 ^ s) | Q s u} ≤ n ^ 2 * (2 ^ s) ^ (n - r - 1)) →
          (#{X : Table n n | Reg a a X ∧ OneRel Q X} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
            Real.exp (-((1 - δ) * r * n * Real.binEntropy p) + ε * n) := by
  obtain ⟨N, h⟩ := square_top hη hη1 hδ hδ1 hε r₀
  exact ⟨N, fun n r hn hr p p1 p2 a ha Q cQ =>
    h n r hn hr p p1 p2 a ha Q (cQ _)⟩

end MarginGain
