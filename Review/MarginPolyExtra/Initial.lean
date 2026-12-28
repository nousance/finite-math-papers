module

public import Review.MarginPolyExtra.SeedCount

@[expose] public section

/-! # All but a small set of normalized arrays have good starting reductions

At the first loss of separation the previous word satisfies a digit test.
The loss from prescribing these digits can be made large enough to pay for
every layout, every precision, and three missing powers of the modulus. -/

noncomputable section
namespace MarginPoly.Start
open Finset MarginGood MarginLowRank MarginSingle
open scoped Classical

lemma choose_layout_size {n L : ℕ} {ξ Q : ℝ} (hn : 1 ≤ n) (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 16) (large : 16 ≤ ξ * n)
    (hQ : 4 * 4 ^ L * Q * (1 + Real.log n) ≤
      (⌊ξ * ((⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 : ℕ) : ℝ) / 8⌋₊ : ℝ)) :
    ∃ W : ℕ, 4 * (Q * rho 1 n) * 4 ^ L ≤ W ∧ W ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 ∧
      4 * W ≤ ⌊ξ * n⌋₊ ∧ 2 * ⌊ξ * n⌋₊ + 2 ≤ n ∧
      ξ * n / 2 ≤ (⌊ξ * n⌋₊ : ℝ) ∧ 4 ≤ ⌊ξ * n⌋₊ := by
  let f := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1
  let W := ⌊ξ * (f : ℝ) / 8⌋₊
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have fn : f ≤ n := by
    have bound : (n : ℝ) ^ (1 / 4 : ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le n1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    have le := Nat.floor_le (show 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) by positivity)
    exact (Nat.sub_le _ _).trans (Nat.cast_le.1 (le.trans bound))
  have wf : (W : ℝ) ≤ ξ * f / 8 := Nat.floor_le (by positivity)
  have wf' : (W : ℝ) ≤ f := by
    have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right hξ' f0]
  have h1 := Nat.floor_le (show 0 ≤ ξ * n by positivity)
  have h2 : ξ * n / 2 ≤ (⌊ξ * n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (ξ * n)]
  have wh : 4 * (W : ℝ) ≤ ⌊ξ * n⌋₊ := by
    linarith [mul_le_mul_of_nonneg_left (show (f : ℝ) ≤ n by exact_mod_cast fn) hξ.le]
  have room : 2 * (⌊ξ * n⌋₊ : ℝ) + 2 ≤ n := by
    linarith [mul_le_mul_of_nonneg_right hξ' (Nat.cast_nonneg n)]
  refine ⟨W, ?_, Nat.cast_le.1 wf', by exact_mod_cast wh, by exact_mod_cast room,
    h2, by exact_mod_cast (show (4 : ℝ) ≤ ⌊ξ * n⌋₊ by linarith)⟩
  simp only [rho, Nat.cast_one]
  change _ ≤ (W : ℝ) at hQ
  linarith

lemma filter_le_set {α : Type*} [Fintype α] (T : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ u, P u → u ∈ T) : #{u | P u} ≤ #T :=
  card_le_card fun u hu => h u (mem_filter.1 hu).2

/-- The starting exception size in the dyadic moment hypothesis follows from
the previously proved separation, digit, and goodness estimates. The same
exception works at every precision from S−J through S, for any fixed J. -/
theorem initial {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (J : ℕ) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      let S := MarginSingle.top δ p n
      ∃ E : Exception n, #{u | E S u} ≤ n ^ 2 * (2 ^ S) ^ (n - 3) ∧
        ∀ w : Lift n, Normal w → Both w → ¬ E S (vector w S) →
          ∀ t, S ≤ t + J → t ≤ S → Seed η p d t w := by
  obtain ⟨ξ₀, x0, H⟩ := most hη hη1 hδ hδ1
  let ξ := min ξ₀ (1 / 16)
  have ξ0 : 0 < ξ := by unfold ξ; positivity
  have ξ1 : ξ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨Q₀, H⟩ := H ξ ξ0 (min_le_left _ _) 15 (by norm_num)
  let Q := max Q₀ (11 / η)
  have Q1 : 11 / η ≤ Q := le_max_right _ _
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) Q1
  obtain ⟨θ, θ0, N₁, H⟩ := H Q (le_max_left _ _)
  let L := ⌈256 / ξ⌉₊ + 12
  have L12 : 12 ≤ L := by unfold L; omega
  have Lξ : 256 ≤ L * ξ := by
    rw [← div_le_iff₀ ξ0]
    unfold L; push_cast
    linarith [Nat.le_ceil (256 / ξ)]
  obtain ⟨N₂, Hg⟩ := quarter_growth (show 0 < 4 * 4 ^ L * Q by positivity) ξ0
  obtain ⟨N₃, Hp⟩ := precisions hη hδ hδ1
  obtain ⟨N₄, Hx⟩ := exists_nat_ge (16 / ξ)
  obtain ⟨N₅, Hθ⟩ := exists_nat_ge (1 / θ)
  obtain ⟨N₆, He⟩ := exists_nat_ge (2 * ((L : ℝ) + J) / η)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 1), ?_⟩
  intro n d hn p p1 p2 hd S
  have n1 : 1 ≤ n := by omega
  have xn : 16 ≤ ξ * n := by
    rw [mul_comm, ← div_le_iff₀ ξ0]
    exact Hx.trans (Nat.cast_le.2 (by omega))
  have θn : 1 ≤ θ * n := by
    rw [mul_comm, ← div_le_iff₀ θ0]
    exact Hθ.trans (Nat.cast_le.2 (by omega))
  have ηn : 2 * ((L : ℝ) + J) ≤ η * n := by
    rw [mul_comm η, ← div_le_iff₀ hη]
    exact He.trans (Nat.cast_le.2 (by omega))
  have ent := entropy_lower hη p1 p2
  have H0 : 0 < Real.binEntropy p := hη.trans_le ent
  have hδ' : 0 < 1 - δ := by linarith
  have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have large : L + J ≤ S := by
    apply Nat.le_floor
    rw [le_div_iff₀ l2, Nat.cast_add]
    calc _ ≤ ((L : ℝ) + J) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ 1 / 2 * (n : ℝ) * η := by linarith
      _ ≤ _ := by gcongr; linarith
  have Sn : S ≤ n := (Hp n d (by omega) p p1 p2 hd).2.le.trans (last_le n d)
  obtain ⟨W, WQ, Wf, Wh, room, half, big⟩ := choose_layout_size n1 ξ0 ξ1 xn (Hg n (by omega)).1
  refine ⟨fun s u => u ∈ failures ξ p Q n L s, ?_, ?_⟩
  · refine le_trans (@filter_le_set _ _ _ _ (fun _ => Classical.propDecidable _) ?_) (failures_count (ξ := ξ) (p := p) (Q := Q) (L := L) Sn n1 ?_)
    · exact fun _ hu => hu
    intro l leg t lt ts
    obtain ⟨h12, h13, h23, s2, s3, sz⟩ := leg
    have grt : Real.log (gr (fun _ : Fin 1 => t)) ≤ (1 - δ) * n * Real.binEntropy p := by
      rw [gr_one, Real.log_pow]
      have mul : (S : ℝ) * Real.log 2 ≤ (1 - δ) * n * Real.binEntropy p :=
        (le_div_iff₀ l2).1 (Nat.floor_le (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ts) l2.le) mul
    apply split_bad n1
    · apply digit_bad L12 lt (ts.trans Sn) (by rw [s2]; exact big) (by rw [s2]; exact Wh) WQ
      rw [s2]
      have u := mul_le_mul_of_nonneg_right Lξ (Nat.cast_nonneg n)
      have v := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg L)
      linarith
    · exact H n n 1 1 (by omega) le_rfl (by rw [Nat.cast_one]; exact θn) le_rfl le_rfl
        (by linarith) p p1 p2 _ grt _ _ _ h12 h13 h23 s2 s3 sz _
  · intro w norm both ok t ht ts
    obtain ⟨l, leg, fix, many⟩ := layout norm both rfl room (by omega : 2 * W ≤ ⌊ξ * n⌋₊) Wf
    have start : Separated (J₂ l) (Q * rho 1 n) (array w L) := by
      intro z hz u
      refine le_trans ?_ (initial_separated (L := L) (by omega) _ _ many z hz u)
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact seed_of_ready leg hη p1 p2 hd xn Q1 (walk leg fix (by omega : 0 < L) start ok t
      (by omega) ts)

end MarginPoly.Start
