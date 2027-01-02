module

public import Review.NearFair.NearSparse.Geometry

@[expose] public section

/-! # The deterministic nearly-two-sparse reduction -/

namespace NearFair.NearSparse

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

theorem l2norm_restrict_sq {n : ℕ} (S : Finset (Fin n)) (y : Fin n → ℝ) :
    l2norm (restrictTo S y) ^ 2 = ∑ i ∈ S, y i ^ 2 := by
  rw [l2norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp [restrictTo, ite_pow, sum_ite_mem]

theorem l2norm_restrict_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (y : Fin n → ℝ) : l2norm (restrictTo S y) ≤ l2norm (restrictTo T y) := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp only [restrictTo, ite_eq_left hi, ite_eq_left (hST hi), le_refl]
  · simp only [restrictTo, ite_eq_right hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

theorem exists_large_head {n : ℕ} (y : Fin n → ℝ) (S : Finset (Fin n))
    (hy : l2norm y = 1) (hS : S.card ≤ 2) {κ : ℝ} (hκ : κ ≤ 1 / 4)
    (ht : l2norm (restrictTo Sᶜ y) ≤ κ) :
    ∃ u ∈ S, (17 : ℝ) / 25 ≤ |y u| := by
  by_contra hno
  push Not at hno
  have hs : (∑ i ∈ S, y i ^ 2) ≤ 2 * ((17 : ℝ) / 25) ^ 2 := by
    have hpt : ∀ i ∈ S, y i ^ 2 ≤ ((17 : ℝ) / 25) ^ 2 := by
      intro i hi
      have h := hno i hi
      nlinarith [sq_abs (y i), abs_nonneg (y i)]
    calc (∑ i ∈ S, y i ^ 2) ≤ ∑ _i ∈ S, ((17 : ℝ) / 25) ^ 2 := sum_le_sum hpt
      _ = (S.card : ℝ) * ((17 : ℝ) / 25) ^ 2 := by simp
      _ ≤ 2 * ((17 : ℝ) / 25) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  have htail : (∑ i ∈ Sᶜ, y i ^ 2) ≤ (1 : ℝ) / 16 := by
    have hpos : 0 ≤ l2norm (restrictTo Sᶜ y) := Real.sqrt_nonneg _
    have he := l2norm_restrict_sq Sᶜ y
    nlinarith
  have hy' : (∑ i, y i ^ 2) = 1 := by
    have he : l2norm y ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [hy] at he
    norm_num at he
    exact he.symm
  have he := sum_add_sum_compl S (fun i => y i ^ 2)
  rw [hy'] at he
  norm_num at hs
  linarith

theorem exists_pair_cover {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) (hS : S.card ≤ 2)
    (u : Fin n) (hu : u ∈ S) : ∃ v : Fin n, u ≠ v ∧ S ⊆ {u, v} := by
  classical
  have hc : (S.erase u).card ≤ 1 := by rw [card_erase_of_mem hu]; omega
  by_cases hnon : (S.erase u).Nonempty
  · obtain ⟨v, hv⟩ := hnon
    refine ⟨v, (mem_erase.mp hv).1.symm, ?_⟩
    intro i hi
    by_cases hiu : i = u
    · simp [hiu]
    · have hiv : i = v := card_le_one_iff.mp hc (mem_erase.mpr ⟨hiu, hi⟩) hv
      simp [hiv]
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨v, hv⟩ := exists_ne u
    refine ⟨v, hv.symm, ?_⟩
    intro i hi
    have hiu : i = u := by
      by_contra h
      exact hnon ⟨i, mem_erase.mpr ⟨h, hi⟩⟩
    simp [hiu]

theorem exists_two_head {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (S : Finset (Fin n))
    (hy : l2norm y = 1) (hS : S.card ≤ 2) {κ : ℝ} (hκ : κ ≤ 1 / 4)
    (ht : l2norm (restrictTo Sᶜ y) ≤ κ) :
    ∃ u v : Fin n, u ≠ v ∧ (17 : ℝ) / 25 ≤ |y u| ∧
      l2norm (restrictTo ({u, v} : Finset (Fin n))ᶜ y) ≤ κ := by
  obtain ⟨u, hu, hyu⟩ := exists_large_head y S hy hS hκ ht
  obtain ⟨v, huv, hcover⟩ := exists_pair_cover hn S hS u hu
  refine ⟨u, v, huv, hyu, (l2norm_restrict_mono (compl_subset_compl.mpr hcover) y).trans ht⟩

theorem two_head_decomposition {m : ℕ} (y : Fin m → ℝ) (u v : Fin m) (huv : u ≠ v) :
    ∀ i, y i = (if i = u then y u else 0) + (if i = v then y v else 0) +
      restrictTo ({u, v} : Finset (Fin m))ᶜ y i := by
  intro i
  by_cases hiu : i = u
  · subst i
    simp [restrictTo, huv]
  · by_cases hiv : i = v
    · subst i
      simp [restrictTo, huv.symm]
    · simp [restrictTo, hiu, hiv]

theorem two_head_equation {m n : ℕ} (W : Fin m → Fin n → Bool) (y : Fin m → ℝ)
    (u v : Fin m) (huv : u ≠ v) (hker : signAction (fun j i => W i j) y = 0) :
    ∀ j, y u * signValue (W u j) + y v * signValue (W v j) =
      -signSum (restrictTo ({u, v} : Finset (Fin m))ᶜ y) (fun i => W i j) := by
  intro j
  have h := congrFun hker j
  change (∑ i, signValue (W i j) * y i) = 0 at h
  have he : (∑ i, signValue (W i j) * y i) =
      signValue (W u j) * y u + signValue (W v j) * y v +
        signSum (restrictTo ({u, v} : Finset (Fin m))ᶜ y) (fun i => W i j) := by
    conv_lhs => arg 2; ext i; rw [two_head_decomposition y u v huv i]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rfl
  rw [he] at h
  nlinarith

theorem kernel_two_head_near_family {p K κ : ℝ} (hK : 1 ≤ K)
    (hκ : κ ≤ 1 / (200 * K)) {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : CenteredNormEvent p K (fun j i => W i j)) (y : Fin m → ℝ)
    (u v : Fin m) (huv : u ≠ v) (hyu : (17 : ℝ) / 25 ≤ |y u|)
    (ht : l2norm (restrictTo ({u, v} : Finset (Fin m))ᶜ y) ≤ κ)
    (hker : signAction (fun j i => W i j) y = 0) :
    W u ∈ nearConstant n ∨ (y v ≠ 0 ∧ W v ∈ nearPair (W u)) := by
  let z := restrictTo ({u, v} : Finset (Fin m))ᶜ y
  let f := centeredAction p (fun j i => W i j) z
  let s := (2 * p - 1) * ∑ i, z i
  have hK0 : 0 < K := by linarith
  have hκK : K * κ ≤ (1 : ℝ) / 200 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * K)).mp hκ
    nlinarith
  have hf : l2norm f ≤ Real.sqrt (n : ℝ) / 200 := by
    have h := (hW z).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have h' := mul_le_mul_of_nonneg_right hκK (Real.sqrt_nonneg (n : ℝ))
    dsimp [f]
    nlinarith
  apply residual_near_family (W u) (W v) f hyu hf (s := s)
  intro j
  rw [two_head_equation W y u v huv hker j]
  dsimp [s, f, centeredAction]
  ring

theorem kernel_sparse_tail_near_family {p K κ : ℝ} (hK : 1 ≤ K)
    (hκ : κ ≤ 1 / (200 * K)) {m n : ℕ} (hm : 2 ≤ m)
    (W : Fin m → Fin n → Bool) (hW : CenteredNormEvent p K (fun j i => W i j))
    (y : Fin m → ℝ) (hy : l2norm y = 1) (S : Finset (Fin m)) (hS : S.card ≤ 2)
    (ht : l2norm (restrictTo Sᶜ y) ≤ κ) (hker : signAction (fun j i => W i j) y = 0) :
    ∃ u v : Fin m, u ≠ v ∧ (17 : ℝ) / 25 ≤ |y u| ∧
      (W u ∈ nearConstant n ∨ (y v ≠ 0 ∧ W v ∈ nearPair (W u))) := by
  have hκ' : κ ≤ (1 : ℝ) / 4 := by
    have hK0 : 0 < K := by linarith
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * K)).mp hκ
    by_contra hnot
    have hkpos : 0 < κ := by linarith
    have hm := mul_le_mul_of_nonneg_left hK hkpos.le
    nlinarith
  obtain ⟨u, v, huv, hyu, htail⟩ := exists_two_head hm y S hy hS hκ' ht
  exact ⟨u, v, huv, hyu, kernel_two_head_near_family hK hκ W hW y u v huv hyu htail hker⟩

end

end NearFair.NearSparse
