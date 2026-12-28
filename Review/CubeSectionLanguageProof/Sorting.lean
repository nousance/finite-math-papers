module

public import Review.CubeSectionLanguageProof.PowerSums
public import Review.CubeSectionLanguageProof.NecessaryCount
public import Review.CubeSectionLanguageProof.SparseDensities
public import Review.CubeSectionLanguageProof.Spectrum
public import Review.CubeSectionProof.FibrePowers

@[expose] public section

/-! # Theorem 1.4: the three items

The first item joins the well-ordering of the densities (`Spectrum`) and the count of dyadic numbers in a
set without increasing sequences (`SparseDensities`). For the second item, (CA) gives sums of boundedly
many powers of two (Theorem 11.3), of which there are polynomially many up to `2^k`; and without (CA)
Theorem 11.5 gives more counts above `2^(-b)` than every power of `k`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset Filter
open scoped Classical Topology

variable {L : Set Relation}

/-- Theorem 1.4, first item. -/
theorem sorting_one_proof (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ densities L) ∧
    Tendsto (fun k : ℕ => ((counts L k).ncard : ℝ) / 2^k) atTop (𝓝 0) :=
  ⟨no_increasing hr, sparse (no_increasing hr) (densities_le_one L) (counts L)
    fun k a ha => ⟨k, a, ha, rfl⟩⟩

/-- A list of powers of two with exponents at most `k` has its sum among the `sums`. -/
theorem list_sum_mem (k : ℕ) (E : List ℕ) (h : ∀ e ∈ E, e ≤ k) :
    (E.map (2 ^ ·)).sum ∈ CubeSections.sums k E.length := by
  induction E with
  | nil => simp [CubeSections.sums]
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, CubeSections.sums]
    refine mem_image.2 ⟨(2^e, (E.map (2 ^ ·)).sum), mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · exact mem_insert_of_mem (mem_image.2 ⟨e, mem_range.2 (by have := h e (by simp); omega), rfl⟩)
    · exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- A sum of at most `T` powers of two that is at most `2^k` is one of at most `(k+2)^T` numbers. -/
theorem mem_sums {T a k : ℕ} (h : IsPowerSum T a) (ha : a ≤ 2^k) : a ∈ CubeSections.sums k T := by
  obtain ⟨E, hE, rfl⟩ := h
  refine CubeSections.sums_mono k hE (list_sum_mem k E fun e he => ?_)
  have h1 : 2^e ≤ (E.map (2 ^ ·)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨e, he, rfl⟩)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans ha)

/-- If the counts at least `α 2^k` are sums of boundedly many powers of two, they are polynomially many. -/
theorem polynomial_of_sums {α : ℝ} {T : ℕ}
    (h : ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a → IsPowerSum T a) :
    ∃ C e : ℕ, ∀ k, {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e := by
  refine ⟨2^T, T, fun k => ?_⟩
  have hsub : {a ∈ counts L k | α * 2^k ≤ a} ⊆ (CubeSections.sums k T : Set ℕ) :=
    fun a ha => mem_coe.2 (mem_sums (h k a ha.1 ha.2) (count_le ha.1))
  calc {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ (CubeSections.sums k T : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (finite_toSet _)
    _ = #(CubeSections.sums k T) := Set.ncard_coe_finset _
    _ ≤ (k+2)^T := CubeSections.card_sums k T
    _ ≤ (2 * (k+1))^T := Nat.pow_le_pow_left (by omega) T
    _ = 2^T * (k+1)^T := mul_pow _ _ _

/-- Polynomially many counts above every density imply (CA), for every language. -/
theorem ca_of_polynomial (h : ∀ α : ℝ, 0 < α → ∃ C e : ℕ, ∀ k,
      {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e) : CA L := by
  by_contra hca
  obtain ⟨b, -, -, hb⟩ := necessary_proof L hca
  obtain ⟨C, e, hC⟩ := h (1/2^b) (by positivity)
  obtain ⟨c, hc, hev⟩ := hb (e+1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn⟩ := exists_nat_gt ((C:ℝ) * (b+2)^e / c)
  let k := max (max K 1) n
  have hkK : K ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hkn : n ≤ k := le_max_right _ _
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hsub : counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b)) ⊆
      {a ∈ counts L (k+b) | (1/2^b : ℝ) * 2^(k+b) ≤ a} := by
    intro a ha
    refine ⟨ha.1, ?_⟩
    have h1 : (2:ℝ)^k ≤ a := by exact_mod_cast ha.2.1
    have h2 : (1/2^b : ℝ) * 2^(k+b) = 2^k := by
      rw [pow_add]; field_simp
    rw [h2]; exact h1
  have h1 := (Set.ncard_le_ncard hsub ((counts_finite L _).subset fun _ h => h.1)).trans (hC (k+b))
  have h2 : ((counts L (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard : ℝ) ≤ C * ((k+b+1 : ℕ) : ℝ)^e := by
    exact_mod_cast h1
  have h3 : ((k+b+1 : ℕ) : ℝ) ≤ (b+2) * k := by
    push_cast
    nlinarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have h4 : c * (k:ℝ)^(e+1) ≤ C * (b+2)^e * k^e := by
    calc c * (k:ℝ)^(e+1) ≤ C * ((k+b+1 : ℕ) : ℝ)^e := (hK k hkK).trans h2
      _ ≤ C * ((b+2) * k)^e := by gcongr
      _ = C * (b+2)^e * k^e := by rw [mul_pow]; ring
  have hpk : (0:ℝ) < (k:ℝ)^e := by positivity
  have h5 : c * (k:ℝ) ≤ C * (b+2)^e := by
    rw [pow_succ] at h4
    nlinarith
  rw [div_lt_iff₀ hc] at hn
  have h6 : (n:ℝ) ≤ k := by exact_mod_cast hkn
  nlinarith

/-- Theorem 1.4, second item. -/
theorem sorting_two_proof (L : Set Relation) (r : ℕ) (hr : ∀ R ∈ L, R.arity ≤ r) :
    (CA L ↔ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a →
      IsPowerSum (2^(r * steps α)) a) ∧
    (CA L ↔ ∀ α : ℝ, 0 < α → ∃ C e : ℕ, ∀ k,
      {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e) := by
  have h1 : CA L → ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a →
      IsPowerSum (2^(r * steps α)) a := fun h α h0 _ k =>
    power_counts h r (fun R hR _ => hr R hR) h0 k
  have h2 : (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ a ∈ counts L k, α * 2^k ≤ a →
      IsPowerSum (2^(r * steps α)) a) → ∀ α : ℝ, 0 < α → ∃ C e : ℕ, ∀ k,
      {a ∈ counts L k | α * 2^k ≤ a}.ncard ≤ C * (k+1)^e := by
    intro h α h0
    obtain ⟨C, e, hC⟩ := polynomial_of_sums (h (min α 1) (lt_min h0 one_pos) (min_le_right _ _))
    refine ⟨C, e, fun k => ?_⟩
    have hsub : {a ∈ counts L k | α * 2^k ≤ a} ⊆ {a ∈ counts L k | min α 1 * 2^k ≤ a} := by
      intro a ha
      refine ⟨ha.1, le_trans ?_ ha.2⟩
      gcongr
      exact min_le_left _ _
    exact (Set.ncard_le_ncard hsub ((counts_finite L k).subset fun _ h => h.1)).trans (hC k)
  exact ⟨⟨h1, fun h => ca_of_polynomial (h2 h)⟩, ⟨fun h => h2 (h1 h), ca_of_polynomial⟩⟩

end FiniteMath.Verification.CubeSectionLanguages.Lang
