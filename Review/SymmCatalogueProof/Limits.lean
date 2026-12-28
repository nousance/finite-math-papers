module

public import Review.SymmCatalogueProof.Naming

@[expose] public section

/-! # The qualitative forms of Theorem 10.1 and the weaker count in `SymmCountMain` -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix Module
open scoped Classical

theorem scaleT_tendsto : Filter.Tendsto (fun s : ℕ => scaleT s) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp
    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem omega_tendsto : Filter.Tendsto (fun s : ℕ => omega s) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun s : ℕ => 2 * scaleT s) Filter.atTop Filter.atTop :=
    scaleT_tendsto.const_mul_atTop two_pos
  have h3 := ((h1.comp h2).const_mul (2/Real.log 2)).sqrt
  rw [mul_zero, Real.sqrt_zero] at h3
  refine h3.congr fun s => ?_
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold omega Real.logb
  congr 1
  simp only [Function.comp]
  field_simp

theorem omega_small (ε : ℝ) (hε : 0 < ε) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → omega s ≤ ε := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (omega_tendsto.eventually (ge_mem_nhds hε))
  exact ⟨max 1 a, le_max_left _ _, fun s hs => ha s ((le_max_right _ _).trans hs)⟩

/-- Theorem 10.1 with one sequence of catalogues, and its qualitative form. -/
theorem naming_full (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℕ, 1 ≤ s →
      NamingAt s (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s))) :
    ∃ (K : ℝ) (𝒞 : ∀ s : ℕ, Finset (Submodule ℚ (Fin s → ℚ))),
      (∀ s : ℕ, 1 ≤ s → NamesAll (𝒞 s) (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → NamesAll (𝒞 s) (ε*(s:ℝ)^2) (ε*s) (ε*s) := by
  obtain ⟨K, K0, h⟩ := h
  have h' : ∀ s : ℕ, ∃ 𝒞 : Finset (Submodule ℚ (Fin s → ℚ)), 1 ≤ s →
      NamesAll 𝒞 (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s)) := fun s => by
    by_cases hs : 1 ≤ s
    · exact (h s hs).imp fun _ h _ => h
    · exact ⟨∅, fun h => absurd h hs⟩
  choose 𝒞 hC using h'
  refine ⟨K, 𝒞, hC, fun ε hε => ?_⟩
  obtain ⟨s₀, h1, h2⟩ := omega_small (ε/(K+1)) (by positivity)
  refine ⟨s₀, fun s hs => ?_⟩
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have hω := h2 s hs
  have T1 := one_le_scaleT s0
  have hKω : K*omega s ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hω
    have : 0 ≤ omega s := Real.sqrt_nonneg _
    nlinarith
  have hsω : K*(s*omega s) ≤ ε*s := by
    calc _ = K*omega s*s := by ring
      _ ≤ _ := by gcongr
  refine (hC s (h1.trans hs)).mono ?_ ?_ hsω
  · calc _ = K*omega s*(s:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ hsω
    have := inv_le_omega s0
    gcongr
    calc (s:ℝ)/scaleT s = s*(1/scaleT s) := by ring
      _ ≤ _ := by gcongr

theorem lead_nonneg {n t : ℝ} : 0 ≤ lead n t := le_trans (by positivity) (le_max_left _ _)

theorem family_mono {n t t' : ℕ} (h : t ≤ t') (hollow : Bool) :
    family n t hollow false ⊆ family n t' hollow false := by
  intro X hX
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
  simp only [Bool.false_eq_true, ite_false] at h2
  exact mem_filter.2 ⟨mem_univ _, h1, by simp only [Bool.false_eq_true, ite_false]; exact h2.trans h⟩

theorem family_pos (n t : ℕ) (hollow : Bool) : 0 < (family n t hollow false).card := by
  refine card_pos.2 ⟨fun _ _ => false, mem_filter.2 ⟨mem_univ _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩⟩
  have : rational (fun _ _ : Fin n => false) = 0 := by ext i j; simp [rational]
  simp only [Bool.false_eq_true, ite_false]
  rw [this, Matrix.rank_zero]; exact Nat.zero_le _

/-- The uniform estimate gives the qualitative conclusions of Theorem 1.1. -/
theorem count_full (h : ∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t)) :
    (∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), t₀ ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ ε*((n:ℝ)*t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → t ≤ n →
      |Real.logb 2 (family n t hollow false).card - lead n t| ≤ ε*(n:ℝ)^2) := by
  refine ⟨h, ?_⟩
  obtain ⟨K₁, h₁⟩ := h
  set K := max K₁ 0 with hK
  have K0 : 0 ≤ K := le_max_right _ _
  have hk : ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t) := by
    intro n t a b h2 h3
    have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
    exact (h₁ n t a b h2 h3).trans (by gcongr; exact le_max_left _ _)
  constructor
  · intro ε hε
    obtain ⟨s₀, h1, h2⟩ := omega_small (ε/(K+1)) (by positivity)
    refine ⟨max 2 s₀, fun n t a b ht htn => (hk n t a b ((le_max_left _ _).trans ht) htn).trans ?_⟩
    have hω := h2 t ((le_max_right _ _).trans ht)
    rw [le_div_iff₀ (by positivity)] at hω
    have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
    calc _ = K*omega t*((n:ℝ)*t) := by ring
      _ ≤ _ := by gcongr; nlinarith
  · intro ε hε
    obtain ⟨s₀, h1, h2⟩ := omega_small (ε/(2*K+1)) (by positivity)
    set R := 2*K*omega (2:ℕ) + 4 with hR
    have R0 : 0 ≤ R := by have : 0 ≤ omega (2:ℕ) := Real.sqrt_nonneg _; positivity
    obtain ⟨s₁, h3⟩ := exists_nat_ge (R/ε)
    refine ⟨max 2 (max s₀ s₁), fun n t a hn htn => ?_⟩
    have n2 : 2 ≤ n := (le_max_left _ _).trans hn
    have n2' : (2:ℝ) ≤ n := by exact_mod_cast n2
    have hn1 : s₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : (s₁:ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hRn : R*n ≤ ε*(n:ℝ)^2 := by
      have h4 : R/ε ≤ n := h3.trans hn2
      rw [div_le_iff₀ hε] at h4
      calc R*n ≤ (n*ε)*n := by gcongr
        _ = _ := by ring
    rcases Nat.lt_or_ge t 2 with ht | ht
    · refine le_trans ?_ hRn
      have t1 : (t:ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 ht
      have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
      have p1 : (1:ℝ) ≤ (family n t a false).card := by exact_mod_cast family_pos n t a
      have p2 : ((family n t a false).card : ℝ) ≤ (family n 2 a false).card := by
        exact_mod_cast card_le_card (family_mono ht.le a)
      have l1 := Real.logb_nonneg one_lt_two p1
      have l2 := Real.logb_le_logb_of_le one_lt_two (by linarith) p2
      have l3 := (abs_le.1 (hk n 2 a false le_rfl n2)).2
      have m1 : lead n t ≤ 2*n := by
        refine max_le (by nlinarith) (by nlinarith)
      have m2 : lead n (2:ℕ) ≤ 2*n := by
        push_cast
        refine max_le (by nlinarith) (by nlinarith)
      have m3 := lead_nonneg (n := n) (t := t)
      rw [abs_le, hR]
      have ω0 : 0 ≤ omega (2:ℕ) := Real.sqrt_nonneg _
      have m4 : K*((n:ℝ)*(2:ℕ)*omega (2:ℕ)) = 2*K*omega (2:ℕ)*n := by push_cast; ring
      have m5 : 0 ≤ 2*K*omega (2:ℕ)*n := by positivity
      rw [m4] at l3
      constructor <;> nlinarith
    · refine (hk n t a false ht htn).trans ?_
      have t1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
      have hω := h2 n hn1
      rw [le_div_iff₀ (by positivity)] at hω
      have ω0 : 0 ≤ omega n := Real.sqrt_nonneg _
      calc K*((n:ℝ)*t*omega t) = K*(n*(t*omega t)) := by ring
        _ ≤ K*(n*(2*(n*omega n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (omega_mono t1 nt) (by linarith)) K0
        _ = 2*K*omega n*(n:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; nlinarith

/-- The two branches of the leading term meet at `t = 4n/5`. -/
theorem branches_meet {n t : ℝ} (ht : 0 < t) : t^2/2 = n*t/2 - t^2/8 ↔ t = 4*n/5 := by
  constructor
  · intro h
    have : t*(5*t - 4*n) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht.ne'
    · linarith
  · rintro rfl; ring

end FiniteMath.SymmCount
