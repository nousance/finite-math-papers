module

public import Review.BallsLowProof.Count
public import Review.BallsLowProof.Numbers

@[expose] public section

/-! # The total probability and the pairs -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset Filter Topology
open BallsNormal (Nonaffine res)
open BallsGumbel (rho cst)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables)
open scoped Classical

lemma dens {η : ℝ} (hη : 0 < η) {n d : ℕ} (n0 : (0 : ℝ) < n) (d1 : η * n ≤ d) (d2 : (d : ℝ) ≤ (1 - η) * n) : η ≤ (d / n : ℝ) ∧ (d / n : ℝ) ≤ 1 - η := by
  constructor
  · rwa [le_div_iff₀ n0]
  · rwa [div_le_iff₀ n0]

/-- The shifts have mean near zero, so the capped weights add up to the number of all indices. -/
theorem mass {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {e : ℝ} (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) → ∀ X₀ ∈ tables n d, ∀ u : ℝ, 0 ≤ u → u ≤ 2 * h * √(Real.log n) →
      (1 - e) * n.choose h ≤ ∑ I ∈ places ρ h with -1 < u * M h (d / n) f ρ X₀ I / √n, (1 + u * M h (d / n) f ρ X₀ I / √n) := by
  have h2 := BallsNormal.nonaffine_two hf
  have hr : (2 : ℝ) ≤ h := by exact_mod_cast h2
  set B : ℝ := (1 / η) ^ h with hB
  have B0 : 0 < B := by positivity
  have c0 := BallsGumbel.cst_pos (h := h)
  set c := cst h
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ e * c / 3 ∧ 2 * h ^ 2 * B * δ ≤ e * c / 3 := by
    refine ⟨min (e * c / 3) (e * c / 3 / (2 * h ^ 2 * B)), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀' (by positivity)]; exact min_le_right _ _
  refine ⟨δ, δ0, ?_⟩
  have num := BallsGumbel.number_ge (sides := {true}) (h := h) (by simp)
  filter_upwards [num, log_top.eventually_ge_atTop 1, eventually_ge_atTop 1, BallsTilt.ev_log (2 * h ^ 3 * B / (e * c / 3)) 1 (s := 1 / 2) (by norm_num)] with n hc l1 n1 hL d d1 d2 G _ ρ hJ X₀ h₀ u u0 u1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have hc' : c * (n : ℝ) ^ h ≤ n.choose h := by simpa [BallsGumbel.number] using hc
  obtain ⟨p0, p1⟩ := dens hη n0 d1 d2
  have sW := sum_W (ρ := ρ) hf h₀ n1 (by linarith) (by linarith) (MM := B) fun t ht => BallsNormal.res_bound hη p0 p1 hf ht
  rw [← sum_M (ρ := ρ)] at sW
  set J : ℝ := ((#{i | ρ i = none} : ℕ) : ℝ) with hJd
  set L := Real.log n
  have L0 : 0 < L := by linarith
  have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have sL : 1 ≤ √L := Real.one_le_sqrt.2 l1
  have sL' : √L ≤ L := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have ss := Real.mul_self_sqrt n0.le
  have J0 : 0 ≤ J := Nat.cast_nonneg _
  have J1 : J * √L ≤ δ * √n := by
    rw [Real.sqrt_div n0.le] at hJ
    calc _ ≤ δ * (√n / √L) * √L := by gcongr
      _ = _ := by field_simp
  have many := places_many (ρ := ρ) (h := h) (by omega)
  have many' : (n.choose h : ℝ) ≤ #(places ρ h) + J * (n : ℝ) ^ (h - 1) := by rw [hJd]; exact_mod_cast many
  have np : (n : ℝ) ^ h = (n : ℝ) ^ (h - 1) * n := by rw [← pow_succ]; congr 1; omega
  have N0 : 0 < (n : ℝ) ^ h := by positivity
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have t1 : J * (n : ℝ) ^ (h - 1) ≤ e * c / 3 * (n : ℝ) ^ h := by
    have : J ≤ e * c / 3 * n := by
      calc J ≤ J * √L := le_mul_of_one_le_right J0 sL
        _ ≤ δ * √n := J1
        _ ≤ e * c / 3 * n := by gcongr; exact Real.sqrt_le_iff.2 ⟨n0.le, by nlinarith⟩
    calc _ ≤ e * c / 3 * n * (n : ℝ) ^ (h - 1) := by gcongr
      _ = _ := by rw [np]; ring
  rw [pow_one, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hL
  have t2 : u / √n * (B * (h ^ 2 + h * J)) ≤ 2 * (e * c / 3) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ sn]
    calc _ ≤ 2 * h * √L * (B * (h ^ 2 + h * J)) := by gcongr
      _ = 2 * h ^ 3 * B * √L + 2 * h ^ 2 * B * (J * √L) := by ring
      _ ≤ 2 * h ^ 3 * B * L + 2 * h ^ 2 * B * (δ * √n) := by gcongr
      _ ≤ √n * (e * c / 3) + e * c / 3 * √n := by
          refine add_le_add hL ?_
          calc _ = 2 * h ^ 2 * B * δ * √n := by ring
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have t3 : |u / √n * ∑ I ∈ places ρ h, M h (d / n) f ρ X₀ I| ≤ 2 * (e * c / 3) * (n : ℝ) ^ h := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u / √n)]
    calc _ ≤ u / √n * (B * (h ^ 2 + h * J) * (n : ℝ) ^ h) := by gcongr
      _ = u / √n * (B * (h ^ 2 + h * J)) * (n : ℝ) ^ h := by ring
      _ ≤ _ := by gcongr
  have all : ∑ I ∈ places ρ h, (1 + u * M h (d / n) f ρ X₀ I / √n) = #(places ρ h) + u / √n * ∑ I ∈ places ρ h, M h (d / n) f ρ X₀ I := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
    congr 1; exact sum_congr rfl fun I _ => by ring
  have part : ∑ I ∈ places ρ h, (1 + u * M h (d / n) f ρ X₀ I / √n) ≤ ∑ I ∈ places ρ h with -1 < u * M h (d / n) f ρ X₀ I / √n, (1 + u * M h (d / n) f ρ X₀ I / √n) := by
    rw [← sum_filter_add_sum_filter_not (places ρ h) fun I => -1 < u * M h (d / n) f ρ X₀ I / √n]
    refine add_le_of_nonpos_right (sum_nonpos fun I hI => ?_)
    have := not_lt.1 (mem_filter.1 hI).2; linarith
  rw [all] at part
  refine le_trans ?_ part
  have := (abs_le.1 t3).1
  nlinarith

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {p : ℝ} {f : ℕ → ℝ}

lemma pair_row {K : ℕ} (hρ : Grouped K ρ) {I : Finset (Fin n)} (hI : I ∈ places ρ h) (h1 : 1 ≤ h) (g : ℕ → ℝ) (g0 : ∀ l, 0 ≤ g l) :
    ∑ J ∈ places ρ h with (J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) ∧ J ≠ I, g #(I ∩ J) ≤
      h * (K + 1) * (n : ℝ) ^ (h - 1) * g 0 + ∑ l ∈ Ico 1 h, (h : ℝ) ^ l * (n : ℝ) ^ (h - l) * g l := by
  have maps : ∀ J ∈ {J ∈ places ρ h | (J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) ∧ J ≠ I}, #(I ∩ J) ∈ range h := by
    intro J hJ
    obtain ⟨a, -, b⟩ := mem_filter.1 hJ
    have cI := (mem_filter.1 hI).2.1
    have cJ := (mem_filter.1 a).2.1
    refine mem_range.2 (lt_of_le_of_ne ((card_le_card inter_subset_left).trans cI.le) fun q => b ?_)
    have e1 : I ∩ J = I := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : I ∩ J = J := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact e2.symm.trans e1
  rw [← sum_fiberwise_of_maps_to maps, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  refine add_le_add ?_ (sum_le_sum fun l hl => ?_)
  · rw [sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (g0 0)
    have := nb_card hρ hI h1
    refine le_trans (Nat.cast_le.2 (card_le_card fun J hJ => ?_)) (by exact_mod_cast this)
    have := mem_filter.1 (mem_filter.1 hJ).1
    exact mem_filter.2 ⟨this.1, this.2.1⟩
  · obtain ⟨l1, l2⟩ := mem_Ico.1 hl
    rw [sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (g0 l)
    have := share_card hI l1 l2.le
    refine le_trans (Nat.cast_le.2 (card_le_card fun J hJ => ?_)) (by exact_mod_cast this)
    exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hJ).1).1, (mem_filter.1 hJ).2⟩

/-- All pairs together are few compared with the rate. -/
theorem pairs (h2 : 2 ≤ h) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ → ∀ (p : ℝ) (f : ℕ → ℝ), 0 < p → p < 1 → Nonaffine h f →
    ∑ I ∈ places ρ h, ∑ J ∈ places ρ h with (J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) ∧ J ≠ I,
      (n : ℝ) ^ (2 * (1 / (16 * h)) - (2 * h - 1) / (1 + rho h p f #(I ∩ J)) : ℝ) ≤ e * (n : ℝ) ^ (1 / 2 - 1 / (16 * h) : ℝ) := by
  have hr : (2 : ℝ) ≤ h := by exact_mod_cast h2
  filter_upwards [BallsGroup.width_facts, eventually_ge_atTop 1, BallsTilt.ev_log ((3 * h + h * h ^ h) / e) 1 (s := 1 / (16 * h)) (by positivity)] with n hw n1 hL G _ ρ hρ p f p0 p1 hf
  obtain ⟨l1, -, w⟩ := hw
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast n1
  set s : ℝ := 1 / (16 * h) with hs
  have s0 : 0 < s := by positivity
  have hs' : 1 / (2 * (h : ℝ)) = 8 * s := by rw [hs]; field_simp; norm_num
  have s1 : s ≤ 1 / 32 := by rw [hs]; gcongr; linarith
  set E : ℝ := (n : ℝ) ^ (1 / 2 - 6 * s : ℝ) with hE
  have E0 : 0 < E := by positivity
  have row : ∀ I ∈ places ρ h, (n : ℝ) ^ h * ∑ J ∈ places ρ h with (J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) ∧ J ≠ I,
      (n : ℝ) ^ (2 * s - (2 * h - 1) / (1 + rho h p f #(I ∩ J)) : ℝ) ≤ (h * (width n + 1) + h * h ^ h) * E := by
    intro I hI
    refine (mul_le_mul_of_nonneg_left (pair_row hρ hI (by omega) (fun l => (n : ℝ) ^ (2 * s - (2 * h - 1) / (1 + rho h p f l) : ℝ)) fun l => by positivity) (by positivity)).trans ?_
    rw [mul_add, add_mul]
    have pn : ∀ m : ℕ, (n : ℝ) ^ m = (n : ℝ) ^ (m : ℝ) := fun m => (Real.rpow_natCast _ _).symm
    refine add_le_add ?_ ?_
    · rw [BallsGumbel.rho_zero, add_zero, div_one]
      calc _ = h * (width n + 1) * ((n : ℝ) ^ (h : ℝ) * (n : ℝ) ^ ((h - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * s - (2 * h - 1) : ℝ)) := by rw [← pn, ← pn]; ring
        _ ≤ _ := by
          rw [← Real.rpow_add n0, ← Real.rpow_add n0]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1r ?_) (by positivity)
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    · rw [mul_sum]
      calc _ ≤ ∑ l ∈ Ico 1 h, (h : ℝ) ^ h * E := ?_
        _ ≤ h * h ^ h * E := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le _ _
      refine sum_le_sum fun l hl => ?_
      obtain ⟨a1, a2⟩ := mem_Ico.1 hl
      have ex := exponent p0 p1 hf a1 a2
      calc _ = (h : ℝ) ^ l * ((n : ℝ) ^ (h : ℝ) * (n : ℝ) ^ ((h - l : ℕ) : ℝ) * (n : ℝ) ^ (2 * s - (2 * h - 1) / (1 + rho h p f l) : ℝ)) := by rw [← pn, ← pn]; ring
        _ ≤ _ := by
          rw [← Real.rpow_add n0, ← Real.rpow_add n0]
          refine mul_le_mul (pow_le_pow_right₀ (by linarith) a2.le) (Real.rpow_le_rpow_of_exponent_le n1r ?_) (by positivity) (by positivity)
          rw [Nat.cast_sub a2.le]; rw [hs'] at ex; linarith
  have N0 : (0 : ℝ) < (n : ℝ) ^ h := by positivity
  have tot := sum_le_sum row
  rw [← mul_sum, sum_const, nsmul_eq_mul] at tot
  have cp : (#(places ρ h) : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast places_card (ρ := ρ) (h := h)
  have c1 : (0 : ℝ) ≤ (h * (width n + 1) + h * h ^ h) * E := by positivity
  refine (le_of_mul_le_mul_left (tot.trans (mul_le_mul_of_nonneg_right cp c1)) N0).trans ?_
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ he] at hL
  have c2 : h * (width n + 1) + h * (h : ℝ) ^ h ≤ (3 * h + h * h ^ h) * Real.log n := by
    have : (h : ℝ) * h ^ h ≤ h * h ^ h * Real.log n := le_mul_of_one_le_right (by positivity) l1
    have : (h : ℝ) * (width n + 1) ≤ h * (3 * Real.log n) := by gcongr; linarith
    linarith
  calc _ ≤ (n : ℝ) ^ s * e * E := by gcongr; exact c2.trans hL
    _ = e * ((n : ℝ) ^ s * E) := by ring
    _ ≤ _ := by
      rw [hE, ← Real.rpow_add n0]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1r ?_) he.le
      linarith

end BallsLow
