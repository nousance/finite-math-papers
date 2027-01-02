module

public import Review.SquaresMainProof.Completions

@[expose] public section

/-! # Null lines and completions when the marked difference is only a part of the diameters -/

noncomputable section
namespace SquaresLn
open Finset Module
open scoped Classical

variable {n : ℕ}

/-- The count of the null lines when the marked difference is only a part 1/κ of the diameters. -/
theorem lines_wide {d κ : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (G : ℕ) (F : Finset (Fin n → Fin n → Bool))
    (hreg : ∀ X ∈ F, Regular X d) (hgood : ∀ X ∈ F, Good d X)
    (hfix : ∀ X ∈ F, ∀ Y ∈ F, ∀ l, l ≠ i → l ≠ j → l ≠ k → X l = Y l)
    (hmark : ∀ X ∈ F, ∃ a b : Fin n → ℤ, Rel X a ∧ Rel (fun l m => X m l) b ∧ (∀ l m, |a l - a m| ≤ κ * |a i - a j|) ∧
      (∀ l m, |b l - b m| ≤ κ * |a i - a j|) ∧ Int.gcd (a i - a j) (a i - a k) ≤ G) :
    #(F.image fun X => LinearMap.ker (real X).mulVecLin) ≤ 4 * (G * (n * (n * κ))) + 2 := by
  let T := ↥(F.image fun X => LinearMap.ker (real X).mulVecLin)
  have hrep : ∀ t : T, ∃ X ∈ F, LinearMap.ker (real X).mulVecLin = t.1 := fun t => mem_image.1 t.2
  choose X hXF hXt using hrep
  choose a b ha hb hda hdb hg using fun t => hmark (X t) (hXF t)
  let z : T → Fin n → ℤ := fun t m => n * b t m - ∑ l, b t l
  have hn1 : 1 ≤ n := Fin.pos i
  have hzsum : ∀ t, ∑ m, z t m = 0 := by
    intro t; simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have hzero : ∀ t l, ∑ m, bi (X t l m) * z t m = 0 := by
    intro t
    obtain ⟨c, hc⟩ := (hb t).1
    have hc : ∀ l, ∑ m, b t m * bi (X t l m) = c := hc
    have h1 : (d : ℤ) * ∑ m, b t m = n * c := by
      have h2 : ∑ l, ∑ m, b t m * bi (X t l m) = n * c := by rw [Finset.sum_congr rfl fun l _ => hc l]; simp
      rw [Finset.sum_comm] at h2
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, col_int (hreg _ (hXF t)), mul_comm]
    intro l
    have h3 : ∑ m, bi (X t l m) * z t m = n * ∑ m, b t m * bi (X t l m) - (∑ m, bi (X t l m)) * ∑ m, b t m := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [z]; ring
    rw [h3, hc, row_int (hreg _ (hXF t)), h1, sub_self]
  have hgap : ∀ t, a t i ≠ a t j := by
    intro t h
    have := (ha t).2 0 (fun l l' => by
      have := hda t l l'
      rw [h, sub_self, abs_zero, mul_zero] at this
      rw [abs_nonpos_iff.1 this])
    simp at this
  have hzne : ∀ t, ∃ m, z t m ≠ 0 := by
    intro t
    by_contra hcon
    push Not at hcon
    have := (hb t).2 0 (fun l l' => by
      have h1 : (n : ℤ) * (b t l - b t l') = 0 := by
        have e1 := hcon l; have e2 := hcon l'
        simp only [z] at e1 e2; linarith
      have h2 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [(mul_eq_zero.1 h1).resolve_left h2])
    simp at this
  have hker : ∀ s t : T, (∀ l, ∑ m, bi (X s l m) * z t m = 0) → (fun m => (z t m : ℝ)) ∈ s.1 := by
    intro s t h
    rw [← hXt s, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext l
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have h2 := congrArg (Int.cast : ℤ → ℝ) (h l)
    push_cast at h2
    simpa only [bi_real] using h2
  have hdim : ∀ t : T, finrank ℝ t.1 = 1 := by
    intro t
    have h1 := (hgood _ (hXF t)).1
    have h2 := LinearMap.finrank_range_add_finrank_ker (real (X t)).mulVecLin
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin, hXt] at h2
    have h3 : (real (X t)).rank = finrank ℝ (LinearMap.range (real (X t)).mulVecLin) := (Matrix.finrank_range_mulVecLin _).symm
    omega
  have main := FiniteMath.Verification.RegularTriples.triple_bound (T := T) (I := Fin n) (J := Fin n) (fun t l m => bi (X t l m)) a z i j k G (n * κ) hij hik hjk
    (fun s t l h1 h2 h3 => by funext m; simp only [hfix _ (hXF s) _ (hXF t) l h1 h2 h3])
    (fun t m => by unfold bi; split_ifs <;> simp)
    (fun t => ⟨d, fun m => col_int (hreg _ (hXF t)) m⟩)
    (fun t => (ha t).1) hzero hzsum
    (fun s t hst => by
      by_contra hcon
      push Not at hcon
      refine hst (Subtype.ext ?_)
      obtain ⟨m, hm⟩ := hzne t
      have hne : (fun m => (z t m : ℝ)) ≠ 0 := fun h => hm (by
        have h2 : ((z t m : ℤ) : ℝ) = 0 := congrFun h m
        exact_mod_cast h2)
      have span : ∀ s : T, (fun m => (z t m : ℝ)) ∈ s.1 → s.1 = Submodule.span ℝ {fun m => (z t m : ℝ)} := by
        intro s hs
        symm
        refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hs) ?_
        rw [finrank_span_singleton hne, hdim]
      rw [span s (hker s t hcon), span t (hker t t (hzero t))])
    (by
      by_cases hT : Nonempty T
      · obtain ⟨t0⟩ := hT
        obtain ⟨u, v, huv⟩ := plane (hreg _ (hXF t0)) (hgood _ (hXF t0)) i j k hij hik hjk
        have : ∀ t : T, ∃ x y : ℝ, ∀ m, (z t m : ℝ) = u m * x + v m * y := by
          intro t
          refine huv (fun m => (z t m : ℝ)) (by exact_mod_cast hzsum t) fun l h1 h2 h3 => ?_
          have h4 := congrArg (Int.cast : ℤ → ℝ) (hzero t l)
          push_cast at h4
          refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h4
          rw [← bi_real, hfix _ (hXF t) _ (hXF t0) l h1 h2 h3]
        choose x y hxy using this
        exact ⟨u, v, x, y, fun t m => hxy t m⟩
      · exact ⟨0, 0, 0, 0, fun t => absurd ⟨t⟩ hT⟩)
    hgap hg
    (fun t m => by
      have h1 : z t m = ∑ l, (b t m - b t l) := by simp [z, Finset.sum_sub_distrib]
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => hdb t m l).trans ?_)
      simp [mul_assoc])
  rw [Fintype.card_coe, Fintype.card_fin] at main
  exact main


end SquaresLn

namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

/-- The marked triple: the difference of i, j is a part 1/κ of the larger diameter and the common divisor is small. -/
def MarkedW {n : ℕ} (κ G : ℕ) (ρ : Fin 3 ↪ Fin n) (X : Table n n) : Prop :=
  ∃ a b : Fin n → ℤ, SquaresLn.Rel X a ∧ SquaresLn.Rel (fun l m => X m l) b ∧
    (∀ l m, |a l - a m| ≤ κ * |a (ρ 0) - a (ρ 1)|) ∧ (∀ l m, |b l - b m| ≤ κ * |a (ρ 0) - a (ρ 1)|) ∧
      Int.gcd (a (ρ 0) - a (ρ 1)) (a (ρ 0) - a (ρ 2)) ≤ G

lemma survivors_wide {n a κ G W : ℕ} (ρ : Fin 3 ↪ Fin n) (S : Finset (Table n n)) (reg : ∀ X ∈ S, MarginLowRank.Answer.Regular a a X)
    (good : ∀ X ∈ S, SquaresLn.Good a X) (mark : ∀ X ∈ S, MarkedW κ G ρ X) (perm : ∀ X ∈ S, ¬ Other a X)
    (mixed : ∀ X ∈ S, W ≤ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2}) :
    #S * 3 ^ W ≤ 6 * (4 * (G * (n * (n * κ))) + 2) * (n + 1) ^ 2 * #{Y : Table n n | MarginLowRank.Answer.Regular a a Y} := by
  let nul : Table n n → Submodule ℝ (Fin n → ℝ) := fun X => LinearMap.ker (SquaresLn.real X).mulVecLin
  have small : ∀ X ∈ S, #{Y ∈ S | Same ρ X Y} ≤ 6 * (4 * (G * (n * (n * κ))) + 2) := by
    intro X hX
    have L := SquaresLn.lines_wide (d := a) (κ := κ) (ρ 0) (ρ 1) (ρ 2) (fun e => by simpa using ρ.injective e) (fun e => by simpa using ρ.injective e)
      (fun e => by simpa using ρ.injective e) G {Y ∈ S | Same ρ X Y} (fun Y hY => reg Y (mem_filter.1 hY).1) (fun Y hY => good Y (mem_filter.1 hY).1)
      (fun Y hY Z hZ l h0 h1 h2 => by
        have hl : ∀ m, l ≠ ρ m := by intro m; fin_cases m <;> assumption
        rw [(mem_filter.1 hY).2 l hl, (mem_filter.1 hZ).2 l hl])
      (fun Y hY => mark Y (mem_filter.1 hY).1)
    refine le_trans (card_le_mul_card_image (f := nul) _ 6 fun c hc => ?_) (Nat.mul_le_mul_left _ L)
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hc
    have pz : ∀ Y ∈ ({Y ∈ {Y ∈ S | Same ρ X Y} | nul Y = nul Z} : Finset _), ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = Z (ρ (σ m)) := by
      intro Y hY
      obtain ⟨hY1, hY2⟩ := mem_filter.1 hY
      by_contra no
      refine perm Z (mem_filter.1 hZ).1 ⟨ρ, Y, reg Y (mem_filter.1 hY1).1, fun i hi => ?_, fun x hx i => ?_, no⟩
      · rw [(mem_filter.1 hY1).2 i hi, (mem_filter.1 hZ).2 i hi]
      · have : x ∈ nul Z := LinearMap.mem_ker.2 (funext hx)
        rw [← hY2] at this
        exact congrFun (LinearMap.mem_ker.1 this) i
    choose! σ hσ using pz
    have : #({Y ∈ {Y ∈ S | Same ρ X Y} | nul Y = nul Z} : Finset _) ≤ #(univ : Finset (Equiv.Perm (Fin 3))) := by
      refine card_le_card_of_injOn σ (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      intro Y hY Y' hY' e
      funext i
      by_cases hi : ∃ m, i = ρ m
      · obtain ⟨m, rfl⟩ := hi
        rw [hσ Y hY, hσ Y' hY', e]
      · push Not at hi
        rw [(mem_filter.1 (mem_filter.1 (mem_coe.1 hY)).1).2 i hi, (mem_filter.1 (mem_filter.1 (mem_coe.1 hY')).1).2 i hi]
    refine this.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  obtain ⟨B, hB⟩ : ∃ B, B = (3 ^ W + (n + 1) ^ 2 - 1) / (n + 1) ^ 2 := ⟨_, rfl⟩
  have n2 : 0 < (n + 1) ^ 2 := by positivity
  have B1 : 3 ^ W ≤ (n + 1) ^ 2 * B := by
    have := Nat.lt_div_mul_add (a := 3 ^ W + (n + 1) ^ 2 - 1) n2
    rw [← hB] at this
    have e : B * (n + 1) ^ 2 = (n + 1) ^ 2 * B := mul_comm _ _
    omega
  have B2 : ∀ Q : ℕ, 3 ^ W ≤ (n + 1) ^ 2 * Q → B ≤ Q := by
    intro Q hQ
    rw [hB, Nat.div_le_iff_le_mul_add_pred n2]
    omega
  have cc := class_count ρ S {Y : Table n n | MarginLowRank.Answer.Regular a a Y} small (B := B) (by
    intro X hX
    apply B2
    refine (Nat.pow_le_pow_right (by norm_num) (mixed X hX)).trans ((completions_lower ρ (reg X hX)).trans (Nat.mul_le_mul_left _ (le_of_eq ?_)))
    congr 1; ext Y; simp only [mem_filter, mem_univ, true_and])
  calc #S * 3 ^ W ≤ #S * ((n + 1) ^ 2 * B) := Nat.mul_le_mul_left _ B1
    _ = (n + 1) ^ 2 * (#S * B) := by ring
    _ ≤ (n + 1) ^ 2 * (6 * (4 * (G * (n * (n * κ))) + 2) * #{Y : Table n n | MarginLowRank.Answer.Regular a a Y}) := Nat.mul_le_mul_left _ cc
    _ = _ := by ring


end SquaresCt
