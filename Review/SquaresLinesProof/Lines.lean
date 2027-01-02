module

public import Review.RegularTriples.Solution
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! The null lines of completions of three rows lie in one plane. -/

noncomputable section
namespace SquaresLn
open Finset Module
open scoped Classical

variable {n : ℕ}

def Regular (X : Fin n → Fin n → Bool) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def real (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if X i j then 1 else 0

def Good (d : ℕ) (X : Fin n → Fin n → Bool) : Prop :=
  n - (real X).rank = 1 ∧ ∀ f g : Fin (n - 2) → Fin n, Function.Injective f → Function.Injective g →
    ((Matrix.of fun i j => real X i j - (d : ℝ) / n).submatrix f g).det ≠ 0

def bi (b : Bool) : ℤ := if b then 1 else 0

def Rel (X : Fin n → Fin n → Bool) (a : Fin n → ℤ) : Prop :=
  (∃ c : ℤ, ∀ k, ∑ l, a l * bi (X l k) = c) ∧ ∀ m : ℤ, (∀ l l', m ∣ a l - a l') → m ∣ 1

lemma bi_real (X : Fin n → Fin n → Bool) (i j : Fin n) : ((bi (X i j) : ℤ) : ℝ) = real X i j := by
  unfold bi real; rcases h : X i j <;> simp [h]

lemma row_int {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (i : Fin n) : ∑ j, bi (X i j) = d := by
  rw [← hX.1 i, Finset.card_filter]; push_cast; rfl

lemma col_int {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (j : Fin n) : ∑ i, bi (X i j) = d := by
  rw [← hX.2 j, Finset.card_filter]; push_cast; rfl

/-- The space cut out by the sum and the fixed rows embeds in the plane. -/
lemma plane {d : ℕ} {X : Fin n → Fin n → Bool} (hX : Regular X d) (hG : Good d X) (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ u v : Fin n → ℝ, ∀ z : Fin n → ℝ, ∑ m, z m = 0 → (∀ l, l ≠ i → l ≠ j → l ≠ k → ∑ m, real X l m * z m = 0) → ∃ x y : ℝ, ∀ m, z m = u m * x + v m * y := by
  have hn : 3 ≤ n := by
    have h : #({i, j, k} : Finset (Fin n)) = 3 := by rw [card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]
    have := card_le_univ ({i, j, k} : Finset (Fin n)); rw [h, Fintype.card_fin] at this; exact this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let S : Finset (Fin n) := {j, k}ᶜ
  have hS : #S = n - 2 := by simp only [S]; rw [card_compl, card_pair hjk, Fintype.card_fin]
  let f := S.orderEmbOfFin hS
  have hfr : ∀ m, m ≠ j → m ≠ k → ∃ a, f a = m := by
    intro m h1 h2
    have : m ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; simp [S, h1, h2]
    exact this
  have hfS : ∀ a, f a ≠ j ∧ f a ≠ k := by
    intro a
    have := Finset.orderEmbOfFin_mem S hS a
    simp only [S, mem_compl, mem_insert, mem_singleton, not_or] at this; exact this
  have hdet := hG.2 f f f.injective f.injective
  have hrow : ∀ l, ∑ m, real X l m = d := by
    intro l
    have := row_int hX l
    have h2 := congrArg (Int.cast : ℤ → ℝ) this
    push_cast at h2
    simpa only [bi_real] using h2
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {z | ∑ m, z m = 0 ∧ ∀ l, l ≠ i → l ≠ j → l ≠ k → ∑ m, real X l m * z m = 0}
      add_mem' := fun {a b} ha hb => ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1, add_zero], fun l h1 h2 h3 => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha.2 l h1 h2 h3, hb.2 l h1 h2 h3, add_zero]⟩
      zero_mem' := ⟨by simp, fun l _ _ _ => by simp⟩
      smul_mem' := fun c a ha => ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.1, mul_zero], fun l h1 h2 h3 => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha.2 l h1 h2 h3, mul_zero]⟩ }
  let φ : W →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z => ![z.1 j - z.1 k, ∑ m, real X i m * z.1 m]
      map_add' := fun a b => by
        ext t; fin_cases t
        · simp; ring
        · simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext t; fin_cases t
        · simp; ring
        · simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ h0
    have e1 : z j - z k = 0 := congrFun h0 0
    have e2 : ∑ m, real X i m * z m = 0 := congrFun h0 1
    let w : Fin n → ℝ := fun m => z m - z k
    have hwj : w j = 0 := e1
    have hwk : w k = 0 := sub_self _
    have hZ : ∀ a, ∑ m, (real X (f a) m - (d : ℝ) / n) * w m = 0 := by
      intro a
      have h3 : ∑ m, real X (f a) m * z m = 0 := by
        by_cases hi : f a = i
        · rw [hi]; exact e2
        · exact hz.2 _ hi (hfS a).1 (hfS a).2
      simp only [w, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h3, hrow, hz.1]
      simp; field_simp; ring
    have hv : ((Matrix.of fun i j => real X i j - (d : ℝ) / n).submatrix f f).mulVec (fun a => w (f a)) = 0 := by
      funext a
      rw [Matrix.mulVec, Pi.zero_apply, ← hZ a]
      unfold dotProduct
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      rw [← Finset.sum_subset (subset_univ (univ.image f)) (fun m _ hm => ?_), Finset.sum_image (fun _ _ _ _ h => f.injective h)]
      have : m = j ∨ m = k := by
        by_contra hcon
        push Not at hcon
        obtain ⟨b, hb⟩ := hfr m hcon.1 hcon.2
        exact hm (mem_image.2 ⟨b, mem_univ _, hb⟩)
      rcases this with rfl | rfl
      · rw [hwj, mul_zero]
      · rw [hwk, mul_zero]
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
    have hwall : ∀ m, w m = 0 := by
      intro m
      by_cases h1 : m = j
      · rw [h1]; exact hwj
      by_cases h2 : m = k
      · rw [h2]; exact hwk
      obtain ⟨a, ha⟩ := hfr m h1 h2
      rw [← ha]; exact congrFun hw0 a
    have hzk : z k = 0 := by
      have h4 := hz.1
      rw [Finset.sum_congr rfl (g := fun _ => z k) (fun m _ => sub_eq_zero.1 (hwall m))] at h4
      simp at h4; rcases h4 with h | h
      · exact absurd h (by omega)
      · exact h
    refine Subtype.ext (funext fun m => ?_)
    have := sub_eq_zero.1 (hwall m)
    change z m = 0; rw [this, hzk]
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨(ψ (Pi.single 0 1)).1, (ψ (Pi.single 1 1)).1, fun z h1 h2 => ?_⟩
  have h3 := LinearMap.congr_fun hψ (⟨z, h1, h2⟩ : W)
  obtain ⟨c, hc⟩ : ∃ c, c = φ ⟨z, h1, h2⟩ := ⟨_, rfl⟩
  refine ⟨c 0, c 1, fun m => ?_⟩
  have h4 : c = c 0 • Pi.single 0 1 + c 1 • Pi.single 1 1 := by ext t; fin_cases t <;> simp
  rw [LinearMap.comp_apply, ← hc, h4, map_add, map_smul, map_smul] at h3
  have h5 := congrFun (congrArg Subtype.val h3) m
  change c 0 * (ψ (Pi.single 0 1)).1 m + c 1 * (ψ (Pi.single 1 1)).1 m = z m at h5
  linarith

theorem lines {d : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (G : ℕ) (F : Finset (Fin n → Fin n → Bool))
    (hreg : ∀ X ∈ F, Regular X d) (hgood : ∀ X ∈ F, Good d X)
    (hfix : ∀ X ∈ F, ∀ Y ∈ F, ∀ l, l ≠ i → l ≠ j → l ≠ k → X l = Y l)
    (hmark : ∀ X ∈ F, ∃ a b : Fin n → ℤ, Rel X a ∧ Rel (fun l m => X m l) b ∧ (∀ l m, |a l - a m| ≤ |a i - a j|) ∧
      (∀ l m, |b l - b m| ≤ |a i - a j|) ∧ Int.gcd (a i - a j) (a i - a k) ≤ G) :
    #(F.image fun X => LinearMap.ker (real X).mulVecLin) ≤ 4 * (G * n ^ 2) + 2 := by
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
      rw [h, sub_self, abs_zero] at this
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
  have main := FiniteMath.Verification.RegularTriples.triple_bound (T := T) (I := Fin n) (J := Fin n) (fun t l m => bi (X t l m)) a z i j k G n hij hik hjk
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
      simp)
  rw [Fintype.card_coe, Fintype.card_fin, ← sq] at main
  exact main

end SquaresLn
