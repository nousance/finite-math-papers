module

public import Review.SquaresLinesProof.Lines
public import Review.MarginMatchProof.Rows
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The integer vectors of a square of deficiency one without a vanishing minor -/

noncomputable section
namespace SquaresLn
open Finset Module
open scoped Classical

variable {n : ℕ}

/-- z is orthogonal to the centered columns. -/
def Ker (d : ℕ) (X : Fin n → Fin n → Bool) (z : Fin n → ℝ) : Prop :=
  ∀ k, ∑ l, z l * (real X l k - (d : ℝ) / n) = 0

abbrev tr (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun l m => X m l

lemma regular_tr {X : Fin n → Fin n → Bool} {d : ℕ} (h : Regular X d) : Regular (tr X) d := ⟨h.2, h.1⟩

lemma good_tr {X : Fin n → Fin n → Bool} {d : ℕ} (h : Good d X) : Good d (tr X) := by
  refine ⟨?_, fun f g hf hg => ?_⟩
  · have := h.1
    rw [← Matrix.rank_transpose] at this
    exact this
  · have := h.2 g f hg hf
    rw [← Matrix.det_transpose] at this
    exact this

lemma row_real {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (i : Fin n) : ∑ j, real X i j = d := by
  have := congrArg (Int.cast : ℤ → ℝ) (row_int hX i)
  push_cast at this
  simpa only [bi_real] using this

lemma col_real {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (j : Fin n) : ∑ i, real X i j = d := by
  have := congrArg (Int.cast : ℤ → ℝ) (col_int hX j)
  push_cast at this
  simpa only [bi_real] using this

lemma ker_one (hn : 0 < n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) : Ker d X fun _ => 1 := by
  intro k
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [one_mul, sum_sub_distrib, col_real hX]
  simp; field_simp; ring

lemma ker_comb {X : Fin n → Fin n → Bool} {d : ℕ} {z w : Fin n → ℝ} (hz : Ker d X z) (hw : Ker d X w) (x y : ℝ) :
    Ker d X fun l => x * z l + y * w l := by
  intro k
  calc _ = x * ∑ l, z l * (real X l k - (d : ℝ) / n) + y * ∑ l, w l * (real X l k - (d : ℝ) / n) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hz, hw]; ring

/-- A constant image is a relation of the centered rows. -/
lemma ker_const (hn : 0 < n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) {z : Fin n → ℝ} {c : ℝ}
    (h : ∀ k, ∑ l, z l * real X l k = c) : Ker d X z := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have e : (n : ℝ) * c = d * ∑ l, z l := by
    calc (n : ℝ) * c = ∑ k : Fin n, ∑ l, z l * real X l k := by simp [h]
      _ = ∑ l, z l * d := by
          rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [← mul_sum, row_real hX]
      _ = _ := by rw [← sum_mul, mul_comm]
  intro k
  simp only [mul_sub, sum_sub_distrib, h, ← sum_mul]
  field_simp; linarith

/-- A relation with two zeros vanishes. -/
lemma kill {X : Fin n → Fin n → Bool} {d : ℕ} (hG : Good d X) {z : Fin n → ℝ} (hz : Ker d X z)
    {i j : Fin n} (hij : i ≠ j) (zi : z i = 0) (zj : z j = 0) : z = 0 := by
  let S : Finset (Fin n) := {i, j}ᶜ
  have hS : #S = n - 2 := by simp only [S]; rw [card_compl, card_pair hij, Fintype.card_fin]
  let f := S.orderEmbOfFin hS
  have hfr : ∀ m, m ≠ i → m ≠ j → ∃ a, f a = m := by
    intro m h1 h2
    have : m ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; simp [S, h1, h2]
    exact this
  have hdet := hG.2 f f f.injective f.injective
  by_contra hne
  apply hdet
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun a => z (f a), ?_, ?_⟩
  · intro h
    apply hne; funext m
    by_cases h1 : m = i
    · rw [h1, zi]; rfl
    by_cases h2 : m = j
    · rw [h2, zj]; rfl
    obtain ⟨a, rfl⟩ := hfr m h1 h2
    exact congrFun h a
  · funext b
    have := hz (f b)
    rw [← sum_subset (subset_univ (univ.map f.toEmbedding))] at this
    · rw [sum_map] at this; exact this
    · intro m _ hm
      have : m = i ∨ m = j := by
        by_contra h; push Not at h
        obtain ⟨a, rfl⟩ := hfr m h.1 h.2
        exact hm (by simp)
      rcases this with rfl | rfl
      · rw [zi, zero_mul]
      · rw [zj, zero_mul]

lemma rel_ker (hn : 0 < n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) {a : Fin n → ℤ} (h : Rel X a) :
    Ker d X fun l => (a l : ℝ) := by
  obtain ⟨⟨c, hc⟩, -⟩ := h
  refine ker_const hn hX (c := c) fun k => ?_
  rw [← hc k]; push_cast; simp only [bi_real]

lemma rel_ne (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {a : Fin n → ℤ} (h : Rel X a) (l : Fin n) : ∃ l', a l' ≠ a l := by
  by_contra hc
  push Not at hc
  have := h.2 2 fun m m' => by rw [hc m, hc m', sub_self]; exact dvd_zero _
  omega

lemma rel_injective (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) {a : Fin n → ℤ} (h : Rel X a) :
    Function.Injective a := by
  intro i j e
  by_contra hij
  have := kill hG (ker_comb (rel_ker (by omega) hX h) (ker_one (by omega) hX) 1 (-(a i : ℝ))) hij (by ring) (by rw [e]; ring)
  obtain ⟨l, hl⟩ := rel_ne hn h i
  have h1 := congrFun this l
  simp only [Pi.zero_apply] at h1
  apply hl
  have : (a l : ℝ) = a i := by linarith
  exact_mod_cast this

lemma ker_span (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) {a : Fin n → ℤ} (h : Rel X a)
    (z : Fin n → ℝ) : Ker d X z ↔ ∃ x y : ℝ, ∀ l, z l = x + y * a l := by
  constructor
  · intro hz
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have ne : (a i : ℝ) - a j ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast fun e => hij (rel_injective hn hX hG h e)
    obtain ⟨y, hy⟩ : ∃ y, y = (z i - z j) / (a i - a j) := ⟨_, rfl⟩
    have hy' : y * (a i - a j) = z i - z j := by rw [hy]; field_simp
    have := kill hG (ker_comb (ker_comb hz (rel_ker (by omega) hX h) 1 (-y)) (ker_one (by omega) hX) 1 (-(z i - y * a i))) hij
      (by ring) (by linarith)
    refine ⟨z i - y * a i, y, fun l => ?_⟩
    have := congrFun this l
    simp only [Pi.zero_apply] at this; linarith
  · rintro ⟨x, y, hz⟩
    have := ker_comb (ker_one (by omega) hX) (rel_ker (by omega) hX h) x y
    intro k; rw [← this k]
    exact sum_congr rfl fun l _ => by rw [hz]; ring

lemma dvd_of_diff {X : Fin n → Fin n → Bool} {a : Fin n → ℤ} (h : Rel X a) {D E : ℤ} (hD : ∀ l m, D ∣ E * (a l - a m)) : D ∣ E := by
  let G := (univ : Finset (Fin n × Fin n)).gcd fun q => a q.1 - a q.2
  have h1 : G ∣ 1 := h.2 G fun l m => Finset.gcd_dvd (f := fun q : Fin n × Fin n => a q.1 - a q.2) (mem_univ (l, m))
  have h2 : D ∣ (univ : Finset (Fin n × Fin n)).gcd fun q => E * (a q.1 - a q.2) := Finset.dvd_gcd fun q _ => hD _ _
  rw [Finset.gcd_mul_left] at h2
  exact ((dvd_normalize_iff.1 (h2.trans (mul_dvd_mul_left _ h1 |>.trans (by rw [mul_one])))))

/-- The differences are unique up to a common sign. -/
lemma rel_unique (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) {a b : Fin n → ℤ} (h : Rel X a) (h' : Rel X b) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ l m, b l - b m = e * (a l - a m) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨x, y, hb⟩ := (ker_span hn hX hG h _).1 (rel_ker (by omega) hX h')
  have key : ∀ l m, (a i - a j) * (b l - b m) = (b i - b j) * (a l - a m) := by
    intro l m
    have : ((a i : ℝ) - a j) * (b l - b m) = (b i - b j) * (a l - a m) := by simp only [hb]; ring
    exact_mod_cast this
  have ne : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hij (rel_injective hn hX hG h e)
  have d1 : a i - a j ∣ b i - b j := dvd_of_diff h fun l m => ⟨_, (key l m).symm⟩
  have d2 : b i - b j ∣ a i - a j := dvd_of_diff h' fun l m => ⟨_, key l m⟩
  rcases Int.natAbs_eq_natAbs_iff.1 (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 d2) (Int.natAbs_dvd_natAbs.2 d1)) with e | e
  · exact ⟨1, Or.inl rfl, fun l m => mul_left_cancel₀ ne (by rw [key, e]; ring)⟩
  · exact ⟨-1, Or.inr rfl, fun l m => mul_left_cancel₀ ne (by rw [key, e]; ring)⟩

lemma centered_rank (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) {a : Fin n → ℤ} (h : Rel X a) :
    (Matrix.of fun i j => real X i j - (d : ℝ) / n).rank = n - 2 := by
  let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => real X i j - (d : ℝ) / n
  have r1 : (real X).rank ≤ Z.rank + 1 := MarginMatch.rank_one ((d : ℝ) / n) X
  have r2 := hG.1
  have e := (Z.transpose).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e
  have mem : ∀ z, Ker d X z → z ∈ Z.transpose.mulVecLin.ker := by
    intro z hz
    refine LinearMap.mem_ker.2 (funext fun k => ?_)
    refine Eq.trans ?_ (hz k)
    show ∑ l, Z l k * z l = _
    exact sum_congr rfl fun l _ => mul_comm _ _
  let v : Fin 2 → Z.transpose.mulVecLin.ker := ![⟨_, mem _ (ker_one (by omega) hX)⟩, ⟨_, mem _ (rel_ker (by omega) hX h)⟩]
  have li : LinearIndependent ℝ v := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    obtain ⟨l, hl⟩ := rel_ne hn h ⟨0, by omega⟩
    have e1 := congrFun (congrArg Subtype.val e) l
    have e2 := congrFun (congrArg Subtype.val e) ⟨0, by omega⟩
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Submodule.coe_zero, Pi.zero_apply] at e1 e2
    have ne : (a l : ℝ) - a ⟨0, by omega⟩ ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hl
    have t0 : t = 0 := by
      apply (mul_eq_zero.1 (show t * ((a l : ℝ) - a ⟨0, by omega⟩) = 0 by linarith)).resolve_right ne
    refine ⟨by rw [t0] at e1; linarith, t0⟩
  have := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  show Z.rank = n - 2
  omega

/-- The integer vector with bounded entries. -/
theorem exists_rel (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) :
    ∃ a : Fin n → ℤ, Rel X a ∧ ∀ l m, |a l - a m| ≤ 2 * n.factorial := by
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k l => bi (X l k)
  have AR : A.map (Int.cast : ℤ → ℝ) = (real X).transpose := by
    ext k l; simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, bi_real]
  have detR : ∀ B : Matrix (Fin n) (Fin n) ℤ, ((B.det : ℤ) : ℝ) = (B.map (Int.cast : ℤ → ℝ)).det := fun B => (Int.castRingHom ℝ).map_det B
  have rk := hG.1
  have d0 : (real X).det = 0 := by
    by_contra h
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    rw [Fintype.card_fin] at this; omega
  have dpos : d ≠ 0 := by
    rintro rfl
    have : real X = 0 := by
      ext i j
      have := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => real X i j) (fun j _ => by
        show 0 ≤ (if X i j then (1 : ℝ) else 0); split_ifs <;> norm_num)).1 (by rw [row_real hX]; simp) j (mem_univ _)
      exact this
    rw [this, Matrix.rank_zero] at rk; omega
  -- kernels on both sides
  obtain ⟨y, y0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d0
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d0
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 y0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 u0
  have hy' : ∀ j, ∑ l, y l * real X l j = 0 := fun j => congrFun hy j
  have hu' : ∀ l, ∑ j, real X l j * u j = 0 := fun l => congrFun hu l
  have ky : Ker d X y := ker_const (by omega) hX hy'
  have sum0 : ∀ w : Fin n → ℝ, (∀ j, ∑ l, w l * real X l j = 0) → ∑ l, w l = 0 := by
    intro w hw
    have : ∑ l, w l * d = 0 := by
      calc _ = ∑ l, ∑ j, w l * real X l j := sum_congr rfl fun l _ => by rw [← mul_sum, row_real hX]
        _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun j _ => hw j
    rw [← sum_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast dpos)
  have one_dim : ∀ w : Fin n → ℝ, (∀ j, ∑ l, w l * real X l j = 0) → w i₀ = 0 → w = 0 := by
    intro w hw w0
    have sy := sum0 y hy'
    have sw := sum0 w hw
    -- y takes a value different from y i₀
    obtain ⟨m, hm⟩ : ∃ m, y m ≠ y i₀ := by
      by_contra hc; push Not at hc
      simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sy
      exact hi ((mul_eq_zero.1 sy).resolve_left (by exact_mod_cast (by omega : n ≠ 0)))
    have ne : i₀ ≠ m := fun e => hm (by rw [e])
    -- a combination of w, y and 1 with zeros at i₀ and m
    obtain ⟨t, ht⟩ : ∃ t, t = w m / (y m - y i₀) := ⟨_, rfl⟩
    have ht' : t * (y m - y i₀) = w m := by rw [ht]; field_simp [sub_ne_zero.2 hm]
    have z := kill hG (ker_comb (ker_comb (ker_const (by omega) hX hw) ky 1 (-t)) (ker_one (by omega) hX) 1 (t * y i₀)) ne
      (by rw [w0]; ring) (by linarith)
    have z' : ∀ l, w l = t * y l - t * y i₀ := fun l => by
      have := congrFun z l; simp only [Pi.zero_apply] at this; linarith
    have : (n : ℝ) * (t * y i₀) = 0 := by
      have h1 : ∑ l, w l = t * ∑ l, y l - n * (t * y i₀) := by simp only [z', sum_sub_distrib, ← mul_sum]; simp; ring
      rw [sy, sw] at h1; linarith
    have t0 : t = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by exact_mod_cast (by omega : n ≠ 0))
      · exact (mul_eq_zero.1 h).resolve_right hi
    funext l; rw [z', t0]; simp
  let x : Fin n → ℤ := fun l => A.adjugate l k
  have x0 : x i₀ ≠ 0 := by
    intro h
    have h1 : (A.updateRow k (Pi.single i₀ 1)).det = 0 := by rw [← Matrix.adjugate_apply]; exact h
    have h2 := detR (A.updateRow k (Pi.single i₀ 1))
    rw [h1, Int.cast_zero, eq_comm] at h2
    obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
    have r1 : w i₀ = 0 := by
      have := congrFun hw k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.updateRow_self, Pi.zero_apply] at this
      rw [sum_eq_single i₀ (fun b _ hb => by simp [hb]) (by simp)] at this
      simpa using this
    have r2 : ∀ j, j ≠ k → ∑ l, w l * real X l j = 0 := by
      intro j hj
      have := congrFun hw j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.updateRow_ne hj, Pi.zero_apply] at this
      rw [← this]; exact sum_congr rfl fun l _ => by rw [← bi_real, mul_comm]; rfl
    have r3 : ∑ l, w l * real X l k = 0 := by
      have : ∑ j, u j * ∑ l, w l * real X l j = 0 := by
        calc _ = ∑ l, w l * ∑ j, real X l j * u j := by
              simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
          _ = 0 := sum_eq_zero fun l _ => by rw [hu', mul_zero]
      rw [sum_eq_single k (fun j _ hj => by rw [r2 j hj, mul_zero]) (by simp)] at this
      exact (mul_eq_zero.1 this).resolve_left hk
    exact w0 (one_dim w (fun j => by by_cases hj : j = k; · rw [hj]; exact r3
                                     · exact r2 j hj) r1)
  have xk : ∀ j, ∑ l, x l * bi (X l j) = 0 := by
    intro j
    have h1 := congrFun (congrFun (Matrix.mul_adjugate A) j) k
    have h2 : A.det = 0 := by
      have := detR A
      rw [AR, Matrix.det_transpose, d0] at this; exact_mod_cast this
    rw [h2, zero_smul, Matrix.mul_apply] at h1
    rw [← show _ = (0 : ℤ) from h1]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have xb : ∀ l, |x l| ≤ n.factorial := by
    intro l
    have := Matrix.det_le (A := A.updateRow k (Pi.single l 1)) (abv := AbsoluteValue.abs) (x := (1 : ℤ)) (by
      intro i j
      by_cases h : i = k
      · subst h; rw [Matrix.updateRow_self]
        by_cases h' : j = l
        · subst h'; simp
        · simp [h']
      · rw [Matrix.updateRow_ne h]
        show |bi (X j i)| ≤ 1
        unfold bi; split_ifs <;> simp)
    rw [← Matrix.adjugate_apply] at this
    simpa using this
  -- divide by the common divisor of the differences
  let G := (univ : Finset (Fin n × Fin n)).gcd fun q => x q.1 - x q.2
  have Gd : ∀ l m, G ∣ x l - x m := fun l m => Finset.gcd_dvd (f := fun q : Fin n × Fin n => x q.1 - x q.2) (mem_univ (l, m))
  have G0 : G ≠ 0 := by
    intro h
    have eq : ∀ l, x l = x i₀ := fun l => sub_eq_zero.1 (Finset.gcd_eq_zero_iff.1 h (l, i₀) (mem_univ _))
    have := sum0 (fun l => (x l : ℝ)) (fun j => by have := congrArg (Int.cast : ℤ → ℝ) (xk j); push_cast at this; simpa only [bi_real] using this)
    simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (by omega : n ≠ 0))
    · exact x0 (by exact_mod_cast h)
  choose a ha using fun l => Gd l i₀
  have diff : ∀ l m, x l - x m = G * (a l - a m) := by
    intro l m; rw [mul_sub, ← ha, ← ha]; ring
  refine ⟨a, ⟨⟨∑ l, a l * bi (X l ⟨0, by omega⟩), fun j => ?_⟩, ?_⟩, fun l m => ?_⟩
  · have im : ∀ j, G * ∑ l, a l * bi (X l j) = - x i₀ * d := by
      intro j
      rw [← col_int hX j, mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib, ← xk j]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← ha]; ring
    exact mul_left_cancel₀ G0 (by rw [im, im])
  · intro m hm
    have : G * m ∣ G := by
      refine Finset.dvd_gcd fun q _ => ?_
      rw [diff]; exact mul_dvd_mul_left _ (hm _ _)
    exact (mul_dvd_mul_iff_left G0).1 (by rw [mul_one]; exact this)
  · have h1 : |a l - a m| ≤ |x l - x m| := by
      rw [diff, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs G0)
    have h2 := abs_sub (x l) (x m)
    linarith [xb l, xb m]

lemma factorial_bound (hn : 2 ≤ n) : (2 * n.factorial : ℝ) ≤ Real.exp (2 * n * Real.log n) := by
  have n0 : (0 : ℝ) < n := by positivity
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ n := by
    calc (2 : ℝ) ≤ n := by exact_mod_cast hn
      _ = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
  calc _ ≤ (n : ℝ) ^ n * (n : ℝ) ^ n := by gcongr
    _ = _ := by
      rw [show 2 * (n : ℝ) * Real.log n = n * Real.log n + n * Real.log n by ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log n0]

/-- Everything together, on the left. -/
theorem vectors (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d) (hG : Good d X) :
    ∃ a : Fin n → ℤ, Rel X a ∧ (∀ z : Fin n → ℝ, Ker d X z ↔ ∃ x y : ℝ, ∀ l, z l = x + y * a l) ∧
      Function.Injective a ∧ (∀ l m, |((a l - a m : ℤ) : ℝ)| ≤ Real.exp (2 * n * Real.log n)) ∧
      ∀ b, Rel X b → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ l m, b l - b m = e * (a l - a m) := by
  obtain ⟨a, h, hb⟩ := exists_rel hn hX hG
  refine ⟨a, h, ker_span hn hX hG h, rel_injective hn hX hG h, fun l m => ?_, fun b h' => rel_unique hn hX hG h h'⟩
  refine le_trans ?_ (factorial_bound hn)
  rw [← Int.cast_abs]
  exact_mod_cast hb l m

end SquaresLn
