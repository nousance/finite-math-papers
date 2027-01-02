module

public import Review.CorankLowProof.MainTerms

@[expose] public section

/-! # Copies of `r` rows or columns -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {r m n x y : ℕ}

def QI (r y : ℕ) : Finset (Fin r → Fin y → Bool) := univ.filter fun V => (mat V).rank = r

/-- The arrays of rank `r` with `r` row types. -/
def goodF (r x y : ℕ) : Finset (Rows x y) := fam x (QI r y)

def famF (r x y : ℕ) : Finset (Rows x y) := fam x (univ : Finset (Fin r → Fin y → Bool))

theorem independent_distinct {V : Fin r → Fin y → Bool} (h : (mat V).rank = r) : Distinct V := by
  have li : LinearIndependent ℝ (mat V).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      Matrix.finrank_span_range_row, h]
  intro a b s
  by_contra ne
  obtain ⟨e, s⟩ := same_iff.1 s
  have := Fintype.linearIndependent_iff.1 li (Pi.single a 1 - sg e • Pi.single b 1) (by
    funext j
    rw [Finset.sum_apply]
    have : ∑ i, ((Pi.single a 1 - sg e • Pi.single b 1 : Fin r → ℝ) i • (mat V).row i) j =
        (Pi.single a 1 - sg e • Pi.single b 1 : Fin r → ℝ) ⬝ᵥ fun i => sg (V i j) := rfl
    rw [this]
    simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
    rw [s, sg_xor, sub_self]; rfl) a
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, smul_zero,
    sub_zero] at this
  exact one_ne_zero this

theorem rank_le_types {x' : Rows x y} : (mat x').rank ≤ types x' := by
  obtain ⟨f, s, V, -, -, e, -⟩ := exists_build x'
  have h := rank_build_le f s V
  rw [← e] at h
  exact h.trans (by simpa using (mat V).rank_le_card_height)

theorem goodF_spec {z : Rows x y} (hz : z ∈ goodF r x y) : (mat z).rank = r ∧ types z = r := by
  obtain ⟨f, s, V, hV, hf, rfl⟩ := mem_fam.1 hz
  have h := (mem_filter.1 hV).2
  exact ⟨by rw [rank_build hf, h], by rw [types_build hf s (independent_distinct h), Fintype.card_fin]⟩

theorem mem_famF {z : Rows x y} (rk : (mat z).rank = r) (h : types z ≤ r) : z ∈ famF r x y := by
  have e : types z = r := le_antisymm h (rk ▸ rank_le_types)
  subst e
  obtain ⟨f, s, V, hf, -, e, -⟩ := exists_build z
  exact mem_fam.2 ⟨f, s, V, mem_univ _, hf, e⟩

theorem famF_le (hr : 1 ≤ r) : cnt (famF r x y) ≤ F r x y := by
  have a := Nat.cast_le (α := ℝ).2 (fam_upper (m := x) (Q := (univ : Finset (Fin r → Fin y → Bool)))
    fun _ _ _ => mem_univ _)
  have c : #(univ : Finset (Fin r → Fin y → Bool)) = 2^(r*y) := SignRectangle.all_rows r y
  rw [c] at a
  push_cast at a
  have e : (2:ℝ)^(r*y) = 2^y * (2^(r-1))^y := by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hr, pow_mul]
  rw [e] at a
  unfold cnt F U
  change (#(fam x (univ : Finset (Fin r → Fin y → Bool))) : ℝ) / _ ≤ _
  rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine a.trans (le_of_eq ?_)
  rw [pow_add]; ring

/-- The number of arrays with `r` row types and `r` independent representatives. -/
theorem goodF_ge (hr : 1 ≤ r) (hy : 0 < y) :
    F r x y ≤ cnt (goodF r x y) + (r:ℝ)^x * (2^r * (2^(r-1)/2)^y) := by
  have a := Nat.cast_le (α := ℝ).2 (fam_lower (m := x) (Q := QI r y) hy fun V hV =>
    independent_distinct (mem_filter.1 hV).2)
  have b := Nat.cast_le (α := ℝ).2 (SignRectangle.full_count_aux ℝ r y)
  have q : SignRectangle.full ℝ r y = QI r y := by
    ext V
    rw [SignRectangle.full, SignRectangle.mem_words, QI, mem_filter]
    exact (and_iff_right (mem_univ _)).symm
  rw [q] at b
  push_cast at a b
  have e : (2:ℝ)^(r*y) = 2^y * (2^(r-1))^y := by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hr, pow_mul]
  have py : (0:ℝ) < 2^y := by positivity
  have px : (0:ℝ) < 2^x := by positivity
  have pr : (0:ℝ) < 2^r := by positivity
  have b' : (2^(r-1))^y ≤ (#(QI r y) : ℝ) / 2^y + 2^r * (2^(r-1)/2)^y := by
    rw [e] at b
    have s : (2^(r-1)/2 : ℝ)^y * 2^y = (2^(r-1))^y := by rw [← mul_pow]; congr 1; ring
    refine le_of_mul_le_mul_right ?_ (mul_pos py py)
    calc (2^(r-1))^y * ((2:ℝ)^y * 2^y) = 2^y * (2^(r-1))^y * 2^y := by ring
      _ ≤ _ := b
      _ = (#(QI r y) / 2^y + 2^r * (2^(r-1)/2)^y) * ((2:ℝ)^y * 2^y) := by
        rw [← s]; field_simp
  unfold cnt F U
  set s : ℝ := (Nat.stirlingSecond x r : ℝ)
  have s0 : 0 ≤ s := by positivity
  have sx : s / 2^r ≤ (r:ℝ)^x := by
    refine (div_le_self s0 (one_le_pow₀ (by norm_num))).trans (le_trans ?_ (surj_le x r))
    have : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    exact le_mul_of_one_le_left s0 this
  have good : s / 2^r * (#(QI r y) / 2^y) ≤ (#(goodF r x y) : ℝ) / 2^(x+y) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    change s * _ ≤ (#(goodF r x y) : ℝ) * _ at a
    calc s * #(QI r y) * 2^(x+y) = (s * (2^x * #(QI r y))) * 2^y := by rw [pow_add]; ring
      _ ≤ (#(goodF r x y) * 2^r) * 2^y := mul_le_mul_of_nonneg_right a py.le
      _ = _ := by ring
  calc 1 / 2^r * s * (2^(r-1))^y = s / 2^r * (2^(r-1))^y := by ring
    _ ≤ s / 2^r * (#(QI r y) / 2^y + 2^r * (2^(r-1)/2)^y) :=
        mul_le_mul_of_nonneg_left b' (by positivity)
    _ = s / 2^r * (#(QI r y) / 2^y) + s / 2^r * (2^r * (2^(r-1)/2)^y) := mul_add _ _ _
    _ ≤ _ := add_le_add good (mul_le_mul_of_nonneg_right sx (by positivity))

/-- Few types on both sides. -/
theorem both_few (r x y : ℕ) :
    cnt (univ.filter fun z : Rows x y => types z = r ∧ types (tr z) = r) ≤
      2^(r*r) * ((r:ℝ)^x * (r:ℝ)^y) := by
  have sub : (univ.filter fun z : Rows x y => types z = r ∧ types (tr z) = r) ⊆
      (univ : Finset (Fin r → Fin r → Bool)).biUnion fun T => univ.filter fun z => Built z T := by
    intro z hz
    obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
    obtain ⟨f, s, V, hf, -, e, hV⟩ := exists_build z
    obtain ⟨g, t, W, -, -, e', -⟩ := exists_build (tr V)
    have h3 : types (tr V) = r := by
      have q := types_col_build hf s V
      rw [← e] at q
      exact q.symm.trans h2
    have b : Built z (tr W) := ⟨f, g, s, t, fun i j => by
      have q1 := congrFun (congrFun e i) j
      have q2 := congrFun (congrFun e' j) (f i)
      change z i j = xor (s i) (V (f i) j) at q1
      change V (f i) j = xor (t j) (W (g j) (f i)) at q2
      rw [q1, q2]; rfl⟩
    have T : ∃ T : Fin r → Fin r → Bool, Built z T :=
      ⟨fun i j => W (Fin.cast h3.symm j) (Fin.cast h1.symm i),
        b.trans ⟨Fin.cast h1, Fin.cast h3, fun _ => false, fun _ => false, fun i j => by
          simp [tr]⟩⟩
    obtain ⟨T, hT⟩ := T
    exact mem_biUnion.2 ⟨T, mem_univ _, mem_filter.2 ⟨mem_univ _, hT⟩⟩
  have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun T _ => built_card T)
  have q : #(univ : Finset (Fin r → Fin r → Bool)) = 2^(r*r) := SignRectangle.all_rows r r
  rw [q, Fintype.card_fin] at c
  have := cnt_le (e := r*r) (K := r^x * r^y) c
  push_cast at this
  exact this

end CorankLow
