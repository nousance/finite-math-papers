module

public import Review.ExpansionMainProof.ThreeRows

@[expose] public section

/-! # Completing three dependent-looking vertices to an independent list -/

noncomputable section
namespace FiniteMath.Boundary.Objection

open Finset Module
open scoped Classical

variable {n : ℕ}

/-- Independent lists of `3+j` vertices whose first three members give a sign vector. -/
def lists (n j : ℕ) : Finset (Fin (3+j) → Signs n) :=
  univ.filter fun w => Free w ∧ Triple (w ∘ Fin.castAdd j)

theorem card_fresh {k : ℕ} {w : Fin (k+1) → Signs n} (hw : Free w) :
    2^n ≤ (univ.filter fun a : Signs n =>
      point a ∉ Submodule.span ℝ (Set.range fun i => point (w i))).card + 2^k := by
  have h1 := card_points (Submodule.span ℝ (Set.range fun i => point (w i)))
  rw [finrank_span_eq_card hw, Fintype.card_fin, pow_succ] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Signs n)))
    fun a => point a ∈ Submodule.span ℝ (Set.range fun i => point (w i))
  rw [card_signs] at h2
  omega

theorem lists_step (n j : ℕ) :
    2^n * (lists n j).card ≤ (lists n (j+1)).card + 2^(j+2) * (lists n j).card := by
  let T : (Fin (3+j) → Signs n) → Finset (Signs n) := fun w =>
    univ.filter fun a => point a ∉ Submodule.span ℝ (Set.range fun i => point (w i))
  have h1 : (lists n j).card * 2^n ≤ ∑ w ∈ lists n j, ((T w).card + 2^(j+2)) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    have hf : Free w := (mem_filter.mp hw).2.1
    have he : 3+j = (j+2)+1 := by omega
    exact card_fresh (k := j+2) (w := fun i => w (Fin.cast he.symm i))
      (hf.comp _ (Fin.cast_injective _)) |>.trans (le_of_eq (by
        congr 2
        ext a
        simp only [T, mem_filter, mem_univ, true_and]
        rw [show (Set.range fun i : Fin (j+2+1) => point (w (Fin.cast he.symm i))) =
          Set.range fun i => point (w i) from
          (finCongr he.symm).surjective.range_comp fun i => point (w i)]))
  have h2 : ∑ w ∈ lists n j, (T w).card ≤ (lists n (j+1)).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x => (Fin.snoc x.1 x.2 : Fin (3+j+1) → Signs n)) ?_ ?_
    · rintro ⟨w, a⟩ hx
      obtain ⟨hw, ha⟩ := mem_sigma.mp hx
      obtain ⟨-, hf, ht⟩ := mem_filter.mp hw
      have ha' := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · have he : (fun i => point ((Fin.snoc w a : Fin (3+j+1) → Signs n) i)) =
            Fin.snoc (fun i => point (w i)) (point a) := by
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_last, Fin.snoc_last]
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        change LinearIndependent ℝ (fun i => point ((Fin.snoc w a : Fin (3+j+1) → Signs n) i))
        rw [he]
        exact linearIndependent_finSnoc.mpr ⟨hf, ha'⟩
      · have he : (Fin.snoc w a : Fin (3+j+1) → Signs n) ∘ Fin.castAdd (j+1) = w ∘ Fin.castAdd j := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ => Signs n) a w (Fin.castAdd j i)
        exact he ▸ ht
    · rintro ⟨w, a⟩ - ⟨u, b⟩ - h
      have h1 : w = u := by
        funext i
        have := congrFun h i.castSucc
        simpa only [Fin.snoc_castSucc] using this
      have h2 : a = b := by
        have := congrFun h (Fin.last _)
        simpa only [Fin.snoc_last] using this
      subst h1 h2
      rfl
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h1
  calc _ = (lists n j).card * 2^n := Nat.mul_comm _ _
    _ ≤ _ := h1
    _ ≤ _ := by rw [Nat.mul_comm (2^(j+2))]; exact Nat.add_le_add_right h2 _

/-- The share of these lists among all lists. -/
def density (n j : ℕ) : ℝ := (lists n j).card / 2^(n*(3+j))

theorem density_step (n j : ℕ) : density n j * (1 - 2^(j+2)/2^n) ≤ density n (j+1) := by
  have h : (2:ℝ)^n * (lists n j).card ≤ (lists n (j+1)).card + 2^(j+2) * (lists n j).card := by
    exact_mod_cast lists_step n j
  have h2 : (0:ℝ) < 2^n := by positivity
  unfold density
  rw [show n*(3+(j+1)) = n*(3+j) + n by ring, pow_add, le_div_iff₀ (by positivity)]
  calc _ = 2^n * ((lists n j).card : ℝ) - 2^(j+2) * (lists n j).card := by
        field_simp
        ring
    _ ≤ _ := by linarith

theorem density_bound (n j : ℕ) (hj : 3+j ≤ n) : density n 0 * (1 - 2^(j+2)/2^n) ≤ density n j := by
  have h0 : 0 ≤ density n 0 := by unfold density; positivity
  induction j with
  | zero =>
    refine mul_le_of_le_one_right h0 ?_
    linarith [show (0:ℝ) ≤ 2^(0+2)/2^n by positivity]
  | succ j ih =>
    refine le_trans ?_ (density_step n j)
    have h1 := ih (by omega)
    have ht : (2:ℝ)^(j+2)/2^n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    set t : ℝ := 2^(j+2)/2^n with htd
    have h2 : (2:ℝ)^(j+1+2)/2^n = 2*t := by rw [htd]; ring
    rw [h2]
    calc density n 0 * (1 - 2*t) ≤ density n 0 * ((1-t)*(1-t)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) h0
      _ = density n 0 * (1-t) * (1-t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by linarith)

theorem density_zero (n : ℕ) : (3/4:ℝ)^n * (1 - 2*(2/3)^n) ≤ density n 0 := by
  have h : ((univ.filter fun w : Fin 3 → Signs n => Triple w ∧ Free w).card : ℝ) = (lists n 0).card := by
    congr 2
    ext w
    simp only [lists, mem_filter, mem_univ, true_and]
    exact and_comm
  have h1 := card_good (n := n)
  rw [h] at h1
  unfold density
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  have e : (2:ℝ)^(n*(3+0)) = 8^n := by rw [Nat.mul_comm, pow_mul]; norm_num
  rw [e]
  calc _ = (3/4*8:ℝ)^n - 2 * (2/3*(3/4)*8)^n := by rw [mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by norm_num

def extra (n : ℕ) : Finset (Fin n → Signs n) :=
  univ.filter fun w => LinearIndependent ℝ (fun i => point (w i)) ∧
    ∃ z : Fin (n+1) → ℝ, (∀ j, z j = 1 ∨ z j = -1) ∧
      z ∈ Submodule.span ℝ (Set.range fun i => point (w i)) ∧
      ∀ i, z ≠ point (w i) ∧ z ≠ -point (w i)

/-- An independent list does not contain the combination of its first three members. -/
theorem combination_new {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {v : ι → V}
    (h : LinearIndependent ℝ v) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : ι) (s : ℝ) :
    v a + v b - v c ≠ s • v i := by
  intro he
  have hg := Fintype.linearIndependent_iff.mp h (fun l => (if l = a then 1 else 0) +
    (if l = b then 1 else 0) - (if l = c then 1 else 0) - (if l = i then s else 0)) (by
      simp only [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, ite_smul, one_smul, zero_smul,
        sum_ite_eq', mem_univ, ite_true]
      rw [he, sub_self])
  have h1 := hg a
  have h2 := hg b
  simp only [ite_true, ite_eq_right hab, ite_eq_right hac] at h1
  simp only [ite_true, ite_eq_right hab.symm, ite_eq_right hbc] at h2
  have h3 : a = i := by
    by_contra hn
    rw [ite_eq_right hn] at h1
    norm_num at h1
  have h4 : b = i := by
    by_contra hn
    rw [ite_eq_right hn] at h2
    norm_num at h2
  exact hab (h3.trans h4.symm)

theorem lists_extra (d : ℕ) : lists (3+d) d ⊆ extra (3+d) := by
  intro w hw
  obtain ⟨-, hf, ht⟩ := mem_filter.mp hw
  let e := Fin.castAdd (n := 3) d
  have hi : Function.Injective e := Fin.castAdd_injective 3 d
  have hm (i) : point (w i) ∈ Submodule.span ℝ (Set.range fun i => point (w i)) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hn (i) (s : ℝ) := combination_new (v := fun i => point (w i)) hf
    (hi.ne (show (0 : Fin 3) ≠ 1 by decide)) (hi.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hi.ne (show (1 : Fin 3) ≠ 2 by decide)) i s
  refine mem_filter.mpr ⟨mem_univ _, hf, point (w (e 0)) + point (w (e 1)) - point (w (e 2)), ht,
    sub_mem (add_mem (hm _) (hm _)) (hm _), fun i => ⟨?_, ?_⟩⟩
  · have := hn i 1
    rwa [one_smul] at this
  · have := hn i (-1)
    rwa [neg_one_smul] at this

theorem extra_lower (n : ℕ) (hn : 3 ≤ n) :
    (3/4)^n * (1 - 2*(2/3)^n) / 2 ≤ ((extra n).card : ℝ) / 2^(n^2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := density_bound (3+d) d le_rfl
  have ht : (2:ℝ)^(d+2)/2^(3+d) = 1/2 := by
    rw [show 3+d = (d+2)+1 by omega, pow_succ]
    field_simp
    ring
  rw [ht] at h1
  have h2 := density_zero (3+d)
  calc _ ≤ density (3+d) d := by linarith
    _ ≤ _ := by
      unfold density
      rw [pow_two (3+d)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (lists_extra d)) (by positivity)

theorem power_bound (n : ℕ) (hn : 18 ≤ n) : 4*(n:ℝ)^2 + 2 < (3/2)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (18:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 4*((n:ℝ)+1)^2 + 2 ≤ (4*(n:ℝ)^2 + 2) * (3/2) := by nlinarith
    rw [Nat.cast_succ]
    calc _ ≤ (4*(n:ℝ)^2 + 2) * (3/2) := h1
      _ < (3/2)^n * (3/2) := by linarith
      _ = _ := (pow_succ _ _).symm

theorem extra_exceeds (n : ℕ) (hn : 18 ≤ n) :
    (n:ℝ)^2 / 2^(n-1) < ((extra n).card : ℝ) / 2^(n^2) := by
  refine lt_of_lt_of_le ?_ (extra_lower n (by omega))
  have h := power_bound n hn
  have hp : (0:ℝ) < 2^n := by positivity
  have e1 : (n:ℝ)^2 / 2^(n-1) = (4*(n:ℝ)^2) / (2 * 2^n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  have e2 : (3/4:ℝ)^n * (1 - 2*(2/3)^n) / 2 = ((3/2)^n - 2) / (2 * 2^n) := by
    have a : (3/4:ℝ)^n = (3/2)^n / 2^n := by rw [← div_pow]; norm_num
    have b : (3/2:ℝ)^n * (2/3)^n = 1 := by rw [← mul_pow]; norm_num
    rw [a]
    field_simp
    linear_combination (-2) * b
  rw [e1, e2]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

end FiniteMath.Boundary.Objection
end
