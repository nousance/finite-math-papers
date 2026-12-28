module

public import Review.CubeSectionExtraProof.Rows
public import Review.CubeSectionProof.FixedGrowth

@[expose] public section
/-!
# The order of the number of missed sizes, and the shape of dense spaces
-/
noncomputable section
namespace CubeSections.Compare
open Finset Filter Module Signs CliqueCounts Deletion Triples
open scoped Classical

variable {k d : ℕ} {α : ℝ}

lemma missing_le (k : ℕ) (α : ℝ) : (missing k α).ncard ≤ (upperTail k α).ncard :=
  (Set.ncard_le_ncard Set.sdiff_subset (linear_finite k α)).trans (linear_le k α)

/-- Decide `d` from the interval that contains `α`. -/
lemma level {e : ℕ} (lo : 1 < α*2^(d+1)) (hi : α*2^d ≤ 1) (lo' : 1 < α*2^(e+1))
    (hi' : α*2^e ≤ 1) : d = e := by
  have key {a b : ℕ} (h : 1 < α*2^(a+1)) (k : α*2^b ≤ 1) : b ≤ a := by
    by_contra! lt
    have p : (0:ℝ) < α := by
      by_contra! n
      have : α*2^(a+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg n (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show a+1 ≤ b from lt)) p.le
    linarith
  exact le_antisymm (key lo' hi) (key lo hi')

theorem full_order (lo : 1 < α*2^(d+1)) (hi : α*2^d ≤ 1)
    (h : α ≤ 3/16 ∨ (1/4 < α ∧ α ≤ 5/16) ∨ (1/2 < α ∧ α ≤ 35/64)) :
    HasOrder (2^d-1) fun k => (missing k α).ncard := by
  obtain ⟨C,hC⟩ := fixed_upper lo
  rcases le_or_gt 3 d with h3|h3
  · exact separation_growth lo hi h3
  have pos : 0 < α := by
    by_contra! n
    have : α*2^(d+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg n (by positivity)
    linarith
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd with rfl|rfl|rfl
  · -- above one half
    norm_num at lo hi
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop 6] with k hk
    rw [half_missing hk (by linarith) (by rcases h with h|h|h <;> linarith),Set.ncard_singleton]
    simp
  · norm_num at lo hi
    refine ⟨C+2,by omega,?_⟩
    filter_upwards [eventually_ge_atTop 100] with k hk
    have a := five_missing (α := α) (by rcases h with h|h|h <;> linarith) k
    have a' : 2*(missing k α).ncard ≤ (C+2)*(missing k α).ncard := Nat.mul_le_mul_right _ (by omega)
    have b := (missing_le k α).trans (hC k)
    norm_num at b ⊢
    exact ⟨by omega,b.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · norm_num at lo hi
    refine ⟨C+20,by omega,?_⟩
    filter_upwards [eventually_ge_atTop 10000] with k hk
    have a := lower k (by rcases h with h|h|h <;> linarith : α ≤ 3/16)
    change _ ≤ (missing k α).ncard at a
    have b := (missing_le k α).trans (hC k)
    have c := choose_lower 167 k
    norm_num at b ⊢
    refine ⟨?_,b.trans (Nat.mul_le_mul_right _ (by omega))⟩
    have h1 : 504*(k+1)^2 ≤ 505*k^2*2 := by nlinarith
    have h2 : 1010*k^2*6 ≤ k^3 := by nlinarith [Nat.zero_le (k^2)]
    have h3 : (k+1)^3 ≤ 2*k^3 := by nlinarith [Nat.zero_le (k^2)]
    have h4 : 2*(missing k α).ncard ≤ (C+20)*(missing k α).ncard := Nat.mul_le_mul_right _ (by omega)
    have h5 : 10*(missing k α).ncard ≤ (C+20)*(missing k α).ncard := Nat.mul_le_mul_right _ (by omega)
    omega

theorem lower_order (lo : 1 < α*2^(d+1)) (hi : α*2^d ≤ 1)
    (h : (3/16 < α ∧ α ≤ 1/4) ∨ (5/16 < α ∧ α ≤ 1/2)) :
    ∃ C : ℕ, ∀ᶠ k in atTop, (missing k α).ncard ≤ C*(k+1)^(2^d-2) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · obtain rfl := level (e := 2) lo hi (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨C,hC⟩ := cubic_free_row a b
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop 4] with k hk
    have := (hC k hk).2.2
    norm_num
    omega
  · obtain rfl := level (e := 1) lo hi (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨C,hC⟩ := linear_missing a
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop 3] with k hk
    simpa using hC k hk

theorem none_missing (h : 35/64 < α) (hk : 6 ≤ k) : missing k α = ∅ := by
  rw [missing,top_same hk h,Set.sdiff_self]

/-! ### The shape of a dense space -/

section Shape
variable {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} (c : Chart W)

def frameSet : Finset (Fin n) := univ.image c.coord

lemma coord_inj : Function.Injective c.coord := by
  intro i l h
  have a := c.unit i l
  rw [h,c.unit l l,ite_eq_left rfl] at a
  by_contra n
  rw [ite_eq_right (Ne.symm n)] at a
  exact one_ne_zero a

theorem frame_basis (y : frameSet c → ℝ) : ∃! x, x ∈ W ∧ ∀ i : frameSet c, x i = y i := by
  let z (i : c.I) : ℝ := y ⟨c.coord i,mem_image_of_mem _ (mem_univ i)⟩
  refine ⟨fun j => ∑ i, c.A j i*z i,⟨c.lift z,?_⟩,?_⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    simp [c.unit,z]
  · rintro x ⟨hx,h⟩
    ext j
    rw [c.rep x hx j]
    exact sum_congr rfl fun i _ => by
      rw [show x (c.coord i) = z i from h ⟨c.coord i,mem_image_of_mem _ (mem_univ i)⟩]

lemma frame_axis {j : Fin n} (h : Axis (c.A j)) :
    ∃ i ∈ frameSet c, (∀ x ∈ W, x j = x i) ∨ ∀ x ∈ W, x j = -x i := by
  obtain ⟨i,e,he,ha⟩ := h
  refine ⟨c.coord i,mem_image_of_mem _ (mem_univ i),?_⟩
  have v (x) (hx : x ∈ W) : x j = e*x (c.coord i) := by
    rw [c.rep x hx j]
    simp [ha]
  rcases he with rfl|rfl
  · exact .inl fun x hx => by rw [v x hx,one_mul]
  · exact .inr fun x hx => by rw [v x hx,neg_one_mul]

theorem shape (W : Submodule ℝ (Fin n → ℝ)) (h : 5*2^finrank ℝ W < 8*(points W 0).ncard) :
    ∃ I : Finset (Fin n), (∀ y : I → ℝ, ∃! x, x ∈ W ∧ ∀ i : I, x i = y i) ∧
    (((∀ j, ∃ i ∈ I, (∀ x ∈ W, x j = x i) ∨ ∀ x ∈ W, x j = -x i) ∧
      (points W 0).ncard = 2^finrank ℝ W) ∨
    ∃ j a b c, j ∉ I ∧
      (∀ l, ∃ i ∈ insert j I, (∀ x ∈ W, x l = x i) ∨ ∀ x ∈ W, x l = -x i) ∧
      a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ e₁ e₂ e₃ : ℝ, Sign e₁ ∧ Sign e₂ ∧ Sign e₃ ∧
        ∀ x ∈ W, x j = e₁ * x a + e₂ * x b + e₃ * x c) ∧
      4*(points W 0).ncard = 3*2^finrank ℝ W) := by
  obtain ⟨c⟩ := exists_chart W
  refine ⟨frameSet c,frame_basis c,?_⟩
  rw [c.zero_size,← c.card] at *
  rcases Signs.core h with ax|⟨t,ht,h3,⟨j,hj⟩,row⟩
  · exact .inl ⟨fun j => frame_axis c (ax j),free_card ax⟩
  right
  obtain ⟨p,q,r,hpq,hpr,hqr,hs⟩ := card_eq_three.mp h3
  have st (i) (hi : i ∈ ({p,q,r} : Finset c.I)) : Sign (t i) :=
    (ht i).resolve_left (mem_supp.mp (hs ▸ hi))
  have val (x) (hx : x ∈ W) : x j = t p*x (c.coord p) + t q*x (c.coord q) + t r*x (c.coord r) := by
    rw [c.rep x hx j,hj]
    have : ∑ i ∈ supp t, t i*x (c.coord i) = ∑ i, t i*x (c.coord i) := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [show t i = 0 by simpa using hi,zero_mul]
    rw [← this,hs,sum_insert (by simp [hpq,hpr]),sum_insert (by simp [hqr]),sum_singleton]
    ring
  have mem (i) : c.coord i ∈ frameSet c := mem_image_of_mem _ (mem_univ i)
  refine ⟨j,c.coord p,c.coord q,c.coord r,?_,?_,mem p,mem q,mem r,(coord_inj c).ne hpq,
    (coord_inj c).ne hpr,(coord_inj c).ne hqr,⟨t p,t q,t r,st p (by simp),st q (by simp),
      st r (by simp),val⟩,?_⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have z (l) (hl : l ∈ supp t) : l = i := by
      by_contra hn
      apply mem_supp.mp hl
      rw [← hj,c.unit,ite_eq_right hn]
    exact hpq ((z p (by rw [hs]; simp)).trans (z q (by rw [hs]; simp)).symm)
  · intro l
    rcases row l with h|h|h
    · obtain ⟨i,hi,h⟩ := frame_axis c h
      exact ⟨i,mem_insert_of_mem hi,h⟩
    · refine ⟨j,mem_insert_self ..,.inl fun x hx => ?_⟩
      rw [c.rep x hx l,c.rep x hx j,h,hj]
    · refine ⟨j,mem_insert_self ..,.inr fun x hx => ?_⟩
      rw [c.rep x hx l,c.rep x hx j,h,hj,← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.neg_apply,neg_mul]
  · rcases frame c (by rw [← c.card,c.zero_size]; exact h) with ⟨⟨_,h⟩|⟨u,_,e,hu,_⟩,_⟩|⟨_,_,_,_,e⟩
    · exfalso
      obtain ⟨i,e,_,ha⟩ := h j
      have z (l) (hl : l ∈ supp t) : l = i := by
        by_contra hn
        apply mem_supp.mp hl
        rw [← hj,ha,ite_eq_right hn]
      exact hpq ((z p (by rw [hs]; simp)).trans (z q (by rw [hs]; simp)).symm)
    · simp at hu
    · rwa [c.zero_size,← c.card] at e

end Shape

end CubeSections.Compare
