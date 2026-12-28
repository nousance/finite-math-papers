module

public import Review.BlocksNearProof.Graded

set_option linter.unusedSectionVars false
@[expose] public section

/-! # No sequence of violations has a limit with a proper leading space -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Near

variable {ι : Type*} [Fintype ι]

/-- A product of powers. -/
def Y (y : ι → MvPolynomial ι ℝ) (c : ι → ℕ) : MvPolynomial ι ℝ := ∏ i, y i ^ c i

theorem Y_add (y : ι → MvPolynomial ι ℝ) (a c : ι → ℕ) : Y y (a + c) = Y y a * Y y c := by
  unfold Y
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]

theorem Y_single (y : ι → MvPolynomial ι ℝ) (j : ι) (k : ℕ) : Y y (Pi.single j k) = y j ^ k := by
  unfold Y
  rw [Finset.prod_eq_single j (fun i _ ne => by rw [Pi.single_eq_of_ne ne, pow_zero])
    fun h => absurd (mem_univ j) h, Pi.single_eq_same]

theorem Y_hom {y : ι → MvPolynomial ι ℝ} (hy : ∀ i, y i ∈ Hom 1) (c : ι → ℕ) :
    Y y c ∈ Hom (∑ i, c i) :=
  graded_prod one_hom (fun _ _ _ _ => Hom_mul) hy c

theorem sum_single (j : ι) (k : ℕ) : ∑ i, (Pi.single j k : ι → ℕ) i = k := by
  simp [Pi.single_apply]

namespace Limit

variable {b h n : ℕ} (D : Limit ι b h n)

theorem vis_slots {S : Finset ι} (hS : S.card + b ≤ Fintype.card ι) {f : MvPolynomial ι ℝ}
    (hf : f ∈ MvPolynomial.supported ℝ (S : Set ι)) (low : f ∈ Low (n+1)) : D.L f = 0 := by
  have : f ∈ Sp fun m : ι →₀ ℕ => ∑ i, m i ≤ n ∧ ∀ i ∉ S, m i = 0 := by
    refine mem_Sp fun m hm => ⟨Nat.lt_succ_iff.mp (Sp_support low m hm), fun i hi => ?_⟩
    by_contra ne
    have : i ∈ f.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr ne⟩
    exact hi (Finset.mem_coe.mp (MvPolynomial.mem_supported.mp hf (Finset.mem_coe.mpr this)))
  refine Sp_zero D.L (fun m hm => D.vis m hm.1 ?_) this
  obtain ⟨B, hB, c⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := b) (by
    rw [Finset.card_compl]; omega)
  exact ⟨B, c, fun i hi => hm.2 i (Finset.mem_compl.mp (hB hi))⟩

/-- The least degree with a nonzero moment. -/
theorem exists_least : ∃ k ≤ n, (∀ f ∈ Low k, D.L f = 0) ∧ ∃ m : ι →₀ ℕ, ∑ i, m i = k ∧
    D.L (MvPolynomial.monomial m 1) ≠ 0 := by
  have ex : ∃ k, ∃ m : ι →₀ ℕ, ∑ i, m i = k ∧ D.L (MvPolynomial.monomial m 1) ≠ 0 := by
    obtain ⟨m, _, h⟩ := D.nz; exact ⟨_, m, rfl, h⟩
  refine ⟨Nat.find ex, ?_, fun f hf => ?_, Nat.find_spec ex⟩
  · obtain ⟨m, le, h⟩ := D.nz
    exact (Nat.find_min' ex ⟨m, rfl, h⟩).trans le
  · refine Sp_zero D.L (fun m hm => ?_) hf
    by_contra ne
    exact Nat.find_min ex hm ⟨m, rfl, ne⟩

/-- Cauchy–Schwarz for leading parts. -/
theorem cs_lead {k : ℕ} (low : ∀ f ∈ Low k, D.L f = 0) {s s' t : ℕ} (ht : t ≤ 1)
    (hn : 2*h-2+t ≤ n) (hk : s + s' + t = k) {p p' q : MvPolynomial ι ℝ} (hp : p ∈ D.Lead s)
    (hp' : p' ∈ D.Lead s') (hq : q ∈ Hom t) (sq : 2*s < k ∨ (2*s = k ∧ D.L (p*p) = 0)) :
    D.L (p * p' * q) = 0 := by
  obtain ⟨hp, f, hf, lf⟩ := hp
  obtain ⟨hp', g, hg, lg⟩ := hp'
  have f1 : f ∈ Low (s+1) := by
    have := Submodule.add_mem _ (Low_mono (Nat.le_succ s) lf) (Hom_low s hp)
    rwa [sub_add_cancel] at this
  have g1 : g ∈ Low (s'+1) := by
    have := Submodule.add_mem _ (Low_mono (Nat.le_succ s') lg) (Hom_low s' hp')
    rwa [sub_add_cancel] at this
  have ff : D.L (f*f) = 0 := by
    rcases sq with lt | ⟨e, z⟩
    · exact low _ (Low_mono (by omega) (Low_mul f1 f1))
    · have : f*f = p*p + ((f-p)*f + p*(f-p)) := by ring
      rw [this, map_add, z, zero_add]
      refine low _ (Submodule.add_mem _ ?_ ?_)
      · exact Low_mono (by omega) (Low_mul lf f1)
      · exact Low_mono (by omega) (Low_mul' (Hom_low s hp) lf)
  have z := D.cs f hf g hg t ht hn q (Hom_low t hq) ff
  have e : f*g*q = p*p'*q + ((f-p)*g + p*(g-p'))*q := by ring
  rw [e, map_add, low _ (Low_mono (by omega) (Low_mul (Submodule.add_mem _ (Low_mul lf g1)
    (Low_mul' (Hom_low s hp) lg)) (Hom_low t hq))), add_zero] at z
  exact z

/-- A slot whose variable is not a leading part, and the leading differences. -/
theorem exists_basis (hh : 2 ≤ h) : ∃ (i₀ : ι) (t : ι → ℝ), MvPolynomial.X i₀ ∉ D.Lead 1 ∧
    ∀ j, MvPolynomial.X j - t j • MvPolynomial.X i₀ ∈ D.Lead 1 := by
  obtain ⟨i₀, hi⟩ : ∃ i, MvPolynomial.X i ∉ D.Lead 1 := by
    by_contra all
    push Not at all
    obtain ⟨q, hq, no⟩ := D.exists_not_lead (s := 1) (by omega)
    refine no ?_
    rw [expand q]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨i, m', rfl, c⟩ := peel (Sp_support hq m hm : ∑ i, m i = 0 + 1)
    have : m' = 0 := by ext j; exact (Finset.sum_eq_zero_iff.mp c) j (mem_univ j)
    rw [this, zero_add]
    exact all i
  have ex : ∀ j, ∃ t : ℝ, MvPolynomial.X j - t • MvPolynomial.X i₀ ∈ D.Lead 1 := by
    intro j
    obtain ⟨c, c', ne, mem⟩ := D.lead_one hh (X_hom j) (X_hom i₀)
    have c0 : c ≠ 0 := by
      rintro rfl
      have c1 : c' ≠ 0 := ne.resolve_left fun k => k rfl
      rw [zero_smul, zero_add] at mem
      have := Submodule.smul_mem _ c'⁻¹ mem
      rw [smul_smul, inv_mul_cancel₀ c1, one_smul] at this
      exact hi this
    refine ⟨-(c⁻¹ * c'), ?_⟩
    have := Submodule.smul_mem _ c⁻¹ mem
    rw [smul_add, smul_smul, inv_mul_cancel₀ c0, one_smul, smul_smul] at this
    rwa [neg_smul, sub_neg_eq_add]
  choose t ht using ex
  exact ⟨i₀, t, hi, ht⟩

section Basis

variable {k : ℕ} (low : ∀ f ∈ Low k, D.L f = 0) {i₀ : ι} {y : ι → MvPolynomial ι ℝ}
  (hy : ∀ i, y i ∈ Hom 1) (ly : ∀ j ≠ i₀, y j ∈ D.Lead 1)

include hy ly in
theorem Y_lead {c : ι → ℕ} {s : ℕ} (hc : ∑ i, c i = s) (hs : s ≤ h-1) {j : ι} (hj : j ≠ i₀)
    (pos : 1 ≤ c j) : Y y c ∈ D.Lead s := by
  obtain ⟨c', rfl⟩ : ∃ c', c = Pi.single j 1 + c' := ⟨c - Pi.single j 1, by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs with k
    · subst k; omega
    · omega⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single] at hc
  rw [Y_add, Y_single, pow_one, ← hc]
  exact D.lead_mul (by omega) (ly j hj) (Y_hom hy c')

include low hy ly in
/-- Two leading factors in odd degree. -/
theorem odd_zero (hn : n = 2*h-2 ∨ n = 2*h-1) (hk : k ≤ n) {d : ℕ} (hd : k = 2*d+1) (d1 : 1 ≤ d)
    {j j' : ι} (hj : j ≠ i₀) (hj' : j' ≠ i₀) (c : ι → ℕ) (hc : ∑ i, c i + 2 = k) :
    D.L (Y y (Pi.single j 1 + Pi.single j' 1 + c)) = 0 := by
  obtain ⟨v, hv, sv⟩ := exists_part (g := c) (k := d-1) (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, c = v + r := ⟨c - v, by
    ext i; have := hv i; simp only [Pi.add_apply, Pi.sub_apply]; omega⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, sv] at hc
  have l1 : Y y (Pi.single j 1 + v) ∈ D.Lead d := D.Y_lead hy ly
    (by simp only [Pi.add_apply, Finset.sum_add_distrib, sv, sum_single]; omega) (by omega) hj
    (by simp)
  rcases hn with hn | hn
  · have l2 : Y y (Pi.single j' 1 + r) ∈ D.Lead (d+1) := D.Y_lead hy ly
      (by simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]; omega) (by omega) hj'
      (by simp)
    have := D.cs_lead low (t := 0) (by omega) (by omega) (by omega) l1 l2 one_hom (Or.inl (by omega))
    rw [mul_one, ← Y_add] at this
    rw [← this]
    congr 2
    abel
  · obtain ⟨v', hv', sv'⟩ := exists_part (g := r) (k := d-1) (by omega)
    obtain ⟨q, rfl⟩ : ∃ q, r = v' + q := ⟨r - v', by
      ext i; have := hv' i; simp only [Pi.add_apply, Pi.sub_apply]; omega⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, sv'] at hc
    have l2 : Y y (Pi.single j' 1 + v') ∈ D.Lead d := D.Y_lead hy ly
      (by simp only [Pi.add_apply, Finset.sum_add_distrib, sv', sum_single]; omega) (by omega) hj'
      (by simp)
    have sq : ∑ i, q i = 1 := by omega
    have := D.cs_lead low (t := 1) (by omega) (by omega) (by omega) l1 l2 (sq ▸ Y_hom hy q)
      (Or.inl (by omega))
    rw [← Y_add, ← Y_add] at this
    rw [← this]
    congr 2
    abel

theorem squares_shift {a : ι → ℕ} {j j' : ι} (ne : j ≠ j') (h1 : 1 ≤ a j') (le : a j' ≤ a j) :
    squares (a - Pi.single j' 1 + Pi.single j 1) > squares a := by
  unfold squares
  have e : ∀ f : ι → ℕ, ∑ i, f i ^ 2 = f j ^ 2 + (f j' ^ 2 + ∑ i ∈ (univ.erase j).erase j', f i ^ 2) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm, mem_univ j'⟩)]
  rw [e, e]
  have r : ∑ i ∈ (univ.erase j).erase j', (a - Pi.single j' 1 + Pi.single j 1 : ι → ℕ) i ^ 2 =
      ∑ i ∈ (univ.erase j).erase j', a i ^ 2 := Finset.sum_congr rfl fun i hi => by
    have h1 := Finset.ne_of_mem_erase hi
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [h1, h2]
  rw [r]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne,
    Pi.single_eq_of_ne ne.symm]
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h1
  rw [hx] at le ⊢
  have : 1 + x - 1 + 0 = x := by omega
  rw [this, Nat.sub_zero]
  nlinarith

include low hy ly in
/-- The squares vanish in even degree. -/
theorem square_zero (sup : ∀ c : ι → ℕ, ∀ j, (∀ i, i ≠ i₀ → i ≠ j → c i = 0) →
      Y y c ∈ MvPolynomial.supported ℝ (({i₀, j} : Finset ι) : Set ι))
    (hm : b + 2 ≤ Fintype.card ι) (hn : 2*h-2 ≤ n) (hk : k ≤ n) {d : ℕ} (hd : k = 2*d)
    (dh : d ≤ h-1) : ∀ a : ι → ℕ, ∑ i, a i = d → (∃ j ≠ i₀, 1 ≤ a j) →
      D.L (Y y a * Y y a) = 0 := by
  by_contra no
  push Not at no
  obtain ⟨a₀, s0, z0, n0⟩ := no
  let F := (Fintype.piFinset fun _ : ι => range (d+1)).filter fun a =>
    ∑ i, a i = d ∧ (∃ j ≠ i₀, 1 ≤ a j) ∧ D.L (Y y a * Y y a) ≠ 0
  have memF : ∀ a : ι → ℕ, ∑ i, a i = d → (∃ j ≠ i₀, 1 ≤ a j) → D.L (Y y a * Y y a) ≠ 0 → a ∈ F := by
    intro a s z n
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, s, z, n⟩
    have := le_total_degree a i
    omega
  obtain ⟨a, haF, top⟩ := F.exists_max_image squares ⟨a₀, memF a₀ s0 z0 n0⟩
  obtain ⟨-, sa, ⟨j, hj, pj⟩, na⟩ := Finset.mem_filter.mp haF
  have key : ∀ j j', j ≠ i₀ → j' ≠ i₀ → j ≠ j' → 1 ≤ a j' → a j' ≤ a j → False := by
    intro j j' hj hj' ne p' le
    have p1 : 1 ≤ a j := p'.trans le
    have big := squares_shift ne p' le
    set a1 := a - Pi.single j' 1 + Pi.single j 1 with h1
    set a2 := a - Pi.single j 1 + Pi.single j' 1 with h2
    have e : a1 + a2 = a + a := by
      ext i
      simp only [h1, h2, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with u v <;> subst_vars <;> omega
    have e1 : a1 + Pi.single j' 1 = a + Pi.single j 1 := by
      ext i
      simp only [h1, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with u v <;> subst_vars <;> omega
    have s1 : ∑ i, a1 i = d := by
      have := congrArg (fun f : ι → ℕ => ∑ i, f i) e1
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single] at this
      omega
    have s2 : ∑ i, a2 i = d := by
      have := congrArg (fun f : ι → ℕ => ∑ i, f i) e
      simp only [Pi.add_apply, Finset.sum_add_distrib] at this
      omega
    have q1 : 1 ≤ a1 j := by simp [h1]
    have q2 : 1 ≤ a2 j' := by simp [h2]
    have z1 : D.L (Y y a1 * Y y a1) = 0 := by
      by_contra nz
      exact absurd (top a1 (memF a1 s1 ⟨j, hj, q1⟩ nz)) (not_le.mpr big)
    have := D.cs_lead low (t := 0) (by omega) (by omega) (by omega)
      (D.Y_lead hy ly s1 dh hj q1) (D.Y_lead hy ly s2 dh hj' q2) one_hom (Or.inr ⟨hd.symm, z1⟩)
    rw [mul_one, ← Y_add, e, Y_add] at this
    exact na this
  by_cases other : ∃ j' ≠ i₀, j' ≠ j ∧ 1 ≤ a j'
  · obtain ⟨j', hj', ne, pj'⟩ := other
    rcases le_total (a j') (a j) with le | le
    · exact key j j' hj hj' ne.symm pj' le
    · exact key j' j hj' hj ne pj le
  · push Not at other
    refine na (D.vis_slots (S := {i₀, j}) ?_ ?_ ?_)
    · have := Finset.card_le_two (a := i₀) (b := j); omega
    · have := sup a j fun i h1 h2 => by have := other i h1 h2; omega
      exact Subalgebra.mul_mem _ this this
    · have := Hom_low _ (Hom_mul (Y_hom hy a) (Y_hom hy a))
      exact Low_mono (by omega) this

end Basis

/-- Products of the new variables span. -/
theorem all_zero {i₀ : ι} {t : ι → ℝ} {y : ι → MvPolynomial ι ℝ} (y0 : y i₀ = MvPolynomial.X i₀)
    (yj : ∀ j ≠ i₀, y j = MvPolynomial.X j - t j • MvPolynomial.X i₀) {k : ℕ}
    (z : ∀ c : ι → ℕ, ∑ i, c i = k → D.L (Y y c) = 0) (m : ι →₀ ℕ) (hm : ∑ i, m i = k) :
    D.L (MvPolynomial.monomial m 1) = 0 := by
  let G : ℕ → Submodule ℝ (MvPolynomial ι ℝ) := fun s =>
    Submodule.span ℝ {f | ∃ c : ι → ℕ, ∑ i, c i = s ∧ f = Y y c}
  have mem : ∏ i, MvPolynomial.X i ^ m i ∈ G (∑ i, m i) := by
    refine graded_prod (G := G) ?_ ?_ ?_ m
    · exact Submodule.subset_span ⟨0, by simp, by simp [Y]⟩
    · intro s t f g hf hg
      have : G s * G t ≤ G (s+t) := by
        simp only [G]
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨a + c, by
          simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hc], (Y_add y a c).symm⟩
      exact this (Submodule.mul_mem_mul hf hg)
    · have ym : ∀ i, y i ∈ G 1 := fun i =>
        Submodule.subset_span ⟨Pi.single i 1, sum_single i 1, by rw [Y_single, pow_one]⟩
      intro i
      by_cases e : i = i₀
      · subst e; rw [← y0]; exact ym i
      · have : MvPolynomial.X i = y i + t i • y i₀ := by rw [yj i e, y0]; abel
        rw [this]
        exact Submodule.add_mem _ (ym i) (Submodule.smul_mem _ _ (ym i₀))
  rw [hm] at mem
  rw [monomial_prod]
  have : G k ≤ LinearMap.ker D.L := by
    simp only [G]
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact z c hc
  exact this mem

include D in
theorem false_of (hh : 2 ≤ h) (hb : 2 ≤ b) (hn : n = 2*h-2 ∨ n = 2*h-1)
    (small : b + 2 ≤ Fintype.card ι ∨ (Fintype.card ι = 3 ∧ b = 2 ∧ h = 2)) : False := by
  obtain ⟨k, kn, low, m, hm, nz⟩ := D.exists_least
  have two : ∀ c : ι →₀ ℕ, ∀ i j, (∀ l, l ≠ i → l ≠ j → c l = 0) →
      MvPolynomial.monomial c (1:ℝ) ∈ MvPolynomial.supported ℝ (({i, j} : Finset ι) : Set ι) := by
    intro c i j hc
    rw [monomial_prod]
    refine Subalgebra.prod_mem _ fun l _ => ?_
    by_cases e : l ∈ ({i, j} : Finset ι)
    · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Finset.mem_coe.mpr e)) _
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at e
      rw [hc l e.1 e.2, pow_zero]; exact Subalgebra.one_mem _
  -- a monomial of degree at most 2 uses at most two slots
  have k3 : 3 ≤ k := by
    by_contra lt
    have shape : ∃ i j, ∀ l, l ≠ i → l ≠ j → m l = 0 := by
      by_cases k0 : k = 0
      · have i : ι := (Fintype.card_pos_iff.mp (by omega)).some
        exact ⟨i, i, fun l _ _ => (Finset.sum_eq_zero_iff.mp (hm.trans k0)) l (mem_univ l)⟩
      · obtain ⟨i, m', rfl, c⟩ := peel (by omega : ∑ i, m i = (k-1)+1)
        by_cases k1 : k - 1 = 0
        · refine ⟨i, i, fun l h1 _ => ?_⟩
          rw [add_apply, (Finset.sum_eq_zero_iff.mp (c.trans k1)) l (mem_univ l),
            Finsupp.single_eq_of_ne h1]
          rfl
        · obtain ⟨j, m'', rfl, c'⟩ := peel (by omega : ∑ i, m' i = 0+1)
          refine ⟨i, j, fun l h1 h2 => ?_⟩
          rw [add_apply, add_apply, (Finset.sum_eq_zero_iff.mp c') l (mem_univ l),
            Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
          rfl
    have lowm : MvPolynomial.monomial m (1:ℝ) ∈ Low (n+1) :=
      Submodule.subset_span ⟨m, by omega, rfl⟩
    rcases small with big | ⟨c3, b2, h2⟩
    · obtain ⟨i, j, hij⟩ := shape
      exact nz (D.vis_slots (S := {i, j}) (by have := Finset.card_le_two (a := i) (b := j); omega)
        (two m i j hij) lowm)
    · -- three slots, and the relations in degree two
      have one : ∀ i, ∀ l : ℕ, l ≤ n → D.L (MvPolynomial.X i ^ l) = 0 := by
        intro i l hl
        refine D.vis_slots (S := {i}) (by simp; omega)
          (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (by simp)) _) ?_
        have := Y_hom (y := fun i : ι => (MvPolynomial.X i : MvPolynomial ι ℝ)) X_hom (Pi.single i l)
        rw [Y_single, sum_single] at this
        exact Low_mono (by omega) (Hom_low _ this)
      have rel : ∀ i, ∑ j, D.L (MvPolynomial.X j * MvPolynomial.X i) = 0 := by
        intro i
        have := D.sum (MvPolynomial.X i) (Low_mono (by omega) (Hom_low 1 (X_hom i)))
        rw [sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum] at this
        have h1 := one i 1 (by omega)
        rw [pow_one] at h1
        rw [h1, sub_zero] at this
        exact this
      have mul0 : ∀ i j, D.L (MvPolynomial.X i * MvPolynomial.X j) = 0 := by
        have sq : ∀ i, D.L (MvPolynomial.X i * MvPolynomial.X i) = 0 := fun i => by
          rw [← sq]; exact one i 2 (by omega)
        intro i j
        by_cases e : i = j
        · subst e; exact sq i
        · obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset ι) := by
            by_contra all
            push Not at all
            have := Finset.card_le_card (fun x _ => all x : (univ : Finset ι) ⊆ {i, j})
            rw [Finset.card_pair e, card_univ] at this
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have u : (univ : Finset ι) = {i, j, l} := by
            symm
            refine Finset.eq_univ_of_card _ ?_
            rw [Finset.card_eq_three.mpr ⟨i, j, l, e, Ne.symm hl.1, Ne.symm hl.2, rfl⟩, c3]
          have ex : ∀ x, D.L (MvPolynomial.X i * MvPolynomial.X x) +
              (D.L (MvPolynomial.X j * MvPolynomial.X x) + D.L (MvPolynomial.X l * MvPolynomial.X x)) = 0 := by
            intro x
            have := rel x
            rw [u, Finset.sum_insert (by simp [e, Ne.symm hl.1]),
              Finset.sum_insert (by simp [Ne.symm hl.2]), Finset.sum_singleton] at this
            exact this
          have r1 := ex i
          have r2 := ex j
          have r3 := ex l
          rw [sq] at r1 r2 r3
          rw [mul_comm (MvPolynomial.X j) (MvPolynomial.X i)] at r1
          rw [mul_comm (MvPolynomial.X l) (MvPolynomial.X i)] at r1
          rw [mul_comm (MvPolynomial.X l) (MvPolynomial.X j)] at r2
          linarith
      refine nz ?_
      interval_cases k
      · exact low _ (Submodule.zero_mem _) |>.symm ▸ (by
          have : m = 0 := by ext j; exact (Finset.sum_eq_zero_iff.mp hm) j (mem_univ j)
          rw [this]
          have i : ι := (Fintype.card_pos_iff.mp (by omega)).some
          have := one i 0 (by omega)
          rw [pow_zero] at this
          simpa using this)
      · obtain ⟨i, m', rfl, c⟩ := peel (hm : ∑ i, m i = 0+1)
        have : m' = 0 := by ext j; exact (Finset.sum_eq_zero_iff.mp c) j (mem_univ j)
        rw [this, zero_add]
        have := one i 1 (by omega)
        rwa [pow_one] at this
      · obtain ⟨i, m', rfl, c⟩ := peel (hm : ∑ i, m i = 1+1)
        obtain ⟨j, m'', rfl, c'⟩ := peel (c : ∑ i, m' i = 0+1)
        have : m'' = 0 := by ext j; exact (Finset.sum_eq_zero_iff.mp c') j (mem_univ j)
        rw [this, zero_add]
        have := mul0 j i
        rwa [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at this
  obtain ⟨i₀, t, no, lead⟩ := D.exists_basis hh
  let y : ι → MvPolynomial ι ℝ := fun j =>
    if j = i₀ then MvPolynomial.X i₀ else MvPolynomial.X j - t j • MvPolynomial.X i₀
  have y0 : y i₀ = MvPolynomial.X i₀ := ite_eq_left rfl
  have yj : ∀ j ≠ i₀, y j = MvPolynomial.X j - t j • MvPolynomial.X i₀ := fun j hj => ite_eq_right hj
  have hy : ∀ i, y i ∈ Hom 1 := fun i => by
    by_cases e : i = i₀
    · subst e; rw [y0]; exact X_hom i
    · rw [yj i e]; exact (lead i).1
  have ly : ∀ j ≠ i₀, y j ∈ D.Lead 1 := fun j hj => by rw [yj j hj]; exact lead j
  have sup : ∀ c : ι → ℕ, ∀ j, (∀ i, i ≠ i₀ → i ≠ j → c i = 0) →
      Y y c ∈ MvPolynomial.supported ℝ (({i₀, j} : Finset ι) : Set ι) := by
    intro c j hc
    refine Subalgebra.prod_mem _ fun l _ => ?_
    have m0 : MvPolynomial.X i₀ ∈ MvPolynomial.supported ℝ (({i₀, j} : Finset ι) : Set ι) :=
      MvPolynomial.X_mem_supported.mpr (by simp)
    by_cases e : l = i₀
    · subst e; rw [y0]; exact Subalgebra.pow_mem _ m0 _
    · by_cases e' : l = j
      · subst e'
        rw [yj l e]
        exact Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (MvPolynomial.X_mem_supported.mpr (by simp))
          (Subalgebra.smul_mem _ m0 _)) _
      · rw [hc l e e', pow_zero]; exact Subalgebra.one_mem _
  have take : ∀ (c : ι → ℕ) j j', (1 ≤ c j ∧ 1 ≤ c j' ∧ j ≠ j' ∨ 2 ≤ c j ∧ j = j') →
      ∃ c', c = Pi.single j 1 + Pi.single j' 1 + c' := by
    intro c j j' h
    refine ⟨c - (Pi.single j 1 + Pi.single j' 1), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    rcases h with ⟨p, p', ne⟩ | ⟨p, rfl⟩
    · by_cases u : i = j
      · have v : i ≠ j' := fun v => ne (u.symm.trans v)
        rw [ite_eq_left u, ite_eq_right v, u]; omega
      · rw [ite_eq_right u]
        split_ifs with v
        · rw [v]; omega
        · omega
    · split_ifs with u
      · rw [u]; omega
      · omega
  have size : ∀ (c : ι → ℕ) j j', ∑ i, (Pi.single j 1 + Pi.single j' 1 + c : ι → ℕ) i = k →
      ∑ i, c i + 2 = k := by
    intro c j j' h
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single] at h
    omega
  refine nz (D.all_zero y0 yj ?_ m hm)
  intro c hc
  rcases small with big | ⟨c3, b2, h2⟩
  · by_cases other : ∃ j j', j ≠ i₀ ∧ j' ≠ i₀ ∧ j ≠ j' ∧ 1 ≤ c j ∧ 1 ≤ c j'
    · obtain ⟨j, j', hj, hj', ne, p, p'⟩ := other
      obtain ⟨c', rfl⟩ := take c j j' (Or.inl ⟨p, p', ne⟩)
      have sc := size c' j j' hc
      rcases Nat.even_or_odd' k with ⟨d, hd | hd⟩
      · obtain ⟨v, hv, sv⟩ := exists_part (g := c') (k := d-1) (by omega)
        obtain ⟨r, rfl⟩ : ∃ r, c' = v + r := ⟨c' - v, by
          ext i; have := hv i; simp only [Pi.add_apply, Pi.sub_apply]; omega⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, sv] at sc
        have s1 : ∑ i, (Pi.single j 1 + v : ι → ℕ) i = d := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, sv, sum_single]; omega
        have s2 : ∑ i, (Pi.single j' 1 + r : ι → ℕ) i = d := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]; omega
        have dh : d ≤ h-1 := by omega
        have := D.cs_lead low (t := 0) (by omega) (by omega) (by omega)
          (D.Y_lead hy ly s1 dh hj (by simp)) (D.Y_lead hy ly s2 dh hj' (by simp)) one_hom
          (Or.inr ⟨hd.symm, D.square_zero low hy ly sup big (by omega) kn hd dh _ s1 ⟨j, hj, by simp⟩⟩)
        rw [mul_one, ← Y_add] at this
        rw [← this]
        congr 2
        abel
      · exact D.odd_zero low hy ly hn kn hd (by omega) hj hj' c' sc
    · push Not at other
      obtain ⟨j, hj⟩ : ∃ j, ∀ i, i ≠ i₀ → i ≠ j → c i = 0 := by
        by_cases ex : ∃ j ≠ i₀, 1 ≤ c j
        · obtain ⟨j, hj, p⟩ := ex
          exact ⟨j, fun i h1 h2 => by have := other j i hj h1 (Ne.symm h2) p; omega⟩
        · push Not at ex
          exact ⟨i₀, fun i h1 _ => by have := ex i h1; omega⟩
      refine D.vis_slots (S := {i₀, j}) ?_ (sup c j hj) ?_
      · have := Finset.card_le_two (a := i₀) (b := j); omega
      · exact Low_mono (by omega) (Hom_low _ (Y_hom hy c))
  · -- three slots, two types, degree three
    have k3' : k = 3 := by omega
    subst k3'
    have n3 : n = 3 := by omega
    have odd : ∀ j j', j ≠ i₀ → j' ≠ i₀ → ∀ i, D.L (y j * y j' * y i) = 0 := by
      intro j j' hj hj' i
      have := D.odd_zero low hy ly hn kn (d := 1) rfl le_rfl hj hj' (Pi.single i 1)
        (by rw [sum_single])
      rwa [Y_add, Y_add, Y_single, Y_single, Y_single, pow_one, pow_one, pow_one] at this
    obtain ⟨j1, j2, ne12, u⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem (mem_univ i₀), card_univ, c3] : (univ.erase i₀).card = 2)
    have h1 : j1 ≠ i₀ := Finset.ne_of_mem_erase (u ▸ Finset.mem_insert_self j1 {j2} : j1 ∈ univ.erase i₀)
    have h2' : j2 ≠ i₀ := Finset.ne_of_mem_erase
      (u ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2) : j2 ∈ univ.erase i₀)
    have sum3 : ∀ f : ι → ℕ, ∑ i, f i = f i₀ + (f j1 + f j2) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), u, Finset.sum_pair ne12]
    have sumX : (∑ i, MvPolynomial.X i : MvPolynomial ι ℝ) =
        MvPolynomial.X i₀ + (MvPolynomial.X j1 + MvPolynomial.X j2) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), u, Finset.sum_pair ne12]
    have cube : ∀ i, D.L (MvPolynomial.X i ^ 3) = 0 := by
      intro i
      refine D.vis_slots (S := {i}) (by simp; omega)
        (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (by simp)) _) ?_
      have := Y_hom (y := fun i : ι => (MvPolynomial.X i : MvPolynomial ι ℝ)) X_hom (Pi.single i 3)
      rw [Y_single, sum_single] at this
      exact Low_mono (by omega) (Hom_low _ this)
    let x : ι → ℝ := fun j => D.L (MvPolynomial.X i₀ ^ 2 * y j)
    have tx : ∀ j ≠ i₀, t j = 0 ∨ x j = 0 := by
      intro j hj
      have e : MvPolynomial.X j ^ 3 = (t j)^3 • MvPolynomial.X i₀ ^ 3 +
          (3 * (t j)^2) • (MvPolynomial.X i₀ ^ 2 * y j) + (3 * t j) • (y j * y j * y i₀) +
          y j * y j * y j := by
        have : MvPolynomial.X j = y j + MvPolynomial.C (t j) * MvPolynomial.X i₀ := by
          rw [yj j hj, MvPolynomial.smul_eq_C_mul]; ring
        rw [this, y0]
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_ofNat]
        ring
      have z := cube j
      rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, cube, odd j j hj hj,
        odd j j hj hj] at z
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at z
      rcases mul_eq_zero.mp z with z | z
      · left
        have : (t j)^2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      · exact Or.inr z
    have xs : x j1 + x j2 = 0 := by
      have sqlow : (MvPolynomial.X i₀ ^ 2 : MvPolynomial ι ℝ) ∈ Low 3 := by
        rw [sq]; exact Hom_low 2 (Hom_mul (X_hom i₀) (X_hom i₀))
      have r := D.sum _ (n3 ▸ sqlow)
      have e : (∑ i, MvPolynomial.X i - 1) * MvPolynomial.X i₀ ^ 2 =
          (1 + t j1 + t j2) • MvPolynomial.X i₀ ^ 3 + (MvPolynomial.X i₀ ^ 2 * y j1 +
            MvPolynomial.X i₀ ^ 2 * y j2) - MvPolynomial.X i₀ ^ 2 := by
        rw [sumX, yj j1 h1, yj j2 h2']
        simp only [MvPolynomial.smul_eq_C_mul, map_add, map_one]
        ring
      rw [e, map_sub, map_add, map_smul, cube, low _ sqlow, map_add, smul_zero, zero_add, sub_zero] at r
      exact r
    have ts : 1 + t j1 + t j2 = 0 := by
      by_contra ne
      have s1 : ∑ i, MvPolynomial.X i ∈ D.Lead 1 := by
        refine ⟨Submodule.sum_mem _ fun i _ => X_hom i, _, D.sumE, ?_⟩
        have : (∑ i, MvPolynomial.X i - 1 - ∑ i, MvPolynomial.X i : MvPolynomial ι ℝ) = -1 := by abel
        rw [this]
        exact Submodule.neg_mem _ (Hom_low 0 one_hom)
      have e : ∑ i, MvPolynomial.X i - (y j1 + y j2) = (1 + t j1 + t j2) • MvPolynomial.X i₀ := by
        rw [sumX, yj j1 h1, yj j2 h2']
        module
      have mem := Submodule.sub_mem _ s1 (Submodule.add_mem _ (ly j1 h1) (ly j2 h2'))
      rw [e] at mem
      have := Submodule.smul_mem _ (1 + t j1 + t j2)⁻¹ mem
      rw [smul_smul, inv_mul_cancel₀ ne, one_smul] at this
      exact no this
    have x0 : x j1 = 0 ∧ x j2 = 0 := by
      rcases tx j1 h1 with a | a
      · rcases tx j2 h2' with b | b
        · rw [a, b] at ts; norm_num at ts
        · exact ⟨by linarith, b⟩
      · exact ⟨a, by linarith⟩
    by_cases other : ∃ j j', j ≠ i₀ ∧ j' ≠ i₀ ∧ (1 ≤ c j ∧ 1 ≤ c j' ∧ j ≠ j' ∨ 2 ≤ c j ∧ j = j')
    · obtain ⟨j, j', hj, hj', p⟩ := other
      obtain ⟨c', rfl⟩ := take c j j' p
      exact D.odd_zero low hy ly hn kn (d := 1) rfl le_rfl hj hj' c' (size c' j j' hc)
    · push Not at other
      have o1 : ¬ 2 ≤ c j1 := fun k => (other j1 j1 h1 h1).2 k rfl
      have o2 : ¬ 2 ≤ c j2 := fun k => (other j2 j2 h2' h2').2 k rfl
      have o3 : ¬ (1 ≤ c j1 ∧ 1 ≤ c j2) := fun k => ne12 ((other j1 j2 h1 h2').1 k.1 k.2)
      have tot := sum3 c
      rw [hc] at tot
      have pr : Y y c = y i₀ ^ c i₀ * (y j1 ^ c j1 * y j2 ^ c j2) := by
        unfold Y
        rw [← Finset.mul_prod_erase _ _ (mem_univ i₀), u, Finset.prod_pair ne12]
      rw [pr, y0]
      by_cases a1 : c j1 = 1
      · have a2 : c j2 = 0 := by omega
        have a0 : c i₀ = 2 := by omega
        rw [a0, a1, a2, pow_one, pow_zero, mul_one]; exact x0.1
      · by_cases a2 : c j2 = 1
        · have a1 : c j1 = 0 := by omega
          have a0 : c i₀ = 2 := by omega
          rw [a0, a1, a2, pow_one, pow_zero, one_mul]; exact x0.2
        · have a1 : c j1 = 0 := by omega
          have a2 : c j2 = 0 := by omega
          have a0 : c i₀ = 3 := by omega
          rw [a0, a1, a2, pow_zero, pow_zero, mul_one, mul_one]; exact cube i₀

end Limit
end Near
end ChangingBlocks
