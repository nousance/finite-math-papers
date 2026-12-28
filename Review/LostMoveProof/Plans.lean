module

public import Review.LostMoveProof.Mass
public import Review.LostStableProof.Nearest

@[expose] public section

/-!
# Mass across a separation when only one support is small, and plans
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

variable {ι κ : Type*} [Fintype ι] {c : ι → κ}

/-- Mass moved across a gap when μ has at most k types. -/
theorem cut_mass_any (c : ι → κ) (hb : 0 < LostLabels.largest c) {h k : ℕ} (hk : 1 ≤ k)
    (kh : k < h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν) (S S₁ A : Finset (Types (LostLabels.renamings c))),
      S.card ≤ 2*h → S₁ ⊆ S → S₁.card ≤ k → (∀ᵐ x ∂μ, x ∈ S₁) → (∀ᵐ x ∂ν, x ∈ S) → A ⊆ S →
      ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
        |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤
          C * discrepancy _ n (law μ n) (law ν n) / s^(LostLabels.largest c * (2*k)) := by
  obtain ⟨C₀, C0, hC⟩ := twisted_words c (2*h-1)
  set b := LostLabels.largest c with hbdef
  set L := b*(2*h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  let r : ℕ := 2*h*Fintype.card ι
  -- constant relating the truncated distance to the coordinates
  let B : ℝ := √(2*L) * (64 * (r * Fintype.card ι) * b) + 1
  have B1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have B0 : 0 < B := by linarith
  let q : ℝ := Fintype.card (ι × Fin b) * 4
  refine ⟨((5*B^b)^(2*k) + (4*B^b)^(2*k) * (q+1)^k) * (C₀ * 2^L), by positivity,
    fun n hn μ ν pμ pν S S₁ A cS sub cS₁ hμ hν hA s s0 s1 cross => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  have K1 : 1 ≤ n/L := Nat.div_pos hn L0
  obtain ⟨F, mono, box', vis⟩ := visible hb K1 S (r := r) (Nat.mul_le_mul_right _ cS)
  have box (B) : 0 ≤ F B ∧ F B ≤ 1 := ⟨(box' B).1, (box' B).2.trans (by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with z | z
    · simp [z]
    · exact div_le_one_of_le₀ (by exact_mod_cast z) (Nat.cast_nonneg _))⟩
  set e := twisted c (response (n/L) F) (response_continuous _ _) with he
  set g := (s/B)^b with hg
  have q0 : 0 < s/B := by positivity
  have q1 : s/B ≤ 1 := by rw [div_le_one B0]; linarith
  have g0 : 0 < g := by positivity
  have g1 : g ≤ 1 := pow_le_one₀ q0.le q1
  have L2 : 1 ≤ √(2*(L:ℝ)) := by
    rw [Real.one_le_sqrt]
    have : (1:ℝ) ≤ L := by exact_mod_cast L0
    linarith
  have sep (a) (ha : a ∈ A) (x) (hx : x ∈ S \ A) : g ≤ LostStable.far e a x := by
    have h1 := cross a ha x hx
    have h2 := vis a (hA ha) x (Finset.mem_sdiff.mp hx).1
    set E := (LostStable.far e a x)^(1/(b:ℝ)) with hE
    have E0 : 0 ≤ E := Real.rpow_nonneg (LostStable.far_nonneg _ _) _
    have h3 : short n a x ≤ √(2*L) * min 1 (√((n/L : ℕ):ℝ) * typeDist _ a x) := by
      rcases le_total 1 (√((n/L : ℕ):ℝ) * typeDist _ a x) with k | k
      · rw [min_eq_left k, mul_one]
        exact (min_le_left _ _).trans L2
      · rw [min_eq_right k, ← mul_assoc]
        exact (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_right (root_ge L0 hn) (typeDist_nonneg _ _))
    have h4 : s ≤ B * E := by
      have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (2*(L:ℝ)))
      have e' : B * E = √(2*L) * (64 * (r * Fintype.card ι) * b * E) + E := by simp only [B]; ring
      rw [e']
      linarith
    have h5 : s/B ≤ E := by rw [div_le_iff₀ B0, mul_comm]; exact h4
    calc g ≤ E^b := pow_le_pow_left₀ q0.le h5 b
      _ = _ := by
        rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul (LostStable.far_nonneg _ _),
          one_div_mul_cancel b0.ne', Real.rpow_one]
  have box1 (i) (t : Types (LostLabels.renamings c)) : |e i t| ≤ 1 := by
    obtain ⟨p, rfl⟩ := typeOf_surjective _ t
    rw [he, twisted, twist_apply, blockPoly_eval]
    have f0 (i : ι) := (response_mem (n/L) box (simplex_le_one p i)).1
    have f1 (i : ι) := response_le (n/L) (fun B => (box' B).2) (simplex_le_one p i)
    obtain ⟨h0, h1⟩ := esymm_bound (LostLabels.block c i.1) (fun i => response (n/L) F (p.1 i)) f0 (i.2+1)
    rw [abs_of_nonneg h0]
    refine h1.trans (pow_le_one₀ (Finset.sum_nonneg fun i _ => f0 i) ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => f1 i).trans ?_
    rw [nsmul_eq_mul, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)
  set A₁ := A ∩ S₁ with hA₁
  set B₁ := (S \ A) ∩ S₁ with hB₁
  have dis : Disjoint A₁ B₁ := (Finset.disjoint_sdiff.mono Finset.inter_subset_left
    Finset.inter_subset_left)
  have un : A₁ ∪ B₁ = S₁ := by
    ext x
    simp only [hA₁, hB₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      by_cases k : x ∈ A
      · exact .inl ⟨k, h⟩
      · exact .inr ⟨⟨sub h, k⟩, h⟩
  have cc : A₁.card + B₁.card = S₁.card := by rw [← un, Finset.card_union_of_disjoint dis]
  obtain ⟨P, tP, vP⟩ := LostStable.cut g0 g1 box1 _ (A₁.toList ++ A₁.toList) (B₁.toList ++ B₁.toList) rfl
    fun a ha x hx => by
      simp only [List.mem_append, Finset.mem_toList, or_self] at ha hx
      exact sep a (Finset.mem_inter.mp ha).1 x (Finset.mem_inter.mp hx).1
  have len : (A₁.toList ++ A₁.toList).length + (B₁.toList ++ B₁.toList).length = 2*S₁.card := by
    simp only [List.length_append, Finset.length_toList]
    omega
  rw [len] at tP vP
  simp only [List.map_append, List.prod_append, Finset.prod_map_toList] at vP
  let Q := squares e S₁.toList
  have Qnn (y) : 0 ≤ Q y := squares_nonneg _ _
  have ρ0 (y a) : 0 ≤ LostStable.far e y a / g := div_nonneg (LostStable.far_nonneg _ _) g0.le
  -- products of distances against the squares
  have key (y) (U V : Finset (Types (LostLabels.renamings c))) (dUV : Disjoint U V) (uUV : U ∪ V = S₁)
      (big : ∀ x ∈ V, g ≤ LostStable.far e y x) :
      (∏ a ∈ U, LostStable.far e y a / g) * (∏ a ∈ U, LostStable.far e y a / g) *
        ((∏ x ∈ V, (1 + LostStable.far e y x / g)) * ∏ x ∈ V, (1 + LostStable.far e y x / g)) ≤
        (2/g)^(2*S₁.card) * Q y := by
    have a1 : ∏ a ∈ U, LostStable.far e y a / g ≤ ∏ a ∈ U, (2/g * LostStable.far e y a) :=
      Finset.prod_le_prod₀ (fun a _ => ρ0 y a) fun a _ => by
        have := ρ0 y a
        rw [show 2/g * LostStable.far e y a = 2 * (LostStable.far e y a / g) by ring]
        linarith
    have a2 : ∏ x ∈ V, (1 + LostStable.far e y x / g) ≤ ∏ x ∈ V, (2/g * LostStable.far e y x) :=
      Finset.prod_le_prod₀ (fun a _ => add_nonneg zero_le_one (ρ0 y a)) fun a ha => by
        have : 1 ≤ LostStable.far e y a / g := by rw [le_div_iff₀ g0, one_mul]; exact big a ha
        rw [show 2/g * LostStable.far e y a = 2 * (LostStable.far e y a / g) by ring]
        linarith
    have u0 : 0 ≤ ∏ a ∈ U, LostStable.far e y a / g := Finset.prod_nonneg fun a _ => ρ0 y a
    have v0 : 0 ≤ ∏ x ∈ V, (1 + LostStable.far e y x / g) :=
      Finset.prod_nonneg fun a _ => add_nonneg zero_le_one (ρ0 y a)
    have both := mul_le_mul a1 a2 v0 (u0.trans a1)
    rw [← Finset.prod_union dUV, uUV, Finset.prod_mul_distrib, Finset.prod_const] at both
    have sq2 := pow_le_pow_left₀ (mul_nonneg u0 v0) both 2
    have df := double_far_le (e := e) S₁.toList y
    rw [Finset.prod_map_toList] at df
    calc _ = ((∏ a ∈ U, LostStable.far e y a / g) * ∏ x ∈ V, (1 + LostStable.far e y x / g))^2 := by ring
      _ ≤ _ := sq2
      _ = (2/g)^(2*S₁.card) * (∏ x ∈ S₁, LostStable.far e y x)^2 := by rw [mul_pow, ← pow_mul, mul_comm 2]
      _ ≤ _ := mul_le_mul_of_nonneg_left df (by positivity)
  have T : (2:ℝ)^(2*S₁.card) * (2/g)^(2*S₁.card) = (4/g)^(2*S₁.card) := by
    rw [← mul_pow]; congr 1; ring
  have near (y) (hy : y ∈ S) : |(if y ∈ A then 1 else 0) - P y| ≤ (4/g)^(2*S₁.card) * Q y := by
    by_cases hyA : y ∈ A
    · rw [ite_eq_left hyA, abs_sub_comm]
      have t := mul_le_mul_of_nonneg_left (key y A₁ B₁ dis un fun x hx =>
        sep y hyA x (Finset.mem_of_mem_inter_left hx)) (by positivity : (0:ℝ) ≤ 2^(2*S₁.card))
      exact (vP y).1.trans (t.trans (le_of_eq (by rw [← T]; ring)))
    · rw [ite_eq_right hyA, zero_sub, abs_neg]
      have t := mul_le_mul_of_nonneg_left (key y B₁ A₁ dis.symm (by rw [Finset.union_comm, un])
        fun x hx => by
          rw [LostStable.far_comm]
          exact sep x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
        (by positivity : (0:ℝ) ≤ 2^(2*S₁.card))
      exact (vP y).2.trans (le_trans (le_of_eq (by ring)) (t.trans (le_of_eq (by rw [← T]; ring))))
  have hμS : ∀ᵐ x ∂μ, x ∈ S := hμ.mono fun x hx => sub hx
  have mz (x) (hx : x ∉ S₁) : μ.real {x} = 0 := by
    have : μ {x} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hμ)
      rw [Set.mem_singleton_iff.mp hy]; exact hx
    rw [Measure.real, this]; rfl
  have Λ (f : C(Types (LostLabels.renamings c), ℝ)) :
      difference μ ν f = ∑ x ∈ S, (μ.real {x} - ν.real {x}) * f x := by
    change ∫ t, f t ∂μ - ∫ t, f t ∂ν = _
    rw [LostPrinciple.integral_atoms hμS, LostPrinciple.integral_atoms hν, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have Qz (x) (hx : x ∈ S₁) : Q x = 0 := squares_zero (by simpa using hx)
  set D := discrepancy _ n (law μ n) (law ν n) with hD
  have D0 : 0 ≤ 2^L * D := (abs_nonneg _).trans (discrepancy_ge L0 hn (law μ n) (law ν n) fun _ _ => 0)
  have words (w : List (ι × Fin b)) (hw : w.length ≤ 2*h-1) :=
    hC n L L0 hn le_rfl F mono box μ ν pμ pν w hw
  have b1 := tP (difference μ ν) (C₀ * (2^L * D)) fun w hw => words w (by omega)
  have b2 := squares_tame box1 S₁.toList (difference μ ν) (C₀ * (2^L * D)) fun w hw => words w (by
    rw [Finset.length_toList] at hw; omega)
  rw [Finset.length_toList] at b2
  -- mass of ν weighted by the squares
  have e2 : ∑ x ∈ S, ν.real {x} * Q x = - difference μ ν Q := by
    rw [Λ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S₁
    · rw [Qz x hx]; ring
    · rw [mz x hx]; ring
  have e1 : ∑ a ∈ A, (μ.real {a} - ν.real {a}) = difference μ ν P +
      ∑ x ∈ S, (μ.real {x} - ν.real {x}) * ((if x ∈ A then 1 else 0) - P x) := by
    rw [Λ, ← Finset.sum_add_distrib]
    have : ∑ a ∈ A, (μ.real {a} - ν.real {a}) =
        ∑ x ∈ S, if x ∈ A then (μ.real {x} - ν.real {x}) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
    rw [this]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have e3 : |∑ x ∈ S, (μ.real {x} - ν.real {x}) * ((if x ∈ A then 1 else 0) - P x)| ≤
      (4/g)^(2*S₁.card) * ∑ x ∈ S, ν.real {x} * Q x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have nr := near x hx
    by_cases h1 : x ∈ S₁
    · rw [Qz x h1, mul_zero] at nr
      rw [abs_nonpos_iff.mp nr, Qz x h1]
      simp
    · rw [mz x h1, zero_sub, abs_mul, abs_neg, abs_of_nonneg measureReal_nonneg]
      calc _ ≤ ν.real {x} * ((4/g)^(2*S₁.card) * Q x) :=
            mul_le_mul_of_nonneg_left nr measureReal_nonneg
        _ = _ := by ring
  have r1 : 1 ≤ 5/g := by rw [le_div_iff₀ g0]; linarith
  have r2 : 1 ≤ 4/g := by rw [le_div_iff₀ g0]; linarith
  have gp (u : ℝ) : (u/g)^(2*k) = (u*B^b)^(2*k) / s^(b*(2*k)) := by
    rw [pow_mul s, ← div_pow, hg, div_pow s]
    congr 1
    field_simp
  have c1 : (5/g)^(2*S₁.card-1) ≤ (5*B^b)^(2*k) / s^(b*(2*k)) := by
    rw [← gp]; exact pow_le_pow_right₀ r1 (by omega)
  have c2 : (4/g)^(2*S₁.card) ≤ (4*B^b)^(2*k) / s^(b*(2*k)) := by
    rw [← gp]; exact pow_le_pow_right₀ r2 (by omega)
  have qq : ((Fintype.card (ι × Fin b) : ℝ) * 4)^S₁.card ≤ (q+1)^k := by
    have q0' : 0 ≤ q := by positivity
    exact (pow_le_pow_left₀ q0' (by linarith : q ≤ q+1) _).trans (pow_le_pow_right₀ (by linarith) cS₁)
  have Z0 : 0 ≤ C₀ * (2^L * D) := mul_nonneg C0 D0
  have b3 : ∑ x ∈ S, ν.real {x} * Q x ≤ (q+1)^k * (C₀ * (2^L * D)) := by
    rw [e2]
    exact (neg_le_abs _).trans (b2.trans (mul_le_mul_of_nonneg_right qq Z0))
  have b30 : 0 ≤ ∑ x ∈ S, ν.real {x} * Q x :=
    Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (Qnn x)
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add (b1.trans (mul_le_mul_of_nonneg_right c1 Z0))
    (e3.trans (mul_le_mul c2 b3 b30 (by positivity)))).trans (le_of_eq ?_))
  ring

/-- Mass bounds across all gaps give a plan for the truncated distance. -/
theorem plan_of_mass {G : Subgroup (Equiv.Perm ι)} {n E : ℕ} (E0 : 0 < E) {C D : ℝ} (C0 : 0 ≤ C)
    (D0 : 0 ≤ D) {S : Finset (Types G)} {u v : Types G → ℝ} (u0 : ∀ x, 0 ≤ u x) (v0 : ∀ x, 0 ≤ v x)
    (u1 : ∑ x ∈ S, u x = 1) (v1 : ∑ x ∈ S, v x = 1)
    (mass : ∀ A ⊆ S, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
      |∑ a ∈ A, (u a - v a)| ≤ C * D / s^E) :
    ∃ π, Plan S u v π ∧ ∑ x ∈ S, ∑ y ∈ S, π x y * short n x y ≤
      K S.card * ((1 + C) * D^(1/(E:ℝ))) := by
  set θ := D^(1/(E:ℝ)) with hθ
  have θ0 : 0 ≤ θ := Real.rpow_nonneg D0 _
  have θE : θ^E = D := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul D0, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  refine exists_plan (short_nonneg n) (short_self n) (short_comm n) (short_triangle n) S.card S rfl
    u v _ (by positivity) (fun x _ => u0 x) (fun x _ => v0 x) (u1.trans v1.symm) ?_
  intro A hA Ane Bne s s0 cross
  have w1 : |∑ a ∈ A, (u a - v a)| ≤ 1 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => u0 x
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => v0 x
    have h3 := Finset.sum_nonneg fun x (_ : x ∈ A) => u0 x
    have h4 := Finset.sum_nonneg fun x (_ : x ∈ A) => v0 x
    rw [Finset.sum_sub_distrib, abs_le]
    constructor <;> linarith
  rcases le_or_gt s θ with le | lt
  · calc _ ≤ θ * 1 := mul_le_mul le w1 (abs_nonneg _) θ0
      _ ≤ _ := by nlinarith [mul_nonneg C0 θ0]
  have sp : 0 < s := θ0.trans_lt lt
  have s1 : s ≤ 1 := by
    obtain ⟨a, ha⟩ := Ane
    obtain ⟨x, hx⟩ := Bne
    exact (cross a ha x hx).trans (min_le_left _ _)
  have b3 := mass A hA s sp s1 cross
  rw [← θE] at b3
  have b4 : s * (θ^E/s^E) ≤ θ := by
    obtain ⟨l, rfl⟩ : ∃ l, E = l+1 := ⟨E-1, by omega⟩
    rw [pow_succ, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ θ0 lt.le l
    calc s * (θ^l * θ) = θ^l * (s*θ) := by ring
      _ ≤ s^l * (s*θ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  calc _ ≤ s * (C * θ^E / s^E) := mul_le_mul_of_nonneg_left b3 s0
    _ = C * (s * (θ^E/s^E)) := by ring
    _ ≤ C * θ := mul_le_mul_of_nonneg_left b4 C0
    _ ≤ _ := by linarith

end LostMove
