module

public import Review.BallsGroupsProof.Profile

@[expose] public section

/-! # The mean of the scores over the indices outside a few rows -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset
open BallsNormal (Nonaffine res)
open BallsGroup (Table W M places Alike)
open BallsStrip (tables)
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {p : ℝ} {f : ℕ → ℝ}

/-- The profile averages have the same sum over the indices as the scores. -/
lemma sum_M (X : Table n) : ∑ I ∈ places ρ h, M h p f ρ X I = ∑ I ∈ places ρ h, W h p f X I := by
  have cl : ∀ σ ∈ BallsGroup.inner ρ, ∑ I ∈ places ρ h, W h p f X (I.map σ.toEmbedding) = ∑ I ∈ places ρ h, W h p f X I := by
    have mem : ∀ σ ∈ BallsGroup.inner ρ, ∀ I ∈ places ρ h, I.map σ.toEmbedding ∈ places ρ h := by
      intro σ hs I hI
      obtain ⟨h1, h2⟩ := (mem_filter.1 hI).2
      refine mem_filter.2 ⟨mem_univ _, by rw [card_map, h1], fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      have := (mem_filter.1 hs).2 j
      change ρ (σ j) ≠ none
      rw [this]; exact h2 j hj
    intro σ hs
    refine sum_bij' (fun I _ => I.map σ.toEmbedding) (fun I _ => I.map (σ⁻¹).toEmbedding) (fun I hI => mem σ hs I hI) (fun I hI => mem _ (BallsGroup.inner_inv hs) I hI) ?_ ?_ fun _ _ => rfl
    · intro J _; ext i; simp [mem_map_equiv]
    · intro J _; ext i; simp [mem_map_equiv]
  have N := BallsGroup.inner_pos ρ
  simp only [BallsGroup.M_eq]
  rw [← sum_div, sum_comm, sum_congr rfl cl, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ N.ne']

lemma prod_weight (A : Finset (Fin n)) (n0 : 0 < n) (F : ℕ → ℝ) :
    ∑ x : Fin h → Fin n, F #{i | x i ∈ A} = (n : ℝ) ^ h * BallsNormal.bern h ((#A : ℝ) / n) F := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have key : ∀ y : Finset (Fin h), (#{x : Fin h → Fin n | (univ.filter fun i => x i ∈ A) = y} : ℝ) = (n : ℝ) ^ h * BallsNormal.lam ((#A : ℝ) / n) y := by
    intro y
    have e : ({x : Fin h → Fin n | (univ.filter fun i => x i ∈ A) = y} : Finset _) = Fintype.piFinset fun i => if i ∈ y then A else Aᶜ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ y <;> simp [hi]
    rw [e, Fintype.card_piFinset]
    push_cast
    unfold BallsNormal.lam
    have pn : (n : ℝ) ^ h = ∏ _i : Fin h, (n : ℝ) := by simp
    rw [pn, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · field_simp
    · rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ A)]; field_simp
  rw [← sum_fiberwise univ fun x : Fin h → Fin n => univ.filter fun i => x i ∈ A]
  have mw := BallsNormal.mean_words (S := Fin h) ((#A : ℝ) / n) F
  rw [Fintype.card_fin] at mw
  rw [← mw, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul, key y]; ring

/-- Orderings of an index. -/
lemma orderings (Z : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ x : Fin h → Fin n with Function.Injective x ∧ ∀ i, x i ∈ Z, F (univ.image x) = h.factorial * ∑ I ∈ powersetCard h Z, F I := by
  have maps : ∀ x ∈ (univ.filter fun x : Fin h → Fin n => Function.Injective x ∧ ∀ i, x i ∈ Z), univ.image x ∈ powersetCard h Z := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    exact mem_powersetCard.2 ⟨fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.1 hi; exact h2 j, by rw [card_image_of_injective _ h1, card_univ, Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨hI1, hI2⟩ := mem_powersetCard.1 hI
  have c : Fintype.card (Fin h ≃ I) = h.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI2])), Fintype.card_fin]
  rw [← c, ← card_univ]
  norm_cast
  symm
  refine card_bij (fun e _ i => (e i : Fin n)) (fun e _ => ?_) (fun e _ e' _ h => ?_) fun x hx => ?_
  · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a b hab => e.injective (Subtype.ext hab), fun i => hI1 (e i).2⟩, ?_⟩
    ext i; simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨a, rfl⟩; exact (e a).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
  · exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨-, i1, i2⟩ := mem_filter.1 hx1
    let g : Fin h → I := fun i => ⟨x i, by rw [← hx2]; exact mem_image_of_mem _ (mem_univ _)⟩
    have gi : Function.Injective g := fun a b hab => i1 (congrArg Subtype.val hab)
    have gb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨gi, by rw [Fintype.card_fin, Fintype.card_coe, hI2]⟩
    exact ⟨Equiv.ofBijective g gb, mem_univ _, rfl⟩

lemma bad_count (Z : Finset (Fin n)) (n0 : 0 < n) :
    (#{x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} : ℝ) * n ≤ (h ^ 2 + h * #Zᶜ) * (n : ℝ) ^ h := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have fixone : ∀ (i : Fin h) (A : Finset (Fin n)), (#{x : Fin h → Fin n | x i ∈ A} : ℝ) * n = #A * (n : ℝ) ^ h := by
    intro i A
    have e : ({x : Fin h → Fin n | x i ∈ A} : Finset _) = Fintype.piFinset fun j => if j = i then A else univ := by
      ext x; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun hx j => ?_, fun hx => by simpa using hx i⟩
      by_cases hj : j = i
      · subst hj; simpa using hx
      · simp [hj]
    rw [e, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i)]
    rw [prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)], prod_const, card_erase_of_mem (mem_univ i), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    have : h = (h - 1) + 1 := by have := i.2; omega
    simp only [ite_true]
    push_cast
    nth_rewrite 2 [this]; rw [pow_succ]; ring
  have eqpair : ∀ i j : Fin h, i ≠ j → (#{x : Fin h → Fin n | x i = x j} : ℝ) * n = (n : ℝ) ^ h := by
    intro i j hij
    have e : #{x : Fin h → Fin n | x i = x j} = ∑ a : Fin n, #{x : Fin h → Fin n | x i = a ∧ x j = a} := by
      rw [card_eq_sum_card_fiberwise (f := fun x : Fin h → Fin n => x i) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_congr rfl fun a _ => ?_
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1 ▸ h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
    have two : ∀ a, (#{x : Fin h → Fin n | x i = a ∧ x j = a} : ℝ) * n = #{x : Fin h → Fin n | x i = a} := by
      intro a
      have : #{x : Fin h → Fin n | x i = a} = ∑ b : Fin n, #{x : Fin h → Fin n | x i = a ∧ x j = b} := by
        rw [card_eq_sum_card_fiberwise (f := fun x : Fin h → Fin n => x j) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
        exact sum_congr rfl fun b _ => by rw [filter_filter]
      have c : ∀ b, #{x : Fin h → Fin n | x i = a ∧ x j = b} = #{x : Fin h → Fin n | x i = a ∧ x j = a} := by
        intro b
        refine card_equiv ((Equiv.refl (Fin h)).arrowCongr (Equiv.refl _) |>.trans ⟨fun x => Function.update x j (Equiv.swap a b (x j)), fun x => Function.update x j (Equiv.swap a b (x j)), fun x => by simp, fun x => by simp⟩) fun x => ?_
        simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hij]
        refine and_congr Iff.rfl ?_
        change x j = b ↔ Equiv.swap a b (x j) = a
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      rw [this, sum_congr rfl fun b _ => c b, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; push_cast; ring
    rw [e]; push_cast; rw [sum_mul, sum_congr rfl fun a _ => two a]
    have t : ∑ a : Fin n, #{x : Fin h → Fin n | x i = a} = n ^ h := by
      rw [← card_eq_sum_card_fiberwise (s := univ) (f := fun x : Fin h → Fin n => x i) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast t
  have sub : ({x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} : Finset _) ⊆
      ((univ : Finset (Fin h)).offDiag.biUnion fun q => {x | x q.1 = x q.2}) ∪ (univ : Finset (Fin h)).biUnion fun i => {x | x i ∈ Zᶜ} := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    rw [not_and_or] at hx
    rcases hx with hx | hx
    · rw [Function.Injective] at hx; push Not at hx
      obtain ⟨a, b, h1, h2⟩ := hx
      exact mem_union_left _ (mem_biUnion.2 ⟨(a, b), mem_offDiag.2 ⟨mem_univ _, mem_univ _, h2⟩, by simpa using h1⟩)
    · push Not at hx
      obtain ⟨a, h1⟩ := hx
      exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_univ _, by simpa using h1⟩)
  have c1 : (#{x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} : ℝ) ≤
      ∑ q ∈ (univ : Finset (Fin h)).offDiag, (#{x : Fin h → Fin n | x q.1 = x q.2} : ℝ) + ∑ i : Fin h, (#{x : Fin h → Fin n | x i ∈ Zᶜ} : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  calc _ ≤ (∑ q ∈ (univ : Finset (Fin h)).offDiag, (#{x : Fin h → Fin n | x q.1 = x q.2} : ℝ) + ∑ i : Fin h, (#{x : Fin h → Fin n | x i ∈ Zᶜ} : ℝ)) * n := by gcongr
    _ = #(univ : Finset (Fin h)).offDiag * (n : ℝ) ^ h + h * (#Zᶜ * (n : ℝ) ^ h) := by
        rw [add_mul, sum_mul, sum_mul, sum_congr rfl fun q hq => eqpair q.1 q.2 (mem_offDiag.1 hq).2.2, sum_congr rfl fun i _ => fixone i Zᶜ]
        simp
    _ ≤ _ := by
        have : (#(univ : Finset (Fin h)).offDiag : ℝ) ≤ (h : ℝ) ^ 2 := by
          rw [offDiag_card, card_univ, Fintype.card_fin]
          have : h * h - h ≤ h ^ 2 := by rw [sq]; exact Nat.sub_le _ _
          exact_mod_cast this
        have : (0 : ℝ) < (n : ℝ) ^ h := by positivity
        nlinarith

/-- The sum of the scores over the indices is small compared with their number. -/
theorem sum_W (hf : Nonaffine h f) {X : Table n} (hX : X ∈ tables n d) (n0 : 0 < n) (p0 : (0 : ℝ) < d / n) (p1 : (d / n : ℝ) < 1) {MM : ℝ}
    (hM : ∀ t ≤ h, |res h (d / n) f t| ≤ MM) :
    |∑ I ∈ places ρ h, W h (d / n) f X I| ≤ MM * (h ^ 2 + h * #{i | ρ i = none}) * (n : ℝ) ^ h := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have M0 : 0 ≤ MM := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  set Z : Finset (Fin n) := {i | ρ i ≠ none} with hZ
  have hp : places ρ h = powersetCard h Z := by
    ext I; simp only [places, mem_filter, mem_univ, true_and, mem_powersetCard, hZ, subset_iff]; exact and_comm
  have hc : #Zᶜ = #{i | ρ i = none} := by congr 1; ext i; simp [hZ]
  have one : ∀ j, |∑ I ∈ places ρ h, res h (d / n) f #{i ∈ I | X i j = true}| * n ≤ MM * (h ^ 2 + h * #{i | ρ i = none}) * (n : ℝ) ^ h := by
    intro j
    set A : Finset (Fin n) := {i | X i j = true} with hA
    have cA : #A = d := (mem_filter.1 hX).2.2 j
    have o := orderings (h := h) Z fun I => res h (d / n) f #{i ∈ I | X i j = true}
    have w := prod_weight (h := h) A n0 (res h (d / n) f)
    rw [cA, BallsNormal.res_mean p0 p1 f, mul_zero] at w
    have eq1 : ∀ x ∈ (univ.filter fun x : Fin h → Fin n => Function.Injective x ∧ ∀ i, x i ∈ Z), res h (d / n) f #{i ∈ univ.image x | X i j = true} = res h (d / n) f #{i | x i ∈ A} := by
      intro x hx
      rw [filter_image, card_image_of_injective _ (mem_filter.1 hx).2.1]; congr 2; ext i; simp [hA]
    rw [sum_congr rfl eq1] at o
    rw [← sum_filter_add_sum_filter_not univ fun x : Fin h → Fin n => Function.Injective x ∧ ∀ i, x i ∈ Z, o] at w
    have b : |∑ x : Fin h → Fin n with ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z), res h (d / n) f #{i | x i ∈ A}| ≤ #{x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} * MM := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => hM _ ((card_le_univ _).trans (by simp))
    have fa : (1 : ℝ) ≤ h.factorial := by exact_mod_cast h.factorial_pos
    rw [hp]
    set T := ∑ I ∈ powersetCard h Z, res h (d / n) f #{i ∈ I | X i j = true}
    have : |T| ≤ h.factorial * |T| := le_mul_of_one_le_left (abs_nonneg _) fa
    have t2 : h.factorial * |T| = |∑ x : Fin h → Fin n with ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z), res h (d / n) f #{i | x i ∈ A}| := by
      rw [← abs_of_pos (show (0 : ℝ) < h.factorial by linarith), ← abs_mul, eq_neg_of_add_eq_zero_left w, abs_neg]
    have bc := bad_count (h := h) Z n0
    rw [hc] at bc
    calc |T| * n ≤ (#{x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} * MM) * n := by gcongr; linarith
      _ = MM * (#{x : Fin h → Fin n | ¬ (Function.Injective x ∧ ∀ i, x i ∈ Z)} * n) := by ring
      _ ≤ MM * ((h ^ 2 + h * #{i | ρ i = none}) * (n : ℝ) ^ h) := by gcongr
      _ = _ := by ring
  unfold W
  rw [sum_comm]
  refine le_of_mul_le_mul_right ?_ nr
  calc _ ≤ (∑ j, |∑ I ∈ places ρ h, res h (d / n) f #{i ∈ I | X i j = true}|) * n := by gcongr; exact abs_sum_le_sum_abs _ _
    _ = ∑ j, |∑ I ∈ places ρ h, res h (d / n) f #{i ∈ I | X i j = true}| * n := sum_mul _ _ _
    _ ≤ ∑ _j : Fin n, MM * (h ^ 2 + h * #{i | ρ i = none}) * (n : ℝ) ^ h := sum_le_sum fun j _ => one j
    _ = _ := by simp [mul_comm]

end BallsLow
