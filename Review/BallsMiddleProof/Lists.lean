module

public import Review.BallsMiddleProof.Coarse

@[expose] public section

/-! # The number of compatible choices in one list is O(T) -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsSw Real
open BallsCor (G)
open scoped Classical

variable {n d : ℕ}

def bb : ℝ := 1 / 1048576
def ee : ℝ := (1 / 2) ^ 60

lemma ee_pos : 0 < ee := by unfold ee; positivity
lemma ee_le : ee ≤ 1 / 64 := by unfold ee; norm_num

lemma eta_le : 0 ≤ η ee ∧ η ee ≤ bb / 8192 := by
  have l0 := log_two_lt_d9
  have l1 := log_two_gt_d9
  have : log ee = -(60 * log 2) := by
    unfold ee; rw [log_pow, one_div, log_inv]; push_cast; ring
  unfold η; rw [this]
  have p := ee_pos
  constructor
  · nlinarith
  · have : 32 * ee - ee * -(60 * log 2) ≤ 74 * ee := by nlinarith
    refine this.trans ?_
    unfold ee bb; norm_num

/-- The four sign pairs of a matching. -/
lemma quarter (σ : V n → Bool) (M : Finset (V n × V n)) :
    ∃ e e', #M ≤ 4 * #{m ∈ M | σ m.1 = e ∧ σ m.2 = e'} := by
  by_contra hn
  push Not at hn
  have h1 := hn true true; have h2 := hn true false; have h3 := hn false true
  have h4 := hn false false
  have : #M ≤ #{m ∈ M | σ m.1 = true ∧ σ m.2 = true} + #{m ∈ M | σ m.1 = true ∧ σ m.2 = false} +
      (#{m ∈ M | σ m.1 = false ∧ σ m.2 = true} + #{m ∈ M | σ m.1 = false ∧ σ m.2 = false}) := by
    refine le_trans (card_le_card (t := (({m ∈ M | σ m.1 = true ∧ σ m.2 = true} : Finset _) ∪
      ({m ∈ M | σ m.1 = true ∧ σ m.2 = false} : Finset _)) ∪
      (({m ∈ M | σ m.1 = false ∧ σ m.2 = true} : Finset _) ∪
      ({m ∈ M | σ m.1 = false ∧ σ m.2 = false} : Finset _))) fun m hm => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    simp only [mem_union, mem_filter, hm, true_and]
    cases σ m.1 <;> cases σ m.2 <;> simp
  omega

/-- The savings from a matching: exp(-128 E / R). -/
lemma matching_saving {X : Board (Fin n)} {σ : V n → Bool} {L U : Finset (V n)} (hLU : L ⊆ U)
    (hL : ∀ p e, n ≤ 32 * #(cl σ L p e)) {F : Finset (Finset (V n))}
    (hF : ∀ S ∈ F, S ⊆ U ∧ B2 σ S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ Kf X σ v w) {R : ℝ} (hR : 0 < R)
    (deg : ∀ v ∈ L, (#{w ∈ L | Kf X σ v w} : ℝ) ≤ bb * R) :
    (#F : ℝ) ≤ exp (-(128 * #(edges X σ L) / R)) * Wf σ U := by
  have b0 : 0 < bb := by unfold bb; norm_num
  have d1 (v : V n) : (#{m ∈ edges X σ L | m.1 = v} : ℝ) ≤ bb * R := by
    by_cases hv : v ∈ L
    · refine le_trans (Nat.cast_le.mpr ?_) (deg v hv)
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro m hm
        simp only [edges, side, mem_coe, mem_filter, mem_product] at hm ⊢
        rw [← hm.2]; exact ⟨hm.1.1.2.1, hm.1.2⟩
      · intro m hm m' hm' h
        exact Prod.ext ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm) h
    · rw [filter_eq_empty_iff.mpr]
      · simp; positivity
      · rintro m hm rfl
        simp only [edges, side, mem_filter, mem_product] at hm
        exact hv hm.1.1.1
  have d2 (v : V n) : (#{m ∈ edges X σ L | m.2 = v} : ℝ) ≤ bb * R := by
    by_cases hv : v ∈ L
    · refine le_trans (Nat.cast_le.mpr ?_) (deg v hv)
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro m hm
        simp only [edges, side, mem_coe, mem_filter, mem_product] at hm ⊢
        rw [← hm.2]; exact ⟨hm.1.1.1.1, Kf_comm.mp hm.1.2⟩
      · intro m hm m' hm' h
        exact Prod.ext h ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm)
    · rw [filter_eq_empty_iff.mpr]
      · simp; positivity
      · rintro m hm rfl
        simp only [edges, side, mem_filter, mem_product] at hm
        exact hv hm.1.2.1
  obtain ⟨M, hM, i1, i2, hE⟩ := greedy (edges X σ L) (c := bb * R)
    (fun v => by convert d1 v) (fun v => by convert d2 v)
  obtain ⟨e, e', hq⟩ := quarter σ M
  set M' := {m ∈ M | σ m.1 = e ∧ σ m.2 = e'} with hM'
  have sub : M' ⊆ M := filter_subset _ _
  have mem (m) (hm : m ∈ M') : m.1 ∈ side L false ∧ m.2 ∈ side L true ∧ Kf X σ m.1 m.2 := by
    have := hM (sub hm)
    simp only [edges, mem_filter, mem_product] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine (by_matching hLU hL hF e e' (M := M') (i1.mono (by exact_mod_cast sub))
    (i2.mono (by exact_mod_cast sub)) (fun m hm => ⟨side_mono hLU _ (mem m hm).1,
      side_mono hLU _ (mem m hm).2.1, (mem_filter.mp hm).2⟩) (fun m hm => (mem m hm).2.2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hq' : (#M : ℝ) ≤ 4 * #M' := by exact_mod_cast hq
  have st : (1 - (1 / 32 : ℝ) ^ 2) ≤ exp (-(1 / 1024)) := by
    have := add_one_le_exp (-(1 / 1024) : ℝ); linarith
  calc (1 - (1 / 32 : ℝ) ^ 2) ^ #M' ≤ exp (-(1 / 1024)) ^ #M' :=
        pow_le_pow_left₀ (by norm_num) st _
    _ = exp (-(#M' / 1024)) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      refine exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_iff₀ hR]
      have := mul_le_mul_of_nonneg_left hq' (mul_pos b0 hR).le
      unfold bb at this hE
      nlinarith

/-- The savings when a line with many conflicts in L is selected. -/
lemma omission_saving {X : Board (Fin n)} {σ : V n → Bool} {L U : Finset (V n)} (hLU : L ⊆ U)
    (hL : ∀ p e, n ≤ 32 * #(cl σ L p e)) {F : Finset (Finset (V n))}
    (hF : ∀ S ∈ F, S ⊆ U ∧ B2 σ S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ Kf X σ v w) {c : ℝ} {v : V n}
    (hv : ∀ S ∈ F, v ∈ S) (deg : c ≤ #{w ∈ L | Kf X σ v w}) :
    (#F : ℝ) ≤ exp (-(c / 64)) * Wf σ U := by
  have : ∃ e, c / 2 ≤ #{w ∈ L | Kf X σ v w ∧ σ w = e} := by
    by_contra hn
    push Not at hn
    have h1 := hn true; have h2 := hn false
    have : #{w ∈ L | Kf X σ v w} ≤ #{w ∈ L | Kf X σ v w ∧ σ w = true} +
        #{w ∈ L | Kf X σ v w ∧ σ w = false} := by
      refine le_trans (card_le_card fun w hw => ?_) (card_union_le _ _)
      simp only [mem_union, mem_filter] at hw ⊢
      cases σ w <;> simp [hw]
    have : (#{w ∈ L | Kf X σ v w} : ℝ) ≤ #{w ∈ L | Kf X σ v w ∧ σ w = true} +
        #{w ∈ L | Kf X σ v w ∧ σ w = false} := by exact_mod_cast this
    linarith
  obtain ⟨e, he⟩ := this
  set D := {w ∈ L | Kf X σ v w ∧ σ w = e}
  refine (by_omission hLU hL (fun S hS => ⟨(hF S hS).1, (hF S hS).2.1⟩) (!v.1) e (D := D) ?_
    ?_).trans ?_
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hLU h1, ?_⟩, h3⟩
    have := h2.1
    revert this; cases v.1 <;> cases w.1 <;> simp
  · intro S hS
    refine disjoint_left.mpr fun w hw hw' => ?_
    exact (hF S hS).2.2 v (hv S hS) w hw (mem_filter.mp hw').2.1
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have st : (1 - 1 / 32 : ℝ) ≤ exp (-(1 / 32)) := by
      have := add_one_le_exp (-(1 / 32) : ℝ); linarith
    calc (1 - 1 / 32 : ℝ) ^ #D ≤ exp (-(1 / 32)) ^ #D := pow_le_pow_left₀ (by norm_num) st _
      _ = exp (-(#D / 32)) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- Weighted sums over the small subsets. -/
lemma few_sum {γ : Type} (H G₀ : Finset γ) (hG : G₀ ⊆ H) (f : Finset γ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ J ∈ few ee H G₀, f J ≤ 32 ^ #J * (C * exp (-(η ee * #H))) ∨
      (J ⊆ G₀ ∧ f J ≤ 32 ^ #J * (C * exp (-(η ee * #G₀))))) :
    ∑ J ∈ few ee H G₀, f J ≤ 2 * C := by
  have hp : ee ≤ 1 := ee_le.trans (by norm_num)
  have one (K : Finset γ) : ∑ J ∈ {J ∈ K.powerset | (#J : ℝ) ≤ ee * #K},
      (32 : ℝ) ^ #J * (C * exp (-(η ee * #K))) ≤ C := by
    rw [← sum_mul]
    calc _ ≤ exp (η ee * #K) * (C * exp (-(η ee * #K))) :=
          mul_le_mul_of_nonneg_right (small_sum K ee_pos hp) (by positivity)
      _ = C * (exp (η ee * #K) * exp (-(η ee * #K))) := by ring
      _ = C := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
  have nn (K : Finset γ) (J : Finset γ) : 0 ≤ (32 : ℝ) ^ #J * (C * exp (-(η ee * #K))) := by
    positivity
  calc _ ≤ ∑ J ∈ few ee H G₀, ((32 : ℝ) ^ #J * (C * exp (-(η ee * #H))) +
        if J ⊆ G₀ then (32 : ℝ) ^ #J * (C * exp (-(η ee * #G₀))) else 0) := by
        refine sum_le_sum fun J hJ => ?_
        rcases h J hJ with a | ⟨a, b⟩
        · refine a.trans (le_add_of_nonneg_right ?_)
          split_ifs
          exacts [nn _ _, le_rfl]
        · rw [if_pos a]; exact b.trans (le_add_of_nonneg_left (nn _ _))
    _ ≤ C + C := by
        rw [sum_add_distrib]
        refine add_le_add ?_ ?_
        · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => nn _ _) (one H)
          intro J hJ
          obtain ⟨a, b, -⟩ := mem_filter.mp hJ
          exact mem_filter.mpr ⟨a, b⟩
        · rw [← sum_filter]
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => nn _ _) (one G₀)
          intro J hJ
          obtain ⟨a, b⟩ := mem_filter.mp hJ
          obtain ⟨-, -, c⟩ := mem_filter.mp a
          rw [inter_eq_left.mpr b] at c
          exact mem_filter.mpr ⟨mem_powerset.mpr b, c⟩
    _ = _ := by ring

/-- The bound for one set J of selected lines, for the list at the maximizer. -/
lemma one_set {X : Board (Fin n)} (hX : Regular X d) (h : Mid n d) (σ : V n → Bool)
    {U H G₀ J : Finset (V n)} (hU : ∀ p e, #(cl σ U p e) ≤ d)
    (hH : H = {v ∈ U | bb * rad n d < #{w ∈ U | Kf X σ v w}})
    (hG : G₀ = {v ∈ H | (#{w ∈ U \ H | Kf X σ v w} : ℝ) < bb * rad n d / 4})
    (hJ : J ∈ few ee H G₀) :
    (#{S ∈ ch (B2 σ) (Kf X σ) U | S ∩ H = J} : ℝ) ≤
        32 ^ #J * (64 * exp 1 ^ 2 * TT n d * exp (-(η ee * #H))) ∨
      (J ⊆ G₀ ∧ (#{S ∈ ch (B2 σ) (Kf X σ) U | S ∩ H = J} : ℝ) ≤
        32 ^ #J * (64 * exp 1 ^ 2 * TT n d * exp (-(η ee * #G₀)))) := by
  obtain ⟨hJH, j1, j2⟩ := mem_filter.mp hJ
  rw [mem_powerset] at hJH
  have hHU : H ⊆ U := by rw [hH]; exact filter_subset _ _
  have hGH : G₀ ⊆ H := by rw [hG]; exact filter_subset _ _
  set F := {S ∈ ch (B2 σ) (Kf X σ) U | S ∩ H = J} with hFdef
  set L := U \ H with hLdef
  have hF : ∀ S ∈ F, S ⊆ L ∪ J ∧ B2 σ S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ Kf X σ v w := by
    intro S hS
    obtain ⟨a, b⟩ := mem_filter.mp hS
    obtain ⟨a1, a2⟩ := mem_ch.mp a
    refine ⟨fun v hv => ?_, a2⟩
    by_cases hvH : v ∈ H
    · exact mem_union_right _ (b ▸ mem_inter.mpr ⟨hv, hvH⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a1 hv, hvH⟩)
  have hJS : ∀ S ∈ F, J ⊆ S := fun S hS => by
    rw [← (mem_filter.mp hS).2]; exact inter_subset_left
  have hLJ : L ∪ J ⊆ U := union_subset sdiff_subset (hJH.trans hHU)
  have hcLJ : ∀ p e, #(cl σ (L ∪ J) p e) ≤ d := fun p e =>
    (card_le_card (cl_mono hLJ p e)).trans (hU p e)
  have hR := h.pos
  have T0 := TT_pos h
  have e1 : 1 ≤ exp 1 ^ 2 := one_le_pow₀ (one_le_exp zero_le_one)
  have hFW : (#F : ℝ) ≤ Wf σ (L ∪ J) := by
    exact_mod_cast count_le fun S hS => ⟨(hF S hS).1, (hF S hS).2.1⟩
  obtain ⟨η0, η1⟩ := eta_le
  have hU4 : #U ≤ 4 * d := by
    rw [← side_card U, ← card_split σ (side U false) true, ← card_split σ (side U true) true]
    have := hU false true; have := hU false (!true); have := hU true true
    have := hU true (!true)
    unfold cl at *; omega
  have hU4' : (#U : ℝ) ≤ 4 * d := by exact_mod_cast hU4
  have cL : (#L : ℝ) = #U - #H := by
    rw [hLdef, card_sdiff_of_subset hHU, Nat.cast_sub (card_le_card hHU)]
  have cLJ : (#(L ∪ J) : ℝ) ≤ #L + #J := by exact_mod_cast card_union_le L J
  have hHc : (#H : ℝ) ≤ #U := by exact_mod_cast card_le_card hHU
  have H0 : (0 : ℝ) ≤ #H := Nat.cast_nonneg _
  have j1' : (#J : ℝ) ≤ 1 / 64 * #H := j1.trans (mul_le_mul_of_nonneg_right ee_le H0)
  have b0 : 0 < bb := by unfold bb; norm_num
  have b1 : bb ≤ 1 / 100 := by unfold bb; norm_num
  -- when a coarse bound suffices
  have weak {w : ℝ} (hw : (Wf σ (L ∪ J) : ℝ) ≤ 30 * TT n d * exp (-w)) (hw' : η ee * #H ≤ w) :
      (#F : ℝ) ≤ 32 ^ #J * (64 * exp 1 ^ 2 * TT n d * exp (-(η ee * #H))) := by
    refine hFW.trans (hw.trans ?_)
    have p : (1 : ℝ) ≤ 32 ^ #J := one_le_pow₀ (by norm_num)
    calc 30 * TT n d * exp (-w) ≤ 1 * (64 * exp 1 ^ 2 * TT n d * exp (-(η ee * #H))) := by
          rw [one_mul]
          refine mul_le_mul ?_ (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) T0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right p (by positivity)
  by_cases big : 8 * rad n d ≤ 4 * d - #L
  · refine Or.inl (weak (coarse_one h σ (L ∪ J) (by linarith)) ?_)
    have : η ee * #H ≤ 1 / 100 * #H := mul_le_mul_of_nonneg_right (by linarith) H0
    linarith
  by_cases small : ∃ p e, 32 * #(cl σ L p e) < n
  · obtain ⟨p, e, hpe⟩ := small
    have hn := h.hi
    refine Or.inl (weak (coarse_two h σ (L ∪ J) hcLJ (p := p) (e := e) ?_) ?_)
    · have a : #(cl σ (L ∪ J) p e) ≤ #(cl σ L p e) + #J := by
        refine (card_le_card fun v hv => ?_).trans (card_union_le _ J)
        simp only [cl, side, mem_filter, mem_union] at hv ⊢
        tauto
      have a' : (#(cl σ (L ∪ J) p e) : ℝ) ≤ #(cl σ L p e) + #J := by exact_mod_cast a
      have hpe' : (32 * #(cl σ L p e) : ℝ) < n := by exact_mod_cast hpe
      linarith
    · have : η ee * #H ≤ 1 / 100 * #H := mul_le_mul_of_nonneg_right (by linarith) H0
      linarith
  push Not at small big
  have hcL : ∀ p e, #(cl σ L p e) ≤ d := fun p e =>
    (card_le_card (cl_mono sdiff_subset p e)).trans (hU p e)
  have pr := price_list hX h σ L small hcL big
  have gr : (Wf σ (L ∪ J) : ℝ) ≤ 32 ^ #J * Wf σ L := by exact_mod_cast grow σ small J
  have s8 : (#H : ℝ) < 8 * rad n d := by linarith
  have deg : ∀ v ∈ L, (#{w ∈ L | Kf X σ v w} : ℝ) ≤ bb * rad n d := by
    intro v hv
    obtain ⟨a, b⟩ := mem_sdiff.mp hv
    rw [hH, mem_filter] at b
    push Not at b
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (b a)
    exact filter_subset_filter _ sdiff_subset
  have ms := matching_saving (subset_union_left : L ⊆ L ∪ J) small hF hR deg
  set E := (#(edges X σ L) : ℝ) with hE
  have E0 : 0 ≤ E / rad n d := div_nonneg (Nat.cast_nonneg _) hR.le
  have O0 : 0 ≤ (out X L : ℝ) / (100 * rad n d) := by positivity
  have fin {w g : ℝ} (hw : (#F : ℝ) ≤ exp (-w) * Wf σ (L ∪ J))
      (hw' : η ee * g ≤ w - 10 * (E / rad n d) + out X L / (100 * rad n d)) :
      (#F : ℝ) ≤ 32 ^ #J * (64 * exp 1 ^ 2 * TT n d * exp (-(η ee * g))) := by
    calc (#F : ℝ) ≤ exp (-w) * Wf σ (L ∪ J) := hw
      _ ≤ exp (-w) * (32 ^ #J * (64 * exp 1 ^ 2 * TT n d *
          exp (10 * E / rad n d - out X L / (100 * rad n d)))) := by gcongr; exact gr.trans (by gcongr)
      _ = 32 ^ #J * (64 * exp 1 ^ 2 * TT n d * (exp (-w) *
          exp (10 * E / rad n d - out X L / (100 * rad n d)))) := by ring
      _ ≤ _ := by
        rw [← exp_add]
        have : -w + (10 * E / rad n d - out X L / (100 * rad n d)) ≤ -(η ee * g) := by
          rw [mul_div_assoc]; linarith
        gcongr
  by_cases meet : J ⊆ G₀
  · refine Or.inr ⟨meet, fin ms ?_⟩
    have o := out_large (X := X) (L := L) (G := G₀) (c := bb * rad n d / 4)
      (fun v hv hv' => (mem_sdiff.mp hv').2 (hGH hv)) (fun v hv => by
        have h1 := hGH hv
        rw [hH, mem_filter] at h1
        rw [hG, mem_filter] at hv
        exact zeros_out hX h.hd.le hHU hU h1.2 hv.2)
    have g0 : (0 : ℝ) ≤ #G₀ := Nat.cast_nonneg _
    have o' : bb / 800 * #G₀ ≤ out X L / (100 * rad n d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have : η ee * #G₀ ≤ bb / 8192 * #G₀ := mul_le_mul_of_nonneg_right η1 g0
    have : 0 ≤ bb * #G₀ := mul_nonneg b0.le g0
    rw [mul_div_assoc]; linarith
  · left
    obtain ⟨v, hv, hvG⟩ := not_subset.mp meet
    have deg' : bb * rad n d / 4 ≤ #{w ∈ L | Kf X σ v w} := by
      by_contra hn
      exact hvG (by rw [hG]; exact mem_filter.mpr ⟨hJH hv, not_le.mp hn⟩)
    have os := omission_saving (subset_union_left : L ⊆ L ∪ J) small hF
      (fun S hS => hJS S hS hv) deg'
    have both : (#F : ℝ) ≤ exp (-(64 * (E / rad n d) + bb * rad n d / 512)) * Wf σ (L ∪ J) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (#F : ℝ) ^ 2 = #F * #F := sq _
        _ ≤ (exp (-(128 * E / rad n d)) * Wf σ (L ∪ J)) *
            (exp (-(bb * rad n d / 4 / 64)) * Wf σ (L ∪ J)) :=
            mul_le_mul ms os (Nat.cast_nonneg _) (by positivity)
        _ = (exp (-(128 * E / rad n d)) * exp (-(bb * rad n d / 4 / 64))) *
            (Wf σ (L ∪ J) : ℝ) ^ 2 := by ring
        _ = _ := by
          rw [mul_pow, sq (exp _), ← exp_add, ← exp_add]; congr 2; ring
    refine fin both ?_
    have : η ee * #H ≤ bb / 8192 * (8 * rad n d) := mul_le_mul η1 s8.le H0 (by positivity)
    have : bb / 8192 * (8 * rad n d) = bb * rad n d / 1024 := by ring
    have : 0 ≤ bb * rad n d := by positivity
    linarith

/-- For one choice of the four classes the number of compatible balanced choices is O(T). -/
theorem list_bound : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} {X : Board (Fin n)}, Regular X d → Mid n d →
    ∀ (σ : V n → Bool) (U₀ : Finset (V n)), (∀ p e, #(cl σ U₀ p e) ≤ d) →
      (#(ch (B2 σ) (Kf X σ) U₀) : ℝ) ≤ C * TT n d := by
  obtain ⟨Λ, Λ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ exp (-(Λ * bb)) ≤ ee / 4 := by
    have b0 : bb ≠ 0 := by unfold bb; norm_num
    have hp := ee_pos
    refine ⟨-log (ee / 4) / bb, div_nonneg ?_ (by unfold bb; norm_num), ?_⟩
    · have : log (ee / 4) ≤ 0 := log_nonpos (by positivity) (by linarith [ee_le])
      linarith
    · rw [div_mul_cancel₀ _ b0, neg_neg, exp_log (by positivity)]
  refine ⟨exp (9 * Λ) * (4 * (64 * exp 1 ^ 2)), by positivity, ?_⟩
  intro n d X hX h σ U₀ hU₀
  have T0 := TT_pos h
  have hU4 : #U₀ ≤ 4 * d := by
    rw [← side_card U₀, ← card_split σ (side U₀ false) true, ← card_split σ (side U₀ true) true]
    have := hU₀ false true; have := hU₀ false (!true); have := hU₀ true true
    have := hU₀ true (!true)
    unfold cl at *; omega
  obtain ⟨U, hUU, h1, h2⟩ := heavy (B2 σ) (Kf X σ) U₀ (m := 4 * d) (R := rad n d) (b := bb)
    h.pos (by unfold bb; norm_num) (by unfold bb; norm_num) Λ0 hΛ (by exact_mod_cast hU4)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hU : ∀ p e, #(cl σ U p e) ≤ d := fun p e =>
    (card_le_card (cl_mono hUU p e)).trans (hU₀ p e)
  have e1 : 1 ≤ exp 1 ^ 2 := one_le_pow₀ (one_le_exp zero_le_one)
  rcases le_or_gt (8 * rad n d) (4 * d - #U) with big | big
  · have w : (#(ch (B2 σ) (Kf X σ) U) : ℝ) ≤ Wf σ U := by
      exact_mod_cast count_le fun S hS => ⟨(mem_ch.mp hS).1, (mem_ch.mp hS).2.1⟩
    refine w.trans ((coarse_one h σ U (by linarith [h.pos])).trans ?_)
    have : exp (-(1 / 10 * (4 * d - #U))) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.pos])
    calc 30 * TT n d * exp (-(1 / 10 * (4 * d - #U))) ≤ 30 * TT n d * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) T0.le
  · have h2 := h2 big
    set H := {v ∈ U | bb * rad n d < #{w ∈ U | Kf X σ v w}} with hH
    set G₀ := {v ∈ H | (#{w ∈ U \ H | Kf X σ v w} : ℝ) < bb * rad n d / 4} with hG
    have hh := half (F := ch (B2 σ) (Kf X σ) U) (H := H) (G := G₀) ee_pos (filter_subset _ _)
      (fun v hv => h2 v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    have s := few_sum H G₀ (filter_subset _ _)
      (fun J => (#{S ∈ ch (B2 σ) (Kf X σ) U | S ∩ H = J} : ℝ))
      (C := 64 * exp 1 ^ 2 * TT n d) (by positivity) (fun J hJ => one_set hX h σ hU hH hG hJ)
    refine le_trans ?_ (b := 2 * (2 * (64 * exp 1 ^ 2 * TT n d))) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s zero_le_two)
    convert hh

end BallsMid
