module

public import Review.BallsEntropyProof.Main

@[expose] public section

/-! The case of equal weights: the loss unless the space is supported on J. -/

noncomputable section
namespace BallsEnt
open Finset Module
open scoped Classical
open BallsFill (words mem_words card_words mean)

variable {ι : Type} [Fintype ι]

lemma dif_bv (x y : ι → Bool) (a : ι) : dif y x a = bv (y a) - bv (x a) := rfl

lemma num_le_choose {U : Submodule ℝ (ι → ℝ)} {J : Finset ι} (inj : ∀ u ∈ U, (∀ i ∈ J, u i = 0) → u = 0)
    (sum : ∀ u ∈ U, ∑ i ∈ J, u i = 0) (x : ι → Bool) : num U x ≤ (#J).choose (wgt (res J x)) := by
  have : (#J).choose (wgt (res J x)) = #(words ↥J (wgt (res J x))) := by rw [card_words, Fintype.card_coe]
  rw [this]
  refine Finset.card_le_card_of_injOn (res J) ?_ ?_
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    refine mem_coe.2 (mem_words.2 ?_)
    have h := sum _ hy
    simp only [dif_bv, Finset.sum_sub_distrib] at h
    have e : ∀ u : ι → Bool, ∑ i ∈ J, bv (u i) = wgt (res J u) := by
      intro u
      rw [← sum_letters, ← Finset.sum_coe_sort J (fun i => bv (u i))]; rfl
    rw [e, e] at h
    have : (wgt (res J y) : ℝ) = wgt (res J x) := by linarith
    exact_mod_cast this
  · intro y hy z hz h
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    have hz := (mem_filter.1 (mem_coe.1 hz)).2
    have hyz : dif y z ∈ U := dif_trans (dif_symm.1 hz) hy
    have := inj _ hyz fun i hi => dif_eq_zero.2 (congrFun h ⟨i, hi⟩)
    funext i
    exact dif_eq_zero.1 (congrFun this i)

theorem gap_out {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) (hJ : 2 ≤ #J)
    (inj : ∀ u ∈ U, (∀ i ∈ J, u i = 0) → u = 0) (sum : ∀ u ∈ U, ∑ i ∈ J, u i = 0)
    (sur : ∀ z : ι → ℝ, ∑ i ∈ J, z i = 0 → ∃ u ∈ U, ∀ i ∈ J, u i = z i)
    (out : ∃ u ∈ U, ∃ m, m ∉ J ∧ u m ≠ 0) : meanLog U p ≤ mean (#J) p - η ^ #J * Real.log 2 := by
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  obtain ⟨u, hu, m, hm, hum⟩ := out
  obtain ⟨i0, hi0⟩ : J.Nonempty := card_pos.1 (by omega)
  have hd : ∀ k, ∃ d ∈ U, k ∈ J → ∀ i ∈ J, d i = (if i = k then 1 else 0) - (if i = i0 then 1 else 0) := by
    intro k
    by_cases hk : k ∈ J
    · obtain ⟨d, hd, h⟩ := sur (fun i => (if i = k then 1 else 0) - (if i = i0 then 1 else 0)) (by
        rw [Finset.sum_sub_distrib]; simp [hk, hi0])
      exact ⟨d, hd, fun _ => h⟩
    · exact ⟨0, U.zero_mem, fun h => absurd h hk⟩
  choose D hDU hD using hd
  let c : ι → ℝ := fun k => D k m
  have hc0 : c i0 = 0 := by
    have : D i0 = 0 := inj _ (hDU i0) fun i hi => by rw [hD i0 hi0 i hi]; ring
    change D i0 m = 0; rw [this]; rfl
  have hc1 : ∃ i1 ∈ J, c i1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : u - ∑ k ∈ J, u k • D k = 0 := by
      refine inj _ (U.sub_mem hu (U.sum_mem fun k _ => U.smul_mem _ (hDU k))) fun i hi => ?_
      rw [Pi.sub_apply, Finset.sum_apply]
      rw [Finset.sum_congr rfl (g := fun k => u k * (if i = k then 1 else 0) - u k * (if i = i0 then 1 else 0))
        (fun k hk => by rw [Pi.smul_apply, hD k hk i hi, smul_eq_mul, mul_sub])]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum u hu]
      simp [hi]
    have h3 := congrFun h2 m
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero (fun k hk => by
      rw [Pi.smul_apply, smul_eq_mul, show D k m = 0 from hcon k hk, mul_zero])] at h3
    simp at h3; exact hum h3
  obtain ⟨i1, hi1, hc1⟩ := hc1
  let S : ι → Bool → Finset ι := fun i v => J.filter fun k => isBit (bv v + (c k - c i))
  -- number of words in the coset of a word of weight one
  have hnum : ∀ i ∈ J, ∀ v, ∀ x : ι → Bool, (∀ a ∈ J, x a = decide (a = i)) → x m = v → num U x ≤ #(S i v) := by
    intro i hi v x hx hxm
    refine le_trans (Finset.card_le_card ?_) (card_image_le (s := S i v) (f := fun k a => decide (bv (x a) + (D k a - D i a) = 1)))
    intro y hy
    have hy := (mem_filter.1 hy).2
    have h := sum _ hy
    simp only [dif_bv, Finset.sum_sub_distrib] at h
    have e1 : ∑ a ∈ J, bv (x a) = 1 := by
      rw [Finset.sum_congr rfl (g := fun a => if a = i then (1 : ℝ) else 0) (fun a ha => by rw [hx a ha]; simp [bv])]
      simp [hi]
    have e2 : ∑ a ∈ J, bv (y a) = #{a ∈ J | y a = true} := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [e1, e2] at h
    have h' : #{a ∈ J | y a = true} = 1 := by
      have : (#{a ∈ J | y a = true} : ℝ) = 1 := by linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ := card_eq_one.1 h'
    have hkJ : k ∈ J := (mem_filter.1 (hk ▸ mem_singleton_self k)).1
    have hyJ : ∀ a ∈ J, y a = decide (a = k) := by
      intro a ha
      have := Finset.ext_iff.1 hk a
      simp only [mem_filter, ha, true_and, mem_singleton] at this
      by_cases hak : a = k
      · rw [this.2 hak]; exact (decide_eq_true hak).symm
      · simp only [hak, decide_false]; exact Bool.eq_false_iff.2 fun h => hak (this.1 h)
    have hdif : dif y x = D k - D i := by
      rw [← sub_eq_zero]
      refine inj _ (U.sub_mem hy (U.sub_mem (hDU k) (hDU i))) fun a ha => ?_
      rw [Pi.sub_apply, Pi.sub_apply, hD k hkJ a ha, hD i hi a ha, dif_bv, hyJ a ha, hx a ha]
      simp [bv]
    have hval : ∀ a, bv (y a) = bv (x a) + (D k a - D i a) := by
      intro a
      have := congrFun hdif a
      rw [dif_bv, Pi.sub_apply] at this; linarith
    refine mem_image.2 ⟨k, mem_filter.2 ⟨hkJ, ?_⟩, ?_⟩
    · have := hval m
      rw [hxm] at this
      change isBit (bv v + (D k m - D i m))
      rw [← this]; unfold isBit bv; cases y m <;> simp
    · funext a
      simp only [← hval a]
      unfold bv; cases y a <;> simp
  have hself : ∀ i ∈ J, ∀ v, 1 ≤ #(S i v) := by
    intro i hi v
    refine card_pos.2 ⟨i, mem_filter.2 ⟨hi, ?_⟩⟩
    rw [sub_self, add_zero]; unfold isBit bv; cases v <;> simp
  -- the pointwise loss
  let F : (ι → Bool) → ℝ := fun x => Real.log ((#J).choose (wgt (res J x))) - Real.log (num U x)
  have hF0 : ∀ x, 0 ≤ F x := fun x => sub_nonneg.2 (Real.log_le_log (num_pos U x) (by exact_mod_cast num_le_choose inj sum x))
  have hFsum : mean (#J) p - meanLog U p = ∑ x : ι → Bool, wt p x * F x := by
    rw [← mean_on p J]; unfold meanLog
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  let E : ι → Bool → (ι → Bool) → Prop := fun i v x => (∀ a ∈ J, x a = decide (a = i)) ∧ x m = v
  have hsplit : ∑ i ∈ J, ∑ v, ∑ x : ι → Bool with E i v x, wt p x * F x ≤ ∑ x : ι → Bool, wt p x * F x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have nn : 0 ≤ wt p x * F x := mul_nonneg (wt_pos p0 p1 x).le (hF0 x)
    have h2 : ∀ i ∈ J, ∑ v, (if E i v x then wt p x * F x else 0) = if ∀ a ∈ J, x a = decide (a = i) then wt p x * F x else 0 := by
      intro i _
      by_cases h3 : ∀ a ∈ J, x a = decide (a = i)
      · rw [Finset.sum_eq_single (x m)]
        · rw [ite_eq_left (show E i (x m) x from ⟨h3, rfl⟩), ite_eq_left h3]
        · intro v _ hv; exact ite_eq_right fun h => hv h.2.symm
        · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right h3]
        exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => h3 h.1
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have h4 : #{i ∈ J | ∀ a ∈ J, x a = decide (a = i)} ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi k hk => ?_
      have hi := mem_filter.1 hi
      have hk := mem_filter.1 hk
      have a := hi.2 i hi.1
      have b := hk.2 i hi.1
      rw [a] at b
      simpa using b
    have h4 : (#{i ∈ J | ∀ a ∈ J, x a = decide (a = i)} : ℝ) ≤ 1 := by exact_mod_cast h4
    exact mul_le_of_le_one_left nn h4
  have hjr : (2 : ℝ) ≤ #J := by exact_mod_cast hJ
  set L := Real.log ((#J : ℝ) / (#J - 1)) with hL
  have hterm : ∀ i ∈ J, ∀ v, p * (1 - p) ^ (#J - 1) * bit p v * (((#J : ℝ) - #(S i v)) * L) ≤
      ∑ x : ι → Bool with E i v x, wt p x * F x := by
    intro i hi v
    rw [← prob_single p J i m hi hm v, Finset.sum_mul]
    refine le_of_eq_of_le (Finset.sum_congr (by ext; simp [E]) fun _ _ => rfl) (Finset.sum_le_sum fun x hx => ?_)
    have hx := (mem_filter.1 hx).2
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos p0 p1 x).le
    have hw : wgt (res J x) = 1 := by
      unfold wgt res
      refine card_eq_one.2 ⟨⟨i, hi⟩, ?_⟩
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hx.1 a.1 a.2, decide_eq_true_eq, Subtype.ext_iff]
    refine (log_ratio hJ (hself i hi v) (card_filter_le _ _)).trans ?_
    change _ ≤ Real.log _ - Real.log _
    have hn := num_pos U x
    have hle : (num U x : ℝ) ≤ #(S i v) := by exact_mod_cast hnum i hi v x hx.1 hx.2
    rw [hw, Nat.choose_one_right, ← Real.log_div (by positivity) hn.ne']
    refine Real.log_le_log ?_ (div_le_div_of_nonneg_left (by positivity) hn hle)
    have := hn.trans_le hle; positivity
  have hLpos : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hmiss : ∀ i ∈ J, ∑ v, bit p v * ((#J : ℝ) - #(S i v)) = ∑ k ∈ J, miss p (c k - c i) := by
    intro i _
    unfold miss
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := Finset.card_filter_add_card_filter_not (s := J) (fun k => isBit (bv v + (c k - c i)))
    have h5 : (#J : ℝ) - #(S i v) = #(J.filter fun k => ¬ isBit (bv v + (c k - c i))) := by
      have : (#J : ℝ) = #(S i v) + #(J.filter fun k => ¬ isBit (bv v + (c k - c i))) := by exact_mod_cast this.symm
      linarith
    rw [h5, Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  have hq : 0 < 1 - p := by linarith
  have hP : 0 < p * (1 - p) ^ (#J - 1) := by positivity
  have hall : p * (1 - p) ^ (#J - 1) * L * ∑ i ∈ J, ∑ k ∈ J, miss p (c k - c i) ≤ ∑ x : ι → Bool, wt p x * F x := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun v _ => hterm i hi v).trans hsplit)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hmiss i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hmt := miss_total p0.le p1.le J c hi0 hi1 hc0 hc1
  have hu2 := log_unit hJ
  have hη2 : η ^ #J ≤ p * (1 - p) ^ (#J - 1) := by
    have : η ^ #J = η * η ^ (#J - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]
    exact mul_le_mul h0 (pow_le_pow_left₀ hη.le (by linarith) _) (by positivity) p0.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have fin : η ^ #J * Real.log 2 ≤ ∑ x : ι → Bool, wt p x * F x := by
    calc η ^ #J * Real.log 2 ≤ p * (1 - p) ^ (#J - 1) * (((#J : ℝ) - 1) * L) :=
          mul_le_mul hη2 hu2 hl2.le hP.le
      _ = p * (1 - p) ^ (#J - 1) * L * ((#J : ℝ) - 1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmt (by positivity)).trans hall
  linarith

theorem entropy {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) : ∀ (a : ℕ) (U : Submodule ℝ (ι → ℝ)),
    (∀ u ∈ U, ∑ i, u i = 0) → finrank ℝ U = a → meanLog U p ≤ mean (a + 1) p ∧
      (1 ≤ a → (∃ J : Finset ι, #J = a + 1 ∧ Full U J) ∨ meanLog U p ≤ mean (a + 1) p - η ^ (a + 1) * Real.log 2) := by
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro U hU hr
  by_cases hbot : U = ⊥
  · subst hbot
    rw [finrank_bot] at hr
    subst hr
    rw [meanLog_bot, zero_add, mean_one]
    exact ⟨le_rfl, fun h => absurd h (by norm_num)⟩
  obtain ⟨l, J, lpos, lzero, lU, hJ2, hdim, sur⟩ := small_relation U hU hbot
  have hK0 : ∀ u ∈ kerOn U J, ∑ i, u i = 0 := fun u hu => hU u hu.1
  have hch := chain p0 p1 U hU l J lzero lU
  have hps := positive_sum hη h0 h1 (fun a : ↥J => l a.1) (fun a => lpos a.1 a.2)
  have hvl := values_lower (fun a : ↥J => l a.1) (fun a => lpos a.1 a.2)
  rw [Fintype.card_coe] at hps hvl
  have hvl' : (#J : ℝ) + 1 ≤ (vals fun a : ↥J => l a.1 : ℕ) := by exact_mod_cast hvl
  have hη0 : ∀ n : ℕ, 0 < η ^ n := fun n => by positivity
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have main : (∃ J : Finset ι, #J = a + 1 ∧ Full U J) ∨ meanLog U p ≤ mean (a + 1) p - η ^ (a + 1) * Real.log 2 := by
    by_cases hja : #J ≤ a
    · right
      have hk := (ih (finrank ℝ (kerOn U J)) (by omega) (kerOn U J) hK0 rfl).1
      obtain ⟨b, hb⟩ : ∃ b, finrank ℝ (kerOn U J) = b + 1 := ⟨a - #J, by omega⟩
      have hs := split_cost p0 p1 (b := b) hJ2
      have hc := cost_lower hη h0 h1 (show 2 ≤ a by omega)
      rw [hb] at hk
      rw [show #J + b + 1 = a + 1 by omega] at hs
      have : 0 ≤ η ^ #J * ((vals fun a : ↥J => l a.1 : ℝ) - (#J + 1)) := mul_nonneg (hη0 _).le (by linarith)
      linarith
    · have hj : #J = a + 1 := by omega
      have hker : kerOn U J = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
      rw [hker, meanLog_bot] at hch
      by_cases heq : ∃ i ∈ J, ∃ k ∈ J, l k < l i
      · right
        obtain ⟨i, hi, k, hk, hlt⟩ := heq
        have hv2 := values_more (fun a : ↥J => l a.1) (fun a => lpos a.1 a.2) (i := ⟨i, hi⟩) (k := ⟨k, hk⟩) hlt
        rw [Fintype.card_coe] at hv2
        have hv2' : (#J : ℝ) + 2 ≤ (vals fun a : ↥J => l a.1 : ℕ) := by exact_mod_cast hv2
        have h3 : η ^ #J * 1 ≤ η ^ #J * ((vals fun a : ↥J => l a.1 : ℝ) - (#J + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hη0 _).le
        have h4 : η ^ #J * Real.log 2 ≤ η ^ #J * 1 := mul_le_mul_of_nonneg_left hl1 (hη0 _).le
        rw [← hj]; linarith
      · push Not at heq
        obtain ⟨i0, hi0⟩ : J.Nonempty := card_pos.1 (by omega)
        have hconst : ∀ i ∈ J, l i = l i0 := fun i hi => le_antisymm (heq i hi i0 hi0) (heq i0 hi0 i hi)
        have hlJ : ∀ z : ι → ℝ, ∑ i, l i * z i = l i0 * ∑ i ∈ J, z i := by
          intro z
          rw [Finset.mul_sum, ← Finset.sum_subset (subset_univ J) (fun i _ hi => by rw [lzero i hi, zero_mul])]
          exact Finset.sum_congr rfl fun i hi => by rw [hconst i hi]
        have hp0 := (lpos i0 hi0).ne'
        have sum : ∀ u ∈ U, ∑ i ∈ J, u i = 0 := fun u hu => by
          have := lU u hu
          rw [hlJ] at this
          exact (mul_eq_zero.1 this).resolve_left hp0
        have sur' : ∀ z : ι → ℝ, ∑ i ∈ J, z i = 0 → ∃ u ∈ U, ∀ i ∈ J, u i = z i := fun z hz =>
          sur z (by rw [hlJ, hz, mul_zero])
        have inj : ∀ u ∈ U, (∀ i ∈ J, u i = 0) → u = 0 := fun u hu h => by
          have : u ∈ kerOn U J := ⟨hu, h⟩
          rw [hker] at this; simpa using this
        by_cases hout : ∃ u ∈ U, ∃ m, m ∉ J ∧ u m ≠ 0
        · right; rw [← hj]
          exact gap_out hη h0 h1 U J hJ2 inj sum sur' hout
        · left
          push Not at hout
          refine ⟨J, hj, fun u => ⟨fun hu => ⟨hU u hu, fun i hi => hout u hu i hi⟩, fun ⟨h2, h3⟩ => ?_⟩⟩
          have h4 : ∑ i ∈ J, u i = 0 := by
            rw [← h2]; exact Finset.sum_subset (subset_univ J) fun i _ hi => h3 i hi
          obtain ⟨w, hw, hwu⟩ := sur' u h4
          have : u = w := by
            funext i
            by_cases hi : i ∈ J
            · exact (hwu i hi).symm
            · rw [h3 i hi, hout w hw i hi]
          rw [this]; exact hw
  refine ⟨?_, fun _ => main⟩
  rcases main with ⟨J, hJ, hfull⟩ | h
  · rw [full_mean hfull, hJ]
  · have := mul_pos (hη0 (a + 1)) hl2
    linarith

end BallsEnt
