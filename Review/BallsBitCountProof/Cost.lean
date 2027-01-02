module

public import Review.BallsBitCountProof.Program

@[expose] public section

/-! # The cost of the search -/

namespace BallsBits
open Finset

lemma num {D L c : ℕ} (k : ℕ) (h : c ≤ 2 ^ k) (hD : 1 ≤ D) (hL : 1 ≤ L) : c ≤ 2 ^ (k * (D * L)) :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hL)))

lemma loop {D m : ℕ} (hm : m ≤ 100 * D) : m ≤ 2 ^ (100 * D) := hm.trans Nat.lt_two_pow_self.le

lemma wide {D L m k : ℕ} (hL : 1 ≤ L) (hm : m ≤ 2 ^ (k * D)) : m ≤ 2 ^ (k * (D * L)) :=
  hm.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hL)))

lemma size_sb : ∃ k, ∀ D L m A, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → A ≤ 2 ^ (100 * (D * L)) → Sb k D L (size m A) :=
  ⟨_, fun _ _ _ _ hD hL hm hA => sum_sb hD hL (loop hm) fun _ hi => op_sb hD hL _ hA hi⟩

lemma cell_sb : ∃ k, ∀ D L m y i j, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → i ≤ 2 ^ (100 * (D * L)) →
    j ≤ 2 ^ (100 * (D * L)) → Sb k D L (cell m y i j) :=
  ⟨_, fun _ _ _ _ _ _ hD hL hm hy hi hj => bind_sb hD hL (op_sb hD hL _ (wide hL (loop hm)) hi) fun _ h1 =>
    bind_sb hD hL (op_sb hD hL _ h1 hj) fun _ h2 => op_sb hD hL _ hy h2⟩

lemma regular_sb : ∃ k, ∀ D L m y d, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → d ≤ 2 ^ (100 * (D * L)) →
    Sb k D L (regular m y d) := by
  obtain ⟨c, hc⟩ := cell_sb
  exact ⟨_, fun D L m y d hD hL hm hy hd =>
    bind_sb hD hL (sum_sb hD hL (loop hm) fun i hi => bind_sb hD hL (sum_sb hD hL (loop hm) fun j hj => hc D L m y i j hD hL hm hy hi hj)
      fun _ h => op_sb hD hL _ h hd) fun _ h1 =>
    bind_sb hD hL (sum_sb hD hL (loop hm) fun j hj => bind_sb hD hL (sum_sb hD hL (loop hm) fun i hi => hc D L m y i j hD hL hm hy hi hj)
      fun _ h => op_sb hD hL _ h hd) fun _ h2 =>
    bind_sb hD hL (op_sb hD hL _ h1 h2) fun _ h3 =>
    bind_sb hD hL (op_sb hD hL _ (wide hL (loop hm)) (wide hL (loop hm))) fun _ h4 => op_sb hD hL _ h3 h4⟩

lemma wrong_sb : ∃ k, ∀ D L m y A B C E, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → A ≤ 2 ^ (100 * (D * L)) →
    B ≤ 2 ^ (100 * (D * L)) → C ≤ 2 ^ (100 * (D * L)) → E ≤ 2 ^ (100 * (D * L)) → Sb k D L (wrong m y A B C E) := by
  obtain ⟨c, hc⟩ := cell_sb
  exact ⟨_, fun D L m y A B C E hD hL hm hy hA hB hC hE =>
    sum_sb hD hL (loop hm) fun i hi => sum_sb hD hL (loop hm) fun j hj =>
    bind_sb hD hL (op_sb hD hL _ hA hi) fun _ ha =>
    bind_sb hD hL (op_sb hD hL _ hB hi) fun _ hb =>
    bind_sb hD hL (op_sb hD hL _ hC hj) fun _ hc' =>
    bind_sb hD hL (op_sb hD hL _ hE hj) fun _ he =>
    bind_sb hD hL (hc D L m y i j hD hL hm hy hi hj) fun _ hx =>
    bind_sb hD hL (op_sb hD hL _ ha hc') fun _ h1 =>
    bind_sb hD hL (op_sb hD hL _ hb he) fun _ h2 =>
    bind_sb hD hL (op_sb hD hL _ h1 h2) fun _ hp =>
    bind_sb hD hL (op_sb hD hL _ ha he) fun _ h3 =>
    bind_sb hD hL (op_sb hD hL _ hb hc') fun _ h4 =>
    bind_sb hD hL (op_sb hD hL _ h3 h4) fun _ hq =>
    bind_sb hD hL (op_sb hD hL _ (num 0 (by norm_num) hD hL) hx) fun _ h5 =>
    bind_sb hD hL (op_sb hD hL _ hp h5) fun _ h6 =>
    bind_sb hD hL (op_sb hD hL _ hq hx) fun _ h7 => op_sb hD hL _ h6 h7⟩

lemma isMove_sb : ∃ k, ∀ D L m y A B C E, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → A ≤ 2 ^ (100 * (D * L)) →
    B ≤ 2 ^ (100 * (D * L)) → C ≤ 2 ^ (100 * (D * L)) → E ≤ 2 ^ (100 * (D * L)) → Sb k D L (isMove m y A B C E) := by
  obtain ⟨c, hc⟩ := size_sb
  obtain ⟨w, hw⟩ := wrong_sb
  exact ⟨_, fun D L m y A B C E hD hL hm hy hA hB hC hE =>
    bind_sb hD hL (hc D L m A hD hL hm hA) fun _ ha =>
    bind_sb hD hL (hc D L m B hD hL hm hB) fun _ hb =>
    bind_sb hD hL (hc D L m C hD hL hm hC) fun _ hc' =>
    bind_sb hD hL (hc D L m E hD hL hm hE) fun _ he =>
    bind_sb hD hL (op_sb hD hL _ ha hb) fun _ hu =>
    bind_sb hD hL (op_sb hD hL _ hc' he) fun _ hv =>
    bind_sb hD hL (op_sb hD hL _ (num 0 (by norm_num) hD hL) ha) fun _ hs =>
    bind_sb hD hL (op_sb hD hL _ (num 0 (by norm_num) hD hL) hc') fun _ ht =>
    bind_sb hD hL (hw D L m y A B C E hD hL hm hy hA hB hC hE) fun _ hw' =>
    bind_sb hD hL (op_sb hD hL _ hw' (num 0 (by norm_num) hD hL)) fun _ hz =>
    bind_sb hD hL (op_sb hD hL _ hu hv) fun _ h1 =>
    bind_sb hD hL (op_sb hD hL _ hs ht) fun _ h2 =>
    bind_sb hD hL (op_sb hD hL _ h1 h2) fun _ h3 => op_sb hD hL _ h3 hz⟩

lemma two_loop {D m : ℕ} (hm : m ≤ 100 * D) : (pow2 m).val ≤ 2 ^ (100 * D) := by
  rw [pow2_val]; exact Nat.pow_le_pow_right (by norm_num) hm

lemma moves_sb : ∃ k, ∀ D L m y, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → Sb k D L (moves m y) := by
  obtain ⟨c, hc⟩ := isMove_sb
  exact ⟨_, fun D L m y hD hL hm hy =>
    bind_at hD hL (pow2_sb hD hL hm) (bind_sb hD hL
      (sum_sb hD hL (two_loop hm) fun A hA => sum_sb hD hL (two_loop hm) fun B hB => sum_sb hD hL (two_loop hm) fun C hC =>
        sum_sb hD hL (two_loop hm) fun E hE => hc D L m y A B C E hD hL hm hy hA hB hC hE)
      fun _ h => op_sb hD hL _ h (num 1 (by norm_num) hD hL))⟩

lemma choose_sb (K : ℕ) : ∃ k, ∀ D L d c, 1 ≤ D → 1 ≤ L → d ≤ 100 * D → c ≤ 2 ^ (K * (D * L)) → Sb k D L (choose d c) := by
  obtain ⟨s, hs⟩ := size_sb
  exact ⟨_, fun D L d c hD hL hd hc => bind_at hD hL (pow2_sb hD hL hd) (sum_sb hD hL (two_loop hd) fun A hA =>
    bind_sb hD hL (hs D L d A hD hL hd hA) fun _ h => op_sb hD hL _ h hc)⟩

lemma rectangles_sb : ∃ k, ∀ D L m y d, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → d ≤ 100 * D →
    Sb k D L (rectangles m y d) := by
  obtain ⟨s, hs⟩ := size_sb
  obtain ⟨w, hw⟩ := wrong_sb
  obtain ⟨c, hc⟩ := choose_sb s
  exact ⟨_, fun D L m y d hD hL hm hy hd =>
    bind_at hD hL (pow2_sb hD hL hm) (sum_sb hD hL (two_loop hm) fun I hI => sum_sb hD hL (two_loop hm) fun J hJ =>
    bind_sb hD hL (hs D L m I hD hL hm hI) fun _ ha =>
    bind_sb hD hL (hs D L m J hD hL hm hJ) fun _ hb =>
    bind_sb hD hL (op_sb hD hL _ (num 0 (by norm_num) hD hL) ha) fun _ h1 =>
    bind_sb hD hL (op_sb hD hL _ (num 0 (by norm_num) hD hL) hb) fun _ h2 =>
    bind_sb hD hL (hw D L m y I 0 J 0 hD hL hm hy hI (Nat.zero_le _) hJ (Nat.zero_le _)) fun _ hw' =>
    bind_sb hD hL (op_sb hD hL _ hw' (num 0 (by norm_num) hD hL)) fun _ hz =>
    bind_sb hD hL (hc D L d _ hD hL hd ha) fun _ hf =>
    bind_sb hD hL (hc D L d _ hD hL hd hb) fun _ hg =>
    bind_sb hD hL (op_sb hD hL _ h1 h2) fun _ h3 =>
    bind_sb hD hL (op_sb hD hL _ h3 hz) fun _ h4 =>
    bind_sb hD hL (op_sb hD hL _ hf hg) fun _ h5 => op_sb hD hL _ h4 h5)⟩

lemma value_sb : ∃ k, ∀ D L n d m y, 1 ≤ D → 1 ≤ L → m ≤ 100 * D → y ≤ 2 ^ (10000 * (D * L)) → d ≤ D →
    n ≤ 2 ^ (1 * (D * L)) → Sb k D L (value n d m y) := by
  obtain ⟨r, hr⟩ := rectangles_sb
  obtain ⟨w, hw⟩ := moves_sb
  obtain ⟨c, hc⟩ := choose_sb 100
  eapply Exists.intro
  intro D L n d m y hD hL hm hy hd hn
  have hd' : d ≤ 2 ^ (100 * (D * L)) := wide hL (loop (by omega))
  have he : d + d ≤ 100 * D := by omega
  exact bind_sb hD hL (op_sb hD hL .sub hn (wide hL (loop hm))) fun _ h1 =>
    bind_sb hD hL (op_sb hD hL .div h1 hd') fun _ ht =>
    bind_sb hD hL (op_sb hD hL .sub ht (num 0 (by norm_num) hD hL)) fun _ ht' =>
    bind_sb hD hL (op_sb hD hL .mul ht ht') fun _ h2 =>
    bind_sb hD hL (op_sb hD hL .div h2 (num 1 (by norm_num) hD hL)) fun _ hp =>
    bind_at hD hL (op_sb hD hL .add hd' hd') (
    bind_sb hD hL (hc D L _ d hD hL he hd') fun _ hc' =>
    bind_sb hD hL (op_sb hD hL .sub hc' (num 0 (by norm_num) hD hL)) fun _ hh =>
    bind_sb hD hL (op_sb hD hL .mul hh hh) fun _ hhh =>
    bind_sb hD hL (op_sb hD hL .mul hp hhh) fun _ hx =>
    bind_sb hD hL (hr D L m y d hD hL hm hy (by omega)) fun _ hf =>
    bind_sb hD hL (op_sb hD hL .mul ht hf) fun _ htf =>
    bind_sb hD hL (hw D L m y hD hL hm hy) fun _ hv =>
    bind_sb hD hL (op_sb hD hL .add hx htf) fun _ hs =>
    bind_sb hD hL (op_sb hD hL .add hs hv) fun _ hs' => op_sb hD hL .add hs' (num 0 (by norm_num) hD hL))

/-- The loop which keeps the best candidate. -/
def Tb (k D L : ℕ) (x : Run (ℕ × ℕ × ℕ)) : Prop := x.val.1 ≤ 2 ^ (k * (D * L)) ∧ x.cost ≤ 2 ^ (k * D) * L ^ 2

lemma scan_tb {k₁ k₂ D L N : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) {f : ℕ → Run (ℕ × ℕ × ℕ)} (hN : N ≤ 2 ^ (k₁ * D))
    (hf : ∀ i, i < N → Tb k₂ D L (f i)) : Tb (5 * max k₁ k₂ + 6) D L (scan N f) := by
  set k := max k₁ k₂
  have hN' : N ≤ 2 ^ (k * D) := hN.trans (up (le_max_left _ _))
  have ND' : N ≤ 2 ^ (k * (D * L)) := wide hL hN'
  have key : ∀ j, j ≤ N → (scan j f).val.1 ≤ 2 ^ (k * (D * L)) ∧ (scan j f).cost ≤ j * (2 ^ ((4 * k + 6) * D) * L ^ 2) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp [scan], by simp [scan]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have g := hf j (by omega)
      have g1 := g.1.trans (up (le_max_right k₁ k₂))
      have g2 := g.2.trans (Nat.mul_le_mul_right (L ^ 2) (up (by have := le_max_right k₁ k₂; omega : k₂ ≤ 4 * k + 4) (D := D)))
      have c1 := cost_le hD hL ((by omega : j ≤ N).trans ND') (Nat.one_le_two_pow : 1 ≤ 2 ^ (k * (D * L)))
      have c2 := cost_le hD hL h1 g1
      have c4 : 3 * 2 ^ ((4 * k + 4) * D) ≤ 2 ^ ((4 * k + 6) * D) := by
        calc _ ≤ 2 ^ 2 * 2 ^ ((4 * k + 4) * D) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (2 + (4 * k + 4) * D) := by rw [pow_add]
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have c5 := Nat.mul_le_mul_right (L ^ 2) c4
      constructor
      · change (if Op.le (scan j f).val.1 (f j).val.1 = 1 then (f j).val else (scan j f).val).1 ≤ _
        by_cases h : Op.le (scan j f).val.1 (f j).val.1 = 1
        · rw [if_pos h]; exact g1
        · rw [if_neg h]; exact h1
      · change (scan j f).cost + ((f j).cost + ((j.size + (1 : ℕ).size + 1) ^ 2 + (((scan j f).val.1.size + (f j).val.1.size + 1) ^ 2 + 0))) ≤ _
        rw [add_mul, one_mul]; nlinarith
  obtain ⟨h1, h2⟩ := key N le_rfl
  refine ⟨h1.trans (up (by omega)), h2.trans ((Nat.mul_le_mul_right _ hN').trans ?_)⟩
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

lemma bind_tb {k₁ k₂ D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) {x : Run ℕ} {f : ℕ → Run (ℕ × ℕ × ℕ)} (hx : Sb k₁ D L x) (hf : Tb k₂ D L (f x.val)) :
    Tb (max k₁ k₂ + 1) D L (x >>= f) :=
  ⟨hf.1.trans (up ((le_max_right k₁ k₂).trans (Nat.le_succ _))), add_cost hD hL hx.2 hf.2⟩

lemma bind_tb' {k₁ k₂ D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) {x : Run ℕ} {f : ℕ → Run (ℕ × ℕ × ℕ)} (hx : Sb k₁ D L x)
    (hf : ∀ v, v ≤ 2 ^ (k₁ * (D * L)) → Tb k₂ D L (f v)) : Tb (max k₁ k₂ + 1) D L (x >>= f) := bind_tb hD hL hx (hf _ hx.1)

lemma none_tb (k D L : ℕ) : Tb k D L (pure (0, 0, 0)) := ⟨Nat.zero_le _, Nat.zero_le _⟩

lemma ite_tb {k D L : ℕ} {p : Prop} [Decidable p] {x y : Run (ℕ × ℕ × ℕ)} (hx : p → Tb k D L x) (hy : Tb k D L y) :
    Tb k D L (if p then x else y) := by split_ifs with h; exacts [hx h, hy]

lemma pair_tb {k D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) (m y : ℕ) {x : Run ℕ} (hx : Sb k D L x) :
    Tb (max k k + 1) D L (x >>= fun v => pure (v, m, y)) := bind_tb hD hL hx ⟨hx.1, Nat.zero_le _⟩

attribute [local irreducible] value regular in
theorem search_cost : ∃ k, ∀ n d, 1 ≤ d → (search n d).cost ≤ 2 ^ (k * d ^ 2) * (n.size + 1) ^ 2 := by
  obtain ⟨v, hv⟩ := value_sb
  obtain ⟨g, hg⟩ := regular_sb
  have : ∃ k, ∀ n d, 1 ≤ d → Tb k (d ^ 2) (n.size + 1) (search n d) := by
    eapply Exists.intro
    intro n d hd
    have hD : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
    have hL : 1 ≤ n.size + 1 := by omega
    have dD : d ≤ d ^ 2 := by nlinarith
    have hd' : d ≤ 2 ^ (100 * (d ^ 2 * (n.size + 1))) := wide hL (loop (by omega))
    have hn : n ≤ 2 ^ (1 * (d ^ 2 * (n.size + 1))) := by
      refine (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    apply bind_tb hD hL (k₁ := 4 * max 7 100 + 4) (op_sb hD hL _ (num 7 (by norm_num) hD hL) hd')
    apply scan_tb hD hL (k₁ := 100) (by simp only [op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit]; exact loop (Nat.mul_le_mul_left _ dD))
    intro m hm
    simp only [op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit] at hm
    have hm1 : m ≤ 100 * d ^ 2 := by nlinarith
    have hm' := wide hL (loop hm1)
    apply bind_tb' hD hL (op_sb hD hL _ hm' hn); intro _ h1
    apply bind_tb' hD hL (op_sb hD hL _ hn hm'); intro _ h2
    apply bind_tb' hD hL (op_sb hD hL _ h2 hd'); intro _ h3
    apply bind_tb' hD hL (op_sb hD hL _ h3 (num 0 (by norm_num) hD hL)); intro _ h4
    apply bind_tb' hD hL (op_sb hD hL _ h1 h4); intro _ h5
    apply ite_tb ?hx (none_tb _ _ _); case' hx => intro _
    have mm : m * m ≤ 10000 * d ^ 2 := by nlinarith
    apply bind_tb hD hL (op_sb hD hL _ hm' hm')
    apply bind_tb hD hL (pow2_sb hD hL (k := 10000) mm)
    apply scan_tb hD hL (k₁ := 10000) (by rw [pow2_val]; exact Nat.pow_le_pow_right (by norm_num) mm)
    intro y hy
    rw [pow2_val] at hy
    have hy' : y ≤ 2 ^ (10000 * (d ^ 2 * (n.size + 1))) := wide hL (hy.le.trans (Nat.pow_le_pow_right (by norm_num) mm))
    apply bind_tb' hD hL (hg _ _ m y d hD hL hm1 hy' hd'); intro _ h1
    apply ite_tb ?hz (none_tb _ _ _); case' hz => intro _
    have s := hv _ _ n d m y hD hL hm1 hy' dD hn
    exact pair_tb hD hL m y s
  obtain ⟨k, hk⟩ := this
  exact ⟨k, fun n d hd => (hk n d hd).2⟩

end BallsBits
