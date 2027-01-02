module

public import Review.LawOneProof.Rate

/-! A qualitative small-ball estimate, uniform for complex coefficients.
For each fixed target probability only a fixed number of terms is
required. In one block we find many well-separated sums using a pair
of letters. In successive blocks at least one translate must hit a
disk of small mass. No quantitative Littlewood-Offord bound is needed. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Moving
open scoped Classical Topology ComplexConjugate

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℂ} {b d : ι}
  {m n t : ℕ} {r p : ℝ}

def form (a : ι → ℂ) (x : Fin n → ℂ) (y : Fin n → ι) := ∑ i, a (y i) * x i

def disk (w : ι → ℝ) (a : ι → ℂ) (x : Fin n → ℂ) (r : ℝ) (z : ℂ) :=
  hit w (fun y => ‖form a x y - z‖ ≤ r)

theorem hit_le_one (law : Law w) (P : (Fin n → ι) → Prop) : hit w P ≤ 1 := by
  refine le_trans ?_ (rowWeight_sum (n := n) law.2).le
  apply sum_le_sum
  intro y _
  split
  · exact le_rfl
  · exact prod_nonneg fun _ _ => law.1 _

theorem farthest {S : Finset ℂ} (hs : S.Nonempty) {u v : ℂ} (h : 2*r < ‖u-v‖) :
    ∃ s ∈ S, ∀ t ∈ S, 2*r < ‖(s+u)-(t+v)‖ := by
  let z := u-v
  obtain ⟨s,hS,hmax⟩ := exists_max_image S (fun t => (conj z * t).re) hs
  refine ⟨s,hS,fun t ht => h.trans_le ?_⟩
  have hp : 0 ≤ (conj z * (s-t)).re := by
    rw [mul_sub,Complex.sub_re]
    exact sub_nonneg.mpr (hmax t ht)
  rw [show s + u - (t + v) = z + (s-t) by unfold z; ring]
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  change ‖z‖ * ‖z‖ ≤ ‖z‖ * ‖z + (s - t)‖
  conv_rhs => lhs; rw [← Complex.norm_conj z]
  rw [← norm_mul (conj z) (z + (s-t))]
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [mul_add,Complex.add_re,Complex.conj_mul',← Complex.ofReal_pow]
  simp only [Complex.ofReal_re]
  nlinarith

theorem separated (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) (hb : p ≤ w b) (hd : p ≤ w d)
    (x : Fin n → ℂ) (hx : ∀ i, 2*r < ‖a b * x i - a d * x i‖) :
    ∃ S : Finset ℂ, #S = n+1 ∧
      (∀ s ∈ S, ∃ y, form a x y = s ∧ p^n ≤ rowWeight w y) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 2*r < ‖s-t‖ := by
  induction n with
  | zero =>
    refine ⟨{0},by simp,?_,by simp⟩
    intro s hs
    obtain rfl := mem_singleton.mp hs
    exact ⟨Fin.elim0,by simp [form],by simp [rowWeight]⟩
  | succ n ih =>
    obtain ⟨S,hS,hy,hdist⟩ := ih (x ∘ Fin.succ) (fun i => hx i.succ)
    obtain ⟨s,hs,hfar⟩ := farthest (card_pos.mp (by omega : 0 < #S)) (hx 0)
    let f (t : ℂ) := t + a d * x 0
    let z := s + a b * x 0
    have hz : z ∉ S.image f := by
      intro e
      obtain ⟨t,ht,h⟩ := mem_image.mp e
      have h1 : 2*r < ‖z-f t‖ := hfar t ht
      rw [h,sub_self,norm_zero] at h1
      linarith
    have mk (t) (ht : t ∈ S) (c : ι) (hc : p ≤ w c) :
        ∃ y, form a x y = t + a c * x 0 ∧ p^(n+1) ≤ rowWeight w y := by
      obtain ⟨y,rfl,hY⟩ := hy t ht
      refine ⟨Fin.cons c y,?_,?_⟩
      · simp [form,Fin.sum_univ_succ,add_comm]
      · rw [rowWeight,Fin.prod_univ_succ,pow_succ']
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact mul_le_mul hc hY (by positivity) (hw _)
    refine ⟨insert z (S.image f),?_,?_,?_⟩
    · rw [card_insert_of_notMem hz,card_image_of_injective _ (show Function.Injective f from
        fun _ _ h => add_right_cancel h),hS]
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact mk s hs b hb
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact mk t ht d hd
    · intro u hu v hv hne
      rcases mem_insert.mp hu with hu | hu <;> rcases mem_insert.mp hv with hv | hv
      · exact (hne (hu.trans hv.symm)).elim
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
        rw [hu]
        exact hfar t ht
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
        rw [hv,norm_sub_rev]
        exact hfar t ht
      · obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
        obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
        unfold f
        rw [add_sub_add_right_eq_sub]
        exact hdist u' hu' v' hv' (fun h => hne (congrArg f h))

theorem disk_add (w : ι → ℝ) (a : ι → ℂ) (x : Fin (n+m) → ℂ) (r : ℝ) (z : ℂ) :
    disk w a x r z = ∑ y : Fin n → ι, rowWeight w y *
      disk w a (x ∘ Fin.natAdd n) r (z - form a (x ∘ Fin.castAdd m) y) := by
  unfold disk hit
  rw [← (Fin.appendEquiv n m).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have he : form a x (Fin.append y u) - z =
      form a (x ∘ Fin.natAdd n) u - (z - form a (x ∘ Fin.castAdd m) y) := by
    unfold form
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
    ring
  change (if ‖form a x (Fin.append y u) - z‖ ≤ r then rowWeight w (Fin.append y u) else 0) = _
  rw [he,mul_ite,mul_zero]
  congr 1
  rw [rowWeight,Fin.prod_univ_add]
  simp [rowWeight]

theorem disk_sum (law : Law w) {S : Finset ℂ}
    (hd : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 2*r < ‖s-t‖)
    (a : ι → ℂ) (x : Fin n → ℂ) (z : ℂ) : ∑ s ∈ S, disk w a x r (z-s) ≤ 1 := by
  unfold disk hit
  rw [sum_comm]
  refine le_trans ?_ (rowWeight_sum (n := n) law.2).le
  apply sum_le_sum
  intro y _
  rw [← sum_filter]
  have hc : #(S.filter fun s => ‖form a x y - (z-s)‖ ≤ r) ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs,h₁⟩ := mem_filter.mp hs
    obtain ⟨ht,h₂⟩ := mem_filter.mp ht
    by_contra hne
    apply (hd s hs t ht hne).not_ge
    rw [show s-t = (form a x y - (z-s)) - (form a x y - (z-t)) by ring,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => law.1 _) (by exact_mod_cast hc)

theorem disk_block (law : Law w) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hb : p ≤ w b) (hd : p ≤ w d)
    (x : Fin (t+n) → ℂ) (hx : ∀ i, 2*r < ‖a b * x i - a d * x i‖)
    {M ε : ℝ} (hM : ∀ z, disk w a (x ∘ Fin.natAdd t) r z ≤ M)
    (hε : 1 ≤ (t+1 : ℕ) * ε) (hle : ε ≤ M) (z : ℂ) :
    disk w a x r z ≤ M - p^t * (M-ε) := by
  obtain ⟨S,hS,hy,hsep⟩ := separated hr law.1 hp hb hd (x ∘ Fin.castAdd n)
    (fun i => hx (i.castAdd n))
  let g (y : Fin t → ι) := disk w a (x ∘ Fin.natAdd t) r (z - form a (x ∘ Fin.castAdd n) y)
  have hle' : ∑ s ∈ S, disk w a (x ∘ Fin.natAdd t) r (z-s) ≤ ∑ _ ∈ S, ε := by
    rw [sum_const,hS,nsmul_eq_mul]
    exact (disk_sum law hsep _ _ _).trans hε
  obtain ⟨s,hs,he⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < #S)) hle'
  obtain ⟨y,rfl,hw⟩ := hy s hs
  have hm : p^t * (M-ε) ≤ ∑ u, rowWeight w u * (M-g u) := by
    refine (mul_le_mul hw (sub_le_sub_left he M) (sub_nonneg.mpr hle)
      (prod_nonneg fun _ _ => law.1 _)).trans ?_
    exact single_le_sum (f := fun i => rowWeight w i * (M-g i)) (fun i _ => mul_nonneg (prod_nonneg fun _ _ => law.1 _)
      (sub_nonneg.mpr (hM _))) (mem_univ y)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,rowWeight_sum law.2,one_mul] at hm
  rw [disk_add (n := t)]
  rw [← mul_sub] at hm
  exact le_sub_comm.mp hm

theorem small_ball (b d : ι) {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ ∀ w : ι → ℝ, Law w → p ≤ w b → p ≤ w d →
      ∀ (a : ι → ℂ) (x : Fin t → ℂ) (r : ℝ), 0 ≤ r →
        (∀ i, 2*r < ‖a b * x i - a d * x i‖) → ∀ z, disk w a x r z ≤ ε := by
  obtain ⟨t,ht⟩ := exists_nat_gt (2 / ε)
  have ht' : 0 < t := Nat.cast_pos.mp ((by positivity : 0 < 2/ε).trans ht)
  have htε : 1 ≤ (t+1 : ℕ) * (ε/2) := by
    push_cast
    linarith [(div_lt_iff₀ hε).mp ht]
  let α := 1 - p^t
  have hα : 0 ≤ α := sub_nonneg.mpr (pow_le_one₀ hp.le hp1.le)
  have hα1 : α < 1 := sub_lt_self _ (pow_pos hp _)
  obtain ⟨m,hm,hpos⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hα hα1).eventually_lt_const
    (half_pos hε) |>.and (eventually_ge_atTop 1)).exists
  refine ⟨m*t,by positivity,fun v hv hb hd A x r hr hx z => ?_⟩
  have h : ∀ m : ℕ, ∀ x : Fin (m*t) → ℂ, (∀ i, 2*r < ‖A b * x i - A d * x i‖) →
      ∀ z, disk v A x r z ≤ ε/2 + α^m := by
    intro l
    induction l with
    | zero =>
      intro x _ z
      exact (hit_le_one hv _).trans (by simp; positivity)
    | succ l ih =>
      rw [Nat.succ_mul,Nat.add_comm]
      intro x hx z
      have h' := ih (x ∘ Fin.natAdd t) (fun i => hx (i.natAdd t))
      refine (disk_block hv hr hp.le hb hd x hx h' htε (le_add_of_nonneg_right (by positivity)) z).trans_eq ?_
      rw [pow_succ]
      unfold α
      ring
  exact (h m x hx z).trans (by linarith)

end JSS.Proper.SquareProof
