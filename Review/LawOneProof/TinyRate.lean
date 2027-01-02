module

public import Review.LawOneProof.Compressible

/-! Summation of the two kinds of packets. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℂ} {m n t D : ℕ}
  {b d : ι} {p C u₀ : ℝ}

def Choices (t n : ℕ) := (Fin t ↪ Fin n) × (Fin t → cells ((n:ℝ)^6))

instance : Fintype (Choices t n) := by unfold Choices; infer_instance

theorem count_choices (t n : ℕ) :
    (Fintype.card (Choices t n) : ℝ) ≤ 49^t * ((n:ℝ)+1)^(13*t) := by
  have hc : Fintype.card (Fin t ↪ Fin n) ≤ n^t := by
    have h := Fintype.card_le_of_injective (fun e : Fin t ↪ Fin n => (e : Fin t → Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simpa using h
  have hcells : (#(cells ((n:ℝ)^6)) : ℝ) ≤ (7*((n:ℝ)+1)^6)^2 := by
    refine (cells_card (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have h1 : (n:ℝ)^6 ≤ ((n:ℝ)+1)^6 := by gcongr; linarith
    have h2 : (1:ℝ) ≤ ((n:ℝ)+1)^6 := one_le_pow₀ (by simp)
    linarith
  unfold Choices
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hc' : (Fintype.card (Fin t ↪ Fin n) : ℝ) ≤ ((n:ℝ)+1)^t :=
    (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_pow]; gcongr; linarith)
  refine (mul_le_mul hc' (pow_le_pow_left₀ (Nat.cast_nonneg _) hcells t) (by positivity)
    (by positivity)).trans_eq ?_
  rw [pow_mul,← mul_pow _ _ t,← mul_pow _ _ t]
  congr 1
  ring

theorem low_cost (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hC : 0 ≤ C) (hA : ∀ i, ‖a i‖ ≤ C) (hu₀ : 0 < u₀) (hm : m+1 = n) (t : ℕ) :
    mass w (firstCase (m := m) (n := n) w a t C u₀) ≤
      (Fintype.card (Choices t n) : ℝ) * (u₀⁻¹ * u₀^n) := by
  let E (l : Choices t n) : Matrix (Fin m) (Fin n) ι → Prop :=
    packet w a l.1 ∅ ∅ l.2 C (n*(C*(n:ℝ)^3)) u₀
  refine mass_union_le hw _ E (by rintro Y ⟨P,code,h⟩; exact ⟨(P,code),h⟩) ?_
  intro l
  refine (packet_cost hw hs hC hA (by positivity) hu₀.le _ _ _ _).trans_eq ?_
  rw [card_empty,Nat.sub_zero,← hm,pow_succ',inv_mul_cancel_left₀ hu₀.ne']

theorem high_cost (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hC : 0 ≤ C) (hA : ∀ i, ‖a i‖ ≤ C) (hm : m+1 = n) (t D : ℕ) :
    mass w (secondCase (m := m) (n := n) w a t D C ((1/16)^D)) ≤
      (Fintype.card (Choices t n) : ℝ) * (16^D * (1/4)^n) := by
  let E (l : Choices t n × Finset (Fin n) × Finset (Fin m)) (Y : Matrix (Fin m) (Fin n) ι) :=
    n ≤ D * (n-#l.2.2) ∧ packet w a l.1.1 l.2.1 l.2.2 l.1.2 C (n*(C*1)) ((1/16)^D) Y
  refine (mass_union_le hw _ E ?_ (b := 16^D * (1/16)^n) ?_).trans ?_
  · rintro Y ⟨P,code,J,S,h⟩
    exact ⟨((P,code),J,S),h⟩
  · rintro ⟨⟨P,code⟩,J,S⟩
    by_cases h : n ≤ D * (n-#S)
    · refine (mass_mono hw (fun Y h => h.2)).trans ((packet_cost hw hs hC hA
        (by positivity) (by positivity) P J S code).trans ?_)
      have hS := (card_le_univ S).trans_eq (Fintype.card_fin m)
      have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpow (by positivity))
      rw [show n-#S = m-#S+1 by omega,Nat.mul_add,Nat.mul_one,pow_add,pow_mul]
      rw [mul_left_comm,← mul_pow]
      norm_num
    · simp [E,h,mass]
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,
      Fintype.card_fin,Fintype.card_fin]
    push_cast
    calc
      _ ≤ (Fintype.card (Choices t n) : ℝ) * (2^n * 2^n) * (16^D * (1/16)^n) := by
        gcongr <;> first | omega | norm_num
      _ = _ := by
        rw [← mul_pow,show (1/4:ℝ) = (2 * 2) * (1/16) by norm_num,mul_pow (2 * 2 : ℝ)]
        ring

theorem thresholds (hn : 1 ≤ n) (ht : t ≤ n) (hm : m+1 = n) (hC : 0 ≤ C)
    {L : ℝ} (h : 6*C < L*n) :
    2 * radius m t C (n*(C*(n:ℝ)^3)) < L * (n:ℝ)^6 ∧
    2 * radius m t C (n*(C*1)) < L * (n:ℝ)^3 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (m:ℝ)+1 = n := by exact_mod_cast hm
  have ht' : (t:ℝ)*C ≤ n*C := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hC
  have h1 := one_le_pow₀ (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n) (n := 3)
  unfold radius
  rw [he]
  constructor
  · have h' := ht'.trans (le_mul_of_one_le_right (by positivity) h1)
    linarith only [mul_lt_mul_of_pos_right h (show (0:ℝ) < (n:ℝ)^5 by positivity),
      mul_le_mul_of_nonneg_left h' hp.le]
  · linarith only [mul_lt_mul_of_pos_right h (show (0:ℝ) < (n:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left ht' hp.le]

theorem tiny_rate (ha : Function.Injective a) (two : Two w) (D : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ p in moving w,
      ∀ m : ℕ, m+1 = p.2 → mass p.1 (Tiny (m := m) (n := p.2) a D) ≤ θ^p.2 := by
  obtain ⟨b,d,hbd,hb,hd⟩ := two
  obtain ⟨p,hp,hbound⟩ := exists_between (lt_min (lt_min hb hd) zero_lt_one)
  obtain ⟨h,hp1⟩ := lt_min_iff.mp hbound
  have hnear : ∀ᶠ v in near w, p ≤ v b ∧ p ≤ v d := by
    have hi (i : ι) (hi : p < w i) : ∀ᶠ v in near w, p ≤ v i :=
      (((continuous_apply i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hi).mono
        (fun _ => le_of_lt)
    exact (hi b (lt_min_iff.mp h).1).and (hi d (lt_min_iff.mp h).2)
  let C := ∑ i, ‖a i‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  have hA (i : ι) : ‖a i‖ ≤ C := single_le_sum (fun j _ => norm_nonneg (a j)) (mem_univ i)
  have hL : 0 < ‖a b - a d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.ne hbd))
  obtain ⟨t,ht,htest⟩ := small_ball b d hp hp1 (by positivity : (0:ℝ) < (1/16)^D)
  let u := 1-p^t
  have hu : 0 < u := sub_pos.mpr (pow_lt_one₀ hp.le hp1 ht.ne')
  have hu' : u < 1 := sub_lt_self _ (pow_pos hp t)
  let s := max u (1/4)
  have hs : 0 < s := hu.trans_le (le_max_left _ _)
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (max_lt hu' (by norm_num : (1:ℝ)/4 < 1))
  have absorb := polynomial_absorption hs.le hθ (C := 49^t * (u⁻¹ + 16^D)) (by positivity) (13*t)
  obtain ⟨N,hN⟩ := exists_nat_gt (6*C / ‖a b - a d‖)
  refine ⟨θ,hs.trans hθ,hθ',?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hnear,
    tendsto_snd.eventually (eventually_ge_atTop (N+t)),tendsto_snd.eventually absorb]
    with p' hv hnear hn hnum
  rcases p' with ⟨v,n⟩
  dsimp only at hv hnear hn hnum ⊢
  intro m hm
  have hv' : Law v := ⟨fun i => (hv.1 i).le,hv.2⟩
  have hL' : 6*C < ‖a b-a d‖ * n := by
    rw [mul_comm ‖a b-a d‖]
    exact (div_lt_iff₀ hL).mp (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  obtain ⟨h₁,h₂⟩ := thresholds (by omega) (by omega : t ≤ n) hm hC hL'
  refine (mass_mono hv.1 (fun _ h => tiny_cover hv' hp hnear.1 hnear.2 hC hA (by omega) (by omega)
    h₁ h₂ (htest v hv' hnear.1 hnear.2 a) h)).trans ((mass_or_le hv.1 _ _).trans ?_)
  refine (add_le_add (low_cost hv.1 hv.2 hC hA hu hm t)
    (high_cost hv.1 hv.2 hC hA hm t D)).trans (le_trans ?_ hnum)
  rw [← mul_add]
  have h1 : u^n ≤ s^n := pow_le_pow_left₀ hu.le (le_max_left _ _) _
  have h2 : (1/4:ℝ)^n ≤ s^n := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
  refine (mul_le_mul (count_choices t n)
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity) (by positivity)).trans_eq ?_
  ring

end JSS.Proper.SquareProof
