module

public import Review.SymmLawsWeightsProof.Allocation
public import Review.SymmLawsMainProof.Main
public import Review.SymmGridProof.Complex

@[expose] public section

/-! # The upper bound for prescribed multiplicities -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open FiniteMath.SymmCount (omega FreimanRuzsa)
open scoped Classical

variable {k : ℕ}

/-- The number of matrices with `Aᵀ = εA`, the prescribed multiplicities of the letters above the
diagonal, diagonal entries in `D`, and rank at most `t`. -/
def withCounts (l : Fin k → ℂ) (D : Finset ℂ) (ε : ℂ) (n t : ℕ) (m : Fin k → ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | Aᵀ = ε • A ∧ (∀ i j, i < j → A i j ∈ Set.range l) ∧ (∀ i, A i i ∈ D) ∧
    (∀ s, {e : Fin n × Fin n | e.1 < e.2 ∧ A e.1 e.2 = l s}.ncard = m s) ∧ A.rank ≤ t}

theorem weight_counts (l : Fin k → ℂ) (hl : Function.Injective l) (W : Fin k → ℝ) {D : Finset ℂ} {ε : ℂ} {n t : ℕ} {m : Fin k → ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ withCounts l D ε n t m) :
    SymmGrid.weight (fun _ _ x => ∑ s, if l s = x then W s else 0) A = ∏ s, W s ^ m s := by
  obtain ⟨-, h2, -, h4, -⟩ := hA
  have val : ∀ s, (∑ s', if l s' = l s then W s' else 0) = W s := by
    intro s; simp [hl.eq_iff]
  have : ∀ q : Fin n × Fin n, ∃ s : Fin k ⊕ Unit, q.1 < q.2 → ∃ s', s = .inl s' ∧ A q.1 q.2 = l s' := by
    intro q
    by_cases h : q.1 < q.2
    · obtain ⟨s, hs⟩ := h2 _ _ h; exact ⟨.inl s, fun _ => ⟨s, rfl, hs.symm⟩⟩
    · exact ⟨.inr (), fun h' => absurd h' h⟩
  choose g hg using this
  unfold SymmGrid.weight
  rw [← prod_fiberwise _ g, Fintype.prod_sum_type]
  have r : (∏ u : Unit, ∏ q ∈ ((univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2).filter fun q => g q = .inr u,
      ∑ s, if l s = A q.1 q.2 then W s else 0) = 1 := by
    refine prod_eq_one fun u _ => prod_eq_one fun q hq => ?_
    obtain ⟨h1, h3⟩ := mem_filter.1 hq
    obtain ⟨s', h5, -⟩ := hg q (mem_filter.1 h1).2
    rw [h5] at h3; cases h3
  rw [r, mul_one]
  refine prod_congr rfl fun s _ => ?_
  have e : (((univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2).filter fun q => g q = .inl s) =
      univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ A q.1 q.2 = l s := by
    ext q
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun h => ?_
    obtain ⟨s', h5, h6⟩ := hg q h
    rw [h5, h6, hl.eq_iff]; simp
  rw [e, prod_congr rfl fun q hq => show _ = W s by
    have := val s; rw [← (mem_filter.1 hq).2.2] at this; exact this, prod_const]
  congr 1
  rw [← h4 s, ← Set.ncard_coe_finset]
  congr 1; ext q; simp

theorem optimal_upper {p c : ℕ} [Fact p.Prime] (hFR : FreimanRuzsa p c) (l : Fin k → ℂ) (hl : Function.Injective l) (hk : 2 ≤ k)
    (D : Finset ℂ) {η : ℝ} (η0 : 0 < η) : ∃ K : ℝ, ∀ (n t : ℕ) (m : Fin k → ℕ) (ε : ℂ), ε = 1 ∨ ε = -1 → 2 ≤ t → t ≤ n →
      ∑ s, m s = n.choose 2 → (∀ s, η * (n.choose 2 : ℕ) ≤ m s) →
      ((withCounts l D ε n t m).ncard : ℝ) ≤
        2^(free n t * ent (fun i => min (m i : ℝ) (cut (fun i => (m i : ℝ)) (free n t)) / free n t) + K*((n:ℝ)*t*omega t)) := by
  obtain ⟨K, hK⟩ := SymmGrid.weighted_upper p c hFR (univ.image l ∪ D) (1+η) k (by linarith)
  refine ⟨lg k*(1 + max K 0), ?_⟩
  intro n t m ε hε ht htn hsum hm
  have M1 : (1:ℝ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have f0 : 0 < free n t := by
    unfold free
    refine lt_min (by linarith) (lt_of_lt_of_le ?_ (le_max_left _ _))
    have : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have fM : free n t ≤ ∑ s, (m s : ℝ) := by
    have : ∑ s, (m s : ℝ) = (n.choose 2 : ℕ) := by exact_mod_cast hsum
    rw [this]; exact min_le_left _ _
  have m0 : ∀ s, 0 < (m s : ℝ) := fun s => lt_of_lt_of_le (by positivity) (hm s)
  obtain ⟨c0, h2, i₀, hi₀⟩ := cut_pos (fun i => (m0 i).le) f0 fM
  have val := alloc_value m0 f0 fM
  set f := free n t with hf
  set lam := cut (fun i => (m i : ℝ)) f with hlam
  set W : Fin k → ℝ := fun i => min (m i : ℝ) lam / lam with hW
  have W0 : ∀ i, 0 < W i := fun i => div_pos (lt_min (m0 i) c0) c0
  have W1 : ∀ i, W i ≤ 1 := fun i => (div_le_one c0).2 (min_le_right _ _)
  have sW : ∑ i, W i = f/lam := by rw [hW, ← sum_div, h2]
  have mM : ∀ s, (m s : ℝ) ≤ (n.choose 2 : ℕ) := fun s => by
    rw [← hsum]; exact_mod_cast single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ s)
  have η1 : η ≤ 1 := by
    have := (hm i₀).trans (mM i₀); nlinarith
  have Wη : ∀ i, η ≤ W i := by
    intro i
    rw [hW, le_div_iff₀ c0]
    refine le_min ?_ (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (hi₀.trans (mM i₀)) η0.le).trans (hm i)
  have a1 : 1+η ≤ f/lam := by
    rw [← sW]
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨j, hj⟩ := exists_ne i₀
    have : W i₀ = 1 := by simp only [hW]; rw [min_eq_right hi₀, div_self c0.ne']
    calc 1 + η ≤ W i₀ + W j := by rw [this]; linarith [Wη j]
      _ = ∑ i ∈ {i₀, j}, W i := (sum_pair hj.symm).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (W0 i).le
  have a2 : f/lam ≤ k := by
    rw [← sW]; exact (sum_le_sum fun i _ => W1 i).trans (by simp)
  set a := f/lam with ha
  have a0 : 0 < a := by linarith
  set w : Fin n → Fin n → ℂ → ℝ := fun _ _ x => ∑ s, if l s = x then W s else 0 with hw
  have wl : ∀ s, (∑ s', if l s' = l s then W s' else 0) = W s := by intro s; simp [hl.eq_iff]
  have wx : ∀ x, x ∉ Set.range l → (∑ s', if l s' = x then W s' else 0) = 0 := fun x hx =>
    sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩
  have wok : ∀ i j : Fin n, i < j → (∀ x ∈ univ.image l ∪ D, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ univ.image l ∪ D, w i j x ≤ a := by
    intro i j _
    refine ⟨fun x _ => ?_, ?_⟩
    · by_cases hx : x ∈ Set.range l
      · obtain ⟨s, rfl⟩ := hx
        simp only [hw, wl]; exact ⟨(W0 s).le, W1 s⟩
      · simp only [hw, wx x hx]; norm_num
    · simp only [hw]
      rw [sum_comm, ← sW]
      refine sum_le_sum fun s _ => ?_
      rw [sum_ite_eq]; split
      · exact le_rfl
      · exact (W0 s).le
  obtain ⟨fin, h3, -⟩ := hK a a1 a2 ε hε n t w (fun _ => D) wok (fun _ => subset_union_right.trans (subset_insert _ _)) htn
  have h3 := h3 ht
  set S := withCounts l D ε n t m with hS
  have sub : S ⊆ {M ∈ SymmGrid.Admissible ε (fun _ _ => univ.image l ∪ D) (fun _ => D) | M.rank ≤ t} := by
    rintro A ⟨b1, b2, b3, -, b5⟩
    exact ⟨⟨b1, fun i j hij => mem_union_left _ (by obtain ⟨s, hs⟩ := b2 i j hij; exact mem_image.2 ⟨s, mem_univ _, hs⟩), b3⟩, b5⟩
  have key : (S.ncard : ℝ) * ∏ s, W s ^ m s ≤ a^(SymmCount.lead n t + K*((n:ℝ)*t*omega t)) := by
    refine le_trans ?_ h3
    rw [finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card _ (fin.subset sub), ← nsmul_eq_mul, ← sum_const]
    refine le_trans (le_of_eq (sum_congr rfl fun A hA => (weight_counts l hl W ((Set.Finite.mem_toFinset _).1 hA)).symm))
      (sum_le_sum_of_subset_of_nonneg (fun A hA => (Set.Finite.mem_toFinset _).2 (sub ((Set.Finite.mem_toFinset _).1 hA))) fun A _ _ => ?_)
    refine prod_nonneg fun q _ => sum_nonneg fun s _ => ?_
    split
    · exact (W0 s).le
    · exact le_rfl
  rw [val]
  rcases Nat.eq_zero_or_pos S.ncard with h0 | h0
  · rw [h0, Nat.cast_zero]; positivity
  have N0 : (0:ℝ) < S.ncard := by exact_mod_cast h0
  have pW : 0 < ∏ s, W s ^ m s := prod_pos fun s _ => pow_pos (W0 s) _
  have l1 := lg_mono (by positivity) key
  have e1 : lg ((S.ncard : ℝ) * ∏ s, W s ^ m s) = lg S.ncard + ∑ s, m s * lg (W s) := by
    unfold lg
    rw [Real.logb_mul N0.ne' pW.ne', Real.logb_prod _ _ fun s _ => (pow_pos (W0 s) _).ne']
    simp only [Real.logb_pow]
  have e2 : lg (a^(SymmCount.lead n t + K*((n:ℝ)*t*omega t))) = (SymmCount.lead n t + K*((n:ℝ)*t*omega t)) * lg a := by
    unfold lg; rw [Real.logb_rpow_eq_mul_logb_of_pos a0]
  rw [e1, e2] at l1
  have La : 0 ≤ lg a := Real.logb_nonneg one_lt_two (by linarith)
  have Lk : lg a ≤ lg k := lg_mono a0 a2
  have lf : SymmCount.lead n t ≤ f + n/2 := lead_free htn
  have ab := linear_absorb (n := n) (t := t) (by omega)
  set X := (n:ℝ)*t*omega t with hX
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have X0 : 0 ≤ X := by linarith
  have b1 : (SymmCount.lead n t + K*X) * lg a ≤ (f + X + max K 0*X) * lg a := by
    gcongr
    · linarith
    · exact le_max_left _ _
  have b2 : (X + max K 0*X)*lg a ≤ (X + max K 0*X)*lg k := by
    have : 0 ≤ max K 0 := le_max_right _ _
    gcongr
  have b3 : lg S.ncard ≤ f*lg a - ∑ s, (m s:ℝ) * lg (W s) + lg k*(1+max K 0)*X := by linarith
  calc (S.ncard : ℝ) = 2^(lg S.ncard) := (Real.rpow_logb two_pos (by norm_num) N0).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two b3

end FiniteMath.SymmLaws
