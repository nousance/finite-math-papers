module

public import Review.BallsConcentrateProof.Cycles

@[expose] public section

/-! # A pattern has the same probability wherever it stands -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b a' b' : ℕ} {S T : Finset (Fin r → ℕ)}

/-- Some of many independent letters. -/
lemma marginal_many (hT : T.Nonempty) {f : Fin b' → Fin b} (hf : Function.Injective f)
    (φ : (Fin b' → Fin r → ℕ) → ℝ) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), φ (q ∘ f)) / (#T : ℝ) ^ b =
      (∑ p ∈ Fintype.piFinset (fun _ : Fin b' => T), φ p) / (#T : ℝ) ^ b' := by
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have fib (p : Fin b' → Fin r → ℕ) (hp : p ∈ Fintype.piFinset (fun _ : Fin b' => T)) :
      (#{q ∈ Fintype.piFinset (fun _ : Fin b => T) | q ∘ f = p} : ℝ) * (#T : ℝ) ^ b' =
        (#T : ℝ) ^ b := by
    rw [Fintype.mem_piFinset] at hp
    have : {q ∈ Fintype.piFinset (fun _ : Fin b => T) | q ∘ f = p} =
        Fintype.piFinset fun k => if h : ∃ i, f i = k then ({p h.choose} : Finset _) else T := by
      ext q
      simp only [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h, rfl⟩ k
        split_ifs with c
        · simp [c.choose_spec]
        · exact h k
      · intro h
        have key : q ∘ f = p := by
          funext i
          have hi := h (f i)
          have c : ∃ i', f i' = f i := ⟨i, rfl⟩
          rw [dif_pos c, mem_singleton] at hi
          rw [Function.comp_apply, hi, hf c.choose_spec]
        refine ⟨fun k => ?_, key⟩
        have hk := h k
        split_ifs at hk with c
        · rw [mem_singleton.mp hk]; exact hp _
        · exact hk
    rw [this, Fintype.card_piFinset]
    push_cast
    have e1 : (#T : ℝ) ^ b' = ∏ k : Fin b, if ∃ i, f i = k then (#T : ℝ) else 1 := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      congr 1
      rw [show ({k | ∃ i, f i = k} : Finset (Fin b)) = univ.image f by ext; simp,
        card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    rw [e1, ← prod_mul_distrib]
    calc _ = ∏ _k : Fin b, (#T : ℝ) := prod_congr rfl fun k _ => by
          by_cases c : ∃ i, f i = k
          · rw [dif_pos c, if_pos c, card_singleton]; simp
          · rw [dif_neg c, if_neg c, mul_one]
      _ = _ := by simp
  rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : Fin b => T))
      (t := Fintype.piFinset (fun _ : Fin b' => T)) (g := fun q => q ∘ f) (fun q hq => by
        rw [Fintype.mem_piFinset] at hq ⊢; exact fun i => hq (f i)), sum_div, sum_div]
  refine sum_congr rfl fun p hp => ?_
  have e : ∑ q ∈ {q ∈ Fintype.piFinset (fun _ : Fin b => T) | q ∘ f = p}, φ (q ∘ f) =
      #{q ∈ Fintype.piFinset (fun _ : Fin b => T) | q ∘ f = p} * φ p := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
  rw [e, div_eq_div_iff (by positivity) (by positivity), ← fib p hp]
  ring

/-- The pattern placed at the rows e and the columns f. -/
def place (H : Finset (Fin a' × Fin b')) (e : Fin a' → Fin a) (f : Fin b' → Fin b) :
    Finset (Fin a × Fin b) := H.image fun p => (e p.1, f p.2)

lemma compat_place (h : Alph S T) (H : Finset (Fin a' × Fin b')) {e : Fin a' → Fin a}
    {f : Fin b' → Fin b} (he : Function.Injective e) (hf : Function.Injective f) :
    compatible S T (place H e f) = compatible S T H := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  rw [reveal, reveal, ← marginal_many (b := b) ⟨0, h.t0⟩ hf (fun p => ∏ i, gg S H i p)]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  symm
  refine Fintype.prod_of_injective e he _ _ (fun i hi => ?_) (fun i => ?_)
  · unfold gg
    rw [filter_true_of_mem, div_self hS0.ne']
    intro x _ j hj
    obtain ⟨p, -, hp⟩ := mem_image.mp hj
    exact absurd ⟨p.1, congrArg Prod.fst hp⟩ hi
  · unfold gg
    congr 2
    refine congrArg card ?_
    ext x; simp only [mem_filter, Function.comp_apply]
    refine and_congr_right fun _ => ⟨fun hh j hj => ?_, fun hh j hj => hh _ ?_⟩
    · obtain ⟨p, h1, h2⟩ := mem_image.mp hj
      simp only [Prod.mk.injEq] at h2
      rw [← h2.2]
      exact hh p.2 (by rw [← he h2.1]; exact h1)
    · exact mem_image.mpr ⟨(i, j), hj, rfl⟩

lemma P_place (hr : 1 ≤ r) (H : Finset (Fin a' × Fin b')) {e : Fin a' → Fin a}
    {f : Fin b' → Fin b} (he : Function.Injective e) (hf : Function.Injective f) :
    P r (place H e f) = P r H := by
  unfold P; rw [compat_place (alph_A hr) H he hf, compat_place (alph_Q hr) H he hf]

/-- A copy of a pattern. -/
def Copy (H' : Finset (Fin a' × Fin b')) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (e : Fin a' → Fin a) (f : Fin b' → Fin b), Function.Injective e ∧ Function.Injective f ∧
    H = place H' e f

lemma has_le (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {H' : Finset (Fin a' × Fin b')}
    (h : Has (fun i k => (i, k) ∈ H) H') : P r H ≤ P r H' ∧ (P r H = P r H' → Copy H' H) := by
  obtain ⟨e, f, he, hf, hs⟩ := h
  have sub : place H' e f ⊆ H := by
    intro p hp
    obtain ⟨p', h1, rfl⟩ := mem_image.mp hp
    exact hs p' h1
  rw [← P_place hr H' he hf]
  by_cases hE : place H' e f = H
  · exact ⟨by rw [hE], fun _ => ⟨e, f, he, hf, hE.symm⟩⟩
  · have := more_edges hr (ssubset_of_subset_of_ne sub hE)
    exact ⟨this.le, fun h => absurd h this.ne⟩

end BallsConc
