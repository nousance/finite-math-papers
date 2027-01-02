module

public import Review.LawEveryProof.ScalarCases
public import Review.LawConstantsProof.Phases

/-! Lemma 17.1 with the constants of the text. The argument is that of `ScalarCases`, with `10^(-6)` for `1/4096`. -/

@[expose] public section
noncomputable section
namespace JSS.ScalarText
open Finset Filter FiniteMath.LawEvery
open scoped Classical Topology

theorem small_square {k s r : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hr : r ≤ 1/2) (hr' : k^r ≤ 2) (hks : k*s ≤ 1/10^6) :
    k*(s^(1-r/2))^2 ≤ s/64 := by
  have hk' : 0 ≤ k*s := by positivity
  have hb : (k*s)^(1-r) ≤ 1/128 := by
    refine (Real.rpow_le_rpow_of_exponent_ge' hk' (by linarith) (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 1/2 ≤ 1-r)).trans ?_
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  calc
    k*(s^(1-r/2))^2 = k^r*(k*s)^(1-r)*s := by
      rw [Real.mul_rpow hk.le hs,← mul_assoc,← Real.rpow_add hk,add_sub_cancel,
        Real.rpow_one,mul_assoc,← Real.rpow_add_one' hs (by linarith : 1-r+1 ≠ 0),
        ← Real.rpow_two,← Real.rpow_mul hs]
      ring_nf
    _ ≤ 2*(1/128)*s := by gcongr
    _ = s/64 := by ring

variable {ι : Type} [Fintype ι] {q : ℕ} [NeZero q] [Fact q.Prime]

/-- The cases with `s ≤ c/l`. -/
theorem case_small (b : ι → ZMod q) (hb : Function.Injective b) (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x ≤ 1)
    (l : ℕ) (hl1 : 1 ≤ l) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1/2) (hN : (Fintype.card ι:ℝ)^(r/2) ≤ 2)
    (hl : (l:ℝ)^r ≤ 2) (y : ι) (hls : l*∑ x ∈ univ.erase y, v x ≤ 1/10^6) :
    ∑ ζ, ‖S b (fun x => v x^(1-r/2)) ζ‖^(2*l) ≤ (q:ℝ) := by
  set s := ∑ x ∈ univ.erase y, v x
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => hv x
  have hl0 : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hvy : v y + s ≤ 1 := by rwa [← add_sum_erase _ _ (mem_univ y)] at hv1
  have hc (x) : 0 ≤ v x^(1-r/2) := Real.rpow_nonneg (hv x) _
  simp only [norm_S_eq b (fun x => v x^(1-r/2)) y]
  have h := small_mass (fun ζ : ZMod q => ∑ x ∈ univ.erase y, ((v x^(1-r/2) : ℝ) : ℂ) *
    ZMod.stdAddChar (ζ*(b x-b y))) (sum_rest b hb _ y) (s := s) (D := ∑ x ∈ univ.erase y, v x^(1-r/2)) (k := l)
    (a := ((v y^(1-r/2) : ℝ) : ℂ)) hl0 (hls.trans (by norm_num)) hs0 ?_ (norm_rest_le b _ hc y) ?_
  · rwa [ZMod.card] at h
  · rw [Complex.norm_real,Real.norm_of_nonneg (hc y),← Real.rpow_two,← Real.rpow_mul (hv y)]
    exact (Real.rpow_le_self_of_le_one (hv y) (by linarith) (by linarith)).trans (by linarith)
  · have hD0 : 0 ≤ ∑ x ∈ univ.erase y, v x^(1-r/2) := sum_nonneg fun x _ => hc x
    have h1 := holder_sum (univ.erase y) (fun _ => (1:ℝ)) v (fun _ _ => zero_le_one) (fun x _ => hv x) (1-r/2)
      (by linarith) (by linarith)
    simp only [Real.one_rpow,one_mul,sum_const,nsmul_eq_mul,mul_one,sub_sub_cancel] at h1
    have hcard : (((univ.erase y).card:ℝ))^(r/2) ≤ 2 :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ _) (by linarith)).trans hN
    have hsh : 0 ≤ s^(1-r/2) := Real.rpow_nonneg hs0 _
    have h2 := pow_le_pow_left₀ hD0 (h1.trans (mul_le_mul_of_nonneg_right hcard hsh)) 2
    have h3 := small_square (by linarith : (0:ℝ) < l) hs0 hr hl hls
    calc (l:ℝ)*(∑ x ∈ univ.erase y, v x^(1-r/2))^2
        ≤ l*(2*s^(1-r/2))^2 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 4*(l*(s^(1-r/2))^2) := by ring
      _ ≤ 4*(s/64) := by linarith
      _ = s/16 := by ring

/-- The gap of the text: a nontrivial `q`th root of unity has real part at most `cos (2π/q)`. -/
theorem gap (z : ZMod q) (hz : z ≠ 0) : (ZMod.stdAddChar z : ℂ).re ≤ 1-(1-Real.cos (2*Real.pi/q)) := by
  have hq : 0 < q := NeZero.pos q
  obtain ⟨h1,h2⟩ := JSS.Constants.killed hq hz (by rw [ZMod.natCast_self,zero_mul])
  have h3 := JSS.Constants.cos_far (by positivity) h1 h2
  have h4 : (ZMod.stdAddChar z : ℂ).re = Real.cos (2*Real.pi*((z.val:ℝ)/q)) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply,show 2*Real.pi*Complex.I*z.val/q =
      ((2*Real.pi*((z.val:ℝ)/q) : ℝ) : ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re]
  rw [h4]
  have e : 2*Real.pi*(1/(q:ℝ)) = 2*Real.pi/q := by ring
  rw [e] at h3
  linarith

/-- Lemma 17.1 for one `l`, given the inequalities between the constants. Here `Ω` is `1/p` and `β` is half of the number in
`decay`. -/
theorem scalar_one [Nonempty ι] (b : ι → ZMod q) (hb : Function.Injective b) (ω : ι → ℝ) (hω0 : ∀ x, 0 < ω x)
    (hω1 : ∀ x, ω x ≤ 1) {α β s₀ R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ' : β = (1-Real.cos (2*Real.pi/q))/(2*Fintype.card ι))
    (hR : 1+((q:ℝ)-1)*Real.exp (-(β*(1/10^6))) = q*R) (hs₀ : (1+√(Fintype.card ι*s₀))^(2*α)*R = 1)
    {l : ℕ} (h1l : 1 ≤ l) (h2 : α/l ≤ 1/2) (h3 : (Fintype.card ι:ℝ)^(α/l/2) ≤ 2)
    (h4 : (∑ x, ω x)^(α/l) ≤ 2) (h5 : (l:ℝ)^(α/l) ≤ 2)
    (h6 : (∑ x, ω x)^α*(1+((q:ℝ)-1)*Real.exp (-(β*s₀*l))) ≤ q) (hs₀' : 0 < s₀)
    (u : ι → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∑ x, u x = 1) :
    ∑ ζ, ‖S b (fun x => ω x^(α/l/2)*u x^(1-α/l/2)) ζ‖^(2*l) ≤ (q:ℝ) := by
  set Ω := ∑ x, ω x
  have hΩ0 : 0 < Ω := sum_pos (fun x _ => hω0 x) univ_nonempty
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : (1:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hl0 : (0:ℝ) < l := by exact_mod_cast h1l
  set r := α/(l:ℝ) with hr
  have hr0 : 0 < r := div_pos hα hl0
  have hrl : r*l = α := div_mul_cancel₀ α hl0.ne'
  have hh : 0 < 1-r/2 := by linarith
  set v : ι → ℝ := fun x => ω x^(r/2/(1-r/2))*u x with hv
  have hv0 (x) : 0 ≤ v x := mul_nonneg (Real.rpow_nonneg (hω0 x).le _) (hu0 x)
  have hvu (x) : v x ≤ u x := mul_le_of_le_one_left (hu0 x) (Real.rpow_le_one (hω0 x).le (hω1 x) (by positivity))
  have hv1 : ∑ x, v x ≤ 1 := (sum_le_sum fun x _ => hvu x).trans_eq hu1
  have hvx (x) : v x ≤ 1 := (single_le_sum (fun x _ => hv0 x) (mem_univ x)).trans hv1
  have hc : (fun x => ω x^(r/2)*u x^(1-r/2)) = fun x => v x^(1-r/2) := by
    funext x
    rw [hv,Real.mul_rpow (Real.rpow_nonneg (hω0 x).le _) (hu0 x),← Real.rpow_mul (hω0 x).le,div_mul_cancel₀ _ hh.ne']
  have hc0 (x) : 0 ≤ v x^(1-r/2) := Real.rpow_nonneg (hv0 x) _
  have hA1 : ∑ x, v x^(1-r/2) ≤ Ω^(r/2) := by
    have h7 := holder_sum univ ω u (fun x _ => (hω0 x).le) (fun x _ => hu0 x) (1-r/2) hh (by linarith)
    rw [hu1,Real.one_rpow,mul_one,sub_sub_cancel] at h7
    rwa [← hc]
  have hA2 : Ω^(r/2) ≤ 2 := by
    have e : (Ω^(r/2))^2 = Ω^r := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hΩ0.le]; congr 1; push_cast; ring
    have h0 : 0 ≤ Ω^(r/2) := Real.rpow_nonneg hΩ0.le _
    nlinarith
  have hA0 : 0 < ∑ x, v x^(1-r/2) := by
    obtain ⟨x,-,hx⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : ι => (0:ℝ)) (g := u) (by simp [hu1])
    exact sum_pos' (fun x _ => hc0 x) ⟨x,mem_univ x,Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (hω0 x) _) hx) _⟩
  rw [hc]
  obtain ⟨y,-,hy⟩ := exists_max_image univ (fun x => v x^(1-r/2)) univ_nonempty
  set s := ∑ x ∈ univ.erase y, v x
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => hv0 x
  by_cases hsmall : l*s ≤ 1/10^6
  · exact case_small b hb v hv0 hv1 l h1l r hr0 h2 h3 h5 y hsmall
  have hbig : 1/10^6 < l*s := not_le.1 hsmall
  have hsc : s ≤ ∑ x ∈ univ.erase y, v x^(1-r/2) := sum_le_sum fun x _ =>
    Real.self_le_rpow_of_le_one (hv0 x) (hvx x) (by linarith)
  have hgap : 0 ≤ 1-Real.cos (2*Real.pi/q) := by linarith [Real.cos_le_one (2*Real.pi/q)]
  have h7 := decay b hb _ hc0 y (fun x => hy x (mem_univ x)) _ hgap gap hA0 (hA1.trans hA2) s hs0 hsc l
  have hβ2 : (1-Real.cos (2*Real.pi/q))/Fintype.card ι = 2*β := by rw [hβ']; field_simp
  rw [hβ2] at h7
  refine h7.trans ?_
  have hE (t : ℝ) (ht : t ≤ β*s*l) :
      1+((q:ℝ)-1)*Real.exp (-(2*β*s*l)) ≤ 1+(q-1)*Real.exp (-t) := by
    have h0 : 0 ≤ β*s*l := by positivity
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (show t ≤ 2*β*s*l by linarith)))
      (by linarith : (0:ℝ) ≤ q-1)
    linarith
  have hE0 (t : ℝ) : 0 ≤ 1+((q:ℝ)-1)*Real.exp t :=
    add_nonneg zero_le_one (mul_nonneg (by linarith) (Real.exp_pos _).le)
  by_cases hs : s₀ ≤ s
  · refine (mul_le_mul ?_ (hE (β*s₀*l) ?_) (hE0 _) (Real.rpow_nonneg hΩ0.le α)).trans h6
    · refine (pow_le_pow_left₀ hA0.le hA1 _).trans_eq ?_
      rw [← Real.rpow_mul_natCast hΩ0.le]
      congr 1
      push_cast
      linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hβ.le) hl0.le
  · refine (mul_le_mul ?_ (hE (β*(1/10^6)) ?_) (hE0 _)
      (Real.rpow_nonneg (by positivity : 0 ≤ 1+√(Fintype.card ι*s₀)) (2*α))).trans ?_
    · have h8 := second_bound v hv0 hv1 r hr0 (by linarith) y s₀ (not_le.1 hs).le
      refine (pow_le_pow_left₀ hA0.le h8 _).trans_eq ?_
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      linarith
    · nlinarith
    · rw [hR]
      nlinarith

/-- The sum over the `q`th roots of unity. -/
theorem sum_roots (b : ι → ZMod q) (c : ι → ℝ) (m : ℕ) :
    ∑ ζ ∈ Polynomial.nthRootsFinset q (1:ℂ), ‖∑ x, (c x:ℂ)*ζ^(b x).val‖^m = ∑ ζ : ZMod q, ‖S b c ζ‖^m := by
  have hq : 0 < q := NeZero.pos q
  have hi : Function.Injective (fun z : ZMod q => (ZMod.stdAddChar z : ℂ)) := ZMod.injective_stdAddChar
  have himg : univ.image (fun z : ZMod q => (ZMod.stdAddChar z : ℂ)) = Polynomial.nthRootsFinset q (1:ℂ) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset hq,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
        AddChar.map_zero_eq_one]
    · rw [card_image_of_injective _ hi,card_univ,ZMod.card,
        (Complex.isPrimitiveRoot_exp q hq.ne').card_nthRootsFinset]
  rw [← himg,sum_image fun _ _ _ _ h => hi h]
  apply sum_congr rfl; intro ζ _
  congr 2
  apply sum_congr rfl; intro x _
  congr 1
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

end JSS.ScalarText
