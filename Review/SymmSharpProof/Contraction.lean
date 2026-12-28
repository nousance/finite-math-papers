module

public import Review.SymmSharpProof.Atom
public import Review.SymmBlockProof.Signed
public import Review.SymmBiasProof.Law

@[expose] public section

/-! # An affine map on a heavy set of inputs

The fair case uses the existing signed-coordinate approximation.
With unequal bias the rank itself is bounded by a constant times the
deficiency. Each atom is small, and the sum of squared output weights
is bounded by projection on independent coordinates.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix Module FiniteMath.SymmCount FiniteMath.SymmBias
open scoped Classical

variable {d n m : ℕ} {p : ℝ} {B : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ}
    {X : Finset (Cube d)} {Y : Cube d → Cube n}

def q (p : ℝ) := max p (1-p)

theorem q_pos (p0 : 0 < p) : 0 < q p := lt_max_of_lt_left p0

theorem q_lt (p0 : 0 < p) (p1 : p < 1) : q p < 1 := max_lt p1 (by linarith)

/-- Per-entry weight when the larger Bernoulli atom is normalised to one. -/
def tilted (p : ℝ) (x : Bool) := coin p x / q p

theorem tilted_eq (p : ℝ) (x : Bool) : tilted p x = coin p x / q p := rfl

theorem tilt_grid (p0 : 0 < p) (p1 : p < 1) :
    IsGrid (1/q p) (fun _ : Fin n => tilted p) := by
  have q0 := q_pos p0
  refine ⟨fun _ x => div_nonneg (coin_nonneg p0 p1 x) q0.le, fun _ x => ?_, fun _ => ?_⟩
  · rw [tilted_eq,div_le_one q0]
    cases x
    · exact le_max_right _ _
    · exact le_max_left _ _
  · rw [tilted_eq,tilted_eq,← add_div]
    simp [coin]

def outWeight (p : ℝ) (y : Cube n) := wgt (fun _ => tilted p) y

def HeavyGraph (p : ℝ) (m : ℕ) (B : Matrix (Fin d) (Fin n) ℚ) (b : Fin n → ℚ)
    (X : Finset (Cube d)) (Y : Cube d → Cube n) : Prop :=
  (∀ x ∈ X, value (Y x) = value x ᵥ* B + b) ∧
    q p ^ m ≤ ∑ x ∈ X, prob p x * outWeight p (Y x)

theorem graph_weight (p0 : 0 < p) (p1 : p < 1) (g : HeavyGraph p m B b X Y) :
    q p ^ m ≤ mass (prob p) X := by
  refine g.2.trans (sum_le_sum fun x _ =>
    mul_le_of_le_one_right (prob_nonneg p0 p1 _) ((tilt_grid p0 p1).wgt_le_one _))

theorem graph_atom (p0 : 0 < p) (p1 : p < 1) (g : HeavyGraph p m B b X Y) (y : Cube n) :
    mass (prob p) (X.filter fun x => Y x = y) ≤ q p ^ B.rank := by
  let K := LinearMap.ker Bᵀ.mulVecLin
  obtain ⟨J,hJ,key⟩ := coord_select K
  let test := fun x => x ∈ X ∧ Y x = y
  let bit := fun _ : Fin d => fun x : Bool => if x then (1:ℚ) else 0
  have q0 := q_pos p0
  have h := determined_le (w := fun _ : Fin d => coin p) (q := q p)
    (fun _ => coin_nonneg p0 p1) (fun _ => by simp [coin]) bit J (by
      intro i _ z
      by_cases h : z = 1
      · subst z; simp [ind,bit,coin,q]
      by_cases z0 : z = 0
      · subst z; simp [ind,bit,coin]; unfold q; linarith [le_max_right p (1-p)]
      · simp [ind,bit,coin,Ne.symm h,Ne.symm z0,q0.le]) test (by
      intro x z hx hz eq i _
      have e : value x - value z ∈ K := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.sub_vecMul,
          sub_eq_zero]
        apply add_right_cancel (b := b)
        rw [← g.1 x hx.1,← g.1 z hz.1,hx.2,hz.2]
      have h0 := key _ e (by intro j hj; simp [value,eq _ hj])
      exact sub_eq_zero.mp (congrFun h0 i))
  have r := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_fin_fun] at r
  have r' : B.rank ≤ Fintype.card (Fin d) - J.card := by
    rw [Fintype.card_fin]
    unfold K at hJ; omega
  refine le_trans ?_ (h.trans (pow_le_pow_of_le_one q0.le (q_lt p0 p1).le r'))
  simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter]
  have eq : univ.filter test = X.filter fun x => Y x = y := by ext; simp [test]
  rw [eq]
  exact le_rfl

def sqCost (p : ℝ) := tilted p true ^ 2 + tilted p false ^ 2

theorem sqCost_one (p0 : 0 < p) : 1 ≤ sqCost p := by
  unfold sqCost
  rw [tilted_eq,tilted_eq]
  have q0 := q_pos p0
  rcases le_total p (1-p) with h | h
  · have e : coin p false = q p := (max_eq_right h).symm
    rw [e, div_self q0.ne', one_pow]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have e : coin p true = q p := (max_eq_left h).symm
    rw [e, div_self q0.ne', one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem sq_cost_lt (p0 : 0 < p) (p1 : p < 1) (ne : p ≠ 1/2) :
    q p * sqCost p < 1 := by
  have q0 := q_pos p0
  have e : q p * sqCost p = (p^2+(1-p)^2)/q p := by
    rw [sqCost,tilted_eq,tilted_eq]
    simp only [coin,ite_true,Bool.false_eq_true,ite_false]
    field_simp
  rw [e,div_lt_one q0,q]
  rcases lt_or_gt_of_ne ne with h | h
  · exact lt_max_of_lt_right (by nlinarith)
  · exact lt_max_of_lt_left (by nlinarith)

theorem output_square (p0 : 0 < p) (p1 : p < 1) (g : HeavyGraph p m B b X Y) :
    ∑ y ∈ X.image Y, outWeight p y ^ 2 ≤ sqCost p ^ B.rank := by
  let W := LinearMap.range Bᵀ.mulVecLin
  have r : finrank ℚ W = B.rank := by
    rw [show W = LinearMap.range Bᵀ.mulVecLin from rfl,finrank_range_mulVecLin,rank_transpose]
  have gr := tilt_grid (n := n) p0 p1
  have sgrid : IsGrid (sqCost p) (fun _ : Fin n => fun x => tilted p x^2) :=
    ⟨fun _ _ => sq_nonneg _, fun i x => pow_le_one₀ (gr.nonneg i x) (gr.le_one i x), fun _ => le_rfl⟩
  rw [← r]
  refine affine_mass (sqCost_one p0) W (X.image Y) value ?_ (fun x _ => value_mem x) ?_ sgrid
    (fun y => outWeight p y^2) ?_
  · intro x _ y _ eq
    funext i
    have h := congrFun eq i
    unfold value at h
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := mem_image.1 hx
    obtain ⟨y',hy',rfl⟩ := mem_image.1 hy
    exact ⟨value x' - value y', by rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.sub_vecMul,
      g.1 _ hx', g.1 _ hy', add_sub_add_right_eq_sub]⟩
  · intro y _
    unfold outWeight wgt
    rw [← prod_pow]
    exact le_of_eq (prod_congr rfl fun i _ => by cases h : y i <;> simp [bitOf,value,h])

theorem graph_contraction (p0 : 0 < p) (p1 : p < 1) (g : HeavyGraph p m B b X Y) :
    (q p ^ 2)^m ≤ (q p * sqCost p)^B.rank := by
  have q0 := q_pos p0
  have E : (q p ^ m)^2 ≤ ∑ x ∈ X, prob p x * outWeight p (Y x) ^ 2 := by
    have upper : ∑ x ∈ X, prob p x ≤ 1 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => prob_nonneg p0 p1 x)).trans ?_
      convert (sum_prob (ι := Fin d) p).le
    have step : ∀ x ∈ X, 2*(q p^m)*(prob p x * outWeight p (Y x)) ≤
        prob p x * outWeight p (Y x)^2 + (q p^m)^2 * prob p x := by
      intro x _
      linarith only [mul_nonneg (prob_nonneg p0 p1 x) (sq_nonneg (outWeight p (Y x)-q p^m))]
    have s := sum_le_sum step
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at s
    linarith only [s, mul_le_mul_of_nonneg_left upper (sq_nonneg (q p^m)),
      mul_le_mul_of_nonneg_left g.2 (pow_nonneg q0.le m)]
  rw [pow_right_comm, mul_pow]
  refine E.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (output_square p0 p1 g) (by positivity)))
  rw [← sum_fiberwise_of_maps_to (g := Y) (t := X.image Y) (fun x hx => mem_image_of_mem _ hx),
    mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (graph_atom p0 p1 g y) (sq_nonneg _))
  unfold mass
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2])

theorem signed_approx (p0 : 0 < p) (p1 : p < 1) :
    ∃ K : ℕ, ∀ {d n m : ℕ} {B : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ}
        {X : Finset (Cube d)} {Y : Cube d → Cube n}, HeavyGraph p m B b X Y →
      ∃ J : Matrix (Fin d) (Fin n) ℚ, FiniteMath.SymmBlock.IsSigned J ∧ (B-J).rank ≤ K*m := by
  by_cases eq : p = 1/2
  · subst p
    refine ⟨46,fun {d n m B b X Y} g => ?_⟩
    have h := graph_weight p0 p1 g
    have e : ∀ x : Cube d, prob (1/2) x = ((1:ℝ)/2)^d := by
      intro x
      have c : ∀ i, coin (1/2) (x i) = 1/2 := fun i => by cases x i <;> norm_num [coin]
      simp only [prob,c,prod_const,card_univ,Fintype.card_fin]
    unfold mass at h
    rw [sum_congr rfl (fun x _ => e x),sum_const,nsmul_eq_mul,
      show q (1/2) = 1/2 by norm_num [q],div_pow,div_pow,one_pow,one_pow] at h
    have sz : (2:ℝ)^((d:ℝ) - m) ≤ X.card := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
      field_simp at h ⊢
      linarith
    have sub : X ⊆ FiniteMath.SymmBlock.good B b := by
      intro x hx
      refine mem_filter.2 ⟨mem_univ _,fun j => ?_⟩
      change (value x ᵥ* B + b) j = 0 ∨ (value x ᵥ* B + b) j = 1
      rw [← g.1 x hx]
      exact value_mem _ _
    obtain ⟨J,j,r⟩ := FiniteMath.SymmBlock.affine_map (by positivity : 0 ≤ (m:ℝ)) B b
      (sz.trans (Nat.cast_le.2 (card_le_card sub)))
    exact ⟨J,j,by exact_mod_cast r⟩
  · have q0 := q_pos p0
    have a0 : 0 < q p * sqCost p := mul_pos q0 (lt_of_lt_of_le zero_lt_one (sqCost_one p0))
    have a1 := sq_cost_lt p0 p1 eq
    obtain ⟨K,k⟩ := exists_pow_lt_of_lt_one (show 0 < q p^2 by positivity) a1
    refine ⟨K,fun {d n m B b X Y} g => ⟨0,⟨by simp,by simp⟩,?_⟩⟩
    rw [sub_zero]
    by_contra! h
    have u := pow_lt_pow_right_of_lt_one₀ a0 a1 h
    rw [pow_mul] at u
    exact (not_lt.2 (graph_contraction p0 p1 g)) (u.trans_le (pow_le_pow_left₀ (by positivity) k.le m))

end FiniteMath.SymmWeight.Sharp
