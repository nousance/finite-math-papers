module

public import Review.SymmSharpProof.Contraction

@[expose] public section

/-! # Concentrating the residual rank on few input positions

After deleting a small set of input positions, the remaining rank
satisfies the deletion hypothesis of `weighted_atom`. On a fixed fibre
of the deleted positions, each independent output column needs at
most two bits to specify its residual. This gives the factor 4^r.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix Module FiniteMath.SymmCount FiniteMath.SymmName FiniteMath.SymmBlock
open scoped Classical

variable {d n m h : ℕ} {p μ : ℝ} {B J : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ}
    {X : Finset (Cube d)} {Y : Cube d → Cube n}

theorem signed_support (hJ : IsSigned J) (L : Finset (Fin n)) :
    ∃ K : Finset (Fin d), K.card ≤ L.card ∧ ∀ j ∈ L, ∀ i ∉ K, J i j = 0 := by
  let support := fun j => univ.filter fun i => J i j ≠ 0
  refine ⟨L.biUnion support,card_biUnion_le.trans ?_,fun j hj i hi => ?_⟩
  · have h : ∀ j, (support j).card ≤ 1 := fun j => card_le_one.2 fun i hi i' hi' =>
      hJ.2 i i' j (mem_filter.1 hi).2 (mem_filter.1 hi').2
    simpa using sum_le_sum (s := L) fun j _ => h j
  · by_contra he
    exact hi (mem_biUnion.2 ⟨j,hj,mem_filter.2 ⟨mem_univ _,he⟩⟩)

theorem agree_on_support {K : Finset (Fin d)} {L : Finset (Fin n)}
    (supp : ∀ j ∈ L, ∀ i ∉ K, J i j = 0) {x y : Fin d → ℚ}
    (eq : ∀ i ∈ K, x i = y i) (j : Fin n) (hj : j ∈ L) : (x ᵥ* J) j = (y ᵥ* J) j := by
  rw [vecMul_apply,vecMul_apply]; unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ K
  · rw [eq i hi]
  · simp [Matrix.col,supp j hj i hi]

def rowList (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) (i : A) := B i

def rows (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) :=
  Submodule.span ℚ (Set.range (rowList B A))

def robust (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) (h : ℕ) : Prop :=
  ∀ E : Finset A, 2*h * vrank (rowList B A) univ ≤ 2*h * vrank (rowList B A) Eᶜ + E.card

theorem vrank_rows (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) :
    vrank (rowList B A) univ = finrank ℚ (rows B A) := by
  have eq : rowList B A '' ((univ : Finset A) : Set A) = Set.range (rowList B A) := by
    ext x; exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,mem_univ _,h⟩⟩
  rw [vrank,rows,eq]

theorem rows_val (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) :
    rows B A = Submodule.span ℚ (B.row '' (A : Set (Fin d))) := by
  have eq : Set.range (rowList B A) = B.row '' (A : Set (Fin d)) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨i,i.2,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  rw [rows,eq]

theorem delete_rows (B : Matrix (Fin d) (Fin n) ℚ) (h : ℕ) :
    ∃ A : Finset (Fin d), Aᶜ.card ≤ 2*h*B.rank ∧ robust B A h := by
  let cost := fun A : Finset (Fin d) => Aᶜ.card + 2*h*finrank ℚ (rows B A)
  obtain ⟨A,-,best⟩ := exists_min_image univ cost univ_nonempty
  have ub := best univ (mem_univ _)
  have r : finrank ℚ (rows B univ) = B.rank := by
    rw [rows_val, coe_univ, Set.image_univ, finrank_span_range_row]
  simp only [cost,r,compl_univ,card_empty,zero_add] at ub
  refine ⟨A,by omega,fun E => ?_⟩
  let A' := Eᶜ.image (fun i : A => i.1)
  have eq : vrank (rowList B A) Eᶜ = finrank ℚ (rows B A') := by
    rw [rows_val, vrank]
    unfold A'
    rw [coe_image,Set.image_image]
    rfl
  have c : A'.card + E.card = A.card := by
    unfold A'
    rw [card_image_of_injective _ Subtype.val_injective, add_comm, card_add_card_compl,Fintype.card_coe]
  have le := best A' (mem_univ _)
  unfold cost at le
  rw [vrank_rows,eq]
  have ca := card_add_card_compl A
  have ca' := card_add_card_compl A'
  omega

def partialSum (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) (x : Cube d) :=
  ∑ i : A, if x i then B i else 0

theorem partial_mem (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) (x : Cube d) :
    partialSum B A x ∈ rows B A := by
  refine Submodule.sum_mem _ fun i _ => ?_
  split
  · exact Submodule.subset_span ⟨i,rfl⟩
  · exact zero_mem _

theorem partial_add (B : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)) (x : Cube d) :
    partialSum B A x + partialSum B Aᶜ x = value x ᵥ* B := by
  have eq : ∀ T : Finset (Fin d), partialSum B T x = ∑ i ∈ T, value x i • B i := by
    intro T
    rw [sum_subtype T (p := (· ∈ T)) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun i _ => by simp [value,ite_smul]
  rw [eq,eq,sum_add_sum_compl,vecMul_eq_sum]

theorem compressed_mass (p0 : 0 < p) (p1 : p < 1) (g : HeavyGraph p m B b X Y)
    (Jsign : IsSigned J) (A : Finset (Fin d)) (h0 : 0 < h) (μ0 : 0 < μ)
    (mom : SmallMoment p μ h) (rob : robust (B-J) A h) :
    mass (prob p) X ≤ (4*μ)^finrank ℚ (rows (B-J) A) := by
  let R := B-J
  let a := finrank ℚ (rows R A)
  obtain ⟨L,la,inj⟩ := FiniteMath.SymmBias.coord_select (rows R A)
  obtain ⟨K,kl,supp⟩ := signed_support Jsign L
  let key : Cube d → ((K → Bool) × (L → Bool)) := fun x => (fun i => x i, fun j => Y x j)
  have card : (Fintype.card ((K → Bool) × (L → Bool)):ℝ) ≤ 4^a := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe,Fintype.card_coe,← pow_add]
    have e : 2^(K.card+L.card) ≤ 4^a := by
      rw [show 4 = 2^2 by rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by change L.card ≤ a at la; omega)
    exact_mod_cast e
  let e := Equiv.sumCompl (fun i : Fin d => i ∈ A)
  refine condition p0 p1 e X (by positivity) ?_
  intro y _ _ _
  let fibre := X.filter fun x => ∀ i, x (e (Sum.inr i)) = y i
  let part := fun x : Cube d => fun i : A => x i
  let sets := fun z => (fibre.filter fun x => key x = z).image part
  refine ⟨fibre.image part,?_, fun z hz hy => mem_image_of_mem _ (mem_filter.2 ⟨hz,hy⟩)⟩
  have cov : ∀ x ∈ fibre.image part, ∃ z ∈ univ, x ∈ sets z := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hx
    exact ⟨key w,mem_univ _,mem_image_of_mem _ (mem_filter.2 ⟨hw,rfl⟩)⟩
  have each : ∀ z, mass (prob p) (sets z) ≤ μ^a := by
    intro z
    rcases (sets z).eq_empty_or_nonempty with zero | ⟨x,hx⟩
    · rw [zero,mass,sum_empty]; positivity
    obtain ⟨x,hx',rfl⟩ := mem_image.1 hx
    obtain ⟨xf,xk⟩ := mem_filter.1 hx'
    obtain ⟨xX,xy⟩ := mem_filter.1 xf
    have atom := weighted_atom p0 p1 μ0 (rowList R A) h h0 mom rob (partialSum R A x)
    rw [vrank_rows] at atom
    refine le_trans (mass_mono (prob_nonneg p0 p1) ?_) atom
    intro w hw
    obtain ⟨w,hw',rfl⟩ := mem_image.1 hw
    obtain ⟨wf,wk⟩ := mem_filter.1 hw'
    obtain ⟨wX,wy⟩ := mem_filter.1 wf
    have eq := wk.trans xk.symm
    have input : ∀ i ∈ K, value w i = value x i := fun i hi => by
      have u : w i = x i := congrFun (congrArg Prod.fst eq) ⟨i,hi⟩
      simp [value,u]
    have outside : partialSum R Aᶜ w = partialSum R Aᶜ x := by
      refine sum_congr rfl fun i _ => ?_
      have u : w i = x i := (wy ⟨i.1,mem_compl.1 i.2⟩).trans (xy ⟨i.1,mem_compl.1 i.2⟩).symm
      rw [u]
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change partialSum R A w = partialSum R A x
    refine sub_eq_zero.1 (inj _ ((rows R A).sub_mem (partial_mem R A w) (partial_mem R A x)) ?_)
    intro j hj
    have u : Y w j = Y x j := congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
    have out : (value w ᵥ* B) j = (value x ᵥ* B) j := by
      have t : value (Y w) j = value (Y x) j := by simp [value,u]
      rw [g.1 w wX,g.1 x xX,Pi.add_apply,Pi.add_apply] at t
      exact add_right_cancel t
    have e₁ := congrFun (partial_add R A w) j
    have e₂ := congrFun (partial_add R A x) j
    rw [outside,Pi.add_apply,show R = B-J from rfl,vecMul_sub,Pi.sub_apply,out,
      agree_on_support supp input _ hj] at e₁
    rw [Pi.add_apply,show R = B-J from rfl,vecMul_sub,Pi.sub_apply] at e₂
    exact sub_eq_zero.2 (add_right_cancel (e₁.trans e₂.symm))
  refine (sum_cover _ _ _ _ (prob_nonneg p0 p1) cov).trans
    ((sum_le_sum (fun z _ => each z)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right card (by positivity)

/-- A fixed deletion coefficient and a residual rank at most m/1200. -/
theorem compress (p0 : 0 < p) (p1 : p < 1) :
    ∃ K : ℕ, ∀ {d n m : ℕ} {B : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ}
        {X : Finset (Cube d)} {Y : Cube d → Cube n}, HeavyGraph p m B b X Y →
      ∃ (J : Matrix (Fin d) (Fin n) ℚ) (A : Finset (Fin d)),
        IsSigned J ∧ Aᶜ.card ≤ K*m ∧ 1200 * finrank ℚ (rows (B-J) A) ≤ m := by
  have q0 := q_pos p0
  let μ := q p ^ 1200 / 4
  have μ0 : 0 < μ := by unfold μ; positivity
  obtain ⟨h,h0,mom⟩ := small_moment p0 p1 μ0
  obtain ⟨K,aff⟩ := signed_approx p0 p1
  refine ⟨2*h*K,fun {d n m B b X Y} g => ?_⟩
  obtain ⟨J,sgn,r⟩ := aff g
  obtain ⟨A,a,rob⟩ := delete_rows (B-J) h
  refine ⟨J,A,sgn,a.trans (by rw [Nat.mul_assoc (2*h) K m]; exact Nat.mul_le_mul_left _ r),?_⟩
  have compare := (graph_weight p0 p1 g).trans (compressed_mass p0 p1 g sgn A h0 μ0 mom rob)
  rw [show 4*μ = q p ^ 1200 by unfold μ; ring, ← pow_mul] at compare
  by_contra! e
  exact (not_lt.2 compare) (pow_lt_pow_right_of_lt_one₀ q0 (q_lt p0 p1) e)

end FiniteMath.SymmWeight.Sharp
