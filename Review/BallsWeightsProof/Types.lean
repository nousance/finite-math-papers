module

public import Review.BallsSignsProof.Bridge
public import Review.BinaryProductProof.MoreZero
public import Review.BallsRectangleProof.Rect

@[expose] public section

/-! Binary tables of rank at most r with the largest product of numbers of types. -/

noncomputable section
namespace BallsWeights
open Finset Matrix
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r : ℕ}

/-- The two sizes at equality, and the zero types. -/
theorem sizes {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bin : ∀ i j, M i j = 0 ∨ M i j = 1) (rows : Function.Injective M) (cols : Function.Injective Mᵀ)
    (rank : M.rank ≤ r) (full : Fintype.card I * Fintype.card J = (r + 1) * 2 ^ r) :
    (∃ i, M i = 0) ∧ (∃ j, Mᵀ j = 0) ∧
      ((Fintype.card I = 2 ^ r ∧ Fintype.card J = r + 1) ∨ (Fintype.card I = r + 1 ∧ Fintype.card J = 2 ^ r)) := by
  have pos : 0 < (r + 1) * 2 ^ r := by positivity
  have grow : ∀ {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → Function.Injective M → Function.Injective Mᵀ → M.rank ≤ r →
      Fintype.card I * Fintype.card J = (r + 1) * 2 ^ r → ∃ i, M i = 0 := by
    intro I J _ _ M bin rows cols rank full
    by_contra z
    have h := BallsSigns.table (I := Option I) (fun o j => o.elim 0 (fun i => M i j)) (J := J) (u := r) ?_ ?_ ?_ ?_
    · rw [Fintype.card_option, add_mul, full] at h
      have : 0 < Fintype.card J := by
        rcases Nat.eq_zero_or_pos (Fintype.card J) with e | e
        · rw [e] at full; omega
        · exact e
      omega
    · rintro (_ | i) j
      · exact .inl rfl
      · exact bin i j
    · rintro (_ | i) (_ | i') h
      · rfl
      · exact (z ⟨i', h.symm⟩).elim
      · exact (z ⟨i, h⟩).elim
      · exact congrArg some (rows h)
    · intro j j' h
      apply cols; funext i; exact congrFun h (some i)
    · have e : (fun (o : Option I) j => o.elim 0 (fun i => M i j) : Matrix (Option I) J ℝ) =
          (Matrix.of fun (o : Option I) (i : I) => if o = some i then (1 : ℝ) else 0) * M := by
        ext o j
        rw [Matrix.mul_apply]
        rcases o with _ | i <;> simp [Finset.sum_ite_eq]
      rw [e]; exact (rank_mul_le_right _ _).trans rank
  obtain ⟨i₀, hi⟩ := grow M bin rows cols rank full
  obtain ⟨j₀, hj⟩ := grow Mᵀ (fun j i => bin i j) cols rows (by rwa [rank_transpose]) (by rw [mul_comm]; exact full)
  refine ⟨⟨i₀, hi⟩, ⟨j₀, hj⟩, ?_⟩
  have rk : (Matrix.of fun a b => 1 - 2 * M a b).rank ≤ r + 1 := by
    have e : (Matrix.of fun a b => 1 - 2 * M a b) =
        Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) + M * (-2 : ℝ) • (1 : Matrix J J ℝ) := by
      ext a b; simp [Matrix.vecMulVec_apply]; try ring
    rw [e]
    refine (BallsSigns.add_rank _ _).trans ?_
    have h1 := Matrix.rank_vecMulVec_le (fun _ : I => (1 : ℝ)) (fun _ : J => (1 : ℝ))
    have h2 := rank_mul_le_left M ((-2 : ℝ) • (1 : Matrix J J ℝ))
    omega
  have key := SignProjection.Model.zero_sizes (s := r + 1) (Matrix.of fun a b => 1 - 2 * M a b)
    (fun a b => by rcases bin a b with h | h <;> simp [h, SignProjection.IsSign]; norm_num) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by omega) rk
  · exact key.mp (by simpa using full)
  · intro a a' h
    apply rows; funext b
    have := h b; simp at this; linarith
  · intro a a' h
    have := h j₀
    have p := congrFun hj a; have q := congrFun hj a'
    simp only [Matrix.transpose_apply, Pi.zero_apply] at p q
    simp [Matrix.row, p, q] at this; norm_num at this
  · intro b b' h
    apply cols; funext a
    have := h a; simp at this; simp only [Matrix.transpose_apply]; linarith
  · intro b b' h
    have := h i₀
    simp [Matrix.col, hi] at this; norm_num at this

theorem mem_Q (x : Fin r → ℕ) : x ∈ Q r ↔ ∀ a, x a = 0 ∨ x a = 1 := by simp [Q, Fintype.mem_piFinset]
theorem mem_A (x : Fin r → ℕ) : x ∈ A r ↔ x = 0 ∨ ∃ a, x = Pi.single a 1 := by simp [A, eq_comm]

/-- The rows realize every word against the nonzero columns. -/
theorem names {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bin : ∀ i j, M i j = 0 ∨ M i j = 1) (rows : Function.Injective M) (zero : ∃ j, Mᵀ j = 0)
    (cI : Fintype.card I = 2 ^ r) (cJ : Fintype.card J = r + 1) :
    ∃ (x : I → Fin r → ℕ) (y : J → Fin r → ℕ), (∀ i, x i ∈ Q r) ∧ (∀ j, y j ∈ A r) ∧
      (∀ v ∈ Q r, ∃ i, x i = v) ∧ (∀ v ∈ A r, ∃ j, y j = v) ∧ ∀ i j, M i j = (x i ⬝ᵥ y j : ℕ) := by
  obtain ⟨j₀, hj⟩ := zero
  have c : Fintype.card {j // j ≠ j₀} = Fintype.card (Fin r) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, cJ, Fintype.card_fin]; rfl
  let e := Fintype.equivOfCardEq c
  let x : I → Fin r → ℕ := fun i a => if M i (e.symm a).1 = 0 then 0 else 1
  let y : J → Fin r → ℕ := fun j => if h : j = j₀ then 0 else Pi.single (e ⟨j, h⟩) 1
  have hx : ∀ i, x i ∈ Q r := fun i => (mem_Q _).mpr fun a => by simp only [x]; split_ifs <;> simp
  have hy : ∀ j, y j ∈ A r := fun j => (mem_A _).mpr (by
    simp only [y]; split_ifs with h
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩)
  have val : ∀ i j, M i j = (x i ⬝ᵥ y j : ℕ) := by
    intro i j
    simp only [y]; split_ifs with h
    · subst h; rw [dotProduct_zero]; simpa using congrFun hj i
    · rw [dotProduct_single, mul_one]
      simp only [x, Equiv.symm_apply_apply]
      rcases bin i j with h | h <;> simp [h]
  have inj : Function.Injective x := by
    intro i i' h; apply rows; funext j; rw [val i j, val i' j, h]
  have im : univ.image x = Q r := eq_of_subset_of_card_le
    (fun v hv => by obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hx i)
    (by rw [card_image_of_injective _ inj, card_univ, cI, card_Q])
  refine ⟨x, y, hx, hy, fun v hv => ?_, fun v hv => ?_, val⟩
  · rw [← im] at hv; obtain ⟨i, -, h⟩ := mem_image.mp hv; exact ⟨i, h⟩
  · rcases (mem_A v).mp hv with rfl | ⟨a, rfl⟩
    · exact ⟨j₀, by simp [y]⟩
    · exact ⟨(e.symm a).1, by simp [y, (e.symm a).2]⟩

/-- A square of bits is small or has names. -/
theorem split {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (bin : ∀ i j, Z i j = 0 ∨ Z i j = 1) (rank : Z.rank ≤ r) :
    #(univ.image Z) * #(univ.image Zᵀ) < (r + 1) * 2 ^ r ∨
    (∃ x y : Fin n → Fin r → ℕ, (∀ i, x i ∈ Q r) ∧ (∀ j, y j ∈ A r) ∧
      (∀ v ∈ Q r, ∃ i, x i = v) ∧ (∀ v ∈ A r, ∃ j, y j = v) ∧ ∀ i j, Z i j = (x i ⬝ᵥ y j : ℕ)) ∨
    (∃ x y : Fin n → Fin r → ℕ, (∀ i, x i ∈ A r) ∧ (∀ j, y j ∈ Q r) ∧
      (∀ v ∈ A r, ∃ i, x i = v) ∧ (∀ v ∈ Q r, ∃ j, y j = v) ∧ ∀ i j, Z i j = (x i ⬝ᵥ y j : ℕ)) := by
  choose p hp using fun v : univ.image Z => mem_image.mp v.2
  choose q hq using fun v : univ.image Zᵀ => mem_image.mp v.2
  let M : Matrix (univ.image Z) (univ.image Zᵀ) ℝ := Z.submatrix p q
  let f : Fin n → univ.image Z := fun i => ⟨Z i, mem_image_of_mem _ (mem_univ i)⟩
  let g : Fin n → univ.image Zᵀ := fun j => ⟨Zᵀ j, mem_image_of_mem _ (mem_univ j)⟩
  have hf : ∀ i, Z (p (f i)) = Z i := fun i => (hp (f i)).2
  have hg : ∀ j, Zᵀ (q (g j)) = Zᵀ j := fun j => (hq (g j)).2
  have eR : ∀ v j, M v (g j) = Z (p v) j := fun v j => congrFun (hg j) (p v)
  have eC : ∀ i w, M (f i) w = Z i (q w) := fun i w => congrFun (hf i) (q w)
  have eM : ∀ i j, M (f i) (g j) = Z i j := fun i j => by rw [eC]; exact congrFun (hg j) i
  have rows : Function.Injective M := by
    intro v v' h
    apply Subtype.ext; rw [← (hp v).2, ← (hp v').2]; funext j
    rw [← eR, ← eR, h]
  have cols : Function.Injective Mᵀ := by
    intro v v' h
    apply Subtype.ext; rw [← (hq v).2, ← (hq v').2]; funext i
    have := congrFun h (f i)
    simp only [transpose_apply] at this ⊢
    rwa [eC, eC] at this
  have rk : M.rank ≤ r := (rank_submatrix_le _ _ _).trans rank
  have binM : ∀ i j, M i j = 0 ∨ M i j = 1 := fun i j => bin _ _
  have bd := BallsSigns.table M binM rows cols rk
  rcases Nat.lt_or_ge (#(univ.image Z) * #(univ.image Zᵀ)) ((r + 1) * 2 ^ r) with lt | ge
  · exact .inl lt
  right
  simp only [Fintype.card_coe] at bd
  have full := le_antisymm bd ge
  obtain ⟨zr, zc, sz⟩ := sizes M binM rows cols rk (by simpa only [Fintype.card_coe] using full)
  have surjf : Function.Surjective f := fun v => by
    obtain ⟨i, -, h⟩ := mem_image.mp v.2; exact ⟨i, Subtype.ext h⟩
  have surjg : Function.Surjective g := fun v => by
    obtain ⟨i, -, h⟩ := mem_image.mp v.2; exact ⟨i, Subtype.ext h⟩
  rcases sz with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · left
    obtain ⟨x, y, hx, hy, sx, sy, v⟩ := names M binM rows zc c1 c2
    refine ⟨x ∘ f, y ∘ g, fun i => hx _, fun j => hy _, fun w hw => ?_, fun w hw => ?_, fun i j => ?_⟩
    · obtain ⟨u, hu⟩ := sx w hw; obtain ⟨i, rfl⟩ := surjf u; exact ⟨i, hu⟩
    · obtain ⟨u, hu⟩ := sy w hw; obtain ⟨i, rfl⟩ := surjg u; exact ⟨i, hu⟩
    · rw [← eM, v]; rfl
  · right
    obtain ⟨y, x, hy, hx, sy, sx, v⟩ := names Mᵀ (fun j i => binM i j) cols zr c2 c1
    refine ⟨x ∘ f, y ∘ g, fun i => hx _, fun j => hy _, fun w hw => ?_, fun w hw => ?_, fun i j => ?_⟩
    · obtain ⟨u, hu⟩ := sx w hw; obtain ⟨i, rfl⟩ := surjf u; exact ⟨i, hu⟩
    · obtain ⟨u, hu⟩ := sy w hw; obtain ⟨i, rfl⟩ := surjg u; exact ⟨i, hu⟩
    · rw [← eM]; have := v (g j) (f i); rw [transpose_apply] at this; rw [this, dotProduct_comm]; rfl

/-- The number of tables of bits with few types. -/
theorem few (n K : ℕ) (hK : 1 ≤ K) : #{Z : Fin n → Fin n → Bool | #(univ.image Z) * #(univ.image fun j i => Z i j) < K} ≤
    K ^ 2 * 2 ^ (K ^ 2) * (K - 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : #{Z : Fin 0 → Fin 0 → Bool | #(univ.image Z) * #(univ.image fun j i => Z i j) < K} ≤ 1 :=
      (card_le_univ _).trans (by simp)
    refine this.trans ?_
    rw [pow_zero, mul_one]; exact Nat.mul_pos (by positivity) (by positivity)
  let R : Finset (Fin K × Fin K) := {p | (p.1 : ℕ) * p.2 < K}
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have cover : ({Z : Fin n → Fin n → Bool | #(univ.image Z) * #(univ.image fun j i => Z i j) < K} : Finset _) ⊆
      R.biUnion fun p => univ.image fun q : (Fin n → Fin p.1) × (Fin n → Fin p.2) × (Fin p.1 → Fin p.2 → Bool) =>
        fun i j => q.2.2 (q.1 i) (q.2.1 j) := by
    intro Z hZ
    have h := (mem_filter.mp hZ).2
    set C : Fin n → Fin n → Bool := fun j i => Z i j
    have p1 : 0 < #(univ.image Z) := card_pos.mpr (univ_nonempty.image _)
    have p2 : 0 < #(univ.image C) := card_pos.mpr (univ_nonempty.image _)
    have l1 : #(univ.image Z) < K := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ p2) h
    have l2 : #(univ.image C) < K := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ p1) h
    refine mem_biUnion.mpr ⟨(⟨_, l1⟩, ⟨_, l2⟩), mem_filter.mpr ⟨mem_univ _, h⟩, mem_image.mpr ?_⟩
    let e1 := (univ.image Z).equivFin
    let e2 := (univ.image C).equivFin
    choose p hp using fun v : univ.image Z => mem_image.mp v.2
    choose q hq using fun v : univ.image C => mem_image.mp v.2
    refine ⟨(fun i => e1 ⟨Z i, mem_image_of_mem _ (mem_univ i)⟩, fun j => e2 ⟨C j, mem_image_of_mem _ (mem_univ j)⟩,
      fun a b => Z (p (e1.symm a)) (q (e2.symm b))), mem_univ _, ?_⟩
    funext i j
    simp only [Equiv.symm_apply_apply]
    rw [(hp _).2]
    exact congrFun (hq ⟨C j, _⟩).2 i
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul R _ (2 ^ (K ^ 2) * (K - 1) ^ n) fun p hp => ?_).trans ?_
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← mul_assoc, ← mul_pow, mul_comm, ← pow_mul]
    have h := (mem_filter.mp hp).2
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.pow_le_pow_left (by omega) n)
    rw [sq]; exact Nat.mul_le_mul p.2.2.le p.1.2.le
  · rw [smul_eq_mul, mul_assoc]
    refine Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)
    simp [sq]

end BallsWeights
