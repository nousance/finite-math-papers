module

public import Review.SymmBlockRankProof.Tight

@[expose] public section

/-! # Appendix A.6: the fixed projection has small rank -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

/-- The complementary projection. -/
def qr (g : Frame s) : Matrix (Fin s) (Fin s) ℚ := 1 - pr g

/-- The inverse of the pivot in the new basis. -/
def vp (g : Frame s) (U : Board s) : Matrix (Fin s) (Fin s) ℚ :=
  (1 - off g) * (rational U)⁻¹ * (1 - off g)ᵀ

theorem basis_inv (g : Frame s) : (1 + off g) * (1 - off g) = 1 ∧ (1 - off g) * (1 + off g) = 1 := by
  have := off_mul_off g
  constructor
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, this]; simp
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, this]; simp

theorem basis_eq (g : Frame s) : 1 + off g = mat g + qr g := by rw [mat, qr]; abel

theorem qr_transpose (g : Frame s) : (qr g)ᵀ = qr g := by rw [qr, transpose_sub, transpose_one, pr_transpose]

theorem qr_mul_qr (g : Frame s) : qr g * qr g = qr g := by
  rw [qr, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, pr_mul_pr]; simp

theorem pr_mul_qr (g : Frame s) : pr g * qr g = 0 := by
  rw [qr, Matrix.mul_sub, pr_mul_pr]; simp

theorem qr_mul_pr (g : Frame s) : qr g * pr g = 0 := by
  rw [qr, Matrix.sub_mul, pr_mul_pr]; simp

theorem vp_symm {U : Board s} (hU : U ∈ pivots s) (g : Frame s) : (vp g U)ᵀ = vp g U := by
  rw [vp, transpose_mul, transpose_mul, transpose_transpose, (pivot_facts hU).2.2.2, Matrix.mul_assoc]

theorem vp_back (g : Frame s) (U : Board s) : (1 + off g) * vp g U * (1 + off g)ᵀ = (rational U)⁻¹ := by
  have h1 := (basis_inv g).1
  have h2 : (1 - off g)ᵀ * (1 + off g)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc _ = ((1 + off g) * (1 - off g)) * (rational U)⁻¹ * ((1 - off g)ᵀ * (1 + off g)ᵀ) := by
        rw [vp]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp

theorem vp_mul {U : Board s} (hU : U ∈ pivots s) (g : Frame s) :
    vp g U * ((1 + off g)ᵀ * rational U * (1 + off g)) = 1 := by
  obtain ⟨-, i1, i2, -⟩ := pivot_facts hU
  have h1 := (basis_inv g).1
  have h2 : (1 - off g)ᵀ * (1 + off g)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc _ = (1 - off g) * (rational U)⁻¹ * ((1 - off g)ᵀ * (1 + off g)ᵀ) * rational U * (1 + off g) := by
        rw [vp]; simp only [Matrix.mul_assoc]
    _ = (1 - off g) * ((rational U)⁻¹ * rational U) * (1 + off g) := by
        rw [h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = 1 := by rw [i2, Matrix.mul_one, (basis_inv g).2]

theorem corner (g : Frame s) (U : Board s) :
    pr g * ((1 + off g)ᵀ * rational U * (1 + off g)) * pr g = prod g g U := by
  rw [prod, mat_eq, transpose_mul, pr_transpose]; simp only [Matrix.mul_assoc]

/-- The lower principal block of the inverse. -/
theorem lower_rank {U : Board s} (hU : U ∈ pivots s) (g : Frame s) :
    (qr g * vp g U * qr g).rank + 2*(inside g).card ≤ s + (prod g g U).rank := by
  set U' := (1 + off g)ᵀ * rational U * (1 + off g) with hU'
  set B := qr g * vp g U * qr g with hB
  have hV := vp_mul hU g
  rw [← hU'] at hV
  have hV' : U' * vp g U = 1 := mul_eq_one_comm.1 hV
  let K : Vec s := LinearMap.range (pr g).mulVecLin ⊓ LinearMap.ker (prod g g U).mulVecLin
  let N : Vec s := LinearMap.range (qr g).mulVecLin ⊓ LinearMap.ker B.mulVecLin
  have inj : Function.Injective U'.mulVecLin := by
    intro x y e
    have := congrArg (fun v => vp g U *ᵥ v) e
    simpa only [mulVecLin_apply, mulVec_mulVec, hV, one_mulVec] using this
  have hK : K.map U'.mulVecLin ≤ N := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have x1 := mem_pr.1 hx1
    have x2 : prod g g U *ᵥ x = 0 := hx2
    have p0 : pr g *ᵥ (U' *ᵥ x) = 0 := by
      rw [← x2, ← corner g U, ← mulVec_mulVec _ _ (pr g), x1, mulVec_mulVec]
    have q1 : qr g *ᵥ (U' *ᵥ x) = U' *ᵥ x := by rw [qr, sub_mulVec, one_mulVec, p0, sub_zero]
    refine ⟨⟨_, q1⟩, ?_⟩
    change B *ᵥ (U' *ᵥ x) = 0
    rw [hB, ← mulVec_mulVec, q1, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, ← x1, mulVec_mulVec, qr_mul_pr,
      zero_mulVec]
  have k1 : finrank ℚ K ≤ finrank ℚ N :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj K)).trans_le (Submodule.finrank_mono hK)
  have k2 := inf_dim (le_top : LinearMap.range (pr g).mulVecLin ≤ ⊤)
    (le_top : LinearMap.ker (prod g g U).mulVecLin ≤ ⊤)
  have k3 := LinearMap.finrank_range_add_finrank_ker (prod g g U).mulVecLin
  rw [finrank_range_mulVecLin, finrank_fin_fun] at k3
  rw [finrank_range_mulVecLin, pr_rank, finrank_top, finrank_fin_fun] at k2
  have k4 := LinearMap.finrank_range_add_finrank_ker (B.mulVecLin.domRestrict (LinearMap.range (qr g).mulVecLin))
  rw [finrank_range_mulVecLin] at k4
  have k5 : B.rank ≤ finrank ℚ (LinearMap.range (B.mulVecLin.domRestrict (LinearMap.range (qr g).mulVecLin))) := by
    rw [← finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨qr g *ᵥ x, x, rfl⟩, ?_⟩
    change B *ᵥ (qr g *ᵥ x) = B *ᵥ x
    rw [mulVec_mulVec, hB, Matrix.mul_assoc, qr_mul_qr]
  have k6 : finrank ℚ N ≤ finrank ℚ (LinearMap.ker (B.mulVecLin.domRestrict (LinearMap.range (qr g).mulVecLin))) := by
    let φ : N →ₗ[ℚ] LinearMap.ker (B.mulVecLin.domRestrict (LinearMap.range (qr g).mulVecLin)) :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := φ) fun x y h =>
      Subtype.ext (congrArg (fun z => z.1.1) h)
  have k7 := Matrix.rank_add_rank_le_card_of_mul_eq_zero (pr_mul_qr g)
  rw [pr_rank, Fintype.card_fin] at k7
  change (inside g).card + _ ≤ finrank ℚ K + s at k2
  omega

/-- Little is lost by the upper block of the inverse. -/
theorem side_rank {U : Board s} (hU : U ∈ pivots s) (g : Frame s) {v : ℕ} (M : Matrix (Fin s) (Fin v) ℚ)
    (hM : pr g * M = M) : M.rank ≤ (qr g * vp g U * M).rank + (prod g g U).rank := by
  set U' := (1 + off g)ᵀ * rational U * (1 + off g) with hU'
  have hV := vp_mul hU g
  rw [← hU'] at hV
  have hV' : U' * vp g U = 1 := mul_eq_one_comm.1 hV
  set A := qr g * vp g U with hA
  have k1 := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin))
  rw [finrank_range_mulVecLin] at k1
  have k2 : finrank ℚ (LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin))) ≤ (A * M).rank := by
    rw [← finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
    exact ⟨x, by simp [mulVec_mulVec]⟩
  have k3 : finrank ℚ (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin))) ≤ (prod g g U).rank := by
    rw [← finrank_range_mulVecLin]
    let ψ := (Submodule.subtype (LinearMap.range M.mulVecLin)).comp
      (Submodule.subtype (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin))))
    refine LinearMap.finrank_le_finrank_of_injective (f := ψ.codRestrict (LinearMap.range (prod g g U).mulVecLin) ?_) ?_
    · rintro ⟨⟨_, x, rfl⟩, hx⟩
      have h1 : qr g *ᵥ (vp g U *ᵥ (M *ᵥ x)) = 0 := by rw [mulVec_mulVec]; exact hx
      have h2 : pr g *ᵥ (vp g U *ᵥ (M *ᵥ x)) = vp g U *ᵥ (M *ᵥ x) := by
        rw [qr, sub_mulVec, one_mulVec, sub_eq_zero] at h1; exact h1.symm
      refine ⟨vp g U *ᵥ (M *ᵥ x), ?_⟩
      change prod g g U *ᵥ _ = M *ᵥ x
      rw [← corner g U, ← mulVec_mulVec _ _ (pr g), h2, mulVec_mulVec, Matrix.mul_assoc, ← hU', hV', Matrix.mul_one,
        mulVec_mulVec, hM]
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
  omega

/-- Independent rows. -/
theorem select_rows {R v : ℕ} (W : Matrix (Fin R) (Fin s) ℚ) (hv : 2*v ≤ W.rank) :
    ∃ ι : Fin v ⊕ Fin v → Fin R, Function.Injective ι ∧ LinearIndependent ℚ fun k => W (ι k) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ W.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have c : Fintype.card κ = W.rank := by
    rw [rank_eq_finrank_span_row, ← hsp]
    exact linearIndependent_iff_card_eq_finrank_span.1 hli
  obtain ⟨j⟩ : Nonempty (Fin v ⊕ Fin v ↪ κ) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sum, Fintype.card_fin, c]; omega
  exact ⟨a ∘ j, ha.comp j.injective, hli.comp j j.injective⟩

/-- The pair of arrays seen by two groups of columns. -/
def seen {R v : ℕ} (ι : Fin v ⊕ Fin v → Fin R) (A : Fin R → Cube s) :
    (Fin v → Fin s → Bool) × (Fin s → Fin v → Bool) :=
  (fun k c => A (ι (Sum.inl k)) c, fun c k => A (ι (Sum.inr k)) c)

theorem seen_card {R v : ℕ} (ι : Fin v ⊕ Fin v → Fin R) (hι : Function.Injective ι)
    (G : Finset ((Fin v → Fin s → Bool) × (Fin s → Fin v → Bool))) :
    2^(2*v*s) * (univ.filter fun A : Fin R → Cube s => seen ι A ∈ G).card ≤ G.card * 2^(R*s) := by
  let C := {i : Fin R // i ∉ Set.range ι}
  have cC : Fintype.card C + 2*v = R := by
    have h1 : Fintype.card C = R - (univ.image ι).card := by
      rw [Fintype.card_subtype]
      have : (univ.filter fun i => i ∉ Set.range ι) = (univ.image ι)ᶜ := by ext i; simp
      rw [this, card_compl, Fintype.card_fin]
    have h2 : (univ.image ι).card = 2*v := by
      rw [card_image_of_injective _ hι, card_univ, Fintype.card_sum, Fintype.card_fin]; ring
    have h3 : (univ.image ι).card ≤ R := by have := card_le_univ (univ.image ι); rwa [Fintype.card_fin] at this
    omega
  have h : (univ.filter fun A : Fin R → Cube s => seen ι A ∈ G).card ≤ (G ×ˢ (univ : Finset (C → Cube s))).card := by
    refine card_le_card_of_injOn (fun A => (seen ι A, fun i : C => A i.1)) ?_ ?_
    · intro A hA
      exact mem_coe.2 (mem_product.2 ⟨(mem_filter.1 (mem_coe.1 hA)).2, mem_univ _⟩)
    · intro A _ A' _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
      funext i c
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨k | k, rfl⟩ := hi
        · exact congrFun (congrFun h3 k) c
        · exact congrFun (congrFun h4 c) k
      · exact congrFun (congrFun h2 ⟨i, hi⟩) c
  calc _ ≤ 2^(2*v*s) * (G ×ˢ (univ : Finset (C → Cube s))).card := Nat.mul_le_mul_left _ h
    _ = G.card * 2^(R*s) := by
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
          mul_left_comm, ← pow_add]
        congr 2
        have h := congrArg (fun x => x*s) cC
        simp only [add_mul] at h
        rw [mul_comm s]; omega

theorem overwrite {R : ℕ} (g : Frame s) (W : Fin R → Fin s → ℚ) (𝒵 : Finset (Fin R → Cube s))
    (hW : ∀ z ∈ 𝒵, ∀ i, (mat g)ᵀ *ᵥ value (z i) = W i) (𝒜 : Finset (Fin R → Cube s))
    (h : ∀ z ∈ 𝒵, ∀ A : Fin R → Cube s, (∀ i, qr g *ᵥ value (A i) = qr g *ᵥ value (z i)) → A ∈ 𝒜) :
    𝒵.card * 2^(R*(inside g).card) ≤ 𝒜.card := by
  let f : (Fin R → Cube s) × (Fin R → inside g → Bool) → Fin R → Cube s :=
    fun p i c => if hc : c ∈ inside g then p.2 i ⟨c, hc⟩ else p.1 i c
  have qrv : ∀ (x : Fin s → ℚ) c, (qr g *ᵥ x) c = if g.1 c = true then 0 else x c := by
    intro x c
    rw [qr, sub_mulVec, one_mulVec, Pi.sub_apply, pr, mulVec_diagonal]
    split_ifs <;> simp
  have c1 : (𝒵 ×ˢ (univ : Finset (Fin R → inside g → Bool))).card = 𝒵.card * 2^(R*(inside g).card) := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, mul_comm R]
  rw [← c1]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨z, w⟩ hp
    refine h z (mem_product.1 (mem_coe.1 hp)).1 _ fun i => ?_
    ext c
    rw [qrv, qrv]
    split_ifs with hc
    · rfl
    · have : c ∉ inside g := fun h => hc (mem_filter.1 h).2
      simp only [value, f, dif_neg this]
  · rintro ⟨z, w⟩ hp ⟨z', w'⟩ hp' e
    have m := (mem_product.1 (mem_coe.1 hp)).1
    have m' := (mem_product.1 (mem_coe.1 hp')).1
    have ww : w = w' := by
      funext i c
      have := congrFun (congrFun e i) c.1
      simpa only [f, dif_pos c.2] using this
    refine Prod.ext (funext fun i => ?_) ww
    have q : qr g *ᵥ value (z i) = qr g *ᵥ value (z' i) := by
      ext c
      rw [qrv, qrv]
      split_ifs with hc
      · rfl
      · have hn : c ∉ inside g := fun h => hc (mem_filter.1 h).2
        have := congrFun (congrFun e i) c
        simp only [f, dif_neg hn] at this
        simp only [value, this]
    have t : (1 + off g)ᵀ *ᵥ value (z i) = (1 + off g)ᵀ *ᵥ value (z' i) := by
      rw [basis_eq, transpose_add, qr_transpose, add_mulVec, add_mulVec, hW z m, hW z' m', q]
    have h2 : (1 - off g)ᵀ * (1 + off g)ᵀ = 1 := by rw [← transpose_mul, (basis_inv g).1, transpose_one]
    have u := congrArg (fun v => (1 - off g)ᵀ *ᵥ v) t
    simp only [mulVec_mulVec, h2, one_mulVec] at u
    exact SymmBlock.val_inj u

end FiniteMath.SymmBlockRank
