module

public import Review.SquaresRouteProof.Atoms
public import Review.SquaresRouteProof.Class
public import Review.SquaresSharpProof.Joint
public import Review.SquaresSharpProof.Walk

@[expose] public section

/-! # The exposed columns identify the list and the modulus -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- The enumeration of the listed rows. -/
def rho {n : ℕ} (J : Finset (Fin n)) (l : Fin #J) : Fin n := (J.equivFin.symm l : {i // i ∈ J})

/-- The products of the column differences with the coefficients. -/
def Um {n : ℕ} (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #J → Fin n) (c : Fin n → Fin n → Bool) : Matrix (Fin #J) (Fin #J) ℤ :=
  fun m l => ∑ i, F i (rho J l) * (SquaresLn.bi (c (f m) i) - SquaresLn.bi (c k₀ i))

/-- Some columns give a nonsingular square. -/
theorem nonsing {n a k : ℕ} {p : ℝ} (hn : 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (kn : k ≤ n) (cl : ¬ Clash k u) (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (F1 : ∀ i j, |F i j| ≤ 1) (b : Fin n)
    (Fb : ∀ j ∈ J, F b j = 0) (FJ : ∀ i ∈ J, ∀ j ∈ J, F i j = if i = j then 1 else 0)
    (many : (k + 1) * (2 * n + 1) ^ #J < 2 ^ k) (k₀ : Fin n) : ∃ f : Fin #J → Fin n, (Um J F k₀ f (SquaresLn.tr X)).det ≠ 0 := by
  let e : Fin #J ≃ {i // i ∈ J} := J.equivFin.symm
  let ρ : Fin #J → Fin n := fun l => e l
  have ρJ : ∀ l, ρ l ∈ J := fun l => (e l).2
  let G : Matrix (Fin #J) (Fin n) ℤ := fun l m => ∑ i, F i (ρ l) * (SquaresLn.bi (X i m) - SquaresLn.bi (X i k₀))
  let K : Finset (Fin n) := univ.map (Fin.castLEEmb kn)
  have cK : #K = k := by simp only [K]; rw [card_map, card_univ, Fintype.card_fin]
  have Kk : ∀ i ∈ K, (i : ℕ) < k := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact j.2
  obtain ⟨S, hS, S', hS', SS, eS⟩ : ∃ S ∈ K.powerset, ∃ S' ∈ K.powerset, S ≠ S' ∧
      ((#S, fun l => ∑ i ∈ S, F i (ρ l)) : ℕ × (Fin #J → ℤ)) = (#S', fun l => ∑ i ∈ S', F i (ρ l)) := by
    apply exists_ne_map_eq_of_card_lt_of_maps_to (t := range (k + 1) ×ˢ Fintype.piFinset fun _ : Fin #J => Icc (-(n : ℤ)) n)
    · rw [card_product, card_range, card_powerset, cK, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      convert many using 3
      omega
    · intro S hS
      have hS := mem_powerset.1 (mem_coe.1 hS)
      refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (by have := card_le_card hS; dsimp only; omega), Fintype.mem_piFinset.2 fun l => ?_⟩)
      have : |∑ i ∈ S, F i (ρ l)| ≤ n := by
        calc _ ≤ ∑ i ∈ S, |F i (ρ l)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => F1 _ _
          _ = (#S : ℤ) := by simp
          _ ≤ _ := by exact_mod_cast (card_le_univ S).trans (by simp)
      exact mem_Icc.2 (abs_le.1 this)
  obtain ⟨eS1, eS2⟩ := Prod.mk.inj eS
  have li : LinearIndependent ℚ fun l m => (G l m : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun i => ∑ l, (g l : ℝ) * F i (ρ l) := ⟨_, rfl⟩
    have h1 : ∀ m, ∑ i, y i * SquaresLn.real X i m = ∑ i, y i * SquaresLn.real X i k₀ := by
      intro m
      have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun hg m)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G] at h
      push_cast at h
      simp only [mul_sum] at h
      rw [sum_comm] at h
      rw [← sub_eq_zero, ← sum_sub_distrib, ← h]
      refine sum_congr rfl fun i _ => ?_
      rw [hy, ← mul_sub, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [← SquaresLn.bi_real, ← SquaresLn.bi_real]; ring
    obtain ⟨s, t, hst⟩ := (SquaresLn.ker_span hn reg (core_good (by omega) ha hX) hu y).1 (SquaresLn.ker_const (by omega) reg h1)
    have yb : y b = 0 := by rw [hy]; exact sum_eq_zero fun l _ => by rw [Fb _ (ρJ l)]; simp
    have t0 : t = 0 := by
      by_contra t0
      apply cl
      refine ⟨S, S', fun i hi => Kk i (mem_powerset.1 hS hi), fun i hi => Kk i (mem_powerset.1 hS' hi), eS1, SS, ?_⟩
      have sy : ∀ A : Finset (Fin n), ∑ i ∈ A, y i = ∑ l, (g l : ℝ) * ((∑ i ∈ A, F i (ρ l) : ℤ) : ℝ) := by
        intro A
        rw [hy, sum_comm]; push_cast
        exact sum_congr rfl fun l _ => by rw [mul_sum]
      have su : ∀ A : Finset (Fin n), ∑ i ∈ A, y i = #A * s + t * ((∑ i ∈ A, u i : ℤ) : ℝ) := by
        intro A
        simp only [hst, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; push_cast; ring
      have h2 := su S
      have h3 := su S'
      rw [sy] at h2 h3
      have h4 : ∀ l, ∑ i ∈ S, F i (ρ l) = ∑ i ∈ S', F i (ρ l) := fun l => congrFun eS2 l
      simp only [h4] at h2
      rw [h2, eS1] at h3
      have := mul_left_cancel₀ t0 (add_left_cancel h3)
      exact_mod_cast this
    have s0 : s = 0 := by have := hst b; rw [yb, t0] at this; linarith
    intro l
    have h2 := hst (ρ l)
    rw [s0, t0, hy] at h2
    dsimp only at h2
    rw [sum_eq_single l (fun m _ hm => by
      rw [FJ _ (ρJ l) _ (ρJ m), ite_eq_right (fun h => hm (e.injective (Subtype.ext h)).symm)]; simp) (by simp), FJ _ (ρJ l) _ (ρJ l), ite_eq_left rfl] at h2
    have : (g l : ℝ) = 0 := by linarith [show ((1 : ℤ) : ℝ) = 1 by norm_num, mul_one (g l : ℝ), show (g l : ℝ) * ((1 : ℤ) : ℝ) = 0 + 0 * (u (ρ l) : ℝ) from h2, show (g l : ℝ) * ((1 : ℤ) : ℝ) = g l by simp]
    exact_mod_cast this
  obtain ⟨f, -, hf⟩ := minor G li
  refine ⟨f, ?_⟩
  have : Um J F k₀ f (SquaresLn.tr X) = (G.submatrix id f).transpose := by funext m l; rfl
  rw [this, Matrix.det_transpose]; exact hf

lemma Um_det {n : ℕ} (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (F1 : ∀ i j, |F i j| ≤ 1) (k₀ : Fin n) (f : Fin #J → Fin n) (c : Fin n → Fin n → Bool) :
    (Um J F k₀ f c).det.natAbs ≤ (#J).factorial * n ^ #J := by
  have bd := det_small (B := n) (Um J F k₀ f c) (by
    intro i j
    unfold Um
    calc _ ≤ ∑ m, |F m (rho J j) * (SquaresLn.bi (c (f i) m) - SquaresLn.bi (c k₀ m))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin n, 1 := by
          refine sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have : |SquaresLn.bi (c (f i) m) - SquaresLn.bi (c k₀ m)| ≤ 1 := by unfold SquaresLn.bi; split_ifs <;> simp
          exact mul_le_one₀ (F1 _ _) (abs_nonneg _) this
      _ = _ := by simp)
  zify; exact bd

/-- The described vector. -/
def Fw {n q : ℕ} (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (w : Fin #J → ZMod q) (i : Fin n) : ZMod q := ∑ l, (F i (rho J l) : ZMod q) * w l

lemma rho_sum {n : ℕ} (J : Finset (Fin n)) {A : Type} [AddCommMonoid A] (f : Fin n → A) : ∑ j ∈ J, f j = ∑ l, f (rho J l) := by
  rw [← sum_coe_sort J]
  exact (J.equivFin.symm.sum_comp fun i : {i // i ∈ J} => f i).symm

/-- The modulus divides the determinant and the list is in the kernel. -/
theorem kernel_mem {n a q : ℕ} [NeZero q] {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (J : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (b : Fin n)
    (hF : ∀ i, ∑ j ∈ J, (F i j : ZMod q) * ((u j - u b : ℤ) : ZMod q) = ((u i - u b : ℤ) : ZMod q)) (k₀ : Fin n) (f : Fin #J → Fin n) :
    ((Um J F k₀ f (SquaresLn.tr X)).map (Int.cast : ℤ → ZMod q)).mulVec (fun l => ((u (rho J l) - u b : ℤ) : ZMod q)) = 0 ∧
    (q : ℤ) ∣ (Um J F k₀ f (SquaresLn.tr X)).det ∧ ∀ i, Fw J F (fun l => ((u (rho J l) - u b : ℤ) : ZMod q)) i = ((u i - u b : ℤ) : ZMod q) := by
  obtain ⟨w, hw⟩ : ∃ w : Fin #J → ZMod q, w = fun l => ((u (rho J l) - u b : ℤ) : ZMod q) := ⟨_, rfl⟩
  have h3 : ∀ i, Fw J F w i = ((u i - u b : ℤ) : ZMod q) := by
    intro i
    rw [← hF i, rho_sum J, hw]; rfl
  obtain ⟨t, ht⟩ : ∃ t : ZMod q, ∀ m, ∑ i, ((u i - u b : ℤ) : ZMod q) * ((SquaresLn.bi (X i m) : ℤ) : ZMod q) = t := by
    obtain ⟨⟨c₀, h⟩, -⟩ := hu
    refine ⟨((c₀ - u b * a : ℤ) : ZMod q), fun m => ?_⟩
    have e : ∑ i, (u i - u b) * SquaresLn.bi (X i m) = c₀ - u b * a := by
      simp only [sub_mul, sum_sub_distrib, h m, ← mul_sum]
      rw [SquaresLn.col_int (d := a) reg m]
    rw [← e]; push_cast; rfl
  have h1 : ((Um J F k₀ f (SquaresLn.tr X)).map (Int.cast : ℤ → ZMod q)).mulVec w = 0 := by
    funext m
    show ∑ l, ((∑ i, F i (rho J l) * (SquaresLn.bi (X i (f m)) - SquaresLn.bi (X i k₀)) : ℤ) : ZMod q) * w l = 0
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    have e2 : ∀ i, ∑ l, (F i (rho J l) : ZMod q) * (((SquaresLn.bi (X i (f m)) : ℤ) : ZMod q) - ((SquaresLn.bi (X i k₀) : ℤ) : ZMod q)) * w l =
        ((u i - u b : ℤ) : ZMod q) * ((SquaresLn.bi (X i (f m)) : ℤ) : ZMod q) - ((u i - u b : ℤ) : ZMod q) * ((SquaresLn.bi (X i k₀) : ℤ) : ZMod q) := by
      intro i
      rw [← h3 i, ← mul_sub]; unfold Fw; rw [sum_mul]
      exact sum_congr rfl fun l _ => by ring
    simp only [e2]
    rw [sum_sub_distrib, ht, ht, sub_self]
  rw [← hw]
  refine ⟨h1, ?_, h3⟩
  let D := (Um J F k₀ f (SquaresLn.tr X)).det
  have dz : ∀ l, (D : ZMod q) * w l = 0 := by
    intro l
    have h2 := congrArg (fun x => ((Um J F k₀ f (SquaresLn.tr X)).map (Int.cast : ℤ → ZMod q)).adjugate.mulVec x) h1
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have h4 := congrFun h2 l
    have d : ((Um J F k₀ f (SquaresLn.tr X)).map (Int.cast : ℤ → ZMod q)).det = (D : ZMod q) := ((Int.castRingHom (ZMod q)).map_det (Um J F k₀ f (SquaresLn.tr X))).symm
    rw [d] at h4
    simpa using h4
  have di : ∀ i, (q : ℤ) ∣ D * (u i - u b) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have := h3 i
    push_cast at this
    rw [← this]; unfold Fw
    rw [mul_sum]
    exact sum_eq_zero fun l _ => by rw [mul_left_comm, dz, mul_zero]
  exact SquaresLn.dvd_of_diff hu fun l m => by
    have : D * (u l - u m) = D * (u l - u b) - D * (u m - u b) := by ring
    rw [this]; exact dvd_sub (di l) (di m)

end SquaresSh
