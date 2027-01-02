module

public import Review.DiagonalSecondProof.Triple

@[expose] public section

/-! # The logarithmic derivative of F up to s^5

2 z F' = Θ F + O(s^5 F) with an explicit Θ. -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- Σ X_i M_{pi} when X_i is close to c_i. -/
theorem cM (h : Ok A x) (p : ℕ) : ∑ i, x.c i * x.M (single i p) = mo 1 2 * SS x (ca x) (cb x) p := by
  rw [SS, mul_sum]
  exact sum_congr rfl fun i _ => by rw [c_ty h, smul_mul_assoc, mul_smul_comm]

theorem mo2 (h : Ok A x) {f : PowerSeries ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : x.N f ≤ E x (ca x) (cb x) 3 c) : x.N (mo 1 2 * f) ≤ E x 1 1 5 (16 * |A| * c) := by
  have hs := h.s0; have hY := Y0 x; have hA := h.A1
  refine (N_mul_le x (N_mo x 1 2) hf).trans ?_
  have cb := cab_le h
  rw [E11, E, abs_of_nonneg (by linarith : 0 ≤ A), abs_one]
  calc _ ≤ 1 * 4 ^ 2 * (c * (2 * A * x.s ^ 2) * x.s ^ 3 * x.Y) := by gcongr
    _ = _ := by ring

theorem XM (A : ℝ) (d : ℝ) (d0 : 0 ≤ d) (p : ℕ) (hp : 3 ≤ p) (t : ∀ x : Ctx, PowerSeries ℝ) (ct : ℝ) (ct0 : 0 ≤ ct)
    (ht : ∀ x, Ok A x → x.N (SS x (ca x) (cb x) p - t x * x.F) ≤ E x (ca x) (cb x) 3 ct) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ X : x.V → PowerSeries ℝ,
    (∀ i, x.N (X i - x.c i) ≤ d * x.s ^ 4) → x.N (∑ i, X i * x.M (single i p) - mo 1 2 * t x * x.F) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A p
  refine ⟨d * c1 + 16 * |A| * ct, by positivity, fun x h X hX => ?_⟩
  have hs := h.s0; have hY := Y0 x
  have e : ∑ i, X i * x.M (single i p) - mo 1 2 * t x * x.F = ∑ i, (X i - x.c i) * x.M (single i p) + mo 1 2 * (SS x (ca x) (cb x) p - t x * x.F) := by
    rw [mul_sub, ← cM h]; simp only [sub_mul, sum_sub_distrib]; ring
  rw [e, ← E_add]
  have q : x.s ^ (2 * ((p + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (N_add x _ _).trans (add_le_add ?_ (mo2 h ct0 (ht x h)))
  refine (tot h _ (e := d * c1 * x.s ^ 6 * x.Y) fun i => ?_).trans ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
  · refine (N_mul_le x (hX i) (h1 x h _ (dg1 i p)).1).trans ?_
    calc _ ≤ d * x.s ^ 4 * (c1 * x.s ^ 4 * x.Y) := by gcongr
      _ = _ := by ring
  · rw [E11]; ring

theorem XM2 (A : ℝ) (d : ℝ) (d0 : 0 ≤ d) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ X : x.V → PowerSeries ℝ,
    (∀ i, x.N (X i - x.c i) ≤ d * x.s ^ 4) →
    x.N (∑ i, X i * x.M (single i 2) - (mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (X i - x.c i) * x.c i) * x.F) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := M2c A
  obtain ⟨c2, c20, h2⟩ := coarse2 A
  refine ⟨d * c1 + 16 * |A| * c2, by positivity, fun x h X hX => ?_⟩
  have hs := h.s0; have hY := Y0 x
  have e : ∑ i, X i * x.M (single i 2) - (mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (X i - x.c i) * x.c i) * x.F =
      ∑ i, (X i - x.c i) * (x.M (single i 2) - x.c i * x.F) + mo 1 2 * (SS x (ca x) (cb x) 2 - t2 x (ca x) (cb x) * x.F) := by
    rw [mul_sub, ← cM h, add_mul, sum_mul]
    have : ∀ i, (X i - x.c i) * (x.M (single i 2) - x.c i * x.F) = X i * x.M (single i 2) - x.c i * x.M (single i 2) - (X i - x.c i) * x.c i * x.F := fun i => by ring
    simp only [this, sum_sub_distrib]; ring
  rw [e, ← E_add]
  refine (N_add x _ _).trans (add_le_add ?_ (mo2 h c20 (h2 x h _ _)))
  refine (tot h _ (e := d * c1 * x.s ^ 6 * x.Y) fun i => ?_).trans ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
  · exact (N_mul_le x (hX i) (h1 x h i)).trans (le_of_eq (by ring))
  · rw [E11]; ring

/-- -P_jj is close to c_j. -/
theorem PPc (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ j : x.V, x.N (-PP x 1 1 j j - x.c j) ≤ c * x.s ^ 4 := by
  obtain ⟨c, c0, hc⟩ := PP_diag A
  refine ⟨2 * c, by positivity, fun x h j => ?_⟩
  have e : -PP x 1 1 j j - x.c j = -(PP x 1 1 j j - ty x (pa x 1) (pb x 1) j • mo 1 2) := by
    rw [c_ty h, show ca x = -1 * pa x 1 by rw [ca, pa]; ring, show cb x = -1 * pb x 1 by rw [cb, pb]; ring, ← ty_smul, neg_one_mul, neg_smul]; ring
  rw [e, N_neg]
  exact (hc x h 1 1 j).trans (le_of_eq (by rw [abs_one]; ring))

/-- The unweighted sums. -/
theorem ty11M (h : Ok A x) (i : x.V) (p : ℕ) : ty x 1 1 i • x.M (single i (p + 1)) = x.M (single i (p + 1)) := by
  rw [single_add, show x.M _ = DiagonalExpansion.M x.S _ from rfl, rec1 x.S h.sm.sym h.sm.row i i p, smul_add, smul_sum, ← mul_smul_comm, ty11' h]
  congr 1; exact sum_congr rfl fun j _ => ty11' h _ _ _

theorem SS11 (h : Ok A x) (p : ℕ) : SS x 1 1 (p + 1) = ∑ i, x.M (single i (p + 1)) := sum_congr rfl fun i _ => ty11M h i p

theorem SS_eq1 (h : Ok A x) (p : ℕ) : SS x 1 1 (p + 1) = (p : PowerSeries ℝ) * ∑ i, x.B i i * x.M (single i (p - 1)) + VV x 1 1 p 2 := by
  rw [SS_eq h, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← mul_smul_comm, ty11' h]

/-- p z 3 Σ P_jj c_j. -/
def ww (x : Ctx) : PowerSeries ℝ := x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * x.c j))

def Θ2 (x : Ctx) : PowerSeries ℝ := ∑ j, x.B j j + HH x 1 1 +
  ((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (-PP x 1 1 i i - x.c i) * x.c i) -
  ((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t3 x (ca x) (cb x)) + ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t4 x (ca x) (cb x))
def Θ3 (x : Ctx) : PowerSeries ℝ := ((2 : ℕ) : PowerSeries ℝ) * (∑ i, ∑ j, x.B i j * (x.B i j * x.B i j)) + ((4 : ℕ) : PowerSeries ℝ) * ww x
def Θ4 (x : Ctx) : PowerSeries ℝ := ((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (x.B i i - x.c i) * x.c i) -
  (((2 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x (ca x) (cb x) j j * x.c j)) +
    ((3 : ℕ) : PowerSeries ℝ) * (∑ i, ∑ j, x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j)))))
def Θ5 (x : Ctx) : PowerSeries ℝ := ((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t3 x (ca x) (cb x)) + ((4 : ℕ) : PowerSeries ℝ) * ww x
def Θ6 (x : Ctx) : PowerSeries ℝ := ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t4 x (ca x) (cb x))

/-- f = θ F + O(s^5). -/
def Ap (A : ℝ) (f θ : Ctx → PowerSeries ℝ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (f x - θ x * x.F) ≤ E x 1 1 5 c

theorem Ap.add {f g θ τ : Ctx → PowerSeries ℝ} (hf : Ap A f θ) (hg : Ap A g τ) : Ap A (fun x => f x + g x) (fun x => θ x + τ x) := by
  obtain ⟨c, c0, h1⟩ := hf; obtain ⟨d, d0, h2⟩ := hg
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  rw [← E_add, show f x + g x - (θ x + τ x) * x.F = (f x - θ x * x.F) + (g x - τ x * x.F) by ring]
  exact (N_add x _ _).trans (add_le_add (h1 x h) (h2 x h))

theorem Ap.sub {f g θ τ : Ctx → PowerSeries ℝ} (hf : Ap A f θ) (hg : Ap A g τ) : Ap A (fun x => f x - g x) (fun x => θ x - τ x) := by
  obtain ⟨c, c0, h1⟩ := hf; obtain ⟨d, d0, h2⟩ := hg
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  rw [← E_add, show f x - g x - (θ x - τ x) * x.F = (f x - θ x * x.F) - (g x - τ x * x.F) by ring]
  exact (N_sub x _ _).trans (add_le_add (h1 x h) (h2 x h))

theorem Ap.nat (k : ℕ) {f θ : Ctx → PowerSeries ℝ} (hf : Ap A f θ) : Ap A (fun x => (k : PowerSeries ℝ) * f x) (fun x => (k : PowerSeries ℝ) * θ x) := by
  obtain ⟨c, c0, h1⟩ := hf
  refine ⟨k * c, by positivity, fun x h => ?_⟩
  rw [show (k : PowerSeries ℝ) * f x - (k : PowerSeries ℝ) * θ x * x.F = (k : PowerSeries ℝ) * (f x - θ x * x.F) by ring]
  exact (natm x k (h1 x h)).trans (le_of_eq (by unfold E; ring))

theorem Ap.of {f θ : Ctx → PowerSeries ℝ} (hf : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (f x - θ x * x.F) ≤ E x 1 1 5 c) : Ap A f θ := hf

theorem Ap.zero {f : Ctx → PowerSeries ℝ} (hf : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (f x) ≤ E x 1 1 5 c) : Ap A f (fun _ => 0) := by
  obtain ⟨c, c0, h1⟩ := hf
  exact ⟨c, c0, fun x h => by rw [zero_mul, sub_zero]; exact h1 x h⟩

theorem Ap.congr {f g θ τ : Ctx → PowerSeries ℝ} (hf : Ap A f θ) (e1 : ∀ x, Ok A x → g x = f x) (e2 : ∀ x, Ok A x → τ x = θ x) : Ap A g τ := by
  obtain ⟨c, c0, h1⟩ := hf
  exact ⟨c, c0, fun x h => by rw [e1 x h, e2 x h]; exact h1 x h⟩

theorem Ap.trans {f g θ : Ctx → PowerSeries ℝ} (hf : Ap A (fun x => f x - g x) (fun _ => 0)) (hg : Ap A g θ) : Ap A f θ :=
  (hf.add hg).congr (fun x _ => by ring) (fun x _ => by ring)

theorem VV0 (A : ℝ) (p q : ℕ) (hk : 6 ≤ p + q) : Ap A (fun x => VV x 1 1 p (q + 1)) (fun _ => 0) := by
  obtain ⟨c, c0, hc⟩ := VVc A p q 5 (by omega)
  exact Ap.zero ⟨c, c0, fun x h => hc x h 1 1⟩

theorem T1a (A : ℝ) (p : ℕ) (hp : 3 ≤ p) : Ap A (fun x => TT x 1 1 1 p - (p : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * x.M (single j (p - 1))) (fun _ => 0) := by
  obtain ⟨c, c0, hc⟩ := T1p A p hp
  exact Ap.zero ⟨c, c0, fun x h => hc x h 1 1⟩

theorem apS2 (A : ℝ) : Ap A (fun x => SS x 1 1 2) Θ2 := by
  obtain ⟨d, d0, hd⟩ := PPc A
  obtain ⟨c3, c30, h3⟩ := coarse3 A
  obtain ⟨c4, c40, h4⟩ := coarse4 A
  have m2 : Ap A (fun x => ∑ i, -PP x 1 1 i i * x.M (single i 2)) (fun x => mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (-PP x 1 1 i i - x.c i) * x.c i) := by
    obtain ⟨c, c0, hc⟩ := XM2 A d d0
    exact ⟨c, c0, fun x h => hc x h (fun i => -PP x 1 1 i i) (hd x h)⟩
  have m3 : Ap A (fun x => ∑ i, -PP x 1 1 i i * x.M (single i 3)) (fun x => mo 1 2 * t3 x (ca x) (cb x)) := by
    obtain ⟨c, c0, hc⟩ := XM A d d0 3 (by norm_num) (fun x => t3 x (ca x) (cb x)) c3 c30 (fun x h => h3 x h _ _)
    exact ⟨c, c0, fun x h => hc x h (fun i => -PP x 1 1 i i) (hd x h)⟩
  have m4 : Ap A (fun x => ∑ i, -PP x 1 1 i i * x.M (single i 4)) (fun x => mo 1 2 * t4 x (ca x) (cb x)) := by
    obtain ⟨c, c0, hc⟩ := XM A d d0 4 (by norm_num) (fun x => t4 x (ca x) (cb x)) c4 c40 (fun x h => h4 x h _ _)
    exact ⟨c, c0, fun x h => hc x h (fun i => -PP x 1 1 i i) (hd x h)⟩
  have a12 : Ap A (fun x => TT x 1 1 1 2) (fun x => HH x 1 1) := by
    obtain ⟨c, c0, hc⟩ := T12 A
    exact ⟨c, c0, fun x h => hc x h 1 1⟩
  have b : Ap A (fun x => (∑ j, x.B j j) * x.F) (fun x => ∑ j, x.B j j) := ⟨0, le_rfl, fun x h => by rw [sub_self, N_zero]; unfold E; simp⟩
  have all := ((((b.add a12).sub ((T1a A 3 le_rfl).sub (m2.nat 3))).add ((T1a A 4 (by norm_num)).sub (m3.nat 4))).sub
    ((T1a A 5 (by norm_num)).sub (m4.nat 5))).add (VV0 A 1 5 (by norm_num))
  refine all.congr (fun x h => ?_) (fun x h => ?_)
  · rw [S2_eq h]
    have e : ∑ j, ty x 1 1 j • x.B j j = ∑ j, x.B j j := sum_congr rfl fun j _ => ty11 h j j
    rw [e]
    simp only [neg_mul, sum_neg_distrib, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl]
    push_cast; ring
  · rw [Θ2]; ring

theorem apβ (A : ℝ) : Ap A (fun x => ∑ i, x.B i i * x.M (single i 1)) (fun _ => 0) ∧
    Ap A (fun x => ∑ i, x.B i i * x.M (single i 2)) (fun x => mo 1 2 * t2 x (ca x) (cb x) + ∑ i, (x.B i i - x.c i) * x.c i) ∧
    Ap A (fun x => ∑ i, x.B i i * x.M (single i 3)) (fun x => mo 1 2 * t3 x (ca x) (cb x)) ∧
    Ap A (fun x => ∑ i, x.B i i * x.M (single i 4)) (fun x => mo 1 2 * t4 x (ca x) (cb x)) := by
  obtain ⟨d, d0, hd⟩ := B_diag A
  obtain ⟨c3, c30, h3⟩ := coarse3 A
  obtain ⟨c4, c40, h4⟩ := coarse4 A
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c1, c10, h1⟩ := M1s A
    refine Ap.zero ⟨d * c1, by positivity, fun x h => ?_⟩
    have hs := h.s0; have hY := Y0 x
    have z : ∑ i, x.c i * x.M (single i 1) = 0 := by
      have := M_ker h (ca x) (cb x) 0
      simp only [zero_add] at this
      rw [cM h, SS, this, mul_zero]
    rw [← sub_zero (∑ i, _), ← z, ← sum_sub_distrib]
    refine (tot h _ (e := d * c1 * x.s ^ 6 * x.Y) fun i => ?_).trans ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity)))
    · rw [← sub_mul]; exact (N_mul_le x (hd x h i) (h1 x h i)).trans (le_of_eq (by ring))
    · rw [E11]; ring
  · obtain ⟨c, c0, hc⟩ := XM2 A d d0
    exact ⟨c, c0, fun x h => hc x h (fun i => x.B i i) (hd x h)⟩
  · obtain ⟨c, c0, hc⟩ := XM A d d0 3 (by norm_num) (fun x => t3 x (ca x) (cb x)) c3 c30 (fun x h => h3 x h _ _)
    exact ⟨c, c0, fun x h => hc x h (fun i => x.B i i) (hd x h)⟩
  · obtain ⟨c, c0, hc⟩ := XM A d d0 4 (by norm_num) (fun x => t4 x (ca x) (cb x)) c4 c40 (fun x h => h4 x h _ _)
    exact ⟨c, c0, fun x h => hc x h (fun i => x.B i i) (hd x h)⟩

theorem ap22 (A : ℝ) : Ap A (fun x => TT x 1 1 2 2) (fun x => ((2 : ℕ) : PowerSeries ℝ) * (∑ i, ∑ j, x.B i j * (x.B i j * x.B i j))) :=
  (((Ap.zero (XA02 A)).add ((Ap.of (XQ11 A)).nat 2)).add (Ap.zero (XK1 A 1 le_rfl))).congr
    (fun x h => by rw [TTrec h 0 1]; push_cast; ring) (fun x h => by ring)

theorem ap23 (A : ℝ) : Ap A (fun x => TT x 1 1 2 3) (fun _ => 0) :=
  (((Ap.zero (XA0 A 3 le_rfl)).add ((Ap.zero (XQ12 A)).nat 3)).add (Ap.zero (XK1 A 2 (by norm_num)))).congr
    (fun x h => by rw [TTrec h 0 2]; push_cast; ring) (fun x h => by ring)

theorem ap24 (A : ℝ) : Ap A (fun x => TT x 1 1 2 4) (fun x => ((4 : ℕ) : PowerSeries ℝ) * ww x) :=
  (((Ap.zero (XA0 A 4 (by norm_num))).add ((Ap.of (XQ13 A)).nat 4)).add (Ap.zero (XK1 A 3 (by norm_num)))).congr
    (fun x h => by rw [TTrec h 0 3]; push_cast; ring) (fun x h => by rw [ww]; ring)

theorem ap32 (A : ℝ) : Ap A (fun x => TT x 1 1 3 2) (fun _ => 0) := by
  obtain ⟨c1, c10, h1⟩ := T12s A
  have a : Ap A (fun x => mo 1 2 * TT x (ca x) (cb x) 1 2) (fun _ => 0) :=
    Ap.zero ⟨16 * |A| * c1, by positivity, fun x h => mo2 h c10 (h1 x h _ _)⟩
  have b := (Ap.zero (XA1 A 2 le_rfl)).trans a
  exact (((b.nat 2).add ((Ap.zero (XQ12 A)).nat 2)).add (Ap.zero (XK22 A))).congr
    (fun x h => by rw [TTrec h 1 1, XQ_swap h (1 + 1) 1]) (fun x h => by ring)

theorem ap33 (A : ℝ) : Ap A (fun x => TT x 1 1 3 3) (fun x => ((2 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x (ca x) (cb x) j j * x.c j)) +
    ((3 : ℕ) : PowerSeries ℝ) * (∑ i, ∑ j, x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j))))) := by
  obtain ⟨c1, c10, h1⟩ := T1p A 3 le_rfl
  obtain ⟨c2, c20, h2⟩ := M2c A
  have a : Ap A (fun x => mo 1 2 * TT x (ca x) (cb x) 1 3) (fun x => mo 1 2 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x (ca x) (cb x) j j * x.c j)) := by
    refine ⟨16 * |A| * (c1 + 6 * |CC A| ^ 2 * c2), by positivity, fun x h => ?_⟩
    have hs := h.s0; have hY := Y0 x; have hC := h.C1
    rw [mul_assoc, ← mul_sub]
    refine mo2 h (by positivity) ?_
    have e : TT x (ca x) (cb x) 1 3 - ((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x (ca x) (cb x) j j * x.c j) * x.F =
        (TT x (ca x) (cb x) 1 3 - ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x (ca x) (cb x) j j * x.M (single j (3 - 1))) +
        ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x (ca x) (cb x) j j * (x.M (single j 2) - x.c j * x.F) := by
      have : ∑ j, PP x (ca x) (cb x) j j * (x.M (single j 2) - x.c j * x.F) = ∑ j, PP x (ca x) (cb x) j j * x.M (single j 2) - (∑ j, PP x (ca x) (cb x) j j * x.c j) * x.F := by
        rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [this]; norm_num; ring
    rw [e, ← E_add]
    refine (N_add x _ _).trans (add_le_add ((h1 x h _ _).trans (E_mono h _ _ (show 3 ≤ 5 by norm_num) c10)) ?_)
    refine ((natm x 3 (PPd h _ _ _ _ (h2 x h))).trans (le_of_eq ?_)).trans (E_mono h _ _ (show 3 ≤ 4 by norm_num) (by positivity))
    unfold E; rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]; push_cast; ring
  have b := (Ap.zero (XA1 A 3 (by norm_num))).trans a
  exact (((b.nat 2).add ((Ap.of (XQ22 A)).nat 3)).add (Ap.zero (XK_high A 2 3 le_rfl))).congr
    (fun x h => by rw [TTrec h 1 2]) (fun x h => by ring)

theorem apS3 (A : ℝ) : Ap A (fun x => SS x 1 1 3) Θ3 := by
  have := ((((apβ A).1.nat 2).add (ap22 A)).sub (ap23 A)).add ((ap24 A).sub (VV0 A 2 4 (by norm_num)))
  refine this.congr (fun x h => ?_) (fun x h => by rw [Θ3]; ring)
  rw [SS_eq1 h 2, VV_eq, VV_eq, VV_eq]; push_cast; ring

theorem apS4 (A : ℝ) : Ap A (fun x => SS x 1 1 4) Θ4 := by
  have := ((((apβ A).2.1.nat 3).add (ap32 A)).sub (ap33 A)).add (VV0 A 3 3 (by norm_num))
  refine this.congr (fun x h => ?_) (fun x h => by rw [Θ4]; ring)
  rw [SS_eq1 h 3, VV_eq, VV_eq]; push_cast; ring

theorem apS5 (A : ℝ) : Ap A (fun x => SS x 1 1 5) Θ5 := by
  have := (((apβ A).2.2.1.nat 4).add (ap24 A)).sub (VV0 A 4 2 (by norm_num))
  refine this.congr (fun x h => ?_) (fun x h => by rw [Θ5]; ring)
  rw [SS_eq1 h 4, VV_eq, TT_swap h 4 2]; push_cast; ring

theorem apS6 (A : ℝ) : Ap A (fun x => SS x 1 1 6) Θ6 := by
  have := ((apβ A).2.2.2.nat 5).add (VV0 A 5 1 (by norm_num))
  refine this.congr (fun x h => ?_) (fun x h => by rw [Θ6]; ring)
  rw [SS_eq1 h 5]

/-- The logarithmic derivative of F. -/
def Θ (x : Ctx) : PowerSeries ℝ := -Θ2 x + Θ3 x - Θ4 x + Θ5 x - Θ6 x

theorem logder (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (D x.F - ((1 / 2 : ℝ) • Θ x) * x.F) ≤ c * x.s ^ 5 * x.Y := by
  have u7 : Ap A (fun x => ∑ i, x.U (single i 7) i) (fun _ => 0) := by
    obtain ⟨c1, c10, h1⟩ := size A 7
    refine Ap.zero ⟨c1, c10, fun x h => ?_⟩
    have hs := h.s0; have hY := Y0 x
    refine (tot h _ (e := c1 * x.s ^ 6 * x.Y) fun i => ((h1 x h _ (dg1 i 7)).2 i).trans (le_of_eq (by norm_num; ring))).trans
      ((le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) c10))
    rw [E11]; ring
  have all := ((((((apS3 A).sub (apS2 A)).sub (apS4 A)).add (apS5 A)).sub (apS6 A)).add u7)
  obtain ⟨c, c0, hc⟩ := all
  refine ⟨c, c0, fun x h => ?_⟩
  have e := euler_F x.S h.sm.sym
  have hU : ∑ i, x.U (single i 1) i = SS x 1 1 3 - SS x 1 1 2 - SS x 1 1 4 + SS x 1 1 5 - SS x 1 1 6 + ∑ i, x.U (single i 7) i := by
    have z : ∑ i, x.M (single i 1) = 0 := by
      have := DiagonalExpansion.sum_M x.S h.sm.sym h.sm.row 0
      simpa using this
    rw [SS11 h 1, SS11 h 2, SS11 h 3, SS11 h 4, SS11 h 5, ← sub_zero (∑ i, x.U (single i 1) i), ← z]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have u : ∀ k, x.U (single i k) i = x.M (single i k) - x.U (single i (k + 1)) i := fun k => by
      have := U_eq x.S (single i k) i
      rw [← single_add] at this; exact this
    rw [u 1, u 2, u 3, u 4, u 5, u 6]; norm_num; ring
  have e2 : D x.F - ((1 / 2 : ℝ) • Θ x) * x.F = (1 / 2 : ℝ) • (∑ i, x.U (single i 1) i - Θ x * x.F) := by
    rw [show x.F = DiagonalExpansion.M x.S 0 from rfl, e, smul_sub, smul_mul_assoc]
  rw [e2, N_smul, hU]
  have := hc x h
  beta_reduce at this
  rw [show Θ3 x - Θ2 x - Θ4 x + Θ5 x - Θ6 x + 0 = Θ x by rw [Θ]; ring] at this
  rw [E11] at this
  rw [abs_of_pos (by norm_num)]
  linarith

end DiagonalSecond
