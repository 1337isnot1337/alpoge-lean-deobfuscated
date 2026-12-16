/- Reading edition
Develops congruences of integer matrices modulo N, shows level-three congruence subgroups
are torsion-free, proves finiteness of integral isometries, and derives Galois congruence
and integrality bounds for theta coordinate ratios.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Datum2
open Top (TriBits)


theorem congr_iff_map_zmod_eq {n N : ℕ} {A B : SquareMatrix n ℤ} :
    sameValueAt N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    simpa [RingHom.mapMatrix_apply] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 this)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply]
    exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this)

theorem eq_zero_of_mul_eq_zero_of_det_ne_zero3 {n : ℕ} {X S : SquareMatrix n ℤ} (h : X * S = 0) (d : S.det ≠ 0) : X = 0 := by
  have e : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left d

theorem eq_zero_of_one_add_pow_prime_eq_one {n : ℕ} (X : SquareMatrix n ℤ) (p : ℕ) (hp : p.Prime) (h3 : sameValueAt 3 X 0) (h : (X + 1) ^ p = 1) : X = 0 := by
  set φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := Fin n)
  have hX : φ X = 0 := by rw [← map_zero φ]; exact congr_iff_map_zmod_eq.1 h3
  by_cases hStep16 : p = 3
  · subst hStep16
    obtain ⟨B, rfl⟩ : ∃ B : SquareMatrix n ℤ, X = (3 : ℤ) • B := ⟨Matrix.of fun i j => X i j / 3, by
      ext i j
      have := h3 i j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_zero] at this
      have h' : (3 : ℤ) ∣ X i j := by exact_mod_cast this
      simpa using (Int.mul_ediv_cancel' h').symm⟩
    have e : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = 0 := by
      rw [← sub_eq_zero.2 h]
      noncomm_ring
    have e' : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
      simpa using this
    have hB : B = 0 := by
      refine eq_zero_of_mul_eq_zero_of_det_ne_zero3 e' fun d => ?_
      have : φ (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 1 := by
        have hThreeSmulZero : ∀ M : SquareMatrix n (ZMod 3), (3 : ℤ) • M = 0 := fun M => by
          ext i j
          simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul]
          rw [show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
        simp only [map_add, map_one, map_zsmul, map_pow, hThreeSmulZero, add_zero]
      have d' := congrArg (Int.castRingHom (ZMod 3)) d
      rw [RingHom.map_det, this, Matrix.det_one, map_zero] at d'
      exact one_ne_zero d'
    simp [hB]
  · let S : SquareMatrix n ℤ := ∑ m ∈ Finset.range p, X ^ m * ((p.choose (m + 1) : ℕ) : SquareMatrix n ℤ)
    have hS : X * S = 0 := by
      have e := (Commute.one_right X).add_pow p
      rw [Finset.sum_range_succ'] at e
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, h] at e
      have e2 : ∑ m ∈ Finset.range p, X ^ (m + 1) * ((p.choose (m + 1) : ℕ) : SquareMatrix n ℤ) = 0 := by
        simpa using e.symm
      rw [← e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', Matrix.mul_assoc]
    refine eq_zero_of_mul_eq_zero_of_det_ne_zero3 hS fun d => ?_
    have hPhiSEqP : φ S = ((p : ℕ) : SquareMatrix n (ZMod 3)) := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, hX]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.2 hp.pos) h0
    have d' := congrArg (Int.castRingHom (ZMod 3)) d
    rw [RingHom.map_det, hPhiSEqP, map_zero, ← Matrix.diagonal_natCast, Matrix.det_diagonal, Finset.prod_const] at d'
    have : ((p : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hThreeDvdP
      exact hStep16 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hThreeDvdP).symm
    exact pow_ne_zero _ this d'

theorem eq_one_of_finite_order_congr_three {n : ℕ} (γ : GL (Fin n) ℤ) (h3 : sameValueAt 3 γ.1 1) (hf : IsOfFinOrder γ) : γ = 1 := by
  by_contra hNonzero
  have ho : orderOf γ ≠ 1 := fun h => hNonzero (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
  have hδ : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have hPowCongrOne : ∀ k : ℕ, sameValueAt 3 (γ ^ k).1 1 := fun k => by
    rw [congr_iff_map_zmod_eq, Units.val_pow_eq_pow_val, map_pow, congr_iff_map_zmod_eq.1 h3, map_one, one_pow]
  have := eq_zero_of_one_add_pow_prime_eq_one ((γ ^ (orderOf γ / p)).1 - 1) p hp (fun i j => by simpa using hPowCongrOne _ i j)
    (by
      have hq := pow_orderOf_eq_one (γ ^ (orderOf γ / p))
      rw [hδ] at hq
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, hq, Units.val_one])
  have h1 : γ ^ (orderOf γ / p) = 1 := Units.ext (by simpa [sub_eq_zero] using this)
  rw [h1, orderOf_one] at hδ
  exact hp.one_lt.ne hδ

theorem exists_coercive_bound_of_posDef {n : ℕ} (Q : SquareMatrix n ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec2 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  set f : Vec2 n ℝ → ℝ := fun x => x ⬝ᵥ (Q *ᵥ x) with hfd
  have hf : Continuous f := by fun_prop
  have hom : ∀ (a : ℝ) x, f (a • x) = a ^ 2 * f x := by
    intro a x; simp only [f, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  by_cases hS : (Metric.sphere (0 : Vec2 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hMinOnSphere⟩ := (isCompact_sphere (0 : Vec2 n ℝ) 1).exists_isMinOn hS hf.continuousOn
    have x0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have c0 : 0 < f x₀ := by simpa [f] using hQ.dotProduct_mulVec_pos x0
    refine ⟨f x₀, c0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hm := isMinOn_iff.1 hMinOnSphere (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      rw [hom] at hm
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩
    subst this; simp [f]

theorem finite_int_isometries_of_posDef {n : ℕ} (Q : SquareMatrix n ℝ) (hQ : Q.PosDef) :
    {A : SquareMatrix n ℤ | ∀ z : Vec2 n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ (Q *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ (Q *ᵥ z)}.Finite := by
  obtain ⟨c, c0, hc⟩ := exists_coercive_bound_of_posDef Q hQ
  set K : ℝ := ∑ j : Fin n, |(Pi.single j (1 : ℝ) : Vec2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c
  set B : ℤ := (⌈K⌉₊ : ℤ)
  refine (Set.finite_Icc (α := Fin n → Fin n → ℤ) (fun _ _ => -B) (fun _ _ => B)).subset fun (A : SquareMatrix n ℤ) hA => ?_
  have hEntryAbsLeB : ∀ i j, |A i j| ≤ B := by
    intro i j
    have hcol := hA (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hcol
    have h1 : c * ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ |(Pi.single j (1 : ℝ) : Vec2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| :=
      (hc _).trans (hcol.le.trans (le_abs_self _))
    have h2 : ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ K := by
      refine ((le_div_iff₀' c0).2 h1).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n => |(Pi.single j (1 : ℝ) : Vec2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c)
        (fun j _ => div_nonneg (abs_nonneg _) c0.le) (Finset.mem_univ j)
    have h3 : ((A i j : ℝ)) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      have := norm_le_pi_norm ((A.map (Int.castRingHom ℝ)).col j) i
      simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast, Real.norm_eq_abs] at this
      calc ((A i j : ℝ)) ^ 2 = |(A i j : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    have h4 : (|A i j| : ℝ) ≤ K := by
      rcases eq_or_ne (A i j) 0 with h0 | h0
      · rw [h0]; simp; exact le_trans (sq_nonneg _) (h0 ▸ h3)
      · have : (1 : ℝ) ≤ |(A i j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        calc (|A i j| : ℝ) = |(A i j : ℝ)| := by push_cast; rfl
          _ ≤ |(A i j : ℝ)| ^ 2 := by nlinarith
          _ = (A i j : ℝ) ^ 2 := sq_abs _
          _ ≤ K := h3
    have : (|A i j| : ℝ) ≤ (B : ℝ) := h4.trans (by simp [B]; exact Nat.le_ceil K)
    exact_mod_cast this
  exact ⟨fun i j => (abs_le.1 (hEntryAbsLeB i j)).1, fun i j => (abs_le.1 (hEntryAbsLeB i j)).2⟩

theorem arithmeticAction_mul7 {n : ℕ} (a b : IntGL n) (y : Vec2 n ℝ) : act2 (a * b) y = act2 a (act2 b y) := by
  show ((a.1 * b.1).map (Int.castRingHom ℝ)) *ᵥ y = (a.1.map (Int.castRingHom ℝ)) *ᵥ ((b.1.map (Int.castRingHom ℝ)) *ᵥ y)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem arithmeticAction_one6 {n : ℕ} (y : Vec2 n ℝ) : act2 (1 : IntGL n) y = y := by
  show ((1 : SquareMatrix n ℤ).map (Int.castRingHom ℝ)) *ᵥ y = y
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem isAut_one2 {n : ℕ} {L : LieLattice2 n} {J₀ : Vec2 n ℝ} : IsAut2 L J₀ 1 := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show act2 (1 : IntGL n) = id from funext arithmeticAction_one6, Set.image_id]

theorem isAut_mul2 {n : ℕ} {L : LieLattice2 n} {J₀ : Vec2 n ℝ} {a b : IntGL n} (ha : IsAut2 L J₀ a) (hb : IsAut2 L J₀ b) :
    IsAut2 L J₀ (a * b) := by
  refine ⟨fun x => ?_, ?_⟩
  · show a.1 * b.1 * ad L ℤ x = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1)
    calc a.1 * b.1 * ad L ℤ x = a.1 * (b.1 * ad L ℤ x) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ad L ℤ (b.1 *ᵥ x) * b.1) := by rw [hb.1]
      _ = (a.1 * ad L ℤ (b.1 *ᵥ x)) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ad L ℤ (a.1 *ᵥ (b.1 *ᵥ x)) * a.1) * b.1 := by rw [ha.1]
      _ = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [show act2 (a * b) = act2 a ∘ act2 b from funext (arithmeticAction_mul7 a b), Set.image_comp, hb.2, ha.2]

theorem isAut_inv {n : ℕ} {L : LieLattice2 n} {J₀ : Vec2 n ℝ} {a : IntGL n} (ha : IsAut2 L J₀ a) : IsAut2 L J₀ a⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e := ha.1 ((a⁻¹ : IntGL n).1 *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
    calc (a⁻¹ : IntGL n).1 * ad L ℤ x = (a⁻¹ : IntGL n).1 * ad L ℤ x * (a.1 * (a⁻¹ : IntGL n).1) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (a⁻¹ : IntGL n).1 * (ad L ℤ x * a.1) * (a⁻¹ : IntGL n).1 := by simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : IntGL n).1 * (a.1 * ad L ℤ ((a⁻¹ : IntGL n).1 *ᵥ x)) * (a⁻¹ : IntGL n).1 := by rw [e]
      _ = ad L ℤ ((a⁻¹ : IntGL n).1 *ᵥ x) * (a⁻¹ : IntGL n).1 := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← ha.2] at hw
      obtain ⟨v, hVMem, rfl⟩ := hw
      rwa [← arithmeticAction_mul7, inv_mul_cancel, arithmeticAction_one6]
    · intro hz
      refine ⟨act2 a z, ?_, ?_⟩
      · rw [← ha.2]; exact ⟨z, hz, rfl⟩
      · rw [← arithmeticAction_mul7, inv_mul_cancel, arithmeticAction_one6]

theorem congr_one_mul2 {n N : ℕ} {A B : SquareMatrix n ℤ} (ha : sameValueAt N A 1) (hb : sameValueAt N B 1) : sameValueAt N (A * B) 1 :=
  congr_iff_map_zmod_eq.2 (by rw [map_mul, congr_iff_map_zmod_eq.1 ha, congr_iff_map_zmod_eq.1 hb, map_one, one_mul])

theorem congr_of_dvd2 {n M M' : ℕ} {A B : SquareMatrix n ℤ} (hd : M ∣ M') (h : sameValueAt M' A B) : sameValueAt M A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.2 hd) (h i j)

theorem isAut_and_congr_of_mem {D : Datum2} {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1 := by
  have h' : γ ∈ Subgroup.closure {γ : IntGL D.n | IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1} := h
  clear h
  induction h' using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨isAut_one2, fun i j => by simp⟩
  | mul x y _ _ hx hy => exact ⟨isAut_mul2 hx.1 hy.1, congr_one_mul2 hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨isAut_inv hx.1, congr_iff_map_zmod_eq.2 ?_⟩
    calc (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : IntGL D.n).1
        = (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : IntGL D.n).1 * (Int.castRingHom (ZMod M)).mapMatrix x.1 := by
          rw [congr_iff_map_zmod_eq.1 hx.2, map_one, mul_one]
      _ = (Int.castRingHom (ZMod M)).mapMatrix 1 := by rw [← map_mul, Units.inv_mul]

theorem mem_principalCongruence_of_isAut {D : Datum2} {M : ℕ} {γ : IntGL D.n} (h1 : IsAut2 D.L D.y₀ γ) (h2 : sameValueAt M γ.1 1) : γ ∈ D.level2 M :=
  Subgroup.subset_closure ⟨h1, h2⟩

theorem arithmeticAction_mem_domain {D : Datum2} {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : act2 γ y ∈ D.X := by
  show act2 γ y ∈ hermitianDomain2 D.L D.y₀
  rw [← h.2]; exact ⟨y, hy, rfl⟩

theorem ad_int_eq_sum {n : ℕ} (L : LieLattice2 n) (x : Vec2 n ℤ) : ad L ℤ x = ∑ i, x i • L.c i := by
  simp only [ad]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem ad_equivariance_real_of_int {n : ℕ} (L : LieLattice2 n) (g : SquareMatrix n ℤ) (h : ∀ x, g * ad L ℤ x = ad L ℤ (g *ᵥ x) * g) (x : Vec2 n ℝ) :
    g.map (Int.castRingHom ℝ) * ad L ℝ x = ad L ℝ (g.map (Int.castRingHom ℝ) *ᵥ x) * g.map (Int.castRingHom ℝ) := by
  set gReal := g.map (Int.castRingHom ℝ) with hgAux
  set cReal : Fin n → SquareMatrix n ℝ := fun i => (L.c i).map (Int.castRingHom ℝ) with hcR
  have hAdSum2 : ∀ z : Vec2 n ℝ, ad L ℝ z = ∑ i, z i • cReal i := fun z => rfl
  have hb : ∀ i, g * L.c i = (∑ k, g k i • L.c k) * g := fun i => by
    have e := h (Pi.single i 1)
    have e1 : ad L ℤ (Pi.single i 1) = L.c i := by
      rw [ad_int_eq_sum]; simp [Pi.single_apply]
    have e2 : g *ᵥ Pi.single i 1 = fun k => g k i := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, e2, ad_int_eq_sum] at e
    exact e
  have hGRealMulC : ∀ i, gReal * cReal i = (∑ k, (g k i : ℝ) • cReal k) * gReal := fun i => by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (hb i)
    simp only [map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at e
    simp only [hgAux, hcR, e, ← Int.cast_smul_eq_zsmul ℝ]
  calc gReal * ad L ℝ x = ∑ i, x i • (gReal * cReal i) := by
        rw [hAdSum2, Finset.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ i, x i • ((∑ k, (g k i : ℝ) • cReal k) * gReal) := by simp only [hGRealMulC]
    _ = ∑ k, ∑ i, (x i * (g k i : ℝ)) • (cReal k * gReal) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = (∑ k, (gReal *ᵥ x) k • cReal k) * gReal := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, hgAux, Matrix.map_apply, eq_intCast]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = ad L ℝ (gReal *ᵥ x) * gReal := by rw [hAdSum2]

theorem trace_cast_mul_structure {n : ℕ} (L : LieLattice2 n) (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℝ) * (L.c j).map (Int.cast : ℤ → ℝ)).trace = (((L.c i * L.c j).trace : ℤ) : ℝ) := by
  show ((L.c i).map (Int.castRingHom ℝ) * (L.c j).map (Int.castRingHom ℝ)).trace = _
  rw [← Matrix.map_mul]
  simp [Matrix.trace, Matrix.diag]

theorem dot_killing_eq_trace_ad2 {n : ℕ} (L : LieLattice2 n) (u w : Vec2 n ℝ) : u ⬝ᵥ (killingMatrix2 L ℝ *ᵥ w) = (ad L ℝ u * ad L ℝ w).trace := by
  calc u ⬝ᵥ (killingMatrix2 L ℝ *ᵥ w) = ∑ i, ∑ j, u i * w j * (((L.c i * L.c j).trace : ℤ) : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, killingMatrix2, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (ad L ℝ u * ad L ℝ w).trace := by
        simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, trace_cast_mul_structure]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem twisted_killing_form_invariant {n : ℕ} (L : LieLattice2 n) (y : Vec2 n ℝ) (g gi : SquareMatrix n ℝ) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (ha : ∀ x, g * ad L ℝ x = ad L ℝ (g *ᵥ x) * g) (hy : g *ᵥ y = y) (z : Vec2 n ℝ) :
    (g *ᵥ z) ⬝ᵥ (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ (g *ᵥ z)) =
      z ⬝ᵥ (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ z) := by
  set B := (1 + (2 : ℝ) • ad L ℝ y ^ 2) with hBAux
  have hc : Commute g (ad L ℝ y) := by have := ha y; rw [hy] at this; exact this
  have hB : Commute g B := (Commute.one_right g).add_right ((hc.pow_right 2).smul_right 2)
  have hAdConjugation : ∀ w, ad L ℝ (g *ᵥ w) = g * ad L ℝ w * gi := fun w => by
    rw [ha w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : ∀ u w : Vec2 n ℝ, (g *ᵥ u) ⬝ᵥ (killingMatrix2 L ℝ *ᵥ (g *ᵥ w)) = u ⬝ᵥ (killingMatrix2 L ℝ *ᵥ w) := fun u w => by
    rw [dot_killing_eq_trace_ad2, dot_killing_eq_trace_ad2, hAdConjugation, hAdConjugation]
    calc (g * ad L ℝ u * gi * (g * ad L ℝ w * gi)).trace = (g * (ad L ℝ u * ad L ℝ w) * gi).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
      _ = (ad L ℝ u * ad L ℝ w).trace := by rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show B *ᵥ (g *ᵥ z) = g *ᵥ (B *ᵥ z) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.eq], key]

theorem eq_one_of_fixes_point_level_three {D : Datum2} {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {γ : IntGL D.n} (hγ : γ ∈ D.level2 3) (hf : act2 γ y = y) :
    γ = 1 := by
  have hyMem : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  have hQ : (-(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))).PosDef := hyMem.2
  have hmem : ∀ k : ℕ, (γ ^ k).1 ∈ {A : SquareMatrix D.n ℤ | ∀ z : Vec2 D.n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ
      ((-(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ ((-(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ z)} := by
    intro k
    have hPowFixesY : act2 (γ ^ k) y = y := by
      induction k with
      | zero => rw [pow_zero]; exact arithmeticAction_one6 y
      | succ k ih => rw [pow_succ, arithmeticAction_mul7, hf, ih]
    have hk := isAut_and_congr_of_mem (pow_mem hγ k)
    intro z
    refine twisted_killing_form_invariant D.L y _ (((γ ^ k)⁻¹ : IntGL D.n).1.map (Int.castRingHom ℝ)) ?_ ?_ (ad_equivariance_real_of_int D.L _ hk.1.1) hPowFixesY z
    · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b : ℕ, a < b → γ ^ a = γ ^ b → IsOfFinOrder γ := fun a b hab e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, Nat.sub_pos_of_lt hab, by
      rw [← Nat.add_sub_cancel' hab.le, pow_add] at e
      exact (mul_left_cancel (e.symm.trans (mul_one _).symm))⟩
  have hfin : IsOfFinOrder γ := by
    by_contra hno
    have inj : Function.Injective fun k : ℕ => (γ ^ k).1 := by
      intro a b hab
      have e : γ ^ a = γ ^ b := Units.ext hab
      by_contra hNonzero
      rcases Nat.lt_or_gt_of_ne hNonzero with h | h
      · exact hno (key a b h e)
      · exact hno (key b a h e.symm)
    exact Set.infinite_of_injective_forall_mem inj hmem (finite_int_isometries_of_posDef _ hQ)
  exact eq_one_of_finite_order_congr_three γ (isAut_and_congr_of_mem hγ).2 hfin

theorem proportional_trans9 {κ : Type} {a b c : κ → ℂ} (h1 : Siegel2.NonzeroScalarProportional a b) (h2 : Siegel2.NonzeroScalarProportional b c) : Siegel2.NonzeroScalarProportional a c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem ratio_eq_of_proportional3 {κ : Type} {a b : κ → ℂ} (h : Siegel2.NonzeroScalarProportional a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem proportional_of_ratios_fixed {κ : Type} (x : κ → ℂ) (σ : IsIntegralAutomorph) (h : ∀ i j, σ (x i / x j) = x i / x j) :
    Siegel2.NonzeroScalarProportional x (fun i => σ (x i)) := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    have hSigmaXNeZero : σ (x j) ≠ 0 := (map_ne_zero σ).2 hj
    refine ⟨σ (x j) / x j, div_ne_zero hSigmaXNeZero hj, funext fun i => ?_⟩
    have e := h i j
    rw [map_div₀, div_eq_div_iff hSigmaXNeZero hj] at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  · simp only [not_exists, not_not] at hx
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    simp [hx i]

theorem galois_congruences_agree {D : Datum2} (C : D.ThetaFamilyData) {σ : IsIntegralAutomorph} {y : Vec2 D.n ℝ} {u u' : ℕ → SquareMatrix D.n ℤ}
    (hu : C.GaloisCompatibleData σ y y u) (hu' : C.GaloisCompatibleData σ y y u') {N : ℕ} (hN : 0 < N) : sameValueAt N (u N) (u' N) := by
  have hy := (C.wf σ y y u hu).1
  obtain ⟨u₁, h1, hInvRelation⟩ := C.inv σ y y u hu
  have hm := C.mul σ.symm σ y y y u₁ u' h1 hu'
  rw [show σ.symm.trans σ = RingEquiv.refl ℂ from RingEquiv.ext fun a => σ.apply_symm_apply a] at hm
  obtain ⟨γ, hγ, hGammaActionEq, hGammaRepresentation⟩ := (C.one y hy y _).1 hm
  have hGammaEq := eq_one_of_fixes_point_level_three hy hγ hGammaActionEq.symm
  subst hGammaEq
  have e1 : sameValueAt N (u' N * u₁ N) 1 := hGammaRepresentation N hN
  have e2 : sameValueAt N (u₁ N * u N) 1 := hInvRelation N hN
  rw [congr_iff_map_zmod_eq] at e1 e2 ⊢
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N)
      = (Int.castRingHom (ZMod N)).mapMatrix (u' N * u₁ N) * (Int.castRingHom (ZMod N)).mapMatrix (u N) := by
        rw [e1, map_one, one_mul]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) * (Int.castRingHom (ZMod N)).mapMatrix (u₁ N * u N) := by
        rw [map_mul, map_mul, mul_assoc]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) := by rw [e2, map_one, mul_one]

theorem exists_level_three_galois_twist {D : Datum2} (C : D.ThetaFamilyData) {k : TriBits} {y : Vec2 D.n ℝ} (hBounds2 : C.Support2 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {σ : IsIntegralAutomorph} (hk : Invariant2 k σ) (hζ : σ (C.ζ M) = C.ζ M) :
    ∃ γ ∈ D.level2 3, ∃ u, C.GaloisCompatibleData σ y (act2 γ y) u ∧ sameValueAt M (u M) 1 ∧
      Siegel2.NonzeroScalarProportional (fun i => σ (C.θ M y i)) (C.θ M (act2 γ y)) := by
  obtain ⟨hy, -, hYCondition, hr⟩ := hBounds2
  obtain ⟨y', u, hm, hc⟩ := (C.ex M σ hM h3 hζ).1 y hy
  have hconj := (C.ex M σ hM h3 hζ).2 y y' u hm hc
  have hc3 : sameValueAt 3 (u 3) 1 := (C.wf σ y y' u hm).2.2.1
  have hCoordRelation3 := (C.ex 3 σ (by norm_num) dvd_rfl (hk _ hYCondition)).2 y y' u hm hc3
  have hp3 : Siegel2.NonzeroScalarProportional (C.θ 3 y) (C.θ 3 y') :=
    proportional_trans9 (proportional_of_ratios_fixed (C.θ 3 y) σ fun i j => hk _ (hr i j)) hCoordRelation3.2.2
  obtain ⟨γ, hγ, rfl⟩ := ((C.base 3 (by norm_num) dvd_rfl).1.sep y hy y' hconj.2.1).1 hp3
  exact ⟨γ, hγ, u, hm, hc, hconj.2.2⟩

theorem theta_ratio_eq_of_congruent {D : Datum2} (C : D.ThetaFamilyData) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) {y : Vec2 D.n ℝ} (hy : y ∈ D.X)
    {γ γ₀ : IntGL D.n} (hγ : γ ∈ D.level2 3) (hGammaZeroMem : γ₀ ∈ D.level2 3) (he : sameValueAt M γ.1 γ₀.1) (i j : Fin (C.r M)) :
    C.θ M (act2 γ y) i / C.θ M (act2 γ y) j = C.θ M (act2 γ₀ y) i / C.θ M (act2 γ₀ y) j := by
  have hδ : γ * γ₀⁻¹ ∈ D.level2 M := mem_principalCongruence_of_isAut (isAut_and_congr_of_mem (mul_mem hγ (inv_mem hGammaZeroMem))).1 (congr_iff_map_zmod_eq.2 (by
      rw [Units.val_mul, map_mul, congr_iff_map_zmod_eq.1 he, ← map_mul, Units.mul_inv]))
  have hx₀ : act2 γ₀ y ∈ D.X := arithmeticAction_mem_domain (isAut_and_congr_of_mem hGammaZeroMem).1 hy
  have hx : act2 γ y ∈ D.X := arithmeticAction_mem_domain (isAut_and_congr_of_mem hγ).1 hy
  have hSep11 := ((C.base M hM h3).1.sep _ hx₀ _ hx).2 ⟨γ * γ₀⁻¹, hδ, by rw [← arithmeticAction_mul7, inv_mul_cancel_right]⟩
  exact ratio_eq_of_proportional3 hSep11 i j

theorem theta_ratio_isIntegral {D : Datum2} (C : D.ThetaFamilyData) {k : TriBits} {y : Vec2 D.n ℝ} (hBounds2 : C.Support2 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    (i j : Fin (C.r M)) : IsIntegral ℚ (C.θ M y i / C.θ M y j) := by
  have hy := hBounds2.1
  haveI : FiniteDimensional ℚ k := hBounds2.2.1
  have hζ : IsIntegral ℚ (C.ζ M) := (C.base M hM h3).2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {C.ζ M}) := IntermediateField.adjoin.finiteDimensional hζ
  set k' : TriBits := k ⊔ IntermediateField.adjoin ℚ {C.ζ M} with hk'
  haveI : FiniteDimensional ℚ k' := inferInstance
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  let g : SquareMatrix D.n (ZMod M) → ℂ := fun c => if h : ∃ γ ∈ D.level2 3, (Int.castRingHom (ZMod M)).mapMatrix γ.1 = c then
      C.θ M (act2 h.choose y) i / C.θ M (act2 h.choose y) j else 0
  have hOrbitSubsetRange : {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ k'.toSubfield, σ e = e) ∧ z = σ (C.θ M y i / C.θ M y j)} ⊆ Set.range g := by
    rintro z ⟨σ, hσ, rfl⟩
    have hk : Invariant2 k σ := fun a ha => hσ a (le_sup_left (a := k) ha)
    have hSigmaFixesZeta : σ (C.ζ M) = C.ζ M :=
      hσ _ (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ (C.ζ M)))
    obtain ⟨γ, hγ, u, -, -, hSep11⟩ := exists_level_three_galois_twist C hBounds2 hM h3 hk hSigmaFixesZeta
    have hex : ∃ γ' ∈ D.level2 3, (Int.castRingHom (ZMod M)).mapMatrix γ'.1 = (Int.castRingHom (ZMod M)).mapMatrix γ.1 :=
      ⟨γ, hγ, rfl⟩
    refine ⟨(Int.castRingHom (ZMod M)).mapMatrix γ.1, ?_⟩
    simp only [g, dif_pos hex]
    rw [theta_ratio_eq_of_congruent C hM h3 hy hex.choose_spec.1 hγ (congr_iff_map_zmod_eq.2 hex.choose_spec.2) i j, ratio_eq_of_proportional3 hSep11 i j, map_div₀]
  have hSubfieldCountable : Countable k'.toSubfield := (Module.finBasis ℚ k').equivFun.injective.countable
  have halg := (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence k'.toSubfield hSubfieldCountable).2.1 _ ((Set.finite_range g).countable.mono hOrbitSubsetRange)
  have hint : IsIntegral k' (C.θ M y i / C.θ M y j) := IsAlgebraic.isIntegral halg
  exact isIntegral_trans _ hint

theorem exists_field_trivializing_congruence {D : Datum2} (C : D.ThetaFamilyData) {k : TriBits} {y : Vec2 D.n ℝ} (hBounds2 : C.Support2 k y) {M : ℕ} (hM : 0 < M) :
    ∃ E : TriBits, FiniteDimensional ℚ E ∧ ∀ σ u, Invariant2 E σ → C.GaloisCompatibleData σ y y u → sameValueAt M (u M) 1 := by
  have hM' : 0 < 3 * M := by omega
  have h3 : 3 ∣ 3 * M := dvd_mul_right 3 M
  have hy := hBounds2.1
  set S : Set ℂ := insert (C.ζ (3 * M)) (Set.range fun indexPair : Fin (C.r (3 * M)) × Fin (C.r (3 * M)) =>
    C.θ (3 * M) y indexPair.1 / C.θ (3 * M) y indexPair.2) with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ u hE hu => ?_⟩
  · rintro x (rfl | ⟨indexPair, rfl⟩)
    · exact (C.base _ hM' h3).2.isIntegral
    · exact theta_ratio_isIntegral C hBounds2 hM' h3 indexPair.1 indexPair.2
  · have hζ : σ (C.ζ (3 * M)) = C.ζ (3 * M) := hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _))
    have hr : ∀ i j, σ (C.θ (3 * M) y i / C.θ (3 * M) y j) = C.θ (3 * M) y i / C.θ (3 * M) y j := fun i j =>
      hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    obtain ⟨y', u', hm, hc⟩ := (C.ex _ σ hM' h3 hζ).1 y hy
    have hconj := (C.ex _ σ hM' h3 hζ).2 y y' u' hm hc
    have hp : Siegel2.NonzeroScalarProportional (C.θ (3 * M) y) (C.θ (3 * M) y') := proportional_trans9 (proportional_of_ratios_fixed _ σ hr) hconj.2.2
    obtain ⟨γ, hγ, rfl⟩ := ((C.base _ hM' h3).1.sep y hy y' hconj.2.1).1 hp
    have hl := isAut_and_congr_of_mem hγ
    have hGammaMem : γ ∈ D.level2 3 := mem_principalCongruence_of_isAut hl.1 (congr_of_dvd2 h3 hl.2)
    have hb : C.GaloisCompatibleData (RingEquiv.refl ℂ) (act2 γ y) y (fun _ => (γ⁻¹ : IntGL D.n).1) :=
      (C.one _ hconj.2.1 y _).2 ⟨γ⁻¹, inv_mem hGammaMem, by rw [← arithmeticAction_mul7, inv_mul_cancel, arithmeticAction_one6],
        fun N _ i j => by simp⟩
    have hmm := C.mul σ (RingEquiv.refl ℂ) y (act2 γ y) y u' _ hm hb
    rw [show σ.trans (RingEquiv.refl ℂ) = σ from RingEquiv.ext fun _ => rfl] at hmm
    have e1 : sameValueAt M (u M) ((γ⁻¹ : IntGL D.n).1 * u' M) := galois_congruences_agree C hu hmm hM
    have e2 : sameValueAt M (γ⁻¹ : IntGL D.n).1 1 := congr_of_dvd2 (dvd_mul_left M 3) (isAut_and_congr_of_mem (inv_mem hγ)).2
    have hUCongrOne : sameValueAt M (u' M) 1 := by
      have w := (C.wf σ y (act2 γ y) u' hm).2.2.2.1 M (3 * M) hM' (dvd_mul_left M 3)
      rw [congr_iff_map_zmod_eq] at w ⊢
      rw [w]
      exact congr_iff_map_zmod_eq.1 (congr_of_dvd2 (dvd_mul_left M 3) hc)
    rw [congr_iff_map_zmod_eq] at e1 ⊢
    rw [e1, map_mul, congr_iff_map_zmod_eq.1 e2, congr_iff_map_zmod_eq.1 hUCongrOne, map_one, one_mul]

theorem theta_torsion_bounds_hold2 : ThetaTorsionAndClosedSubgroupBounds := fun _ C _ _ hBounds2 _ hM =>
  ⟨fun _ _ _ hu hu' => galois_congruences_agree C hu hu' hM, exists_field_trivializing_congruence C hBounds2 hM⟩

end PureShimura2.hasTranslationInvariantSize
