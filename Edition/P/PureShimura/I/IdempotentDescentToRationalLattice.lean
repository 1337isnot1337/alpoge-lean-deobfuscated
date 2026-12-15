/- Reading edition
Uses an idempotent ε commuting with the adjoint image over a number field F to build a
rational Lie lattice, relating its traces and Killing forms to F and bounding its
determinant.
-/

import P.PureShimura.A.AdjointCentralizerAlgebraFacts

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.E.Estimates31
open Matrix Module PureShimura2.L PureShimura2.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {ε : SquareMatrix n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev optionExtend (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev queryKey (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem ad_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem mapMatrix_mulVec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : Vec2 n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem ratCastMatrix_intCast2 (A : Matrix (Fin m) (Fin k) ℤ) : hqMem3 F (queryKey A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem ratVecCast_smul (c : ℚ) (x : Vec2 m ℚ) : padicVal F (c • x) = (c : F) • padicVal F x := funext fun _ => Rat.cast_mul _ _
theorem ratVecCast_sub (x y : Vec2 m ℚ) : padicVal F (x - y) = padicVal F x - padicVal F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure AuxVar2 : Prop where
  cf : ε ∈ adCentralizer L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (optionExtend F)
  inj : ∀ x, P *ᵥ padicVal F x = 0 → x = 0
  jet_block_map_eq_top : ∀ v : Vec2 n (𝓞 F), ∃ x, P *ᵥ padicVal F (matrixCentralizer x) = ε *ᵥ (optionExtend F ∘ v)
theorem localShiftPoint (c : ε ∈ adCentralizer L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ AuxVar2 L ε P := by
  let π : Vec2 n (𝓞 F) →ₗ[ℤ] Vec2 n F := (ε.mulVecLin.toAddMonoidHom.comp ((optionExtend F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v hWitness using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ padicVal F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, padicVal, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (hWitness k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [matrixCentralizer, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace AuxVar2
variable (h : AuxVar2 L ε P)
include h
theorem perm_apply_eq_of_fixes_torsion : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem eq_of_proj_mulVec_eq {x y : Vec2 m ℚ} (e : P *ᵥ padicVal F x = P *ᵥ padicVal F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [ratVecCast_sub, mulVec_sub, e, sub_self]))
theorem eq_of_proj_mul_ratCastMatrix_eq {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * hqMem3 F A = P * hqMem3 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.eq_of_proj_mulVec_eq (by rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, e])
theorem exists_rat_mulVec_eq_proj (w : Vec2 n F) : ∃ x, P *ᵥ padicVal F x = ε *ᵥ w := by
  classical
  obtain ⟨N, hNNeZero, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.jet_block_map_eq_top fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • matrixCentralizer x, ?_⟩
  rw [ratVecCast_smul, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hNNeZero)]
theorem exists_uniform_period_probe (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * hqMem3 F B = ε * A := by
  choose x hx using fun j => h.exists_rat_mulVec_eq_proj fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem exists_int_matrix (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * hqMem3 F (queryKey B) = ε * A.map (optionExtend F) := by
  choose x hx using fun j => h.jet_block_map_eq_top fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem ad_proj_mulVec_mul_eq (v : Vec2 n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [ad_mulVec_of_mem h.cf, mem_centralizer_iff3.1 h.cf, Matrix.mul_assoc, h.perm_apply_eq_of_fixes_torsion]
theorem uniform_points_of_bounds : ∃ L' : LieLattice2 m, IsAdjointIntertwiner L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.exists_int_matrix (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (optionExtend F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (ratCastMatrix_intCast2 _).symm).trans (hc i)).trans ?_
    rw [q, h.ad_proj_mulVec_mul_eq, Matrix.map_mul, ad_map_ringHom, ← Matrix.mul_assoc, mem_centralizer_iff3.1 h.cf, Matrix.mul_assoc, ← e]
  have hConjAd : ∀ x : Vec2 m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_ad_linear, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ padicVal F (matrixCentralizer fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← ratCastMatrix_intCast2 (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.eq_of_proj_mul_ratCastMatrix_eq ?_)⟩, hConjAd⟩
  · have : (matrixCentralizer fun a => c i a j) = (-1 : ℚ) • matrixCentralizer fun a => c j a i := h.eq_of_proj_mulVec_eq (by
      rw [ratVecCast_smul, mulVec_smul, hw, hw, ad_mul_vec_antisymm, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, matrixCentralizer, matrixCentralizer] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, padicVal F (matrixCentralizer fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, padicVal, matrixCentralizer, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [ratCastMatrix_intCast2, ratCastMatrix_intCast2, s, t, hConjAd, hw, ad_bracket_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem translateWitt {A : SquareMatrix n F} {B : SquareMatrix m ℚ} (e : P * hqMem3 F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : Vec2 m ℚ →ₗ[ℚ] Vec2 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ padicVal F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ padicVal F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ padicVal F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.perm_apply_eq_of_fixes_torsion, ratCastMatrix_mulVec, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← trace_restrictScalars_eq_trace_trace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ padicVal F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.exists_rat_mulVec_eq_proj w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : IsAdjointIntertwiner L' L P)
include l
theorem ackermann_bound_add_one_le_of_lt (u v : Vec2 m ℚ) : u ⬝ᵥ killingMatrix2 L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ padicVal F u) ⬝ᵥ killingMatrix2 L F *ᵥ P *ᵥ padicVal F v) := by
  rw [killing_eq_trace_ad_mul, killing_eq_trace_ad_mul]
  refine h.translateWitt ?_ ?_
  · rw [castMatrix_mul6, ← ad_ratCast_eq_ratCastMatrix_ad, ← ad_ratCast_eq_ratCastMatrix_ad, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← mem_centralizer_iff3.1 h.cf, ← ad_mulVec_of_mem h.cf, mulVec_mulVec _ ε, h.perm_apply_eq_of_fixes_torsion]
theorem dualValuation {u : Vec2 m ℚ} {i : Fin n} {t : F} (e : P *ᵥ padicVal F u = ε *ᵥ Pi.single i t) (x : Vec2 m ℚ) :
    u ⬝ᵥ killingMatrix2 L' ℚ *ᵥ x = Algebra.trace ℚ F ((killingMatrix2 L F *ᵥ P *ᵥ padicVal F x) i * t) := by
  rw [h.ackermann_bound_add_one_le_of_lt l, e, killingForm_centralizer_symm h.cf, mulVec_mulVec _ ε, h.perm_apply_eq_of_fixes_torsion, single_dotProduct, mul_comm]
theorem det {J : Vec2 n ℝ} (p : J ∈ periodPoints2 L) : (killingMatrix2 L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.exists_rat_mulVec_eq_proj (Pi.single i ((killingMatrix2 L F *ᵥ P *ᵥ padicVal F x) i)⁻¹)
  have := h.dualValuation l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : Vec2 m ℚ} {z : Vec2 m ℤ} (e : killingMatrix2 L' ℚ *ᵥ x = matrixCentralizer z) : ∃ x', matrixCentralizer x' = ((discr F * (killingMatrix2 L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (killingMatrix2 L F *ᵥ P *ᵥ padicVal F x) i = b := fun i => discr_mul_mem_of_trace_integral fun b => by
    obtain ⟨u, hu⟩ := h.jet_block_map_eq_top (Pi.single i b)
    rw [show optionExtend F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.dualValuation l hu, e]; simp [dotProduct, matrixCentralizer]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.jet_block_map_eq_top ((killingMatrix2 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.eq_of_proj_mulVec_eq ?_⟩
  have s : optionExtend F ∘ b = (discr F : F) • (killingMatrix2 L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ padicVal F x := funext fun i => (hb i).symm
  have t : ((killingMatrix2 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (optionExtend F) = (killingMatrix2 L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (optionExtend F) _
  rw [q, mapMatrix_mulVec, s, t, mulVec_smul, ← adjoin_eq_ev, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.perm_apply_eq_of_fixes_torsion, ratVecCast_smul, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : Vec2 n ℝ} (p : J ∈ periodPoints2 L) : (killingMatrix2 L' ℤ).det.natAbs ≤ ((discr F).natAbs * (killingMatrix2 L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (killingMatrix2 L' ℚ)⁻¹ *ᵥ matrixCentralizer (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : killingMatrix2 L' ℤ * of (fun a i => x i a) = (discr F * (killingMatrix2 L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (killingMatrix2 L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, matrixCentralizer, killingMatrix2]
    · simp only [matrixCentralizer, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (killingMatrix2 L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) p ((Int.cast_det (killingMatrix2 L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end AuxVar2

end PureShimura2.E.Estimates31
