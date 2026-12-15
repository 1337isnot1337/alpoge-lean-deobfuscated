/- Reading edition
Bounds eigenvalues of matrices by entry size or skew-adjointness, controls powers and
polynomial evaluations of integer matrices, and combines these with Galois input to prove
uniform point stabilizer bounds.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.A.AdditiveRelationPolynomialFamilies
import P.PureShimura.S.SpecialPointsTorusStabilizers
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.E.EigenvectorsAndFixingAutomorphisms
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Polynomial Matrix PureShimura2.L
open Transfer4 (queryKey Lower2)
variable {n : ℕ} {D : Datum2} {y : Vec2 D.n ℝ}

theorem map_aeval_eq_aeval_map5 {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') (M : SquareMatrix n K) (p : K[X]) :
    (aeval M p).map φ = aeval (M.map φ) (p.map φ) := by
  exact map_aeval_eq_aeval_map (φ := φ) (ψ := φ.mapMatrix) (RingHom.ext fun c => Matrix.ext fun i j => by
    simp [Matrix.algebraMap_matrix_apply, apply_ite φ]) p M
theorem aeval_mulVec_eigen {K : Type} [CommRing K] {M : SquareMatrix n K} {μ : K} {v : Vec2 n K} (h : M *ᵥ v = μ • v) (p : K[X]) :
    aeval M p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, eval_add, add_smul]
  | monomial k c a => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, a, eval_mul_X, smul_smul,
      mul_comm]
theorem eigenvalue_norm_le_card_mul_bound {M : SquareMatrix n ℂ} {t : ℝ} (b : ∀ i j, ‖M i j‖ ≤ t) {μ : ℂ} {v : Vec2 n ℂ} (h : M *ᵥ v = μ • v) (z : v ≠ 0) : ‖μ‖ ≤ n * t := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 z
  have t0 := (norm_nonneg _).trans (b i i)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 z)
  rw [← norm_smul, ← h]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le_of_le (n := fun _ => t * ‖v‖) _ fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (b i j) (norm_le_pi_norm v j) (norm_nonneg _) t0)).trans_eq (by simp [mul_assoc])
theorem eigenvalue_norm_le_of_skew_adjoint {Q A : SquareMatrix n ℝ} (h : Q.PosDef) (s : Aᵀ * Q = -(Q * A)) {t : ℝ} (b : |(A * A).trace| ≤ t) {μ : ℂ} {v : Vec2 n ℂ}
    (e : A.map Complex.ofRealHom *ᵥ v = μ • v) (z : v ≠ 0) : ‖μ‖ ≤ n * (t + 1) := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have k : (P' * A * P)ᵀ = -(P' * A * P) := by
    have j := congrArg transpose i'
    rw [transpose_mul, transpose_one] at j
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * Aᵀ * P'ᵀ * i' - j * P' * A * P
  rw [show (A * A).trace = (P' * A * P * (P' * A * P)).trace by
    rw [← mul_assoc, trace_mul_comm _ P]
    exact congrArg trace (by linear_combination (norm := noncomm_ring) -(i * A * P * P' * A) - A * i * A)] at b
  refine eigenvalue_norm_le_card_mul_bound (M := (P' * A * P).map Complex.ofRealHom) (v := P'.map Complex.ofRealHom *ᵥ v) (fun a l => ?_) (by
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_assoc, i, mul_one, Matrix.map_mul, ← mulVec_mulVec, e, mulVec_smul]) fun w => z (by
      rw [← one_mulVec v, ← Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), ← i, Matrix.map_mul, ← mulVec_mulVec, w,
        mulVec_zero])
  generalize P' * A * P = S at k b
  have : (S * S).trace = -∑ a, ∑ l, S a l ^ 2 := by
    simp only [trace, diag_apply, mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by
      rw [show S l a = -S a l from congrFun (congrFun k a) l]; ring
  have c := (Finset.single_le_sum (f := fun l => S a l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun a => ∑ l, S a l ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
  refine (Complex.norm_real _).trans_le (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [neg_abs_le (S * S).trace]
theorem abs_pow_entry_le {A : SquareMatrix n ℤ} {t : ℕ} (b : ∀ i j, |A i j| ≤ t) (k : ℕ) : ∀ i j, |(A ^ k) i j| ≤ ((n * t) ^ k : ℕ) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs <;> simp
  | succ k ih => intro i j; rw [pow_succ', pow_succ', mul_assoc]; exact LinearGroup.HeightBoundedSubspaces.rowSchedule (b i) fun l => ih l j
theorem transpose_ad_mul (h : y ∈ D.X) {a : Vec2 D.n ℝ} (H : ad D.L ℝ y *ᵥ a = 0) :
    (ad D.L ℝ a)ᵀ * extendModuli D.L y = -(extendModuli D.L y * ad D.L ℝ a) := by
  have c := ad_bracket_eq_commutator (L := D.L) y a
  rw [H, ad_zero] at c
  simp only [extendModuli, twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (killingMatrix2 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c)) -
    ad_transpose_killing (L := D.L) a * (1 + 2 * ad D.L ℝ y ^ 2)

def SubFamily (A : SquareMatrix n ℂ) : Set ℂ := {μ | μ = 0 ∨ ∃ v ≠ 0, A *ᵥ v = μ • v ∨ -A *ᵥ v = μ • v}
theorem toFamily2 (A : SquareMatrix n ℤ) : (SubFamily (A.map (Int.castRingHom ℂ))).Finite ∧ (SubFamily (A.map (Int.castRingHom ℂ))).ncard ≤ 1 + n + n ∧
    ∀ μ ∈ SubFamily (A.map (Int.castRingHom ℂ)), IsIntegral ℤ μ ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ SubFamily (A.map (Int.castRingHom ℂ)) := by
  have m := (monic_X.mul A.charpoly_monic).mul (-A).charpoly_monic
  have k : ∀ (B : SquareMatrix n ℤ) (μ : ℂ) v, v ≠ 0 → B.map (Int.castRingHom ℂ) *ᵥ v = μ • v → aeval μ B.charpoly = 0 := fun B μ v z e => by
    have := aeval_mulVec_eigen e (B.charpoly.map (Int.castRingHom ℂ))
    rw [← map_aeval_eq_aeval_map5, aeval_self_charpoly, Matrix.map_zero _ (map_zero _), zero_mulVec] at this
    exact (eval_map_algebraMap _ _).symm.trans ((smul_eq_zero.1 this.symm).resolve_right z)
  have r : ∀ μ ∈ SubFamily (A.map (Int.castRingHom ℂ)), aeval μ (X * A.charpoly * (-A).charpoly) = 0 := by
    rintro μ (rfl | ⟨v, z, e | e⟩)
    · simp
    · simp [k A μ v z e]
    · simp [k (-A) μ v z (by rwa [Matrix.map_neg _ (map_neg _)])]
  have s : _ ⊆ rootSet _ ℂ := fun μ h => (mem_rootSet_of_ne m.ne_zero).2 (r μ h)
  refine ⟨(rootSet_finite _ _).subset s, (Set.ncard_le_ncard s (rootSet_finite _ _)).trans ((ncard_rootSet_le _ _).trans
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (by simp)) (by simp)))), fun μ h => ⟨⟨_, m, r μ h⟩, fun σ => ?_⟩⟩
  have t : ∀ v, A.map (Int.castRingHom ℂ) *ᵥ (σ ∘ v) = σ ∘ (A.map (Int.castRingHom ℂ) *ᵥ v) := fun v => funext fun i => by
    simp [mulVec, dotProduct]
  refine h.imp (fun e => by rw [e, map_zero]) fun ⟨v, z, e⟩ => ⟨σ ∘ v, fun w => z (funext fun i =>
    (map_eq_zero σ).1 (congrFun w i)), ?_⟩
  simp only [neg_mulVec, neg_eq_iff_eq_neg, t] at e ⊢
  refine e.imp (fun e => ?_) fun e => ?_ <;> rw [e] <;> exact funext fun i => by simp

section
variable (h : y ∈ D.X) {a : Vec2 D.n ℚ} (H : LinearGroup.IsKilledByAd D y a) {A : SquareMatrix D.n ℂ} (hA : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = A)
include h H hA
theorem ex {M M' : SquareMatrix D.n ℂ} (e : ∀ μ ∈ SubFamily A, -μ ∈ SubFamily A → ∀ v, A *ᵥ v = μ • v → M *ᵥ v = M' *ᵥ v) : M = M' := by
  refine LinearGroup.SpecialPointFixing.fiberPerm (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)) (transpose_ad_mul h H) fun μ v k => ?_
  rw [ad_rat_cast_real, show (realMatrix (ad D.L ℚ a)).map Complex.ofReal = A from hA ▸ Matrix.ext fun _ _ => Complex.ofReal_ratCast _] at k
  obtain rfl | z := eq_or_ne v 0
  · rw [mulVec_zero, mulVec_zero]
  · exact e μ (.inr ⟨v, z, .inl k⟩) (.inr ⟨v, z, .inr (by rw [neg_mulVec, k, neg_smul])⟩) v k
theorem first_joint_of_inputs {P : ℚ[X]} (P0 : aeval (0 : ℂ) P = 1) (p : ∀ μ ∈ SubFamily A, ∀ ν ∈ SubFamily A, μ + ν ∈ SubFamily A → aeval (μ + ν) P = aeval μ P * aeval ν P) :
    D.EquivariantBasisChanges D (aeval (ad D.L ℚ a) P) ∧ aeval (ad D.L ℚ a) P * aeval (-ad D.L ℚ a) P = 1 ∧
      ∀ b, ad D.L ℚ a *ᵥ b = 0 → aeval (ad D.L ℚ a) P *ᵥ b = b := by
  have x := @ex D y h a H A hA
  subst hA
  have hMapOfReal : ∀ B : SquareMatrix D.n ℚ, (realMatrix B).map Complex.ofReal = B.map (Rat.cast : ℚ → ℂ) := fun B =>
    Matrix.ext fun i j => Complex.ofReal_ratCast _
  have hr := ad_rat_cast_real (L := D.L) a
  have hc : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) = _ := (ad_complexify _).trans ((congrArg (·.map Complex.ofReal) hr).trans (hMapOfReal _))
  generalize ad D.L ℚ a = A at *
  have hm : harm D.L ((aeval A P).map (Rat.cast : ℚ → ℂ)) := fun z => x fun μ m _ u e => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm z, ad_mul_vec_antisymm (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (x fun ν m' _ w e' => ?_)
    have k : A.map (Rat.cast : ℚ → ℂ) *ᵥ ad D.L ℂ u *ᵥ w = (μ + ν) • ad D.L ℂ u *ᵥ w := by
      rw [← hc, base_scale_input, hc, e, e', ad_smul, smul_mulVec, mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearGroup.SpecialPointFixing.ev e, LinearGroup.SpecialPointFixing.ev e', LinearGroup.SpecialPointFixing.ev k, ad_smul, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ u *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    · rw [p μ m ν m' (.inr ⟨_, z0, .inl k⟩)]
  have i : aeval A P * aeval (-A) P = 1 := map_injective (Rat.castHom ℂ).injective (Matrix.map_mul.trans ((x fun μ m m' v e => by
    have e' : (-A).map (Rat.cast : ℚ → ℂ) *ᵥ v = -μ • v := by rw [Matrix.map_neg _ Rat.cast_neg, neg_mulVec, e, neg_smul]
    rw [← mulVec_mulVec, Rat.coe_castHom, LinearGroup.SpecialPointFixing.ev e', mulVec_smul, LinearGroup.SpecialPointFixing.ev e, smul_smul, ← p _ m' μ m
      (.inl (neg_add_cancel μ)), neg_add_cancel, P0, one_smul, one_mulVec]).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have fx : ∀ v, realMatrix A *ᵥ v = 0 → realMatrix (aeval A P) *ᵥ v = v := fun v k => by
    rw [realMatrix, LinearGroup.SpecialPointFixing.ev (k.trans (zero_smul ℝ v).symm), show aeval (0 : ℝ) P = 1 from Complex.ofReal_injective
      ((aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℚ) 0 P).symm.trans P0), one_smul]
  have j := (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix i).trans realMatrix_one)
  have hm' : harm D.L (realMatrix (aeval A P)) := LinearGroup.SpecialPointFixing.isHom_intMatrixToReal Complex.ofRealHom ((hMapOfReal _).symm ▸ hm :)
  exact ⟨scaleFactor5.SpecialPointStructure.basisChange_iff_entrywise.2 ⟨⟨isUnit_det_of_right_inverse j, hm'⟩, fun _ => scaleFactor5.SpanProjection.restrictedStabilizer hm' j h
    ((fx y (by rw [← hr, ad_mul_vec_antisymm, H, neg_zero])).symm ▸ h)⟩, i, fun b k => funext fun l => Rat.cast_injective (α := ℝ)
      (congrFun ((realMatrix_mulVec_cast _ b).symm.trans (fx _ ((realMatrix_mulVec_cast A b).trans ((congrArg countable_algebraicClosure_rat k).trans (funext fun _ => Rat.cast_zero))))) l)⟩
end

def specializeDivide (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) : ℚ[X] := C (aeval w q)⁻¹ * P.map (eval₂RingHom (Int.castRingHom ℚ) w)
theorem hLePowOne (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) (μ : ℂ) : aeval μ (specializeDivide P q w) = ((aeval w q : ℚ) : ℂ)⁻¹ * (ev P μ).eval (w : ℂ) ∧
    ((aeval w q : ℚ) : ℂ) = (q.map (Int.castRingHom ℂ)).eval (w : ℂ) := by
  refine ⟨?_, (aeval_algebraMap_apply ℂ w q).symm.trans (eval_map_algebraMap q _).symm⟩
  rw [specializeDivide, map_mul, aeval_C, eq_ratCast, Rat.cast_inv]
  exact congrArg _ (RingHom.congr_fun (f := (aeval μ : ℚ[X] →ₐ[ℚ] ℂ).toRingHom.comp (mapRingHom _))
    (g := (evalRingHom (w : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P)
theorem evalTwo (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) (A : SquareMatrix n ℤ) :
    aeval (queryKey A) (specializeDivide P q w) = (aeval w q)⁻¹ • (aeval (A.map C) P).map (aeval w) := by
  rw [specializeDivide, map_mul, aeval_C, ← Algebra.smul_def]
  refine congrArg _ (.trans ?_ (map_aeval_eq_aeval_map5 (eval₂RingHom (Int.castRingHom ℚ) w) _ P).symm)
  exact congrArg (aeval · _) (Matrix.ext fun i j => (eval₂_C (Int.castRingHom ℚ) w).symm)
theorem mulVec_coeff_eigen (P : ℤ[X][X]) (l : ℕ) {A : SquareMatrix n ℤ} {μ : ℂ} {v : Vec2 n ℂ} (h : A.map (Int.castRingHom ℂ) *ᵥ v = μ • v) :
    ((aeval (A.map C) P).map (·.coeff l)).map (Int.castRingHom ℂ) *ᵥ v = (ev P μ).coeff l • v := by
  have := aeval_mulVec_eigen (M := (A.map C).map (mapRingHom (Int.castRingHom ℂ))) (μ := C μ) (v := C ∘ v) (funext fun i => by
    simpa [mulVec, dotProduct] using congrArg C (congrFun h i)) (P.map (mapRingHom (Int.castRingHom ℂ)))
  rw [← map_aeval_eq_aeval_map5] at this
  exact funext fun i => by simpa [mulVec, dotProduct, ev] using congrArg (·.coeff l) (congrFun this i)
theorem aeval_matrix_degree_coeff_bound {P : ℤ[X][X]} {c B t : ℕ} (d : P.natDegree ≤ c) (s : ∀ k, SizeAtMost2 c B (P.coeff k)) {A : SquareMatrix n ℤ} (b : ∀ i j, |A i j| ≤ t)
    (i j : Fin n) : (aeval (A.map C) P i j).natDegree ≤ c ∧
      ∀ l, |(aeval (A.map C) P i j).coeff l| ≤ ((c + 1) * ((B + 2) ^ c * (n * t + 1) ^ c) : ℕ) := by
  have e : aeval (A.map C) P i j = ∑ k : Fin (c + 1), P.coeff k * C ((A ^ (k : ℕ)) i j) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.sum_range, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, map_apply]
  rw [e]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (s k).1, fun l => ?_⟩
  simp only [finsetSum_coeff, coeff_mul_C]
  exact LinearGroup.HeightBoundedSubspaces.rowSchedule (fun k => (s k).2 l) fun k => (abs_pow_entry_le b k i j).trans (Int.ofNat_le.2
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) k.is_le)))

theorem uniform_point_stabilizer_bound (a2 : Siegel2.F.GaloisTransitivity) : uniformPointStabilizerBound := by
  intro D
  obtain ⟨c, E⟩ := finite_doubleCosets_of_bound a2 (1 + D.n + D.n)
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  obtain ⟨c', b⟩ := LinearGroup.HeightBoundedSubspaces.exists_eval_le_pow (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H => ?_⟩
  have hAdCast : ad D.L ℚ (matrixCentralizer a) = queryKey (ad D.L ℤ a) := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    hAdCast ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, hDecomp⟩ := toFamily2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(hDecomp μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (hDecomp μ m).2⟩
  have I := fun {t P q m z₀} (u : BoundedEquationFamily c t (SubFamily ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (specializeDivide P q w) = 1 := by rw [(hLePowOne P q w 0).1, u.zero (.inl rfl), ← (hLePowOne P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (first_joint_of_inputs hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (hLePowOne P q w 0).2] at this
      rw [(hLePowOne P q w _).1, (hLePowOne P q w _).1, (hLePowOne P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact LinearGroup.HeightBoundedSubspaces.rowSchedule k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (eigenvalue_norm_le_card_mul_bound (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, hSizeBound, hMemCover2, u4, -, hSz, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : SquareMatrix D.n ℤ), (∀ μ ∈ SubFamily ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (mulVec_coeff_eigen P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, hSz, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨hMemCover2.1.trans l1, fun i => (hMemCover2.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (aeval_matrix_degree_coeff_bound u1 hSizeBound t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.jets μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.jets μ m).2]
      module
    · rw [← evalTwo, ← hAdCast]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_norm_le_of_skew_adjoint (t := B) (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (transpose_ad_mul hx H) (by
    rw [← killing_eq_trace_ad_mul, show countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a : ℤ) by
      simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_real, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, hMemCover2, -, u4, -, hSz⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hSz
  obtain ⟨i0, hOneLeITwo, hAlphaAddThree, hIndexSpec⟩ := I u _ n
  have d : ∀ M : SquareMatrix D.n ℤ, queryKey (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (queryKey M) (specializeDivide P q z₀) := fun M => by
    rw [evalTwo, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), hOneLeITwo.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hSz) 2, (isUnit_det_of_right_inverse hAlphaAddThree).ne_zero, _, _, hAdCast ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv hAlphaAddThree, hAdCast, queryKey, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, hIndexSpec v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le hMemCover2.1), Finset.sum_range]
    exact LinearGroup.HeightBoundedSubspaces.rowSchedule (fun i => hMemCover2.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : SubFamily _ => aeval μ.1 (specializeDivide P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(hLePowOne P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := aeval_mulVec_eigen ((scaleFactor5.SpecialPointStructure.modularAction (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (matrixCentralizer a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (aeval_mulVec_eigen (LinearGroup.SpecialPointFixing.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← scaleFactor5.SpecialPointStructure.modularAction] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)

end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
