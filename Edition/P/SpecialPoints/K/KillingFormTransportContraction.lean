/- Reading edition
Uses Killing form orthogonality and positivity to prove that projected transport decreases
the twisted quadratic form and derives an auxiliary matrix existence criterion.
-/

import P.SpecialPoints.T.ThetaChartSetupCriteria
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.KillingFormTransport
open Matrix Complex PureShimura2 PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.WronskianJacobian HeightSizeComparisons
open scoped ComplexOrder MatrixOrder
variable {D : Datum2} {y y₁ : Vec2 D.n ℝ} {u v : Vec2 D.n ℂ} {s t : ℂ}

theorem killingForm_apply (u v : Vec2 D.n ℂ) : bounded_generated_field_properties D u v = u ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem hsCompat (u v : Vec2 D.n ℂ) : bounded_generated_field_properties D u v = bounded_generated_field_properties D v u := by rw [killingForm_apply, killingForm_apply, L.killing_symm]
theorem hK6 (h : ∀ u, bounded_generated_field_properties D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.killing_det_ne_zero D.mem) (funext fun i => by
  simpa [killingForm_apply] using h (Pi.single i 1))
theorem star_ad_mulVec (a x : Vec2 D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_ofReal_vec (y : Vec2 D.n ℝ) : star (permutationTags y) = permutationTags y := funext fun _ => conj_ofReal _
theorem re_bilin_star (u v : Vec2 D.n ℂ) : (bounded_generated_field_properties D (star u) (star v)).re = (bounded_generated_field_properties D u v).re := by
  rw [← conj_re (bounded_generated_field_properties D u v)]; simp [killingForm_apply, killingMatrix2, mulVec, dotProduct]
theorem isFormula_set_eq (h : D.complexAdjoint y *ᵥ u = s • u) : D.complexAdjoint y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, Datum2.complexAdjoint, star_ad_mulVec, star_ofReal_vec]
theorem trace_zero_on_real_span (h : D.complexAdjoint y *ᵥ u = s • u) (k : D.complexAdjoint y *ᵥ v = t • v) (n : s + t ≠ 0) : bounded_generated_field_properties D u v = 0 := by
  have := killingForm_ad_skew (D := D) (permutationTags y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem hMem8 (y : Vec2 D.n ℝ) : (D.twistedKillingForm y).map ofReal = -(killingMatrix2 D.L ℂ * (1 + (D.complexAdjoint y * D.complexAdjoint y + D.complexAdjoint y * D.complexAdjoint y))) := by
  rw [Datum2.twistedKillingForm, two_smul, L.killing_complexify, Datum2.complexAdjoint, ad_ofReal_eq_map, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem dotProduct_eq_neg_killing (y : Vec2 D.n ℝ) (u v : Vec2 D.n ℂ) : u ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ v =
    -bounded_generated_field_properties D u (v + (D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ v + D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ v)) := by
  simp only [hMem8, killingForm_apply, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem scaled_adjoint_product_nonneg (h : y ∈ D.X) (e : D.complexAdjoint y *ᵥ v = s • v) (i : s * s = -1) : supportFiltration D y v = (bounded_generated_field_properties D (star v) v).re ∧ 0 ≤ (bounded_generated_field_properties D (star v) v).re := by
  have a : supportFiltration D y v = (bounded_generated_field_properties D (star v) v).re := by
    rw [supportFiltration, dotProduct_eq_neg_killing, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.pos_coeff (mem_periodPoints_of_mem_domain h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
include hc ce
theorem complexAdjoint_e2_co_mulVec_eq_I_smul (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.complexAdjoint y₁ *ᵥ v = I • v) :
    D.complexAdjoint y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    cube_apply_eq_zero (E := (D.complexAdjoint y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) negI_mul_negI (ResidueVector (mem_periodPoints_of_mem_domain h₁)) s v
  have e : ad D.L ℂ (permutationTags y₁) *ᵥ v = I • v := e
  refine k1_2 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ResidueVector (mem_periodPoints_of_mem_domain h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.ad_sub, L.ad_add, L.ad_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.complexAdjoint y *ᵥ _)) ?_
  simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem projected_transport_energy_le (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : Vec2 D.n ℂ) : supportFiltration D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ supportFiltration D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := admissible_of_choice hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have hPairing := adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have b1 := isFormula_set_eq hPairing
  have u1 := adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h) e
  have hStarNegI : star (-I) = I := by simp
  have hStarI : star I = -I := by simp
  rw [hStarNegI] at b1
  have hGenResult := complexAdjoint_e2_co_mulVec_eq_I_smul hc ce h₁ h b1
  have n : bounded_generated_field_properties D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      bounded_generated_field_properties D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [killingForm_projector_adjoint y, positive_proj_eq_self_of_eigen_I hGenResult, killingForm_projector_adjoint y₁, positive_proj_eq_self_of_eigen_I b1]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [Datum2.e2, L.ad_neg, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, killingForm_ad_skew, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (permutationTags β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.ad_add, ← L.ad_smul, x, Lie.residue_partition_sum_mem, star_add, star_smul, star_ofReal_vec, star_ofReal_vec, hStarI]
    exact congrArg _ (by module)
  rw [(scaled_adjoint_product_nonneg h₁ hPairing negI_mul_negI).1, (scaled_adjoint_product_nonneg h u1 negI_mul_negI).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have k1_2 : D.complexAdjoint y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, Datum2.complexAdjoint, shift r, show ad D.L ℂ _ *ᵥ star w = _ from b1, mulVec_smul]; module
  have c1 : D.complexAdjoint y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, Datum2.complexAdjoint, shift r, show ad D.L ℂ _ *ᵥ k = _ from k1_2, mulVec_smul]; module
  have d1 : D.complexAdjoint y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, Datum2.complexAdjoint, shift (isFormula_set_eq r), show ad D.L ℂ _ *ᵥ k = _ from k1_2, mulVec_smul, hStarNegI]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have hAdMulVecSum : ad D.L ℂ (permutationTags β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.pos_coeff hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have hOrthoAdjoint : ∀ z, bounded_generated_field_properties D (star k) (D.complexAdjoint y₁ *ᵥ z) = 0 := fun z => by
    rw [Datum2.complexAdjoint, killingForm_ad_skew, show ad D.L ℂ _ *ᵥ star k = _ from isFormula_set_eq k1_2]; simp
  rw [show (Lie.extendModuli D.L y₁ * (1 - ad D.L ℝ β ^ 2) : SquareMatrix D.n ℝ).map ofReal = (D.twistedKillingForm y₁).map ofReal * (1 - ad D.L ℂ (permutationTags β) * ad D.L ℂ (permutationTags β)) by
    rw [ad_ofReal_eq_map, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, dotProduct_eq_neg_killing, map_add, map_add, hOrthoAdjoint, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, killingForm_ad_skew, hAdMulVecSum, ← star_ofReal_vec β, ← star_ad_mulVec, hAdMulVecSum] at p1
  have hFormulaSet := isFormula_set_eq hGenResult
  rw [hStarI] at hFormulaSet
  have p2 := (scaled_adjoint_product_nonneg h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, hFormulaSet, smul_sub]) negI_mul_negI).2
  have hEquivRes := (scaled_adjoint_product_nonneg h₁ d1 I_mul_I).2
  have q := re_bilin_star u (D.e2 ξ *ᵥ star w)
  rw [hsCompat u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    hsCompat (D.e2 ξ *ᵥ star w), B] at p2
  have hTwoINe : I + I ≠ 0 := by simp [← two_mul]
  have hNegTwoINe : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, hsCompat w (star w), trace_zero_on_real_span hPairing k1_2 (by simp), trace_zero_on_real_span hPairing c1 hNegTwoINe, trace_zero_on_real_span (isFormula_set_eq k1_2) b1 (by simp),
    trace_zero_on_real_span (isFormula_set_eq k1_2) c1 (by simp), trace_zero_on_real_span (isFormula_set_eq c1) b1 (hStarNegI.symm ▸ hTwoINe), trace_zero_on_real_span (isFormula_set_eq c1) k1_2 (by simp), trace_zero_on_real_span (isFormula_set_eq c1) d1 (hStarNegI.symm ▸ hTwoINe),
    trace_zero_on_real_span (isFormula_set_eq d1) c1 (hStarI.symm ▸ hNegTwoINe), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem exists_supported_translate_relation : ProjectedTransportBound := fun D y h y₁ h₁ e => by
  have := scaled_adjoint_product_nonneg h (adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h) e) negI_mul_negI
  linarith [projected_transport_energy_le hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem eq_zero_of_posDef_conj {n : ℕ} {Q W Z : SquareMatrix n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', b1⟩ := b.exists_right_inv
  have hMulComm := mul_eq_one_comm.1 b1
  have hConjMulEq : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, b1, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + hConjMulEq * B * W * B', trace_mul_comm, ← mul_assoc, hMulComm, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - hMulComm * Z * B' * B - Z * hMulComm
theorem mid (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (hScale41 : scaleFactor5.CompactProjectionLaws) : ExistsCommutingIdempotentInverse := fun D => by
  obtain ⟨E, i, -⟩ := hIdempotentExists D
  obtain ⟨e1, e2, -⟩ := hScale41 D E i
  have hAnnihilatesE : ∀ A : SquareMatrix D.n ℂ, (∀ y ∈ D.X, A *ᵥ permutationTags y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : Vec2 D.n ℂ) = permutationTags (Pi.single j 1) from funext fun k => by
      simp [permutationTags, Pi.single_apply, apply_ite ofReal], ← L.complexify_mulVec2]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (complexifyLinear _)))).2 h (i.2 _).1
  have hConjTransposeE : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have hEIdem : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have hEMulAdj : E.map ofReal * D.complexAdjoint D.y₀ = D.complexAdjoint D.y₀ := (e2 _).1.trans (by rw [← L.complexify_mulVec2, i.1 _ basePoint_mem]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have hECommAdj : E * D.complexAdjoint D.y₀ = D.complexAdjoint D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) hEIdem, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, hEMulAdj, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.bracket2 D.y₀ *ᵥ v = -(D.complexAdjoint D.y₀ *ᵥ D.complexAdjoint D.y₀ *ᵥ v) := fun v => by rw [holoProj_mulVec_eq, antiholoProj_mulVec_eq]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + bounded_generated_field_properties D u ((1 - E) *ᵥ x) +
      2⁻¹ * bounded_generated_field_properties D u (D.complexAdjoint D.y₀ *ᵥ D.complexAdjoint D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (bounded_generated_field_properties D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, killingForm_apply, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.killing_det_ne_zero D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.complexAdjoint D.y₀ * A = A * D.complexAdjoint D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.complexAdjoint D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.matrix_ext_of_dot_mul_vec fun u v => by rw [← mulVec_mulVec, adjoint_holoProj_eigen D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have hAdjMulVecZero : D.complexAdjoint D.y₀ *ᵥ x = 0 := hK6 fun u => by
    have := t (ad D.L ℂ (permutationTags D.y₀) *ᵥ u)
    rw [L.ad_bracket_eq_commutator, ← Datum2.complexAdjoint, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.complexAdjoint _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, Datum2.complexAdjoint, hsCompat (_ *ᵥ u), hsCompat (_ *ᵥ u), killingForm_ad_skew, killingForm_ad_skew,
      ResidueVector D.mem, mulVec_mulVec, ← Datum2.complexAdjoint, mul_sub, ← hECommAdj, hEMulAdj, hsCompat (-_)] at this
    simpa using this
  have hKernelCommute : ∀ x, D.complexAdjoint D.y₀ *ᵥ x = 0 → D.complexAdjoint D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.complexAdjoint D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.ad_bracket_eq_commutator _ x).symm.trans ((congrArg _ h).trans L.ad_zero))
  have a1 := hKernelCommute x hAdjMulVecZero
  have a2 := hKernelCommute (star x) (by rw [Datum2.complexAdjoint, ← star_ofReal_vec, ← star_ad_mulVec, ← Datum2.complexAdjoint, hAdjMulVecZero, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * killingMatrix2 D.L ℂ = -(killingMatrix2 D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.ad_transpose_killing _)
  have h1 : (D.complexAdjoint D.y₀)ᴴ * killingMatrix2 D.L ℂ = -(killingMatrix2 D.L ℂ * D.complexAdjoint D.y₀) := by rw [Datum2.complexAdjoint, h0, star_ofReal_vec]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * E := L.matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.killing_eq_trace_ad_mul, L.killing_eq_trace_ad_mul, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [Datum2.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, hConjTransposeE, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (killingMatrix2 D.L ℂ), neg_mul, neg_neg]
    simp
  have hEFixesPm : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [Datum2.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, hEMulAdj]
  have hProjEq := (cp E hECommAdj.symm).trans hEFixesPm
  have id := L.lowerProj_idempotent (D := D) D.mem
  have tr := t (star x)
  rw [hAdjMulVecZero, mulVec_zero, map_zero, mul_zero, add_zero, killingForm_apply, L.killing_eq_trace_ad_mul, sub_mulVec, one_mulVec, L.ad_sub, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have hCommX := cm x
  have hCommStarX := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine eq_zero_of_posDef_conj (L.pos_coeff (M := D.twistedKillingForm D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have hProjAdj := cp _ rfl
    rw [hMem8, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.complexAdjoint D.y₀ = J, D.pm D.y₀ = P, killingMatrix2 D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J hProjAdj hECommAdj).mul_right (this J hProjAdj hECommAdj)
      exact ((this _ p2 hCommStarX).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 hCommX)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have hIdempotent : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + hEIdem - hEFixesPm - hProjEq
    have hProdIdentity : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [hProdIdentity]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * hIdempotent +
      K * c2.eq * A * N
  have hAdMulPmZero : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * hEFixesPm
  have hAdKillsV : ∀ v, ad D.L ℂ x *ᵥ D.bracket2 D.y₀ *ᵥ v = 0 := fun v => hK6 fun u => by
    rw [killingForm_ad_skew, hsCompat, ← killingForm_projector_adjoint, mulVec_mulVec, p1, hAdMulPmZero, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.eq_zero_of_ad_eq_zero D.mem ?_)
  have hAdZero := hAnnihilatesE (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := admissible_of_choice hc ce basePoint_mem h
    have k : ad D.L ℂ x *ᵥ permutationTags β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (permutationTags β))
      simp only [mulVec_add, hAdKillsV, mulVec_mulVec _ _ (D.pm _), hAdMulPmZero, zero_mulVec, add_zero, Datum2.complexAdjoint, ad_ofReal_mulVec_ofReal, mem_pp_iff2.1 b.1] at this
      rwa [ofReal_eq_complexify, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (permutationTags β) = ad D.L ℂ (permutationTags β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.ad_bracket_eq_commutator x _).symm.trans ((congrArg _ k).trans L.ad_zero))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (scaleParameter b).isUnit)
    rw [Lie.constrainedValue, L.complexify_mulVec2, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← ad_ofReal_eq_map] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (permutationTags β))) = N * (1 + ad D.L ℂ (permutationTags β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (permutationTags β))) + N * c * N * (1 + ad D.L ℂ (permutationTags β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (permutationTags β)) + N * c, ← mulVec_mulVec, L.ad_mul_vec_antisymm, show ad D.L ℂ _ *ᵥ x = _ from hAdjMulVecZero, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - hAdMulPmZero + hAdZero

end PureShimuraBounds2.ThetaChartSetup.KillingFormTransport
