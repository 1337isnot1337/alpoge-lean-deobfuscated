/- Reading edition
Builds matrix identities and invertibility results for relative period maps on subdomains
cut out by an embedding, yielding local analytic charts whose tangent spaces match Lie
algebra images.
-/

import P.MixedShimura.B.BlockConjugationAndLowerParts
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.MemSubvarietyIffCoordInSlice
open Matrix Complex Siegel2 Siegel2.AnalyticUniformization
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : CoordinateFamily G}

theorem scaled_adjoint_product_nonneg (hStabFinite2 : SiegelCoordinateChart) {τ s : CoordinateFamily g} (h : τ ∈ siegelProof g) (hs : s ∈ additional_joint_input_proof τ) {x : CoordinateFamily g} (e : x = s * (τ - matrixConj τ)) :
    ∃ k : CoordinateFamily g, k.PosDef ∧ ((1 - matrixConj x * x) * k).PosDef ∧ ((1 - x * matrixConj x) * k).PosDef := by
  have z := ((hStabFinite2 g τ h).1 τ h).1.2
  have p := hs.2
  rw [(hStabFinite2 g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - matrixConj τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : matrixConj ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - matrixConj x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, conj_conj3, ← neg_sub τ, b, show matrixConj s = sᴴ from congrArg matrixConj hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (matrixConj ((1 - matrixConj x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, conj_conj3, c] at q
  exact ⟨_, z, p, q⟩
theorem isUnit_det_sub_conj2 (hStabFinite2 : SiegelCoordinateChart) {τ τ' : CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) : IsUnit (τ' - matrixConj τ).det := by
  have := ((hStabFinite2 g τ h).2.1 _ ((hStabFinite2 g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem analytic_and_deriv_affine {n : ℕ} (A : CoordinateFamily G) (L : (Fin n → ℂ) →ₗ[ℂ] CoordinateFamily G) (s : Set (Fin n → ℂ)) :
    matrixAnalyticOn ℂ (fun w => A + L w) s ∧ ∀ w y, hNoPrimeFactor ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem of_fderiv_eq_matrix_deriv {n : ℕ} {Φ : (Fin n → ℂ) → CoordinateFamily G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = hNoPrimeFactor ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def siegelCompressionDomain (E : Matrix (Fin G) (Fin g) ℂ) : Set (CoordinateFamily G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ siegelProof g}
abbrev chartDifferenceFactor (E : Matrix (Fin G) (Fin g) ℂ) (T' T : CoordinateFamily G) : CoordinateFamily G := 1 - E * Eᵀ - (T' - matrixConj T) * (E * Eᵀ)
def normalizedCompression (E : Matrix (Fin G) (Fin g) ℂ) (y : CoordinateFamily g) : CoordinateFamily G →ₗ[ℂ] CoordinateFamily g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def IsConjugationAndAdStableLieSubspace (H : MatrixFamily G ℂ) (W : Submodule ℂ (MatrixFamily G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, matrixConj A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (hStabFinite2 : SiegelCoordinateChart) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem conj_sandwich (A : CoordinateFamily G) : matrixConj (Eᵀ * A * E) = Eᵀ * matrixConj A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem sandwich_sub_conj : Eᵀ * (T' - matrixConj T) * E = Eᵀ * T' * E - matrixConj (Eᵀ * T * E) := by rw [conj_sandwich hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem transpose_mul_defect : Eᵀ * chartDifferenceFactor E T' T = -((Eᵀ * T' * E - matrixConj (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← sandwich_sub_conj hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem sandwich_relation (rel : (T' - T) * (1 + E * Eᵀ * X) = chartDifferenceFactor E T T * X) :
    (Eᵀ * T' * E - matrixConj (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - matrixConj (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (chartDifferenceFactor E T T), transpose_mul_defect hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include hStabFinite2
theorem isUnit_defect_matrix (h : T ∈ siegelCompressionDomain E) (h' : T' ∈ siegelCompressionDomain E) : IsUnit (chartDifferenceFactor E T' T) := by
  have n : -(E * (Eᵀ * T' * E - matrixConj (Eᵀ * T * E))⁻¹ * Eᵀ) * chartDifferenceFactor E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, transpose_mul_defect hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (isUnit_det_sub_conj2 hStabFinite2 h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - matrixConj (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - matrixConj T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, chartDifferenceFactor]; abel)
theorem scaled_sandwich_isSymm (h : T ∈ siegelCompressionDomain E) (hyPolar : (chartDifferenceFactor E T T * X).IsSymm) : (normalizedCompression E (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - matrixConj (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : normalizedCompression E (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) X = -((Eᵀ * T * E - matrixConj (Eᵀ * T * E))⁻¹ * (Eᵀ * (chartDifferenceFactor E T T * X) * E) *
      (Eᵀ * T * E - matrixConj (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, transpose_mul_defect hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (isUnit_det_sub_conj2 hStabFinite2 h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, hyPolar.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem is_unit_det_and_mem_of_chart_equation (h : T ∈ siegelCompressionDomain E) (hyPolar : (chartDifferenceFactor E T T * X).IsSymm) (hs : normalizedCompression E (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) X ∈ additional_joint_input_proof (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = chartDifferenceFactor E T T * X → T' ∈ siegelCompressionDomain E := by
  have u := isUnit_det_sub_conj2 hStabFinite2 h.2 h.2
  obtain ⟨a, -, b⟩ := (hStabFinite2 g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - matrixConj (Eᵀ * T * E))⁻¹ + normalizedCompression E _ X) * (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have hSymm : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := hyPolar.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, hSymm, h.1.eq,
      show (matrixConj T)ᵀ = matrixConj T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, hSymm, chartDifferenceFactor] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := sandwich_relation hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ siegelProof g)) a
theorem exists_chart_parameter_of_mem (h : T ∈ siegelCompressionDomain E) (h' : T' ∈ siegelCompressionDomain E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = chartDifferenceFactor E T T * X ∧
    normalizedCompression E (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) X ∈ additional_joint_input_proof (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, chartDifferenceFactor E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_defect_matrix hStabFinite2 hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = chartDifferenceFactor E T T * X := by
    simp only [chartDifferenceFactor] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - matrixConj (Eᵀ * T * E))⁻¹) (sandwich_relation hE hc rel)
  simp only [mul_nonsing_inv _ (isUnit_det_sub_conj2 hStabFinite2 h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ additional_joint_input_proof _)) ((hStabFinite2 g _ h.2).1 _ h'.2).1⟩

theorem chart2 (u1 : hNeg) (hDetNe24 : MatrixInvDetDerivative) {H : CoordinateFamily G → MatrixFamily G ℂ}
    (hH : ∀ T ∈ siegelCompressionDomain E, IsUnit (chartFrame (E * Eᵀ) T).det ∧ H T * chartFrame (E * Eᵀ) T = chartFrame (E * Eᵀ) T * GlobalSections2) (h : T ∈ siegelCompressionDomain E)
    {W : Submodule ℂ (MatrixFamily G ℂ)} (hRelation3 : IsConjugationAndAdStableLieSubspace (H T) W) (hyPolar : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → CoordinateFamily G) (Ξ : Fin n → CoordinateFamily G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ siegelCompressionDomain E | H T' - H T ∈ W}) ∧ matrixAnalyticOn ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : CoordinateFamily G, k.det ≠ 0 ∧ periodGraphInclusion (Φ w) * k = chartFrame (E * Eᵀ) T * fromRows (1 : CoordinateFamily G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', IsConjugationAndAdStableLieSubspace (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ siegelCompressionDomain E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := isUnit_defect_matrix hStabFinite2 hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, IsConjugationAndAdStableLieSubspace (H T) W → ∀ X, chartDifferenceFactor E T T * X ∈ W.map (ev T) ↔ conjugationLinearMap (chartFrame (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [mem_map_eval_iff_exists_lower_block u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, IsConjugationAndAdStableLieSubspace (H T) W → ∀ T' ∈ siegelCompressionDomain E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = chartDifferenceFactor E T T * X → normalizedCompression E _ X ∈ additional_joint_input_proof (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ conjugationLinearMap (chartFrame (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (scaled_adjoint_product_nonneg hStabFinite2 h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (isUnit_det_sub_conj2 hStabFinite2 h.2 h.2)).symm).elim fun k ⟨hAdjointBound, hkAddTwo, hRest⟩ =>
      ratio_scalar_descends u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          sylvester_eq_zero_of_posDef hAdjointBound hkAddTwo hRest (by rw [conj_sandwich hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] CoordinateFamily G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (chartDifferenceFactor E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (chartDifferenceFactor E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have hLMem : ∀ w, chartDifferenceFactor E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have hSurj : ∀ X, conjugationLinearMap (chartFrame (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W hRelation3 X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, hc0Spec, ⟨O, hOrth, hOBound⟩, -⟩ := hStabFinite2 g _ h.2
  let S := normalizedCompression E (Eᵀ * T * E - matrixConj (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' additional_joint_input_proof (Eᵀ * T * E)) => is_unit_det_and_mem_of_chart_equation hStabFinite2 hE hc h (hyPolar _ (hLMem w)) a
  have z : 0 ∈ S ⁻¹' additional_joint_input_proof (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ additional_joint_input_proof _)) ((hStabFinite2 g _ h.2).1 _ h.2).1
  have a1 := analytic_and_deriv_affine T (LinearMap.mulLeft ℂ (matrixConj T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := analytic_and_deriv_affine 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨hAnalyticPart, hNonvanish⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at hNonvanish
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → CoordinateFamily G, Φ = fun w => (T + (matrixConj T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace hAnalyticPart : matrixAnalyticOn ℂ Φ _ := hΦ ▸ hAnalyticPart
  have rel : ∀ w ∈ S ⁻¹' additional_joint_input_proof (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = chartDifferenceFactor E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, chartDifferenceFactor]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' additional_joint_input_proof (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      chartDifferenceFactor E (Φ w) T * L y := fun w a y => by
    rw [of_fderiv_eq_matrix_deriv fun i j => hAnalyticPart i j w a, hΦ]
    refine (congrArg (· * _) (hNonvanish w a y)).trans ?_
    rw [(hDetNe24 ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, chartDifferenceFactor]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((matrixConj T * e + (1 - e)) * L y - (T + (matrixConj T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' additional_joint_input_proof (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, hc0Spec.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, hAnalyticPart,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((isUnit_defect_matrix hStabFinite2 hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (chartDifferenceFactor E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert hOrth.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [hOBound]; exact and_iff_left (scaled_sandwich_isSymm hStabFinite2 hE hc h (hyPolar _ (hLMem w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W hRelation3 _ (m w a) _ (rel w a) a).2 ((e0 W hRelation3 _).1 (hLMem w))⟩
    · obtain ⟨X, r, s⟩ := exists_chart_parameter_of_mem hStabFinite2 hE hc h a
      obtain ⟨w, rfl⟩ := hSurj X ((ln W hRelation3 _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (periodInclusion_mul (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : CoordinateFamily G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [mem_map_eval_iff_exists_lower_block u (rel w a) hRelation3.1 hT hRelation3.2.2 ((e0 W hRelation3 _).1 (hLMem w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (hSurj ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W hRelation3 _).1 (hLMem y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (chartDifferenceFactor E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (CoordinateFamily G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = chartDifferenceFactor E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := ev_conjAct_fromBlocks u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W hRelation3 X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end MixedShimura2.MemSubvarietyIffCoordInSlice
