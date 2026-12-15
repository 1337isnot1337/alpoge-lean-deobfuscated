/- Reading edition
Expresses theta Wronskians as determinants of value-and-gradient matrices, shows how
dividing all functions by a common factor scales the determinant by its (g+1)th power, and
assembles the resulting quotient formula.
-/

module

public import P.AbelianHeights.T.ThetaWronskianRelationStatements
public import P.AbelianHeights.D.DifferentialFormIntegrality
public import P.AbelianHeights.T.ThetaFunctionFieldTopFormComparison
public import P.AbelianHeights.T.ThetaFunctionFieldRealization
public import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation
public import P.AbelianHeights.A.AnalyticZeroSetsAreNull
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
public import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology ThetaFunctionField

private def valueGradientMatrix {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_valueGradient_div {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (hNe27 : q z ≠ 0) :
    (valueGradientMatrix (fun s w => h s w / q w) z).det =
      (valueGradientMatrix h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have hDetOne : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t hLt
      have hNe : a ≠ t := fun h => lt_irrefl _ (h ▸ hLt)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ hLt
      simp [hU, hNe, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv hNe27).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have hDivEqMul : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [hDivEqMul, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have hDerivDiv : valueGradientMatrix (fun s w => h s w / q w) z =
      (q z)⁻¹ • (valueGradientMatrix h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [valueGradientMatrix, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [valueGradientMatrix, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [hDerivDiv, Matrix.det_smul, Matrix.det_mul, hDetOne, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ hNe27), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hNe27),
    one_mul]

private theorem thetaWronskian_eq_det {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → ThetaCharacteristic g M) :
    thetaWronskianDet M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (valueGradientMatrix (fun s w => thetaSeries M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (valueGradientMatrix _ z), thetaWronskianDet]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [valueGradientMatrix, Matrix.reindex_apply]

private theorem det_valueGradient_expand {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (valueGradientMatrix h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [valueGradientMatrix, Matrix.det_succ_column_zero]
  rfl

private theorem formIn_ne_zero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : ImportedTopFormModel L K g) : m.formIn2 L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, hSpan⟩ := deriv_basis_of_separating_basis deriv_independent_and_spanning
    deriv_basis_of_separable_extension L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := DifferentialFormIntegrality.exterior_power_basis_ne_zero (Module.Basis.mk hli hSpan.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [ImportedTopFormModel.formIn2, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem theta_wronskian_quotient_formula : wronskianEvalFormula := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ hM0 b e V hyb hW
  have hBase := theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null
  have hS : AnalyticThetaCone i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (analyticOnNhd_theta_series2 g M τ hτ c).differentiableOn,
    fun Q hQ => hBase g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => thetaSeries M τ z c := hS.differentiable
  set c₀ := zeroCharacteristic (g := g) hM with hc₀
  set r : Fin (g + 1) → thetaFunctionField hM ρ := fun j => thetaRatio2 hM ρ (e j) with hr
  set signOf : Fin (g + 1) → thetaFunctionField hM ρ :=
    fun k => algebraMap L (thetaFunctionField hM ρ) ((-1 : L) ^ (k : ℕ)) with hSignCancel
  have hFamily := fun k : Fin (g + 1) => theta_top_form_comparison analyticOnNhd_theta_series2 hBase g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J hIndexJ hJEv using hFamily
  have hω : (∑ k, signOf k * r k * J k) = V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) := by
    apply smul_left_injective (thetaFunctionField hM ρ) (formIn_ne_zero m₀)
    show (∑ k, signOf k * r k * J k) • m₀.formIn2 L _ =
      (V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) • m₀.formIn2 L _
    rw [mul_smul, ← hW, wedgeOfFunctions, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hIndexJ k, smul_smul]
    simp [hSignCancel, hr]
  have hRhoNeZero : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := theta_not_identically_zero g M τ hτ c₀
    have h1 := thetaPolyFun_eq_zero_of_ker hρ h0 z
    simp [thetaPolynomialEval2, evalThetaPolynomial] at h1
    exact hz h1
  have hEventually : ∀ c, ∀ᶠ z in conullOpenFilter g, ∀ᶠ w in 𝓝 z,
      thetaSeries M τ w c₀ ≠ 0 ∧
        realizeSubfieldElement i τ (thetaRatio2 hM ρ c) w = thetaSeries M τ w c / thetaSeries M τ w c₀ := by
    intro c
    have h1 := eventually_realize_eq_div hS hRhoNeZero (P := X c) (k := ((thetaRatio2 hM ρ c : _) : F)) rfl
    filter_upwards [eventually_eventually_nhds_conullOpen h1] with z hz
    filter_upwards [hz] with w hw
    simpa [thetaPolynomialEval2, evalThetaPolynomial] using hw
  have hSignEventually : ∀ k, ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (signOf k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [hSignCancel]
    simpa using hz
  have hopen : ∀ᶠ z in conullOpenFilter g,
      (∀ k, ∀ᶠ w in 𝓝 z, thetaSeries M τ w c₀ ≠ 0 ∧
        realizeSubfieldElement i τ (r k) w = thetaSeries M τ w (e k) / thetaSeries M τ w c₀) ∧
      (∀ k, realizeSubfieldElement i τ (signOf k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, realizeSubfieldElement i τ (signOf k * r k * J k) z =
        realizeSubfieldElement i τ (signOf k * r k) z * realizeSubfieldElement i τ (J k) z) ∧
      (∀ k, realizeSubfieldElement i τ (signOf k * r k) z = realizeSubfieldElement i τ (signOf k) z * realizeSubfieldElement i τ (r k) z) ∧
      realizeSubfieldElement i τ (∑ k, signOf k * r k * J k) z = ∑ k, realizeSubfieldElement i τ (signOf k * r k * J k) z ∧
      realizeSubfieldElement i τ (V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z =
        realizeSubfieldElement i τ V z * realizeSubfieldElement i τ (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z ∧
      realizeSubfieldElement i τ (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => hEventually (e k)).and ((eventually_all.2 hSignEventually).and
      ((eventually_all.2 fun k => eventually_realize_mul hS (signOf k * r k) (J k)).and
      ((eventually_all.2 fun k => eventually_realize_mul hS (signOf k) (r k)).and
      ((eventually_realize_sum hS Finset.univ fun k => signOf k * r k * J k).and
      ((eventually_realize_mul hS V _).and (eventually_realize_algebraMap hS _))))))
  filter_upwards [ae_of_eventually_conullOpen hopen, hM0, ae_all_iff.2 hJEv] with z hz hEq45 hJ7
  obtain ⟨hZEstimate, hAtomCount, hm1, hUnipotent, hsum, hVBound, hya⟩ := hz
  have hAtPoint := fun k => (hZEstimate k).self_of_nhds
  have hNe27 : thetaSeries M τ z c₀ ≠ 0 := (hAtPoint 0).1
  have hFDerivEq : ∀ k (v : Fin g → ℂ), fderiv ℂ (realizeSubfieldElement i τ (r k)) z v =
      fderiv ℂ (fun w => thetaSeries M τ w (e k) / thetaSeries M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((hZEstimate k).mono fun w hw => hw.2)]
  have hProdEq : realizeSubfieldElement i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      thetaWronskianDet M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        thetaSeries M τ z c₀ ^ (g + 1) := by
    rw [thetaWronskian_eq_det, ← det_valueGradient_div _ _ z (fun s => hdiff _ z) (hdiff _ z) hNe27,
      det_valueGradient_expand, ← hEq45, ← map_pow, ← hya, ← hVBound, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, hUnipotent, hAtomCount, (hAtPoint k).2, mul_assoc, hJ7 k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact hFDerivEq _ _
  have hb : thetaConstant M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have hTwoPiINe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show realizeSubfieldElement i τ V z = _
  rw [normalizedWronskian, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hTwoPiINe) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ hNe27))]
  rw [eq_div_iff (pow_ne_zero _ hNe27)] at hProdEq
  linear_combination hProdEq

end ArithmeticCore.AbelianHeights2
