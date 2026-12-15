/- Reading edition
Constructs a point of order equal to the generating compatible matrix’s determinant whose
cyclic subgroup is preserved by automorphisms fixing both embedded fields.
-/

module
public import P.Consequences.P.PrimitiveIsogenyMatrices
public import P.Consequences.F.FramePeriodLatticeHomothety
public import P.Consequences.C.CyclicCokernelOfPrimitiveMatrix
public import P.Consequences.P.PrimitiveGeneratorsOfCompatibleMatrices
public import P.Consequences.G.GaloisStabilityOfLatticeMultipliers
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentatives
public import P.Consequences.W.WeierstrassUniformizationHom
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem exists_stable_point_of_matrix_generator (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hCompat88 : IsMobiusTransform X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, IsMobiusTransform X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          mapAffinePointTo (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := weierstrassP_surjective_and_fibers
  obtain ⟨sourceLattice, denomCoeff, hLambdaAux2, hca, hPeriodA⟩ := exists_compatible_scaled_period_pair f hΔ a
  obtain ⟨hDimLe2, finalCost, hBInv, hcb, hPeriodB⟩ := exists_compatible_scaled_period_pair f hΔ b
  have hMemAlgebra := mem_scaled_lattice_iff_exists hPeriodA
  have hPreserved2 := mem_scaled_lattice_iff_exists hPeriodB
  set μ := detAutomorphyQuotient X₀ (f.τ a) with hMuDef
  have hμ0 : μ ≠ 0 := det_automorphy_quotient_ne_zero hCompat88
  obtain ⟨hμ₁, hμ₂⟩ := det_quotient_period_coords hCompat88
  have hAux : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, hBetaDef⟩ : ∃ β, β = finalCost / denomCoeff * μ := ⟨_, rfl⟩
  have hBeta : β ≠ 0 := hBetaDef ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have hMult : β ∈ multiplierSubgroup sourceLattice hDimLe2 := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (hMemAlgebra ω).mp hω
    refine (hPreserved2 _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← hAux m k, hBetaDef]
    field_simp
  have hBetaGen : ∀ γ ∈ multiplierSubgroup sourceLattice hDimLe2, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | hGammaNe16
    · exact ⟨0, by simp⟩
    have hγ' : γ * denomCoeff / finalCost ∈ multiplierSubgroup (periodPairOf (f.τ a)) (periodPairOf (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := mem_period_lattice_iff_exists.mp hω
      obtain ⟨u, v, huv⟩ := (hPreserved2 _).mp (hγ _ ((hMemAlgebra _).mpr ⟨m, k, rfl⟩))
      refine mem_period_lattice_iff_exists.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, hXScale⟩ := exists_matrix_of_multiplier hγ' (div_ne_zero (mul_ne_zero hGammaNe16 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [det_automorphy_quotient_zsmul, ← hMuDef, eq_div_iff hcb] at hXScale
    have hγ : γ = k * μ * finalCost / denomCoeff := by
      rw [hXScale]
      field_simp
    rw [hγ, hBetaDef]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ denomCoeff * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = denomCoeff * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ hDimLe2.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [hPreserved2]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc denomCoeff * ((u : ℂ) + v * f.τ b) = denomCoeff / finalCost * (finalCost * (u + v * f.τ b)) := by field_simp
        _ = denomCoeff / finalCost * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [hBetaDef]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, hBetaDef]
      field_simp
  let φ := (weierstrassUniformizationHom hF hLambdaAux2).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have hDetNeZero3 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine common_dvd_generator_is_unit hCompat88 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have hKer : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change weierstrassPoint _ sourceLattice (ℓ w) = 0 ↔ _
    rw [weierstrassPoint_eq_zero_iff hF hLambdaAux2, hMemAlgebra]
    constructor
    · rintro ⟨m, k, hAuxBound6⟩
      rw [hℓ, div_eq_iff hμ0] at hAuxBound6
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← hAux m k]
        exact mul_left_cancel₀ hca (hAuxBound6.trans (by ring))
      obtain ⟨h0, h1⟩ := (int_period_eq_iff (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, hAux]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, hValEq, hcyc⟩ := exists_generator_of_primitive_kernel (hDetNeZero3 ▸ hCompat88.1) hprim φ hKer
  refine ⟨φ w₀, hValEq.trans hDetNeZero3, fun τ h _ hRatioLe ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact hRatioLe y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := hBetaGen _ (map_lattice_multiplier_of_curves_fixed τ hF h hτ₂ hLambdaAux2 hBInv hMult)
  obtain ⟨m, hm⟩ := hBetaGen _ (map_lattice_multiplier_of_curves_fixed τ.symm hF (hsymm h) (hsymm hτ₂) hLambdaAux2 hBInv hMult)
  have hkm2 : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ hBeta h1
  have hpPow : ∀ z, τ β * z ∈ hDimLe2.lattice ↔ β * z ∈ hDimLe2.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkm2 with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair hDimLe2 hBeta
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps (L := sourceLattice) (L' := L') fun ω hω ↦ (hL' ω).mpr (hMult ω hω)
  obtain ⟨L'', s'', hCompression, hs'', e, he⟩ := exists_conjugate_lattice_coset_reps τ hF h hτ₂ hLambdaAux2 hBInv hBeta hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (weierstrassPoint_eq_zero_iff hF hLambdaAux2 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = weierstrassPoint _ sourceLattice t := by
      change weierstrassPoint _ sourceLattice (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, weierstrass_point_add hF hLambdaAux2,
        (weierstrassPoint_eq_zero_iff hF hLambdaAux2 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((hpPow _).mp ((hCompression _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end ArithmeticResults.DegreeTheory
