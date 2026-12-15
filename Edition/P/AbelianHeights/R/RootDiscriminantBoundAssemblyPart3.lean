/- Reading edition
Combines field-extension, Galois, unramifiedness and prime-counting hypotheses into a root
discriminant statement, then joins it with a theta height bound to derive the main
estimate.
-/

module
public import P.AbelianHeights.T.ThetaModelHeightAndDiscriminant

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module Height

theorem root_discriminant_of_components (h₁ : galoisClosureBounded) (h₂ : isGalois_of_stable)
    (h₃ : unramified_of_inertiaTrivial) (h₄ : primeDivisorsNormBound) (h₅ : rootDiscriminantMonotone)
    (h₆ : rootDiscriminantBound) : rootDiscriminantBound2 := by
  intro D d
  choose C₆ hFactorialSpec using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', hLLe, hfin, hNormal, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have hKLe : K ≤ L' := hKL.trans hLLe
  obtain ⟨T, hT, hTSpec⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion hKLe).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' hKLe hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFinrankPos : 0 < finrank ℚ K := Module.finrank_pos
  have hFinrankLeFact : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ hFinrankPos
    exact h1.trans (hNormal.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw hwNeBot hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, hwNeBot⟩
    have hvNotS : v ∉ S := fun hWitness => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ hWitness, rfl⟩)
    have hvNotT : v ∉ T := fun hWitness => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ hWitness, rfl⟩)
    have hFactNotMem : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => hvNotT (hT v h)
    exact h₃ K L' hKLe hstab v (hfix v (hS v hvNotS hFactNotMem))
  have key := hFactorialSpec (finrank ℚ K) K L' rfl hFinrankLeFact ((S ∪ T).image (·.asIdeal)) hunr
  have hImageSum : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hUnionSum : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion hLLe).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hFinrankPos
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hImageSum.trans hUnionSum) (by positivity)
  have hDefEq : normalizedLogNormDiscriminant K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [normalizedLogNormDiscriminant]
    field_simp
    ring
  linarith

theorem main_bound_of_theta_height (hT : thetaHeightDiscriminantBound) (hA : thetaModelFieldControl)
    (hB : rootDiscriminantBound2) : thetaModelHeightBound2 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, hM1Spec⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have h8Dvd : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM h8Dvd d
  obtain ⟨hBSpec, hCB⟩ := hB D d
  choose constOf2 hThetaSpec15 using hM1Spec M hM h1
  refine ⟨D, (8 * g + ε) * hBSpec + ∑ k ∈ Finset.range (D + 1), |constOf2 k|, ?_⟩
  intro K _ X S σ U t u hK hX hGood hExp
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, hLocalAux, hfac, hBounds⟩ := hD K X S σ U t u hK hX hGood hExp
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hLocalAux, hfac, ?_⟩
  have hθ := hThetaSpec15 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK hLocalAux S hBounds
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hRatioLeSum : constOf2 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |constOf2 k| := by
    have a : constOf2 (finrank ℚ L) / finrank ℚ L ≤ |constOf2 (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |constOf2 (finrank ℚ L)| / finrank ℚ L ≤ |constOf2 (finrank ℚ L)| := div_le_self (abs_nonneg _) hFinrankOne
    have c : |constOf2 (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |constOf2 k| :=
      Finset.single_le_sum (f := fun k => |constOf2 k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hLocalAux))
    linarith
  have hCoefNonneg : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have hHeightIneq : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + constOf2 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc hCoefNonneg
  nlinarith

theorem main_bound_of_all_components (hT : thetaHeightDiscriminantBound) (hA : thetaModelFieldControl)
    (h₁ : galoisClosureBounded) (h₂ : isGalois_of_stable) (h₃ : unramified_of_inertiaTrivial)
    (h₄ : primeDivisorsNormBound) (h₅ : rootDiscriminantMonotone) (h₆ : rootDiscriminantBound) :
    thetaModelHeightBound2 :=
  main_bound_of_theta_height hT hA (root_discriminant_of_components h₁ h₂ h₃ h₄ h₅ h₆)

end ArithmeticCore.AbelianHeights2
