/- Reading edition
Shows uniformly over parameter families that the existence of a nonzero scaling, effective
value representations and approximation certificates for Gaussian filtration data is
expressible by a formula.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableFamilyQuantifierLemmas

set_option autoImplicit false
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta.DefinabilityApi DiagonalCoefficientSums

theorem GaussianFiltration.den (K : GaloisBasis) (val : Vojta.BoundedValueFormulas) (weightedColumnBlocks : LocalChartDefinable) {Γ : EncodedContext} (D : Γ.α → SystemData3) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : bigN Γ fun z => (D z).s) (hN : bigN Γ fun z => (D z).N)
    (hn : bigN Γ fun z => (D z).n) (ha : bigN Γ fun z => (D z).a) (hb : bigN Γ fun z => (D z).b) (hT : bigN Γ fun z => (D z).T) (hk : bigN Γ k) (hG : HasScaledHomogeneousFamily Γ fun z => (D z).G)
    (hy : Vec2 Γ fun z => (D z).y) (hu : AdmissibleSubspaceSequence Γ u) : IsFormula Γ fun z => u z ≠ 0 ∧ Vojta.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, IsEffectiveCanonicalCertificate {t | Vojta.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ HasIntegralPointFrame {t | Vojta.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := sort_fin2 K (bigN_succ K hs)
  have T := sort_fin2 K hT
  have w := morphism_sigma_fst K Γ fun _ => Unit
  have hValSetDef : IsSizeBounded2 Γ fun z => {t | Vojta.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (hOrth3 K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (is_nat_comp K w hk) (isVector_pullback K w hy :) (segmentProfile K (hAbsBound4 K w hu) (is_scalar_unit_coordinate K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | Vojta.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at hValSetDef ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := isFormula_exists_le K hk (Φ := fun z e' => ∃ γ, IsEffectiveCanonicalCertificate (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    weightedColumnBlocks Δ _ (hOrth3 K m J) _ (fun b => (D (σ b)).G) (is_nat_comp K m hN) (expansion_reindex_family K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m hValSetDef :) (is_nat_comp K m hn) (is_nat_comp K m ha) (is_nat_comp K m hb) (is_nat_comp K m hk) he
  have h3 := is_formula_exists_invertible_matrix_eval_zero K J hN (fun z => (D z).G) hG (fun z t => MonomialExponents (Z z) (k z) t) fun Δ σ m t ht => isFormula_exists_power_relation K (Z := fun b => Z (σ b)) (pS K m hValSetDef :) (is_nat_comp K m hk) ht
  exact (isFormula_and2 K (isFormula_ne_zero K hu) (isFormula_and2 K h1 (isFormula_and2 K h2 h3)) :)

theorem denominator_condition_is_formula : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → GeometricPointDefinable → LocalChartDefinable → UniformOverData CertificateFromGeometricPoint := by
  intro f mem _ hAux weightedColumnBlocks Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.toGaloisBasis
  have h1 := hAux Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (sort_fin2 K hT)).1 (fun z => (D z).y) hy
  have h2 := hActive K (sort_fin2 K (bigN_succ K hs)) (Φ := fun z j => HasBoundedDegreeCoeffsIn (rangeWithZero (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (hOrth3 K m (sort_fin2 K hN))).2 (fun b => rangeWithZero (D (τ b)).y) _ _ (pS K m en :) (hPointwise6 K (fun z => (D z).G) m hG hj) (is_nat_comp K m hd)).2.1
  have h3 := xc K (Φ := fun z u => u ≠ 0 ∧ Vojta.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, IsEffectiveCanonicalCertificate {t | Vojta.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    HasIntegralPointFrame {t | Vojta.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => GaussianFiltration.den K f.denominatorInput weightedColumnBlocks (fun b => D (σ b)) (is_nat_comp K m hs :) (is_nat_comp K m hN :) (is_nat_comp K m hn :) (is_nat_comp K m ha :) (is_nat_comp K m hb :)
      (is_nat_comp K m hT :) (is_nat_comp K m hk) (expansion_reindex_family K (fun z => (D z).G) m hG) (isVector_pullback K m hy :) hu
  exact (isFormula_imp K h1 (isFormula_imp K h2 h3) :)
end ProjectiveVarieties2.E
