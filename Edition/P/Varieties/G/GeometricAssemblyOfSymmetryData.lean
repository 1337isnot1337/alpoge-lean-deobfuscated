/- Reading edition
Combines definability of geometric points, canonical data and label symmetry to produce
uniform bounded symmetric labels, yielding two assembled consequences.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false

noncomputable section

open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi

namespace ProjectiveVarieties2.E

attribute [local irreducible] HasIntegralGoodData HasBoundedCoordinateChange SystemData3.UniformBoundStatement4 HasBoundedJacobianData HasBoundedFrameData

theorem WeightedFormula.exists_bounded_certificate_of_good (K : GaloisBasis) (ge : GeometricPointDefinable) (go : CanonicalDataDefinable) (hLabelSymmetry : LabelSymmetryDefinable) (R : ℕ → Prop)
    (hR : ∀ (Γ : EncodedContext) (b : Γ.α → ℕ), bigN Γ b → IsFormula Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : EncodedContext) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), bigN Γ T → bigN Γ E → bigN Γ b → bigN Γ p →
      Vec2 Γ y → Vec2 Γ τ → IsFormula Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    UniformOverData fun D k E => 0 < D.a ∧ R D.b → D.UniformBoundStatement4 k → HasIntegralGoodData (rangeWithZero D.y) (D.N - (D.n + 1)) D.e (determinantForm D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ HasBoundedCoordinateChange k (determinantForm D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : IsFormula Γ fun z => 0 < (D z).a ∧ R (D z).b := isFormula_and2 K (hLogNorm3 K (constants6 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (isNat_sub K hN (isNat_add2 K hn (constants6 1))) hG hy hg
  have h5 : ∀ (Θ : EncodedContext) (σ : Θ.α → Γ.α), HomogeneousSelfMap Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), bigN Θ p → Vec2 Θ τ → IsFormula Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ HasBoundedCoordinateChange (k (σ c)) (determinantForm (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : HomogeneousSelfMap (Γ.finiteIndex fun z => Fin ((D z).s + 1)) (Θ.finiteIndex fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (computable_comp3 K m (index_projection_morphism K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (isIndex_snd K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : HasScaledHomogeneousFamily Θ fun c => (D (σ c)).G := (isPolynomial_pullback K m' hG :)
    have g2 : Vec2 Θ fun c => (D (σ c)).y := (isVector_pullback K m hy :)
    have hGMatrix : Vec2 Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (isVector_pullback K m hg :)
    exact isFormula_and2 K (hQ Θ _ _ _ p _ τ (is_nat_comp K m hT) (is_nat_comp K m hE) (is_nat_comp K m hk) hp g2 hτ)
      (hLabelSymmetry Θ (fun c => D (σ c)) (fun c => k (σ c)) (is_nat_comp K m hs) (is_nat_comp K m hN) (is_nat_comp K m hn) (is_nat_comp K m hd) (is_nat_comp K m ha) (is_nat_comp K m hb)
        (is_nat_comp K m he) (is_nat_comp K m hT) (is_nat_comp K m hk) g1 g2 hGMatrix p τ hp hτ)
  have h4 : IsFormula Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ HasBoundedCoordinateChange (k z) (determinantForm (D z).G) (D z).y τ :=
    isFormula_exists_le K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ HasBoundedCoordinateChange (k z) (determinantForm (D z).G) (D z).y τ)
      fun Δ σ m p hp => is_formula_exists_vector K (sort_fin2 K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        HasBoundedCoordinateChange (k (σ b)) (determinantForm (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (computable_comp3 K m m') (fun c => p (σ' c)) τ (is_nat_comp K m' hp) hτ
  exact isFormula_imp K h1 (isFormula_imp K h2 (isFormula_imp K h3 h4))

theorem geometric_assembly_laws : DefinabilityToolkit → GeometricPointDefinable → CanonicalDataDefinable → LabelSymmetryDefinable → UniformOverData BoundedJacobianCase ∧ (RationalCertificateDefinable → UniformOverData BoundedFrameCase) := fun f ge go hLabelSymmetry =>
  ⟨WeightedFormula.exists_bounded_certificate_of_good f.toGaloisBasis ge go hLabelSymmetry (· = 0) (fun _ _ h => isFormula_congr (hLogNorm3 f.toGaloisBasis h (constants6 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => HasBoundedJacobianData E k y τ) fun Γ _ E b p y τ hT => f.extensionSearchResults Γ _ (sort_fin2 f.toGaloisBasis hT) E b p y τ,
    fun t => WeightedFormula.exists_bounded_certificate_of_good f.toGaloisBasis ge go hLabelSymmetry (0 < ·) (fun _ _ h => hLogNorm3 f.toGaloisBasis (constants6 1) h)
      (fun _ _ E k y τ => HasBoundedFrameData E k y τ) fun Γ _ E b p y τ hT => t Γ _ (sort_fin2 f.toGaloisBasis hT) E b p y τ⟩

end ProjectiveVarieties2.E
