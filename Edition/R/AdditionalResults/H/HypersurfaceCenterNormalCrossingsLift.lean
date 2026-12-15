/- Reading edition
Uses Jacobian determinants and compatible coordinate charts to lift a center with normal
crossings on a hypersurface to the ambient scheme.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.J.JacobianChartChangesAndPartialDerivatives
import R.AdditionalResults.N.NormalCrossingsCentersInHypersurfaces
import R.AdditionalResults.D.DerivationDescentAndJacobianMinors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.B.BoundaryChartsOnNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsCenterExtension
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

section LocalCoordinates3

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem appLE_restrict_preimage {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end LocalCoordinates3

section BoundaryCharts

variable {X : Scheme.{u}}

theorem restrict_mem_primeIdealOf_iff {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := mem_basic_open_of_not_mem_prime hU (hVU hx) f hf
    refine not_mem_basicOpen_of_mem_prime hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      mem_basic_open_of_not_mem_prime hV hx _ hf
    rw [hbo] at hxb
    exact not_mem_basicOpen_of_mem_prime hU (hVU hx) f hmem hxb.2

end BoundaryCharts

section CoordinateIdeals

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_deriv_mul_sub_det_mul_prod_mem {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have hMatrixEq5 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with hWitness | hxb
    · simp [Matrix.mul_diagonal, hWitness]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, hMatrixEq5,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem det_deriv_notMem_comap_of_unit {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (hCommute37 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (hDetEq22 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have hMatrixEq5 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [hCommute37, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, hMatrixEq5]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := det_deriv_mul_sub_det_mul_prod_mem (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (hDetEq22.mul hp))

end CoordinateIdeals

section LocalModels2

theorem differential_det_eq_partial_det (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (CoordinateDerivations2.differentialBasis k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => CoordinateDerivations2.partialDerivation2 k ι S i (w j)).det := by
  have hM : (CoordinateDerivations2.differentialBasis k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => CoordinateDerivations2.partialDerivation2 k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [CoordinateDerivations2.partial_derivation_apply]
  rw [Module.Basis.det_apply, hM]

end LocalModels2

section TameRamification

private theorem primeIdealOf_image_eq_comap {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      mem_basic_open_of_not_mem_prime hW hy _ hcon
    rw [← hbo s] at hyb
    exact not_mem_basicOpen_of_mem_prime hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      mem_basic_open_of_not_mem_prime hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact not_mem_basicOpen_of_mem_prime hW hy _ hs hyb

private theorem exists_subscheme_point_of_support {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem exists_basicOpen_preimage_inside {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have hAffine : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_open_preimage_subscheme H hU
  obtain ⟨g, hgLe, hyg⟩ :=
    hAffine.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans hgLe inf_le_left

private theorem span_image_eq_of_unit_mul {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem extend_coordinate_matching_equiv {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (hCoordInj : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (hReducedCoordInj : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (hAvoid10 : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (hCovered : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ idx32 : {idx32 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨idx32, i₀, hi₀, hGammaEq2⟩
    obtain ⟨b, hb⟩ := hCovered i₀ hi₀ _ hGammaEq2
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := hCoordInj i₀ i hi₀ hi _ hGammaEq2 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ hValEq
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [hValEq]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := hReducedCoordInj i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {idx32 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ idx32, g idx32 = b}, ∀ idx32, ((e1 idx32 : {b : Fin m // ∃ idx32, g idx32 = b}) : Fin m)
        = g idx32 := by
    refine ⟨Equiv.ofBijective (fun idx32 => ⟨g idx32, ⟨idx32, rfl⟩⟩) ⟨?_, ?_⟩, fun idx32 => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, idx32, rfl⟩
      exact ⟨idx32, rfl⟩
  obtain ⟨e1, heOneSpec⟩ := he1
  have hCardCompl : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {idx32 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {idx32 : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ idx32, g idx32 = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ idx32, g idx32 = b} :=
    Fintype.card_subtype_compl _
  have hCardCongr := Fintype.card_congr e1
  have hCardFin : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {idx32 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((idx32 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ idx32, g idx32 = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (idx32 : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((idx32 : Fin n))), σ idx32 = g ⟨idx32, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun idx32 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((idx32 : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ idx32, g idx32 = b))), ?_⟩
    intro idx32 hQ
    have hsymm : (Equiv.sumCompl (fun idx32 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((idx32 : Fin n)))).symm idx32 = Sum.inl ⟨idx32, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ idx32, g idx32 = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun idx32 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((idx32 : Fin n)))).symm idx32)) = g ⟨idx32, hQ⟩
    rw [hsymm]
    show ((e1 ⟨idx32, hQ⟩ : {b : Fin m // ∃ idx32, g idx32 = b}) : Fin m) = g ⟨idx32, hQ⟩
    exact heOneSpec ⟨idx32, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have hNe : j ≠ j₀ := by
    intro hcon
    exact hAvoid10 i hi (by rw [hγ, hcon])
  have hExistsIdx : ∃ i', i' < len ∧ γ i' = some (((⟨j, hNe⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, hNe⟩, hExistsIdx⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, hNe⟩, hExistsIdx⟩ i hi hγ).symm.trans hb)
  have hSigmaEq : σ ⟨j, hNe⟩ = b := by
    rw [hσ ⟨j, hNe⟩ hExistsIdx, hgb]
  have hfin : σ.symm b = ⟨j, hNe⟩ := by
    rw [← hSigmaEq, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end TameRamification

section Bounds25

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem chartPartial_comap_hypersurface {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : restrictIdeal2 H U = c.coordinateIdeal {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (chartPartial hU c (complementIndex2 n {j₀} i) r)
      = chartPartial (affine_open_preimage_subscheme H hU)
          (c.coordinateSubschemeChart hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have hAffine : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_open_preimage_subscheme H hU
  let ambientAlgebra : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let subschemeAlgebra : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    sectionsAlgebra4 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let polyAlgebra3 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have hPolyTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.is_scalar_tower
  have hPolyFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  let algPolyKW : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.coordinateSubschemeChart hU H {j₀} hH).algebra
  have hTowerPolyW : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.coordinateSubschemeChart hU H {j₀} hH).is_scalar_tower
  have hEtalePolyW : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.coordinateSubschemeChart hU H {j₀} hH).algebra_formally_etale hAffine
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact app_le_base_ring_hom_apply k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have hSurj10 : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have hKerSpan : RingHom.ker π.toRingHom = Ideal.span ({c.coord2 j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.coord2 '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_span_coords hU H {j₀} hH
    have h3 : (c.coord2 '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.coord2 j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have hNonzero : complementIndex2 n {j₀} i ≠ j₀ := by
    have hnm := complement_index_not_mem n {j₀} i
    simpa using hnm
  have hD0 : (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complementIndex2 n {j₀} i))) (c.coord2 j₀) = 0 := by
    rw [← c.algebra_coord_eq_chart_coord j₀]
    refine CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complementIndex2 n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact hNonzero (congrArg ULift.down hcon)
  set δ := CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complementIndex2 n {j₀} i)) with hDeltaDef
  set δ' := descendDerivation π hSurj10 (c.coord2 j₀) hKerSpan δ hD0 with hDeltaDef5
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    descendDerivation_apply π hSurj10 (c.coord2 j₀) hKerSpan δ hD0 z
  have hAllB : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (CoordinateDerivations2.coord2 k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : CoordinateDerivations2.coord2 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.coordinateSubschemeChart hU H {j₀} hH).coord2 b.down :=
      (c.coordinateSubschemeChart hU H {j₀} hH).algebra_coord_eq_chart_coord b.down
    have hcd : (c.coordinateSubschemeChart hU H {j₀} hH).coord2 b.down
        = π (c.coord2 (complementIndex2 n {j₀} b.down)) :=
      EtaleCoordinateChart.coordinate_subscheme_chart_coord c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.coord2 (complementIndex2 n {j₀} b.down)) = 1 := by
        rw [hb, hDeltaDef, ← c.algebra_coord_eq_chart_coord (complementIndex2 n {j₀} i)]
        exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complementIndex2 n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.coord2 (complementIndex2 n {j₀} b.down)) = 0 := by
        rw [hDeltaDef, ← c.algebra_coord_eq_chart_coord (complementIndex2 n {j₀} b.down)]
        refine CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complementIndex2 n {j₀} i)) (ULift.up (complementIndex2 n {j₀} b.down)) ?_
        intro hcon
        exact hb ((complementIndex2 n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have hDeltaEq5 : δ' = CoordinateDerivations2.partialDerivation2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [CoordinateDerivations2.derivation_eq_sum_partials k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [hAllB]
  show π (δ r) = CoordinateDerivations2.partialDerivation2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← hDeltaEq5]
  exact (hdesc r).symm

end Bounds25

section Preliminaries9

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem hypersurface_center_chart_data (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : IsSimpleNormalCrossings p (H :: N))
    (hDataZ : CenterHasNormalCrossings (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    HypersurfaceCenterChartData p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (ideal_le_subscheme_comp_ker H Z) hx
  have hSubschemeSmooth2 : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have hSubschemeFiniteType : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := exists_subscheme_point_of_support H hxH
  obtain ⟨U₀, hxU0, n₀, c₀, a₀, hLocalSpec, hCoordNone, hCoordSome⟩ := hN.2 x
  obtain ⟨U₁, hU₁, hxU1, hOpenLe⟩ := exists_isAffineOpen_mem_and_subset hxU0
  have hRestrictedCoords : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → restrictIdeal2 ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          restrictIdeal2 ((H :: N)[i]'hi) U₁ = (c₀.restrict2 hOpenLe).coordinateIdeal {j}) := by
    intro i hi
    exact ⟨fun hn => restrict_ideal_top_of_le _ hOpenLe (hCoordNone i hi hn),
      fun j hj => restrict_coordinate_ideal_of_le hOpenLe c₀ _ {j} (hCoordSome i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, hTop⟩ :=
    exists_chart_with_vanishing_coords (H :: N) x U₁ hU₁ hxU1 (c₀.restrict2 hOpenLe) a₀ hRestrictedCoords
      (fun i i' hi hi' j h1 h2 => hLocalSpec i hi i' hi' j h1 h2)
  have hConsLengthPos : 0 < (H :: N).length := by simp
  have hRestrictHead : restrictIdeal2 ((H :: N)[0]'hConsLengthPos) U = restrictIdeal2 H U := by simp
  obtain ⟨j₀, hAvoid10⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (not_mem_support_of_restrict_ideal_eq_top H U x hxU ?_)
        rw [← hRestrictHead]
        exact (hdesc 0 hConsLengthPos).1 hc
    | some j => exact ⟨j, rfl⟩
  have hRestrictH : restrictIdeal2 H U = c.coordinateIdeal {j₀} := by
    rw [← hRestrictHead]
    exact (hdesc 0 hConsLengthPos).2 j₀ hAvoid10
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have hAffine : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_open_preimage_subscheme H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (hAffine.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hPointEq11 : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← hPointEq11]
    exact primeIdealOf_image_eq_comap H.subschemeι hU hAffine hyU
  have hySupp : y ∈ Z.support := by
    refine mem_support_of_ideal_le_prime Z hAffine hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have hbMem : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [subscheme_comp_ker_ideal H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_le_prime_of_mem_support (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx hbMem
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', hInjective, hNoneEq, hSomeCoord, hComapTop⟩ := hDataZ y hySupp
  obtain ⟨V₁, hV₁, hyMemVOne, hVOneLe⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', hAffineU, hyPre, hPreimageLeVOne, hULe⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := exists_basicOpen_preimage_inside H hU V₁ hyU hyMemVOne
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have hxU2 : x ∈ U' := by
    rw [← hyx]
    exact hyPre
  have hAffinePre : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := affine_open_preimage_subscheme H hAffineU
  have hRestrictH2 : restrictIdeal2 H U' = (c.restrict2 hULe).coordinateIdeal {j₀} :=
    restrict_coordinate_ideal_of_le hULe c H {j₀} hRestrictH
  have hRestrictedZIdeal : restrictIdeal2 Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coordinateIdeal S' := by
    have h1 : restrictIdeal2 Z V₁ = (c'.restrict2 hVOneLe).coordinateIdeal S' :=
      restrict_coordinate_ideal_of_le hVOneLe c' Z S' hComapTop
    exact restrict_coordinate_ideal_of_le hPreimageLeVOne (c'.restrict2 hVOneLe) Z S' h1
  have hmn : m + 1 = n :=
    hypersurface_chart_dimension_succ p H hAffineU (c.restrict2 hULe) j₀ hRestrictH2 hAffinePre
      ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne) y hyPre hyPre
  have hPrime : (hAffineU.primeIdealOf ⟨x, hxU2⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (hAffinePre.primeIdealOf ⟨y, hyPre⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hPointEq11 : (⟨H.subschemeι.base y, hyPre⟩ : ↥U') = ⟨x, hxU2⟩ := Subtype.ext hyx
    rw [← hPointEq11]
    exact primeIdealOf_image_eq_comap H.subschemeι hAffineU hAffinePre hyPre
  have hSurj10 : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', hAffineU⟩
  have hComapIdealFormula : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hAffinePre⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', hAffineU⟩) := fun D =>
    Scheme.IdealSheafData.comap_ideal_eq_map D H.subschemeι ⟨U', hAffineU⟩
      ⟨H.subschemeι ⁻¹ᵁ U', hAffinePre⟩ le_rfl
  have hGammaSome3 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      restrictIdeal2 (N[i]'hi) U' = (c.restrict2 hULe).coordinateIdeal {j} := by
    intro i hi j hij
    refine restrict_coordinate_ideal_of_le hULe c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have hGammaSome2 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ hU hxU ?_
    have hIdealSpan : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.coord2 '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_span_coords hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [hIdealSpan, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have hjEq7 : j' = j := by simpa using hj'
    subst hjEq7
    exact hTop (i + 1) (by simpa using hi) j' hij
  have hGammaSome : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ hAffinePre hyPre ?_
    rw [hComapIdealFormula, Ideal.map_le_iff_le_comap, ← hPrime]
    exact ideal_le_prime_of_mem_support _ hAffineU hxU2 (hGammaSome2 i hi j hij)
  have hGammaSome4 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have hiLt4 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := hNoneEq i hiLt4 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiLt4)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have hRestrictTop : restrictIdeal2 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          restrict_ideal_top_of_le _ (le_trans hPreimageLeVOne hVOneLe) htop
        exact not_mem_support_of_restrict_ideal_eq_top _ _ y hyPre hRestrictTop (hGammaSome i hi j hij)
  have hReducedCoordInj : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact hInjective i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have hCoordInj : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have hTailAvoidsHead : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) hConsLengthPos (by simpa using hi) j₀ hAvoid10 hcon
    omega
  obtain ⟨ρ, hρ⟩ := extend_coordinate_matching_equiv hmn j₀ N.length (fun i => γ (i + 1)) a'
    hCoordInj hReducedCoordInj hTailAvoidsHead (fun i hi j hij => hGammaSome4 i hi j hij)
  have hCoordReindex : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.restrict2 hULe).coord2 j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b) ∧
      ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b ∈
        (hAffinePre.primeIdealOf ⟨y, hyPre⟩).asIdeal := by
    intro i hi j b hij hib
    have hiLt4 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiLt4)
        = (N[i]'hi).comap H.subschemeι := by simp
    have hRestrictEq : restrictIdeal2 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coordinateIdeal {b} := by
      have h1 := hSomeCoord i hiLt4 b hib
      rw [hE] at h1
      have h2 := restrict_coordinate_ideal_of_le hVOneLe c' _ {b} h1
      exact restrict_coordinate_ideal_of_le hPreimageLeVOne (c'.restrict2 hVOneLe) _ {b} h2
    have hIdealEq : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hAffinePre⟩
        = Ideal.span {((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b} := by
      have h := ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).ideal_eq_span_coords hAffinePre _ {b} hRestrictEq
      simpa using h
    have hTailIdealSpan : (N[i]'hi).ideal ⟨U', hAffineU⟩
        = Ideal.span {(c.restrict2 hULe).coord2 j} := by
      have h := (c.restrict2 hULe).ideal_eq_span_coords hAffineU _ {j} (hGammaSome3 i hi j hij)
      simpa using h
    have hSpanEq : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.restrict2 hULe).coord2 j)}
        = Ideal.span {((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b} := by
      rw [← hIdealEq, hComapIdealFormula, hTailIdealSpan, Ideal.map_span, Set.image_singleton]
    refine ⟨exists_unit_mul_coord_of_span_eq (H.subschemeι ≫ p) hAffinePre
      ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne) b _ hSpanEq, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← hIdealEq]
    exact ideal_le_prime_of_mem_support _ hAffinePre hyPre (hGammaSome i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (hSumDivZeroLtOne : Γ(P, U'))
      (unitFactor : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom hSumDivZeroLtOne
          = (unitFactor : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b ∧
      (unitFactor = 1 ∨ ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b ∈
        (hAffinePre.primeIdealOf ⟨y, hyPre⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        hSumDivZeroLtOne = (c.restrict2 hULe).coord2 j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, hWitness⟩, hmem⟩ := hCoordReindex i hi j b hij hib
      refine ⟨(c.restrict2 hULe).coord2 j, v, hWitness, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' hGammaEq
      have hii : i' = i := hReducedCoordInj i' i hi' hi b hGammaEq hib
      subst hii
      have hjEq7 : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [hjEq7]
    · obtain ⟨hSumDivZeroLtOne, hPreimEq⟩ := hSurj10 (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b)
      refine ⟨hSumDivZeroLtOne, 1, ?_, Or.inl rfl, ?_⟩
      · rw [hPreimEq]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose lifts4 vb hValB hVolumeEq4 hReindexCompat using hlift
  obtain ⟨w, hw0, hwSpec⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.restrict2 hULe).coord2 j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = lifts4 b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.restrict2 hULe).coord2 j₀
      else lifts4 (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have hNonzero : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.restrict2 hULe).coord2 j₀
        else lifts4 (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = lifts4 b
      rw [dif_neg hNonzero]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), hNonzero⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let openAlgebra : Algebra k Γ(P, U') := sectionsAlgebra4 k p U'
  let polyAlgebra3 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict2 hULe).algebra
  have hPolyTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict2 hULe).is_scalar_tower
  have hPolyFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrict2 hULe).algebra_formally_etale hAffineU
  let kAlgebra : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    sectionsAlgebra4 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let algPolyKW : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).algebra
  have hTowerPolyW : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).is_scalar_tower
  have hEtalePolyW : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).algebra_formally_etale hAffinePre
  let reducedPolyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict2 hULe).coordinateSubschemeChart hAffineU H {j₀} hRestrictH2).algebra
  have hReducedPolyTower : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict2 hULe).coordinateSubschemeChart hAffineU H {j₀} hRestrictH2).is_scalar_tower
  have hReducedFormallyEtale : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrict2 hULe).coordinateSubschemeChart hAffineU H {j₀} hRestrictH2).algebra_formally_etale hAffinePre
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have hIndexLift : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      complementIndex2 n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact exists_complement_index n {j₀} (by simpa using (ρ b).2)
  choose indexMap14 hSpec78 using hIndexLift
  have hIndexInjective2 : Function.Injective indexMap14 := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← hSpec78 a, ← hSpec78 b, hab]
    exact ρ.injective (Subtype.ext h)
  have hIndexBijective : Function.Bijective indexMap14 := by
    refine (Fintype.bijective_iff_injective_and_card indexMap14).mpr ⟨hIndexInjective2, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have hCommute37 : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = CoordinateDerivations2.partialDerivation2 k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (indexMap14 a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := chartPartial_comap_hypersurface hAffineU (c.restrict2 hULe) H j₀ hRestrictH2 (indexMap14 a) r
    rw [hSpec78 a] at h
    exact h
  have hDetEq22 : IsUnit (Matrix.of fun a b : Fin m =>
      CoordinateDerivations2.partialDerivation2 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (indexMap14 a))
        (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (indexMap14 t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective indexMap14 hIndexBijective).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, hTauSpec11⟩ := hτ
    have h1 : IsUnit (((CoordinateDerivations2.differentialBasis k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((CoordinateDerivations2.differentialBasis k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            CoordinateDerivations2.partialDerivation2 k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (indexMap14 a))
              (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          CoordinateDerivations2.partialDerivation2 k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (indexMap14 a))
            (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        CoordinateDerivations2.differential_basis_apply, hTauSpec11,
        ← CoordinateDerivations2.partial_derivation_apply,
        ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).algebra_coord_eq_chart_coord t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, hFTail⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, hFTail] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, hFTail] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [hFTail, hFTail] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, hEquivSpec⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact hFTail b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.restrict2 hULe).algebra_coord_eq_chart_coord j₀]
    exact CoordinateDerivations2.partial_derivation_coord k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (lifts4 b) := by
    ext a b
    show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (lifts4 b)
    rw [hEquivSpec a, hEquivSpec b, hwSpec b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (lifts4 b)).det := by
    rw [det_eq_minor_of_unit_col e _ hcol]
    exact congrArg Matrix.det hsub
  have hEtaleLift := det_deriv_notMem_comap_of_unit (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => CoordinateDerivations2.partialDerivation2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (indexMap14 a)))
    hCommute37 lifts4 vb (fun b => ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b) hValB
    (hAffinePre.primeIdealOf ⟨y, hyPre⟩).asIdeal
    (hAffinePre.primeIdealOf ⟨y, hyPre⟩).isPrime.ne_top hVolumeEq4 hDetEq22
  have hDetEq : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (hAffineU.primeIdealOf ⟨x, hxU2⟩).asIdeal := by
    rw [hM, hPrime]
    exact hEtaleLift
  have hJacobianDet : ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (hAffineU.primeIdealOf ⟨x, hxU2⟩).asIdeal := by
    rw [differential_det_eq_partial_det k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact hDetEq
  obtain ⟨V', hAffineV, hVPrimeLeUPrime, hxV, c₃, hc₃⟩ :=
    jacobian_chart_section_family_at hAffineU
      (c.restrict2 hULe) hxU2 w hJacobianDet
  have hVLeU : V' ≤ U := le_trans hVPrimeLeUPrime hULe
  have hPreimageMono : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => hVPrimeLeUPrime ha
  refine ⟨V', hAffineV, hxV, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine restrict_ideal_eq_of_span_coordinates hAffineV c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', hAffineU⟩ = Ideal.span {(c.restrict2 hULe).coord2 j₀} := by
      have h := (c.restrict2 hULe).ideal_eq_span_coords hAffineU H {j₀} hRestrictH2
      simpa using h
    have h2 := ideal_restrict_eq_span_image H hAffineU hAffineV hVPrimeLeUPrime _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : restrictIdeal2 (N[i]'hi) U = ⊤ := by simpa using h
    exact restrict_ideal_top_of_le _ hVLeU h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := hGammaSome4 i hi j hij
    have hRhoEq : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have hwCoord : w (ULift.up j) = (c.restrict2 hULe).coord2 j := by
      have h1 : w (ULift.up j) = lifts4 b := by
        rw [← hRhoEq]
        exact hwSpec b
      rw [h1]
      exact hReindexCompat b i hi j hij hb
    refine restrict_ideal_eq_of_span_coordinates hAffineV c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', hAffineU⟩ = Ideal.span {(c.restrict2 hULe).coord2 j} := by
      have h := (c.restrict2 hULe).ideal_eq_span_coords hAffineU _ {j} (hGammaSome3 i hi j hij)
      simpa using h
    have h2 := ideal_restrict_eq_span_image (N[i]'hi) hAffineU hAffineV hVPrimeLeUPrime _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, hwCoord]
  · intro i i' hi hi' j h1 h2
    exact hCoordInj i i' hi hi' j h1 h2
  · have hZIdealEqSpan : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', hAffinePre⟩
        = Ideal.span (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 '' (S' : Set (Fin m))) :=
      ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).ideal_eq_span_coords hAffinePre Z S' hRestrictedZIdeal
    have hZIdealRestrict : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', affine_open_preimage_subscheme H hAffineV⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE hPreimageMono).op).hom ''
            (((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 '' (S' : Set (Fin m)))) :=
      ideal_restrict_eq_span_image Z hAffinePre (affine_open_preimage_subscheme H hAffineV)
        hPreimageMono _ hZIdealEqSpan
    rw [hZIdealRestrict, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (span_image_eq_of_unit_mul (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.coord2 ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE hPreimageMono).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.restrict2 hVOneLe).restrict2 hPreimageLeVOne).coord2 b) := by
      rw [hc₃ ((ρ b : Fin n)), appLE_restrict_preimage H.subschemeι hVPrimeLeUPrime hPreimageMono, hwSpec b,
        hValB b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE hPreimageMono).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end Preliminaries9

theorem lift_center_normal_crossings :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      IsSimpleNormalCrossings p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        CenterHasNormalCrossings (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        CenterHasNormalCrossings p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z hDataZ
  exact lift_center_crossings_to_full_boundary p H N Z hN hDataZ
    (hypersurface_center_chart_data p H N Z hN hDataZ)

end SchemeGeometry

end
