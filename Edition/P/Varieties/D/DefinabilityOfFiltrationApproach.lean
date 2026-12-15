/- Reading edition
Combines definability of section data, approaches and projections to prove that the
filtration approach statement is expressible by formulas uniformly over definable
families.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.D.DefinableExpansionClosureLemmas
import P.Varieties.D.DefinableFamilyQuantifierLemmas

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi ProjectiveVarieties2.E
attribute [local irreducible] JacobianMinorLocalGeneration IsPrimeToDegree HasSeparatingSections HasBoundedLinearApproach HasBoundedProjection HasBoundedIdealRepresentation HasBoundedDegreeCoeffsIn withJacobianMinors rangeWithZero IsDefinablePolynomialFamily AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex HomogeneousSelfMap

theorem filtration_approach_definable : SearchFoundations → SectionDefinability → ApproachDefinability → ProjectionDefinability → UniformOverData FiltrationYieldsApproach := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : GaloisBasis := o.toDefinabilityToolkit.toGaloisBasis
  have y := sort_fin2 K hN
  have s1 : bigN Γ fun z => (D z).s + 1 := isNat_add2 K hs (constants6 1)
  have n1 : bigN Γ fun z => (D z).n + 1 := isNat_add2 K hn (constants6 1)
  have hc : bigN Γ fun z => (D z).N - ((D z).n + 1) := isNat_sub K hN n1
  have hFiltS := sort_fin2 K s1
  have hFiltT := sort_fin2 K hT
  have a1 := isFormula_and2 K (hLogNorm3 K (constants6 1) ha) (hLogNorm3 K n1 hN)
  have sz := (o.searchInput.1 Γ _ hFiltT).1 (fun z => (D z).y) hy
  have m := index_projection_morphism K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b hbMem hb => (o.searchInput.1 (Γ.finiteIndex fun z => Fin ((D z).s + 1)) _ (hOrth3 K m y)).2 Z (fun z => (D z.1).G z.2) b hbMem hG hb
  have a2 := isFormula_forall_index3 K hFiltS (q (fun _ => Set.univ) (fun z => (D z.1).d) (LadderCompactness.unit_univ_has_local_expansion K _) (is_nat_comp K m hd :)).2.2.1
  have a3 := DiagonalCoefficientSums.forall_le_definable K hk (Φ := fun z e => JacobianMinorLocalGeneration ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e he2 =>
    (o.jointSearchAux Δ _ (hOrth3 K c hFiltS) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (is_nat_comp K c hN :) (LadderCompactness.hPointwise6 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (is_nat_comp K c hc :) (is_nat_comp K c hd :) he2).1
  have g := gt Γ _ hFiltS (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have hGk := (g k hn hd ha hk).1
  have hGe := (g (fun z => (D z).e) hn hd ha he).2
  have hEst := isFormula_forall_index3 K hFiltS (q (fun z => rangeWithZero (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ rangeWithZero (D z).y}) sz :) (is_nat_comp K m he :)).2.1
  have sg := (o.searchAux.2 Γ _ hFiltS (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have hEstY := is_index_sum K hFiltS (lift6 K (isType_fin_arrow K hFiltS hc) (isType_fin_arrow K y hc))
  have a7 := hActive K y (Φ := fun z l => HasBoundedIdealRepresentation (rangeWithZero (D z).y) (D z).e (withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.searchAux.1 Δ _ (hOrth3 K c y)
    have x := p.1 l hl
    exact o.searchInput.2.1 Δ _ (hOrth3 K c hEstY) (fun b => (D (σ b)).N) (fun b => withJacobianMinors ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (is_nat_comp K c hN :)
      (LadderCompactness.hPointwise6 K c (G := fun z => withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => rangeWithZero (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ rangeWithZero (D z).y}) sz :) (is_nat_comp K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (is_nat_comp K c he :))
  have hLocal := isFormula_exists_le K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, HasBoundedLinearApproach (E z) (k z) (D z).y τ ∧ HasBoundedProjection (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => is_formula_exists_vector K (sort_fin2 K hp) (Φ := fun b τ => HasBoundedLinearApproach (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      HasBoundedProjection (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := computable_comp3 K c c'
      have v := isVector_pullback K u (x := fun z => (D z).y) hy
      have p' := is_nat_comp K c' hp
      exact isFormula_and2 K (ce Θ _ (hOrth3 K u hFiltT) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (is_nat_comp K u hE :)
        (is_nat_comp K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (is_nat_comp K u hs :) (is_nat_comp K u hN :) (is_nat_comp K u hn :) (is_nat_comp K u hd :)
        (is_nat_comp K u ha :) (is_nat_comp K u hb :) (is_nat_comp K u he :) (is_nat_comp K u hT :) (is_nat_comp K u hk :) (LadderCompactness.hPointwise6 K u (G := fun z => (D z).G) hG :) v
        (isVector_pullback K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact isFormula_congr (isFormula_imp K a1 (isFormula_imp K a2 (isFormula_imp K a3 (isFormula_imp K hGk (isFormula_imp K hGe (isFormula_imp K (isFormula_and2 K hEst a7) hLocal)))))) fun _ => Iff.rfl
end ProjectiveVarieties2.C
