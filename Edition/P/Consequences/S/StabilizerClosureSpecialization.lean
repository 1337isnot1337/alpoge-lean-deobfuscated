/- Reading edition
Applies linear functionals coefficientwise to polynomials and pulls polynomials back along
a group law to show a point specializes to its translate by any point in its stabilizer
closure.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.S.StabilizerClosureAndTranslation
public import P.Consequences.M.MultiplicationFormulasAndStabilizers
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UsesStepsOfStabilizerClosure
open MvPolynomial TensorProduct importedLogForms

private def mapCoeffsLinear {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem aeval_mapCoeffsLinear {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (mapCoeffsLinear f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [mapCoeffsLinear, map_sum, aeval_monomial]

private theorem aeval_mapCoeffsLinear_eq_apply {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (mapCoeffsLinear f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [aeval_mapCoeffsLinear]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hProdBound : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [hProdBound, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem aeval_map_eq_zero_of_coord {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (mapCoeffsLinear ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [aeval_mapCoeffsLinear] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have hT0 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have hProdBound := congrArg (Algebra.TensorProduct.productMap i j) hT0
  rw [map_zero] at hProdBound
  rw [← hProdBound]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : ProductCompatibility) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem map_pull {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem specialises_add_of_mem_stabilizer {P : S.G.RationalPoint2 K} {b : S.G.RationalPoint2 S.E} (hb : b ∈ S.specialisationStabilizer P) :
    P.Specialises2 S.E (P + S.const K b) := by
  have h0 : S.zariskiDominated (S.specialisations P) P := (S.locus_vanishing_iff_specialises P P).2 fun q e hq h => h
  have h1 := StabilizerClosureAndAvoidance.zariskiClosure_translate S h0 b
  refine (S.locus_vanishing_iff_specialises P _).1 fun q e hq hEvalZero => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hEvalZero _ ((S.mem_stabilizer_iff2 P b).1 hb p hp)

theorem specialises_add_of_stabilizer_closure (P : S.G.RationalPoint2 K) (δ : S.G.RationalPoint2 L)
    (hδ : S.zariskiDominated (S.specialisationStabilizer P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.Specialises2 S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have hDeltaPos : S.zariskiDominated (S.specialisationStabilizer P) (-δ) := by
    intro q e hq hEvalZero
    have h := SelfStepsFromUnitMultiplier.zariskiClosure_zsmul S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact hEvalZero _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have hPoint12 : (S.G.map S.homogeneous (i.restrictScalars S.k) P).Has2 fun l => i (ξ l) :=
    S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep P)
  have hHas3 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).Has2 fun l => j (y l) :=
    S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ hPoint12 hHas3
  have hCoord : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).Has2 fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ hPoint12 hHas3 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at hCoord
  intro q e hq hqAux2
  refine (StabilizerClosureAndAvoidance.aeval_eq_zero_iff_of_has_coords3 S (RationalPoint2.has_rep _) hCoord hq).2 ?_
  set G := pull S q ξ j₀
  have hScale32 : ∀ p ∈ S.specialisationStabilizer P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).Has2 fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((RationalPoint2.has_rep p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have hValEq14 := map_pull S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at hValEq14
    rw [hValEq14]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (RationalPoint2.has_rep P) hw j₀ l hl
      have homogeneous_eq_span_variable_pow : P.Specialises2 S.E (P - S.const K p) := by
        have := specialises_add_of_mem_stabilizer S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (StabilizerClosureAndAvoidance.aeval_eq_zero_iff_of_has_coords3 S (RationalPoint2.has_rep _) hs hq).1 (homogeneous_eq_span_variable_pow q e hq hqAux2)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq (0 : K) ξ
      rwa [zero_smul, hqAux2, mul_zero] at h0
  have hcomp : ∀ β, aeval y (mapCoeffsLinear ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (mapCoeffsLinear _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => hDeltaPos _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine StabilizerClosureAndAvoidance.aeval_homogeneousComponent_eq_zero _ _ (fun t ht => ?_) d
    rw [aeval_mapCoeffsLinear_eq_apply, hScale32 p hp t ht, map_zero]
  have hfin := aeval_map_eq_zero_of_coord i j G y hcomp
  have hValEq14 := map_pull S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at hValEq14
  rw [← hValEq14]
  exact hfin

end ArithmeticResults.LogCotangent2.UsesStepsOfStabilizerClosure
