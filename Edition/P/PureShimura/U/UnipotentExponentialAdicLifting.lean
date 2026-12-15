/- Reading edition
Studies exponentials of nilpotent elements with cube-zero adjoint, showing they are
invertible lattice automorphisms compatible with ring maps, and constructs p-adic
power-series lifts with lower-triangular evaluations at large primes.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.F.FrobeniusLiftsOnPowerSeries
import P.PureShimura.F.FrobeniusTransportMatrices
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PowerSeries

namespace unitMonomialSupport
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A : Type} [CommRing A] {Z : Vec2 n A}
theorem exp_neg_mul_exp_eq_one2 (G : TaggedIndex H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.ad_neg, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.eq_zero_of_zsmul_eq_zero • (ad H.L A Z * ad H.L A Z)
theorem exp_isLatticeAutomorphism2 (G : TaggedIndex H μ A) (t : ad H.L A Z ^ 3 = 0) (z : IsIrreducibleClosed H Λ Z) : isLatticeAutomorphism H Λ (ex H Z) := by
  have s : SubFamily H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (exp_neg_mul_exp_eq_one2 G t)), fun x => ?_⟩,
    ((diagonal_weightSupported (H := H) (S := Λ) Λ.zero_mem _).add s).add (SubFamily.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_bracket_eq_commutator, zero_mulVec, L.ad_zero] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_add, L.ad_smul, L.ad_bracket_eq_commutator]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := smul_left_cancel_of_isRegular G.six_isUnit.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.eq_zero_of_zsmul_eq_zero • (a * (b * a) - b * (a * a))
end unitMonomialSupport

theorem unitMonomialSupport.exists_retraction_not_dvd {n l : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : TaggedIndex H μ A) (τ : A →+* B) (Z : Vec2 n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.eq_zero_of_zsmul_eq_zero, map_one]) ((mul_comm _ _).trans (G.map τ).eq_zero_of_zsmul_eq_zero)
  rw [ex, ex, ad_map_ringHom, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem unitMonomialSupport.hDist7 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : right2 B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem unitMonomialSupport.exists_adic_powerSeries_lift (s : TaggedSlotIndex) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (hStep16 : 3 < p) (pd : TorsionApproximation p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex s.H s.μ A) (a : LocalAlgebraicChart s.s.N m R) (x : R →+* A)
    (Z : Vec2 s.s.N A) (ok : a.withinBounds p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ MatchedBasic s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, IsPrimrecBoundedIndex s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ isWeightTriangular s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : TorsionApproximation p (PowerSeries A) := AuxiliaryHypothesis.mvPowerSeries pd
  have P := IsPrimrecBoundedIndex.isChartPlace_span_p hp (by omega) pd
  have P' := IsPrimrecBoundedIndex.isChartPlace_span_p hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := IsPrimrecBoundedIndex.withinBounds_zero ok
  obtain ⟨ε, hε⟩ := ok.hsCompat
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.ad_smul, smul_pow, ad_map_ringHom, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have hSmulRelation := unitMonomialSupport.exp_neg_mul_exp_eq_one2 G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at hSmulRelation
  obtain ⟨Z', ⟨hZLift, hZCompatibility⟩, -⟩ := G'.exists_unique_exp_normal_form P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (unitMonomialSupport.exp_isLatticeAutomorphism2 (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (IsPrimrecBoundedIndex.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.ad_smul, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨hPsiCondition, Y, hYCondition, y2⟩, -⟩ := o.existsUnique_lift4 hp P' G' ε hε (C.comp x) Z' hZLift
  have hProductCondition : isWeightTriangular s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := weightLowerTriangular_of_mul_right hZCompatibility (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse hSmulRelation).mul (isUnit_det_of_left_inverse (G'.ex_neg_mul_ex (Λ := ⊤)
      (IsIrreducibleClosed.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : FiniteGrowthAlgebra.AuxVar2 _)}) hZLift _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 hSmulRelation, one_mul])
  have hSpecialization : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → IsPrimrecBoundedIndex s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      isWeightTriangular s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := IsPrimrecBoundedIndex.transport_map f (IsPrimrecBoundedIndex.span_le_comap f) hYCondition
    have d := isWeightTriangular_map hProductCondition f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, unitMonomialSupport.exists_retraction_not_dvd G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : AsympMonotone (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.exists_unique_transport hp P m0
  obtain rfl : Y₀ = 1 := (o.transport_weight_and_congr hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.transport_trans hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨hConstantCoeffCondition, hConstantCoeffRelation⟩ := hSpecialization constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at hConstantCoeffRelation
  have e0 : constantCoeff.comp ψ = x := (o.existsUnique_lift4 hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨hConstantCoeffCondition.1, _, hConstantCoeffCondition, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.ad_zero]]; exact isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (zero_mem _) _)⟩
  rw [e0] at hConstantCoeffCondition
  obtain ⟨d, hd, d0⟩ := unitMonomialSupport.hDist7 (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.chain_of_normal (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ hConstantCoeffCondition, ?_, ?_⟩, fun ev => ⟨_, hSpecialization ev ev.commutes⟩⟩
  · convert hProductCondition using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.connection_of_derivation_kills hp P' hPsiCondition hYCondition (d := d) d0 (IsPrimrecBoundedIndex.derivation_preserves_pow_span d)
    rw [isGaugeCompatible, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.ad_zero, mul_zero,
      add_zero] at this
    exact this

theorem local_lift_of_boundedFiberWitnesses (hBoundedFibers2 : boundedFiberWitnesses) : PadicSolutionExistence := fun s => by
  obtain ⟨c, c0, g⟩ := curve_point_gives_solution s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨hStep16, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact unitMonomialSupport.exists_adic_powerSeries_lift e.toTaggedSlotIndex e.v.hp.1 hStep16 (hBoundedFibers2.2 p e).2.2.1 g
end PureShimura2.TangentSymplecticCorrespondence
