/- Reading edition
Shows a transversal complete intersection form has good reduction over the whole field,
and combines derivative bounds, closure frames and log reduction charts to get uniform
frame existence.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.V.ValuationFramesFromLogDerivatives
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2
namespace CurvePoints2

theorem holds_top_of_coeffMatrix_det_ne_zero (curveInput2 : FormLaws) {s N c d : ℕ} {L : Type} [Field L] {F : MultiForm s N L} (h : IsLocalCompleteIntersection c (components3 d F)) (t : ∃ I, (jacobianCoeffMatrix I F).det ≠ 0) :
    GoodReduction3 c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (curveInput2.components3 s N d).1
  have e2 : components3 d (map e F) = quarterMin e (components3 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, quarterMin, coeff_map, coeff_map, hj]
  have r : MinorsNonvanishing c (components3 d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((curveInput2.gen N L _ (components3 d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((curveInput2.linearSubst4 s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end CurvePoints2
open SmoothHypersurfaces2.LogDerivativeFrames

theorem valuation_frames_of_derivative_bounds : FormLaws → SmoothHypersurfaces2.DerivationCriteria → FrameDerivationRigidity → Base → SmoothHypersurfaces2.FrameOfAlgebraicClosure → SmoothHypersurfaces2.LogDerivativeExpansion → RelativeDerivativeDeterminantBounds → FiniteLogReductionCharts → UniformFrameExistence := by
  intro curveInput2 hBoundedData sl hBase nd ld ci hSubspace s' N n d a' b' c₀ θ 𝒞 hFormula k K _ _ _ _ F 𝒯 hAuxIter fin mod
  have hBaseData := curveInput2.linearSubst4 s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hField := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 hAuxIter
  obtain ⟨p, τ, g1, hTau, ind, s1, hD⟩ := hBase s' N (N - (n + 1)) d k K F (CurvePoints2.holds_top_of_coeffMatrix_det_ne_zero curveInput2 (𝒞.basic _ _ hField).2.1.2.1 (𝒞.basic _ _ hField).2.2)
  obtain ⟨q, g, hs, hO⟩ := hSubspace s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F hAuxIter).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = poly11 at s1 hD hs hO hField ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((linearSubst4 g1.val poly11).coeff α) := fun α => ((hBoundedData k _).1 _ _).2 fun D h => by
    rw [← ((hBaseData _ (linearSubst4 g1.val poly11)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : one2 τ i = 1 := Fin.cases (motive := fun i => one2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, linearSubst4 (g1⁻¹ * g j).val (linearSubst4 g1.val poly11) = linearSubst4 (g j).val poly11 := fun j => by
    rw [(hBaseData _ poly11).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 hFormula p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (linearSubst4 g1.val poly11)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ poly11 g1 hField)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ poly11 g1 hTau s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : NormalizedFrame k ⊤ (linearSubst4 g1.val poly11) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, one_algebra_map] at core
  obtain ⟨r, f, hfSpec, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, hfSpec, alg, fun O hOValid => hn O _ ?_⟩
  rintro O' rfl i
  have hOver : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact hOValid a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' hOver i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' hOver hT
    obtain ⟨α, M', hWidthBound, hTwoMulDistLe⟩ := c2 j good
    choose c c1 hDistBound25 using hc
    refine has_log_derivative_frame_of_fintype z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (hTwoMulDistLe D b).trans (hDistBound25 (α b) D)) hWidthBound
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 hDistBound25 using fun b => ld k K O' (y b) hOver
    refine has_log_derivative_frame_of_fintype (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (hDistBound25 b D)).trans (sum_eq_sigma_sum_of_row c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end ProjectiveVarieties2
