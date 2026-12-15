/- Reading edition
Shows the adjoint projector is preserved by ring maps, bounds weight pairings, controls
determinants of lifted adjugates, and combines three bound inputs into a uniform estimate.
-/

import P.PureShimura.I.IteratedFrobeniusMatrixProducts
import P.PureShimura.P.PolynomialDegreeBoundsForSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix TriBits MvPowerSeries

theorem abs_weight_dotProduct_le_one (s : TaggedSlotIndex) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem frobTwist_map_eq_map_frobTwist {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : SquareMatrix n A) (N : ℕ) : frobTwist ψ (G.map τ) (Γ.map τ) N = (frobTwist φ G Γ N).map τ := by
  have : iterate_shifted_ack_le ψ (G.map τ) N = (iterate_shifted_ack_le φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [iterate_shifted_ack_le, iterate_shifted_ack_le, ih, Matrix.map_mul, map_map_eq_of_comp_eq e]
  rw [frobTwist, frobTwist, this, Matrix.map_mul, map_map_eq_of_comp_eq (pow_comp_of_semiconj2 e N)]
theorem adjoint_projector_map {n l : ℕ} (H : Transfer4.WeightedLieData n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (adjointProjector H μ A).map τ = adjointProjector H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [adjointProjector, apply_ite τ])
theorem adjugate_det_dvd_pow_and_mul_mem_range {n l p N : ℕ} {H : Transfer4.WeightedLieData n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : TaggedIndex H μ S) (r : IsRegular (p : O))
    {M : SquareMatrix n S} {Z : Vec2 n O} (z : ActiveKeysBounded H μ Λ Z) (F : isWeightTriangular H μ (ex H Z * M.map ι)) (u : Upper p H Λ N (M.map ι)) :
    (∃ k, ι (liftToGenericFiber H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (liftToGenericFiber H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : ActiveKeysBounded H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.ex_neg_mul_ex z, one_mul, ← Matrix.map_mul, adjugate_mul, matrix_map_smul, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : isWeightTriangular H μ (M.adjugate.map ι * ex H (-Z)) := weightLowerTriangular_of_mul_right F (by rw [det_mul]; exact (bounded_det2 (E'.exp_isLatticeAutomorphism z)).isRegular.mul (isRegular_det_of_upper r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := projected_det_dvd_pow_and_mul_mem_range ι (h := E.h) (adjoint_projector_map H μ ι) SubmoduleModel (E'.ex_mul_adjointProjector z') (by rw [E.comp_eq2 ι E']; exact E'.exp_mulVec_gradingElement z') (projector_mulVec_of_supported z)
    (by rw [E.comp_eq2 ι E']; exact E'.projector_mulVec_h_eq_zero) (E'.lowerTriangular_iff_projector.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (det_pow_dvd_of_mul_eq_pow_smul_one e)⟩, b⟩

theorem uniform_bound_of_inputs2 (hP : PairIterationProperties) (hO : PairNormalizationExists) (hH : StripAlgebraicBoundedness) : TwistedIterateChartBound := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨hHFirst, -, h3⟩ := hH s
  obtain ⟨extraConst, c0, h4⟩ := curve_point_gives_solution s.hH.1
  refine ⟨c1 + c2 + hHFirst + extraConst + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := abs_weight_dotProduct_le_one e.toTaggedSlotIndex
  have W := r.scale2.1.1
  obtain ⟨O, hOMem, hOPrime, sat⟩ := r.of_boundedStrip
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.scale2.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨gateInput_map2 a.wn.1 _, gateInput_map2 a.wn.2 _⟩, upper_map a.up _, commutesWithCalc_map a.stabilizer_proj_eq_of_cond_indep _ r.scale2.2.1⟩
  have un : ∀ G : SquareMatrix _ (FormalCoordinateData 1 e.W), ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G → IsUnit (weightOneMinor e.H e.μ (G.map r.ι)) := fun G u =>
    isUnit_of_not_mem_maximal hOPrime ((Ideal.span_singleton_le_iff_mem _).2 (base_scale_input O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O hOMem
    (fun a h => Ideal.mem_span_singleton.1 (hOPrime.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [frobTwist_map_eq_map_frobTwist r.scale2.2.1] at F up
  obtain ⟨⟨k, hDefinable⟩, hScalars⟩ := adjugate_det_dvd_pow_and_mul_mem_range r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, hVal⟩ := val r.ι sat O.1 (fun t => hOPrime.ne_top (Ideal.span_singleton_eq_top.2 t)) hDefinable
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (C_dvd_iff_forall_coeff_dvd.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (hVal _ (hScalars i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := projected_det_isPolynomialOfDegreeLE (adjointProjector e.H e.μ e.W) (adjoint_projector_map e.H e.μ (C : e.W →+* FormalCoordinateData 1 e.W)) (extended_degree_adjugate (extended_degree_frobenius_iterate (frobenius_comp_poly_to_series r.scale2.1.2.2.1 r.scale2.1.2.2.2) hp.two_le (iterate_shifted_ack_le r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.2 (d1 i j)) (fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.2 (d2 i j)) N))
  refine (le_of_not_dvd_coeff_of_pow_mul W.1 (Eq.mp (congrArg (IsPolynomialOfDegreeLE2 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self

end PureShimura2.LatticeModel.Reduction25
