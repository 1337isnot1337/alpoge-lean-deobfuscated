/- Reading edition
Represents operators commuting with D on harmonic vectors by frame matrices, proves
exactness when such a matrix vanishes, and deduces commuting nilpotent frame matrices for
homogeneous forms.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.P.PartialDerivativeIdealNilpotency
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces2.OperatorModel
namespace InnerHom
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : HodgeData S} {r : ℕ} {b : Fin r → S}

theorem eq_harmonic_add_exact_of_closed {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem harmonic_projection_frame (f : IsAdaptedBasis2 h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem d_frame_eq_zero (f : IsAdaptedBasis2 h b) (j : Fin r) : h.D (b j) = 0 := by rw [← harmonic_projection_frame f j]; exact LinearMap.congr_fun h.pairMap3 _

theorem inner_frame_d_eq_zero (f : IsAdaptedBasis2 h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← harmonic_projection_frame f i, h.eigen, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem inner_frame_apply_eq_matrix_sum (f : IsAdaptedBasis2 h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, matrixOfInnerProducts b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (eq_harmonic_add_exact_of_closed hu), map_add, e, inner_add_right, inner_frame_d_eq_zero f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem closed_apply_of_commute {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : IsAdaptedBasis2 h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, matrixOfInnerProducts b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, matrixOfInnerProducts b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => matrixOfInnerProducts b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact inner_frame_apply_eq_matrix_sum f (c ξ) (closed_apply_of_commute (c η) (d_frame_eq_zero f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem frame_matrix_anticommutator_eq_zero (f : IsAdaptedBasis2 h b) (y : Module.End ℂ S) : matrixOfInnerProducts b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [d_frame_eq_zero f, map_zero, add_zero, inner_frame_d_eq_zero f]

theorem exists_preimage_of_zero_matrix (f : IsAdaptedBasis2 h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : matrixOfInnerProducts b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [inner_frame_apply_eq_matrix_sum f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := eq_harmonic_add_exact_of_closed (closed_apply_of_commute c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end InnerHom

theorem frame_matrices_commute_nilpotent : OperatorPerturbationIdentities → SmoothnessJacobianCriterion → NonTangentKernelSeparation → MultiplicationOperatorModel := by
  intro sh hClosure cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.hCommDX
  obtain ⟨θ, hθ⟩ := InnerHom.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨hTheta, hScaleChain⟩ := hClosure n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, InnerHom.frame_matrix_anticommutator_eq_zero f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun hContra => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact InnerHom.is_nilpotent_theta_of_powers_mem_jacobian θ k d1 (hScaleChain (hTheta.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ hContra
    rw [← hD] at u0 s2
    obtain ⟨v, hValueEq⟩ := InnerHom.exists_preimage_of_zero_matrix f (c ξ) h0 u0
    rw [hValueEq, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact InnerHom.theta_eq_zero_of_mem_span_X_mul_pderiv θ k ht
end SmoothHypersurfaces2.OperatorModel
