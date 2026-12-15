/- Reading edition
Develops ultrafilter limits of complex points defined by preservation of polynomial
vanishing, showing stability under coordinate maps, eventual equality, equations of
coordinates and nonvanishing products.
-/

import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.PureShimura.F.FrameVarietyAndIteratedDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Z.SizeAtMost2
open Matrix MvPolynomial Filter Topology PureShimura2.H
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2 (IsAlgebraicUltralimit)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem eval_map_algebraMap_eq_aeval4 (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem isLimit_iff_aeval_eq_zero_eventually : IsAlgebraicUltralimit K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [eval_map_algebraMap_eq_aeval4] using h _ (MixedShimura2.FieldDegreeStatement.over_iff_exists_map_eq.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := MixedShimura2.FieldDegreeStatement.over_iff_exists_map_eq.1 hP
    simpa only [eval_map_algebraMap_eq_aeval4] using h Q
theorem aeval_sub3 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : IsAlgebraicUltralimit K 𝒰 x ξ)
include h
theorem ultralimit_comp (π : κ' → κ) : IsAlgebraicUltralimit K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := isLimit_iff_aeval_eq_zero_eventually.2 fun Q => by
  simpa only [aeval_rename] using isLimit_iff_aeval_eq_zero_eventually.1 h (rename π Q)
theorem limit_eq_iff_eventually (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((aeval_sub3 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((isLimit_iff_aeval_eq_zero_eventually.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem limit_eq_one_iff_eventually (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((aeval_sub3 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((isLimit_iff_aeval_eq_zero_eventually.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem prod_ne_zero_iff_eventually (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := isLimit_iff_aeval_eq_zero_eventually.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem ultralimit_congr (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : IsAlgebraicUltralimit K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end PureShimura2.Z.SizeAtMost2
