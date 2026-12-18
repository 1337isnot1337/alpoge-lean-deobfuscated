/- Reading edition
Shows ultralimits of projective theta coordinates of domain points are realized by a
domain point, and lifts such limits to combined higher-level coordinates.
-/

import P.PureShimura.U.UltralimitAlgebraicRelations
import P.PureShimura.A.AlgebraicNumbersCountableAdjoin
import P.PureShimura.P.ProjectiveThetaClosurePoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.SizeAtMost2
open Matrix MvPolynomial Filter Topology PureShimura2.H
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2 (IsAlgebraicUltralimit)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
variable {D : Datum2} (C : D.ThetaFamilyData) {𝒰 : Ultrafilter ℕ} {y : ℕ → Vec2 D.n ℝ} {c₁ : Fin (C.r 3)}

theorem exists_point_of_ultralimit (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : IsAlgebraicUltralimit AlgNumbers 𝒰 (fun m => embed2 (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ embed2 (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (limit_eq_one_iff_eventually h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.ratIndicator _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (prod_ne_zero_iff_eventually h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have hThetaResult := dq _ _ D.X (C.θ 3) AlgNumbers countable_algebraicNumbers fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (logT.rootOfUnity_mem_algebraic C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (hThetaResult k P hP v)
      rintro Q ⟨hDvd18, hQSpec, hDeltaLe⟩
      refine (h Q hQSpec).2 (.of_forall fun m => ?_)
      show eval (embed2 (C.θ 3) c₁ (y m)) Q = 0
      rw [logT.projectiveEmbedding_eq_inv_smul, logT.isHomogeneous_eval_smul hDvd18, hDeltaLe _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [logT.projectiveEmbedding_eq_inv_smul, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem combinedCoords_inr_zero {M a : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ} (hFirstOne : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : Vec2 D.n ℝ) (i : Fin (C.r 3)) :
    etaOfScale C M 𝒜 c₀ x (.inr (0, c₁, i)) = embed2 (C.θ 3) c₁ x i := by
  show embed2 (C.θ 3) c₁ (realMatrix (𝒜 0) *ᵥ x) i = _
  rw [hFirstOne, L.realMatrix_one, one_mulVec]

theorem lift (lim : MixedShimura2.TaggedLimitProperty) (level2 : uniformGeneralTypeBound) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : Vec2 D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : IsAlgebraicUltralimit AlgNumbers 𝒰 (fun m => embed2 (C.θ 3) c₁ (y m)) (embed2 (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ}
    (hFirstOne : 𝒜 0 = 1) (lv : GradingRep M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → Vec2 D.n ℝ,
      IsAlgebraicUltralimit AlgNumbers 𝒰 (fun m => etaOfScale C M 𝒜 c₀ (x m)) (etaOfScale C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        embed2 (C.θ 3) c₁ (x m) = embed2 (C.θ 3) c₁ (y m) ∧ Siegel2.NonzeroScalarProportional (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, hLocalSpec⟩ := level2 D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ AlgNumbers 𝒰 _ countable_algebraicNumbers).2 _ h).2 _ (etaOfScale C M 𝒜 c₀ p) fun j =>
    isAlgebraic_of_adjoin_subset (fun t ht => (le_sup_right : _ ≤ AlgNumbers ⊔ _) (Subfield.subset_closure ht)) (hLocalSpec c₁ j p1)
  have h2 : IsAlgebraicUltralimit AlgNumbers 𝒰 z (etaOfScale C M 𝒜 c₀ p) := ultralimit_comp hz .inr
  obtain ⟨q, hDvd18, -⟩ := lv.2.1
  obtain ⟨T, T1, hModelSpec⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans hDvd18)).1.model.ratIndicator p hp
  have e1 := (prod_ne_zero_iff_eventually h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 hModelSpec i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = embed2 (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (limit_eq_iff_eventually hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (combinedCoords_inr_zero C hFirstOne c₀ p i)
  have hEventuallyExistsPreimage : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ etaOfScale C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ AlgNumbers 𝒰 _ countable_algebraicNumbers).2 _ h2).1, e1] with m b1 b2
    exact l1 _ (mem_frameVariety_iff.2 fun Q e => (eval_map_algebraMap_eq_aeval4 _ Q).symm.trans (b1 _ (MixedShimura2.FieldDegreeStatement.over_iff_exists_map_eq.2 ⟨Q, rfl⟩) ((eval_map_algebraMap_eq_aeval4 _ Q).trans e))) ⟨T, T1, b2⟩
  obtain ⟨x, hx⟩ := hEventuallyExistsPreimage.choice
  refine ⟨x, ultralimit_congr h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m b1 b2 first_index_card_le_two_pow_T
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (combinedCoords_inr_zero C hFirstOne c₀ (x m) i).symm.trans ((congrFun b1.2.2 _).trans (b2 i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero first_index_card_le_two_pow_T first_index_card_le_two_pow_T ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨b1.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' first_index_card_le_two_pow_T, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end PureShimura2.Z.SizeAtMost2
