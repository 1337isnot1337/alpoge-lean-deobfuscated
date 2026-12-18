/- Reading edition
Reduces bounded degree polynomial systems to uniformly finite families and augments linear
constraints with commutation equations whose values admit explicit bounds.
-/

import P.SpecialPoints.L.LocalUnipotentChartCovers
import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.PureShimura.A.AdjointRepresentationEigenvectors

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F.natSmulCancels
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections
open Siegel2 (NonzeroScalarProportional)
open Siegel2.Count2 (expMap GermCountingHypothesis)
open PureShimura2.N.HeightCounting (polynomialFunctions2 point2 matrixOfPairs PointCountHypotheses HasLocalDeformation)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
variable {D : Datum2} {α κ κ' : Type}

theorem exists_finite_defining_polys (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def flattenMatrix3 {n : ℕ} : SquareMatrix n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def combineLinearCoordinates {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem star_mul_mul_eq_of_left_mul {u v G G' : SquareMatrix D.n ℂ} (a : isAutomorphismMatrix D G) (a' : isAutomorphismMatrix D G') (e : G' = u * G) (c : u * v = v * u) :
    logHeight2 G' * v * G' = logHeight2 G * v * G := by
  refine cancel_left_of_det_ne_zero a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, mul_adjoint_eq_one a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, mul_adjoint_eq_one a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_entry_mem_bot {x : Vec2 D.n ℂ} (h : IsIntegerVector x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura2.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem forms2 {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] Vec2 D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : preservesIntegerVectors Z ∧ preservesIntegerVectors A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : SquareMatrix D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, preservesIntegerVectors A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, hBPos, hb⟩ := HeightCounting.finalCost (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have hCastNormLe : ‖(fun i j => (v i j : ℂ) : hasGraphSizeBound D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : SquareMatrix D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : hasGraphSizeBound D.n)‖ := fun w => hb w _
  have hCastMemBot : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨combineLinearCoordinates (flattenMatrix3 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ negStep.adLinear D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w hZeta hW hPairCond => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_entry_mem_bot (z.1 ζ u) i e) (hCastMemBot e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (hCastMemBot i e) (ad_entry_mem_bot (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left hW hBPos) hCastNormLe (norm_nonneg _) p2)
      rw [negStep.ad_add, add_mul, mul_add, hZeta.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (hPairCond k).trans (by nlinarith)
def BoundedEquationFamily (θ : Vec2 D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (Vec2 D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, NonzeroScalarProportional x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : GermCountingHypothesis) (idealUnit : domainAutomorphismProperties) (relfinrank_bounds_of_orbit_card : N.AdaptedValuationEstimates)
include h0 idealUnit relfinrank_bounds_of_orbit_card
theorem subringCounting_of_isProductDecomp [Fintype α] {θ : Vec2 D.n ℝ → α → ℂ} {𝔊} (h : IsProductDecomp θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    SubringCounting ε (fun V : BoundedEquationFamily θ m δ => PointCountHypotheses V.1) (fun V => HasLocalDeformation V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have hTransformIff : ∀ {ζ y} d, movesTo D (G ζ) x₀ y → (D.PreservesPeriodFlag d y ↔ D.PreservesPeriodFlag (logHeight2 (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((idealUnit _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (mul_adjoint_eq_one (h.aut ζ))]
  have p1 := h.pm _ (polynomialFunctions2 ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => coord_mem_polynomialFunctions (Sum.inr j)
  have hMatrixProjectionBound : BoundedEntries (polynomialFunctions2 ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => matrixOfPairs fun e => x (.inl e) := fun i j => coord_mem_polynomialFunctions (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := exists_pair_germ_of_card_gt h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.hAnalytic2
    (evalFn := fun d ζ => D.PreservesPeriodFlag (logHeight2 (G ζ) * matrixOfPairs d * G ζ) x₀) (isCommonZeroSet_cancelsOnSteps (((comp_conjTranspose p1).mul hMatrixProjectionBound).mul p1) x₀) hε
  obtain ⟨x₂, hZBasisNormBound⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, hABasisNormBound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', hScalePos, hScaleBound⟩ := forms2 h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => point2 (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', PointCountHypotheses V Y (point2 (G ζ) x₀) (v (point2 (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) hScalePos
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, hAuxCond, h7⟩ := hC (c' * Y) S' (fun ζ e => v (point2 (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (hTransformIff _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := hScaleBound Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [negStep.eq_zero_of_ad_eq_zero]; exact Commute.zero_right _) ((hZBasisNormBound j).trans (c0 2))
        fun k => (hABasisNormBound (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.PreservesPeriodFlag · x₀) (star_mul_mul_eq_of_left_mul (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, b1, b2, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (b2.trans (c0 1)) fun k => (b1 k).trans (c0 1)
      rw [negStep.ad_smul]
      exact Commute.smul_right (HeightCounting.genericFiberMap idealUnit (t p m).1 ((hTransformIff _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨b1, b2⟩ := HeightCounting.arithmetic_action_preserves_curve idealUnit h.mem relfinrank_bounds_of_orbit_card (g := fun s => G (ζ s)) (h.pm _ _ _ (vector_mem_analyticAt_iff.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := HeightCounting.exists_scale_ball (b1.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (hAuxCond.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => point2 (G (ζ (ρ * t))) x₀, fun t => matrixOfPairs (d (ρ * t)), ⟨HeightCounting.holomorphic fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    HeightCounting.holomorphic (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (hTransformIff _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show point2 (G (ζ (ρ * t))) x₀ = point2 (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change matrixOfPairs (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem assemble_reduction_region_bounds (sl : LocalUnipotentChart) (rowSchedule : spanCondition) (hUniform14 : ThetaAnalyticContinuation) (sg : UniformGenusBound) : CountingYieldsCurveStatement := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 hIndexSpec8 hLiftSpec20 using exists_finite_cover_of_base idealUnit relfinrank_bounds_of_orbit_card hM sl rowSchedule hUniform14 h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using exists_finite_defining_polys κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => SubringCounting.of_finite_cover (fun i : Σ a : 𝒞, n a => subringCounting_of_isProductDecomp h0 idealUnit relfinrank_bounds_of_orbit_card (hIndexSpec8 _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (targetSet2 := {q | D.IntegralChangeOfBasis P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := hLiftSpec20 a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, HeightCounting.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end PureShimuraBounds2.F.natSmulCancels
