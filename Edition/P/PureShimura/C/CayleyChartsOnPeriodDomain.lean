/- Reading edition
Defines the Cayley domain of adjoint elements and shows it is symmetric, connected near
zero, maps the period domain to itself, and yields rational degree data for rational
points.
-/

import P.PureShimura.W.WeightBlockDecomposition
import P.PureShimura.A.ArithmeticQuotientAxiomChain
import P.PureShimura.S.SpecialPointsInProductDomains
import P.PureShimura.A.AdjointRepresentationEigenvectors
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.CayleyParametrization
open Matrix Set PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
variable {D : Datum2} {T : AuxiliaryBounds} (o : TorsionExponents T D) {y : Vec2 D.n ℝ} {f : T.R} {j : ℕ}

theorem rational_action_one (y : Vec2 D.n ℝ) : normProduct.translateWitt (1 : SquareMatrix D.n ℚ) y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem holomorphic_eval_of_homogeneous (h : T.extendedDegree j f) : D.IsHolomorphicAtIdentity fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.exists_finite_valuation_conditions f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.coordForm M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem degree4 (h : T.extendedDegree j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem projection_mem_domain (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem projection_smul2 (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem exists_scalar_eq_section (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (projection_mem_domain o x)).1
theorem section_ne_zero (m : T.termModel) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.theta_tangent_eq_zero_of_proportional x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : Vec2 D.n R}
variable (D) in
def cayleyTransform (x : Vec2 D.n R) : SquareMatrix D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def SampleDomain (R : Type) [Field R] : Set (Vec2 D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem neg_mem_cayley_domain (h : x ∈ SampleDomain D R) : -x ∈ SampleDomain D R := by
  rwa [SampleDomain, mem_setOf, ad_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem commute_inv_one_sub_ad (h : x ∈ SampleDomain D R) {w : SquareMatrix D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem cayley_mul_cayley_neg (h : x ∈ SampleDomain D R) : cayleyTransform D x * cayleyTransform D (-x) = 1 := by
  rw [cayleyTransform, cayleyTransform, ad_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem hasHomogeneousRepresentation_cayley {𝔱} (ρ : firstRadius D 𝔱) (φ : R →+* ℂ) (h : x ∈ SampleDomain D R) : L.harm D.L (cayleyTransform D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, cayleyTransform D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [cayleyTransform, (commute_inv_one_sub_ad h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := IsIntegralAutomorph.ad_sandwich_eq_zero (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [negStep.map_ad_mulVec] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, ad_add, ad_sub, mulVec_add, mulVec_sub, z, base_scale_input (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, cayleyTransform, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem rat_cayley_domain_cast {x : Vec2 D.n ℚ} (h : countable_algebraicClosure_rat x ∈ SampleDomain D ℝ) : x ∈ SampleDomain D ℚ ∧ realMatrix (cayleyTransform D x) = cayleyTransform D (countable_algebraicClosure_rat x) := by
  have a : 1 - ad D.L ℝ (countable_algebraicClosure_rat x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, ad_rat_cast_real]; rfl
  have b : 1 + ad D.L ℝ (countable_algebraicClosure_rat x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, ad_rat_cast_real]; rfl
  have c : x ∈ SampleDomain D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [cayleyTransform, cayleyTransform, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem continuous_ad2 : Continuous (ad D.L ℝ) := (negStep.adLinear D.L ℝ).continuous_of_finiteDimensional
theorem continuousOn_cayley_mulVec (y : Vec2 D.n ℝ) : ContinuousOn (fun x => cayleyTransform D x *ᵥ y) (SampleDomain D ℝ) := by
  simp only [cayleyTransform, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub continuous_ad2).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub continuous_ad2).matrix_adjugate.matrix_mul (continuous_const.add continuous_ad2)).matrix_mulVec
      continuous_const).continuousOn
theorem zero_mem_component : (0 : Vec2 D.n ℝ) ∈ connectedComponentIn (SampleDomain D ℝ) 0 := mem_connectedComponentIn (by simp [SampleDomain, ad_zero])
theorem cayley_mulVec_mem_domain {𝔱} (ρ : firstRadius D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (SampleDomain D ℝ) 0) : cayleyTransform D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (SampleDomain D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((continuousOn_cayley_mulVec y).mono s)).subset_connectedComponentIn
    (F := periodPoints2 D.L) ⟨0, zero_mem_component, by simp [cayleyTransform, ad_zero]⟩ (image_subset_iff.2 fun x b => harm.periodPoints2 (hasHomogeneousRepresentation_cayley ρ Complex.ofRealHom (s b)) (cayley_mul_cayley_neg (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem neg_mem_component {x} (a : x ∈ connectedComponentIn (SampleDomain D ℝ) 0) : -x ∈ connectedComponentIn (SampleDomain D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := SampleDomain D ℝ)
    ⟨0, zero_mem_component, neg_zero⟩ (image_subset_iff.2 fun _ b => neg_mem_cayley_domain (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem cayley_has_rational_degree {𝔱} (ρ : firstRadius D 𝔱) {x} (a : countable_algebraicClosure_rat x ∈ connectedComponentIn (SampleDomain D ℝ) 0) : ∃ d, normProduct.IsBoundedIsogeny D D d (cayleyTransform D x) := by
  have s := connectedComponentIn_subset (SampleDomain D ℝ) 0
  have h : ∀ x, countable_algebraicClosure_rat x ∈ connectedComponentIn (SampleDomain D ℝ) 0 → D.Hom D (cayleyTransform D x) := fun x a =>
    ⟨hasHomogeneousRepresentation_cayley ρ (Rat.castHom ℂ) (rat_cayley_domain_cast (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (rat_cayley_domain_cast (s a)).2).mpr (cayley_mulVec_mem_domain ρ b a)⟩
  have i := cayley_mul_cayley_neg (rat_cayley_domain_cast (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (cayleyTransform D x q.1 q.2).den * (cayleyTransform D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (neg_mem_component a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (cayleyTransform D x q.1 q.2).den * (cayleyTransform D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem combine_coordinate_and_torsion_bounds (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) : CentralizerOrbitVanishing := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 hMSpec is => by
  have hBFirst := b.1.1
  have mt : D.partner D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.hVertical
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [rational_action_one, (o.sc _ hBFirst).1] at v
  obtain ⟨k, hThetaNe : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 hMSpec).1.model.ne _ hBFirst)
  have p := (projection_smul2 o (Units.mk0 _ (mul_ne_zero (section_ne_zero m v) (pow_ne_zero (a + 1) hThetaNe)))⁻¹ _).trans (o.sc _ hBFirst).1
  refine ⟨_, p, fun i => ?_, fun d f hDf h => by_contra fun hContra => ?_⟩
  · refine (congrArg (· ∈ AlgNumbers) ?_).mp (prod_mem (t := Finset.univ) fun j _ => LinearGroup.SubmoduleModel.theta_quotient_algebraic a2 frameworkInput inertia_of_inputs C M0 hMSpec
      ⟨hBFirst, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := section_ne_zero m v
    rw [degree4 (m.hOneLeZ2 i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have hCompSubset := connectedComponentIn_subset (SampleDomain D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (cayleyTransform D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (SampleDomain D ℝ) 0 ∩ range countable_algebraicClosure_rat) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (cayley_has_rational_degree ρ u)
    have c : Commute (ad D.L ℚ w) (normProduct.queryKey ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.lieCenter.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (commute_inv_one_sub_ad (rat_cayley_domain_cast (hCompSubset u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := exists_scalar_eq_section o (g • x)
    rw [t, degree4 hDf, o.eqv, p, q, show normProduct.translateWitt (cayleyTransform D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (rat_cayley_domain_cast (hCompSubset u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (holomorphic_eval_of_homogeneous o hDf)).1).comp ((continuousOn_cayley_mulVec _).mono hCompSubset) fun u => cayley_mulVec_mem_domain ρ hBFirst) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range countable_algebraicClosure_rat) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := SampleDomain D ℝ)
      (isOpen_ne_fun ((continuous_const.sub continuous_ad2).matrix_det.mul (continuous_const.add continuous_ad2).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton hContra)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := exists_scalar_eq_section o x
  obtain ⟨u, u1, hUEq⟩ := h1.surjOn (projection_mem_domain o x)
  show T.ev x f = 0
  rw [t, degree4 hDf, ← hUEq]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [ad_zero, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end PureShimura2.ModPFrobenius.CayleyParametrization
