/- Reading edition
Identifies functions regular away from a marked point using Laurent orders and constructs
a normalized parameter and ring map realizing the prescribed quotient dimension and
vanishing conditions.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module IntermediateField Polynomial WithZero SmoothCurveData Localization5 MilnorWood2
open scoped Classical LaurentSeries

namespace RegularFunctionSystems

theorem mem_regularOff_iff_exists {k M : Type} [Field k] [Field M] [Algebra k M] (j : M →ₐ[k] k⸨X⸩) (a : k⸨X⸩) :
    a ∈ regularOff2 j ↔ ∃ f, Field.IsRegularAwayFromCenter j f ∧ j f = a := by
  refine ⟨fun h => ?_, fun ⟨f, h, e⟩ => Algebra.subset_adjoin ⟨f, h, e⟩⟩
  replace h : a ∈ Algebra.adjoin k (j '' {f | Field.IsRegularAwayFromCenter j f}) := h
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, fun _ h _ => h c, j.commutes c⟩
  | add _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f + g, fun W a b => add_mem (h W a b) (h' W a b), map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f * g, fun W a b => mul_mem (h W a b) (h' W a b), map_mul _ _ _⟩

def leadingCoeffHom (k : Type) [Field k] : k⸨X⸩ →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : Place2 K L} {J : L →ₐ[K] K⸨X⸩}

theorem order_eq_of_regular_iff (h : ∀ f, x.1 f ≤ 1 ↔ 0 ≤ (J f).order) {τ : L} (hτ : (J τ).order = 1) (z : L) :
    (J z).order = x.ord2 z := by
  have t0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have ne : ∀ {z : L}, z ≠ 0 → J z ≠ 0 := fun e => (map_ne_zero J).2 e
  have hOrderPow : ∀ n : ℤ, (J (τ ^ n)).order = n := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [HahnSeries.order_pow, hτ]
    · rw [zpow_neg, map_inv₀, base_change_expansion_proof.order_inv3 (ne (zpow_ne_zero _ t0))]
      simp [HahnSeries.order_pow, hτ]
  have one : ∀ z ≠ 0, (J z).order = 0 → x.ord2 z = 0 := fun z z0 e => by
    have a := (x.order_nonneg_iff_valuation_le_one2 z).2 ((h z).2 e.ge)
    have b := (x.order_nonneg_iff_valuation_le_one2 z⁻¹).2 ((h _).2 (by rw [map_inv₀, base_change_expansion_proof.order_inv3 (ne z0), e, neg_zero]))
    rw [← zpow_neg_one, x.order_zpow2] at b
    omega
  have key : ∀ z ≠ 0, x.ord2 z = (J z).order * x.ord2 τ := fun z z0 => by
    have p := zpow_ne_zero (-(J z).order) t0
    have := one _ (mul_ne_zero z0 p) (by rw [map_mul, HahnSeries.order_mul (ne z0) (ne p), hOrderPow, add_neg_cancel])
    rw [x.order_mul3 z0 p, x.order_zpow2] at this
    linarith
  have e := key _ x.uniformizer_spec.2.2
  rw [x.uniformizer_spec.2.1] at e
  have e' := Int.eq_one_of_mul_eq_one_left ((x.order_nonneg_iff_valuation_le_one2 τ).2 ((h τ).2 (by omega))) e.symm
  rcases eq_or_ne z 0 with rfl | z0
  · simp [Place2.ord2]
  · rw [key z z0, e', mul_one]

theorem ev_eq_of_residue (h : ∀ z, (J z).order = x.ord2 z) {z : L} (hz : x.ord2 z = 0) : x.ev z = leadingCoeffHom K (J z) := by
  refine x.ev_eq_of_residue ?_
  set w := z - algebraMap K L (leadingCoeffHom K (J z)) with hw
  rcases eq_or_ne w 0 with e | w0
  · simp [e]
  rw [← x.order_pos_iff_valuation_lt_one w0, ← h]
  by_contra! c
  refine base_change_expansion_proof.coeff_order_ne_zero ((map_ne_zero J).2 w0) ?_
  generalize (J w).order = n at c
  rw [hw, map_sub, J.commutes, base_change_expansion_proof.algebraMap_eq_C2 K K, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases c.eq_or_lt with rfl | c
  · rw [HahnSeries.coeff_single_same, sub_eq_zero]
    change _ = (J z).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, h, hz]
  · rw [HahnSeries.coeff_single_of_ne c.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h, hz])

theorem exists_uniformizer_leadingCoeff_one : ∃ τ, x.ord2 τ = 1 ∧ leadingCoeffHom K (J τ) = 1 := by
  have c : leadingCoeffHom K (J x.u) ≠ 0 := (_root_.map_ne_zero _).2 ((map_ne_zero J).2 x.uniformizer_spec.2.2)
  refine ⟨algebraMap K L (leadingCoeffHom K (J x.u))⁻¹ * x.u, ?_, ?_⟩
  · rw [x.order_mul3 (by simpa using x.uniformizer_spec.2.2) x.uniformizer_spec.2.2, x.order_algebraMap, x.uniformizer_spec.2.1, zero_add]
  · rw [map_mul, map_mul, J.commutes, base_change_expansion_proof.algebraMap_eq_C2 K K]
    change HahnSeries.leadingCoeff _ * _ = _
    rw [HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
    exact inv_mul_cancel₀ c

theorem isPolynomial_iff_integral_away [IsAlgClosed K] [hasGraphSizeBound K L] (h : ∀ z, (J z).order = x.ord2 z) (z : L) :
    Field.IsRegularAwayFromCenter J z ↔ ∀ P ≠ x, P.1 z ≤ 1 := by
  refine ⟨fun H P hP => ?_, fun H W hW ⟨y, hy, hy'⟩ => ?_⟩
  · obtain ⟨w, a, b⟩ := exists_element_separating_places hP.symm
    refine H P.1.valuationSubring (valuation_constant_le_one P) ⟨w, b.le, ?_⟩
    rw [h, ← not_le, x.order_nonneg_iff_valuation_le_one2, not_le]
    exact a
  · rcases eq_or_ne W ⊤ with rfl | t
    · trivial
    obtain ⟨P, hP⟩ := exists_place_of_valuation_subring W t hW
    refine (hP z).2 (H P ?_)
    rintro rfl
    rw [h, ← not_le, P.order_nonneg_iff_valuation_le_one2] at hy'
    exact hy' ((hP y).1 hy)

theorem exists_param_of_regularOff_base_change [IsAlgClosed K] [hasGraphSizeBound K L] {F : Type} [Field F] [Algebra F K] (A : Subalgebra F F⸨X⸩)
    [Algebra.FiniteType F A] (ψ : A →+* L) (h : ∀ z, (J z).order = x.ord2 z)
    (hψ : ∀ a, J (ψ a) = base_change_expansion_proof.laurentMap F K a) (hA : regularOff2 J = extend2 A K) :
    ∃ τ, IsLaurentParametrization A ψ x τ := by
  obtain ⟨τ, h1, h2⟩ := exists_uniformizer_leadingCoeff_one (x := x) (J := J)
  have t0 : τ ≠ 0 := fun e => by simp [e] at h2
  have hA' : regularOff2 J = (Algebra.adjoin K (Set.range ψ)).map J := by
    rw [hA, AlgHom.map_adjoin]
    change Algebra.adjoin K ((fun y : F⸨X⸩ => y.map (algebraMap F K)) '' A) = _
    congr 1
    ext s
    exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨⟨a, b⟩, rfl⟩, (hψ _).trans e⟩, fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, a.2, (hψ a).symm.trans e⟩⟩
  have hm : ∀ z, z ∈ Algebra.adjoin K (Set.range ψ) ↔ ∀ P ≠ x, P.1 z ≤ 1 := fun z => by
    rw [← isPolynomial_iff_integral_away h]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨f, a, e⟩ := (mem_regularOff_iff_exists J (J z)).1 (hA' ▸ ⟨z, H, rfl⟩)
      exact J.injective e ▸ a
    · obtain ⟨f, a, e⟩ : J z ∈ (Algebra.adjoin K (Set.range ψ)).map J := hA' ▸ (mem_regularOff_iff_exists J (J z)).2 ⟨z, H, rfl⟩
      exact J.injective e ▸ a
  have o : ∀ a, x.ord2 (ψ a) = a.1.order := fun a => by rw [← h, hψ, base_change_expansion_proof.laurentMap_order]
  refine ⟨τ, fun c => J.injective ?_, ‹_›, h1, fun a => ⟨o a, ?_⟩,
    fun a => (hm _).1 (Algebra.subset_adjoin ⟨a, rfl⟩), fun k z hz => ?_⟩
  · change J _ = J _
    rw [hψ, J.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, base_change_expansion_proof.algebraMap_eq_C2 K K,
      base_change_expansion_proof.algebraMap_eq_C2 F K]
    rfl
  · rw [ev_eq_of_residue h, map_div₀, map_div₀, map_zpow₀, map_zpow₀, h2, one_zpow, div_one, hψ]
    · change (base_change_expansion_proof.laurentMap F K a).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, base_change_expansion_proof.laurentMap_order]
      rfl
    · rcases eq_or_ne (ψ a) 0 with e | e
      · simp [e, Place2.ord2]
      · rw [div_eq_mul_inv, ← zpow_neg, x.order_mul3 e (zpow_ne_zero _ t0), x.order_zpow2, o, h1]
        ring
  · have : z ∈ (Algebra.adjoin K (Set.range ψ)).toSubmodule := (hm z).2 fun P hP => by
      simpa [hP] using mem_riemann_roch_iff_valuation_le.1 hz P
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    exact (Submonoid.closure_le (S := ψ.range.toSubmonoid)).2 subset_rfl

end RegularFunctionSystems
open RegularFunctionSystems

theorem exists_marked_ideal_model (_h : WithLineFamily) : CurveHeightHypotheses.regularSubalgebraData := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y j I G hj hI
  let _ : Algebra P.C.field L := ι.toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field L := .of_algebraMap_eq fun c => (G.const c).symm
  obtain ⟨J, h1, h2, h3⟩ := base_change_expansion_proof second_effective_companion (closure_base_change_of_finite_orbits second_effective_companion) F P.C.field K L
    (copy_family_assembly.words' F P.C).1 ‹_› G.top j hj.1
  obtain ⟨hA, I', hI', -, -, hd⟩ := copy_family_assembly.divisor_ideal_exists F P j hj
  choose g hg using fun a : regularOff2 j => ((mem_regularOff_iff_exists j a).1 a.2).imp fun _ h => h.2
  have inj : Function.Injective j := j.injective
  let φ : regularOff2 j →+* P.C.field :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg]) }
  obtain ⟨t, ht⟩ := hj.1
  have ho := order_eq_of_regular_iff (x := x) (h3 x.1.valuationSubring fun f => (G.point f).trans (hj.2 f).symm) (τ := ι t)
    ((congrArg _ (h1 t)).trans ((base_change_expansion_proof.laurentMap_order F K _).trans ht))
  have := hA.1
  obtain ⟨τ, hτ⟩ := exists_param_of_regularOff_base_change (regularOff2 j) (ι.comp φ) ho
    (fun a => (h1 (g a)).trans (congrArg (base_change_expansion_proof.laurentMap F K) (hg a))) h2
  obtain rfl : I = I' := Ideal.ext fun a => (hI _ a (hg a)).trans (hI' _ a (hg a)).symm
  exact ⟨_, τ, hτ, G.degree.trans hd.symm, fun a ha => G.divisor _ ((hI _ a (hg a)).1 ha)⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
