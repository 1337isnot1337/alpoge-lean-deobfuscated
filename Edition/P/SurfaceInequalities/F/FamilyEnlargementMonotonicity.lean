/- Reading edition
Shows enlarging a family by members dominated at every exposed valuation preserves spans,
suprema and lattices, so admissibility, vanishing weights, log spans, measure and
determinant bounds are monotone.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical Matrix

namespace GrowthFunctionBoundedEnlargement

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem valuation_linear_le_on_span (V : ValuationSubring F) (φ : SubFamily F ρ →ₗ[F] F) {S : Set (SubFamily F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : SubFamily F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem rho_mem_of_span (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (SubFamily F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, contractPair κ s ∈ T) {w : SubFamily F ρ} (hw : w ∈ Submodule.span V S) : contractPair κ w ∈ T := by
  rw [← rhoLinear_apply]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def shiftedCoordinate2 (c : F) (j : Fin ρ) : SubFamily F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem exists_of_mem_tensors {d : Finset (GeneratorDatum Ω F ρ)} {s : SubFamily F ρ} (h : s ∈ (auxiliaryImage d : Set (SubFamily F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [auxiliaryImage] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem generator_image_mono {d d' : Finset (GeneratorDatum Ω F ρ)} (hs : d ⊆ d') : (auxiliaryImage d : Set (SubFamily F ρ)) ⊆ auxiliaryImage d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem directions_mono {d d' : Finset (GeneratorDatum Ω F ρ)} (hs : d ⊆ d') : (hNegS d : Set (Fin ρ → Ω)) ⊆ hNegS d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (GeneratorDatum Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ IsBoundedByFamily b d i)
include hs hd

theorem sMax_eq_of_cover {V : ValuationSubring F} (hH : IsUnitBounded b V) : supScalarValuation d' V = supScalarValuation d V := by
  unfold supScalarValuation
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem sup_second_valuation_eq_of_enlargement {V : ValuationSubring F} (hH : IsUnitBounded b V) : supSecondValuation d' V = supSecondValuation d V := by
  unfold supSecondValuation
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := valuation_linear_le_on_span V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := auxiliaryImage d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := exists_of_mem_tensors hs'
      exact Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem span_tensors_eq_of_cover {V : ValuationSubring F} (hH : IsUnitBounded b V) :
    Submodule.span V (auxiliaryImage d' : Set (SubFamily F ρ)) = Submodule.span V (auxiliaryImage d : Set (SubFamily F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (generator_image_mono hs))
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_tensors hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem span_directions_eq : Submodule.span b.integer (hNegS d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (hNegS d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (directions_mono hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [hNegS] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem smul_mem_of_valuation_le_sup {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | hNonzero
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup hNonzero fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem lattice_action_eq : coefficientLattice b d' = coefficientLattice b d := by
  ext v
  simp only [coefficientLattice, Set.mem_ofPred_eq, span_directions_eq hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact smul_mem_of_valuation_le_sup h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem admissible_mono8 (h : PreservesConstantsAndValuation E n d) : PreservesConstantsAndValuation E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (directions_mono hs))
  · have hH : IsUnitBounded b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [sMax_eq_of_cover hs hd hH, sup_second_valuation_eq_of_enlargement hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := valuation_linear_le_on_span V (shiftedCoordinate2 (E.localCorrection2 V j) j) (S := auxiliaryImage d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := exists_of_mem_tensors hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem local_condition_of_bounded_enlargement (t : Ω) {V : ValuationSubring F} (hH : IsUnitBounded b V) (h : LocalSpanValuationCondition t E b d V) : LocalSpanValuationCondition t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hDerivSpec, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [sMax_eq_of_cover hs hd hH]; exact hDerivSpec, hxV,
    ⟨p, by rw [lattice_action_eq hs hd]; exact hp, ⟨c, p₀, directions_mono hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [span_tensors_eq_of_cover hs hd hH, lattice_action_eq hs hd]
  exact hw

theorem logSpan_mono {V : ValuationSubring F} (hH : IsUnitBounded b V) (h : logFormSpanCondition E d V) : logFormSpanCondition E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • logDerivativePair E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • logDerivativePair E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (rho_mem_of_span V E.κ (S := auxiliaryImage d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := exists_of_mem_tensors hs'
    exact h i' hi'

theorem admissible_data_of_bounded_enlargement (t : Ω) (h : AdmissibleLocalExtensionData L t E n b d) : AdmissibleLocalExtensionData L t E n b d' where
  adm := admissible_mono8 hs hd E n h.adm
  span5 V hV := local_condition_of_bounded_enlargement hs hd E t hV (h.span5 V hV)
  log V hV := logSpan_mono hs hd E hV (h.log V hV)
  hPreserved3 := by rw [lattice_action_eq hs hd]; exact h.hPreserved3

theorem detBound_mono {z y : ℝ} (h : determinantDropBound E b d z y) : determinantDropBound E b d' z y := by
  unfold determinantDropBound at h ⊢
  rw [lattice_action_eq hs hd]
  exact h

omit hs hd in
theorem gradeExposed_of_place [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (y : Place5 Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.OrderAtLeast3 0 f ∧ b (y.val f) ≤ 1) : IsUnitBounded b V := by
  intro a ha
  rw [hV, y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
  exact ⟨y.ordGe_zero_algebraMap hC.valZero a, ha⟩

theorem measureBound_mono [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (t : Ω) {μ : Place5 Ω F → ℝ} (h : depthCondition t E b d μ) :
    depthCondition t E b d' μ := fun y V hV => by
  have hH := gradeExposed_of_place hC y hV
  rw [sMax_eq_of_cover hs hd hH, sup_second_valuation_eq_of_enlargement hs hd hH]
  exact h y V hV

theorem count_of_bounded_enlargement [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (t : Ω) {μ : Place5 Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : Count2 t E n b d μ 𝒱 z) : Count2 t E n b d' μ 𝒱 z where
  published_result := h.published_result
  depth := measureBound_mono hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (sup_second_valuation_eq_of_enlargement hs hd (h.published_result V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (sMax_eq_of_cover hs hd (h.published_result V hV'))
  can := h.can

end GrowthFunctionBoundedEnlargement

theorem monotonicity_proof : monotoneSubadditiveReduction := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨GrowthFunctionBoundedEnlargement.admissible_data_of_bounded_enlargement hs hd E n t hF, z, μ, 𝒱, GrowthFunctionBoundedEnlargement.detBound_mono hs hd E hP,
    GrowthFunctionBoundedEnlargement.count_of_bounded_enlargement hs hd E n k.saturated_of_lift_base t hC⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
