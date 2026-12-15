/- Reading edition
Proves multiplicativity of valuation suprema over products, reduces valuation inequalities
to finitely many constants, and characterises integral spans of coordinate vectors to
establish cofinite generic behaviour.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.cofiniteGenericBehavior

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem sup_product_valuation_mul (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem exists_finite_constants_sup_le (hs : HasBoundedFibers) (G H : Finset F)
    (hSupEq8 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ unitSubmodule G V := fun w hw =>
    hs Ω F F G w fun V hV => (mem_span_iff_val_le_sup V G w).2 ((Finset.le_sup hw).trans (hSupEq8 V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (mem_span_iff_val_le_sup V G w).1 this

theorem mem_integer_span_iff_coord_le_one (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro hWitness
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (hWitness j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem mem_span_one_of_coord_le_one (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (hWitness : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (hWitness j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem valuation_dot_product_le_one (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.cofiniteGenericBehavior

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness cofiniteGenericBehavior
open scoped NNReal Classical Matrix

theorem cofinite_generic_behavior_proof : cofiniteBehaviorReduction := by
  intro k hBaseProp hSecondProp L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have hMean := k.hMoment3 hB
  have hC := k.saturated_of_lift_base
  obtain ⟨-, hd'⟩ := hSecondProp L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ hNegS d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (hNegS d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let tripleProducts : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let tripleScaledProducts : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have hSupCube : ∀ V : ValuationSubring F, tripleProducts.sup V.valuation = supSecondValuation d V ^ 3 := fun V => by
    have h1 := sup_product_valuation_mul V d (d ×ˢ d) (fun i : GeneratorDatum Ω F ρ => i.g.2) (fun q : GeneratorDatum Ω F ρ × GeneratorDatum Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := sup_product_valuation_mul V d d (fun i : GeneratorDatum Ω F ρ => i.g.2) (fun i : GeneratorDatum Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [tripleProducts, Finset.sup_image, Function.comp_def]
    rw [h1, h2, supSecondValuation, pow_three]
  have hSupCubeMul : ∀ V : ValuationSubring F, tripleScaledProducts.sup V.valuation = supScalarValuation d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := sup_product_valuation_mul V (d ×ˢ (d ×ˢ d)) E.l (fun q : GeneratorDatum Ω F ρ × GeneratorDatum Ω F ρ × GeneratorDatum Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := sup_product_valuation_mul V d (d ×ˢ d) (fun i : GeneratorDatum Ω F ρ => i.s) (fun q : GeneratorDatum Ω F ρ × GeneratorDatum Ω F ρ => q.1.s * q.2.s)
    have h2 := sup_product_valuation_mul V d d (fun i : GeneratorDatum Ω F ρ => i.s) (fun i : GeneratorDatum Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [tripleScaledProducts, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, supScalarValuation, pow_three]
  have hSupEq8 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → tripleProducts.sup V.valuation = tripleScaledProducts.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [hSupCube, hSupCubeMul, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := exists_finite_constants_sup_le hBaseProp.extendByZero8 tripleProducts tripleScaledProducts fun V hV => (hSupEq8 V hV).ge
  obtain ⟨A2, hA2⟩ := exists_finite_constants_sup_le hBaseProp.extendByZero8 tripleScaledProducts tripleProducts fun V hV => (hSupEq8 V hV).le
  have a1 := cofinite_units_of_finset hMean {t}
  have a2 := cofinite_units_of_finset hMean (Finset.univ.image E.κ)
  have a3 := cofinite_units_of_finset hMean ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have hCofiniteC := cofinite_units_of_finset hMean (d.image GeneratorDatum.c)
  have hCofiniteCoords := cofinite_units_of_finset hMean ((hNegS d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have hCofiniteVals := cofinite_units_of_finset hMean ((Finset.univ ×ˢ hNegS d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := cofinite_units_of_finset hMean (A1 ∪ A2)
  refine cofinite_mono (hMean.both _ _ a1 (hMean.both _ _ a2 (hMean.both _ _ a3 (hMean.both _ _ hCofiniteC (hMean.both _ _ hCofiniteCoords
    (hMean.both _ _ hCofiniteVals a7)))))) fun b ⟨h1, h2, h3, h4, h5, hFactorBound, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have hXiLeOne : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have hCoordLeOne : ∀ e ∈ hNegS d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ hNegS d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ hNegS d, b.1 (f j e) ≤ 1 := fun j e he =>
    (hFactorBound _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ hNegS d))).1
  have hball : coefficientLattice b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [coefficientLattice, Set.mem_ofPred_eq, mem_integer_span_iff_coord_le_one b.1 (hNegS d) f hf hCoordLeOne hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, hBaseMem⟩ := hd.base.1
      simpa [(hc i hi).2 hBaseMem] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have hIdLeOne : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hNonvanish : ∀ V, IsUnitBounded b.1 V → supScalarValuation d V ≠ 0 ∧ supSecondValuation d V ≠ 0 ∧
      supSecondValuation d V ^ 3 * baseValuationPower t E V = supScalarValuation d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have hSlotDegOne : baseValuationPower t E V = 1 := by
      rw [baseValuationPower, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ supScalarValuation d V := Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ supSecondValuation d V := Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [hSlotDegOne, mul_one, ← hSupCube, ← hSupCubeMul, e]
  have hmem : ∀ v, v ∈ coefficientLattice b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v hWitness => mem_span_one_of_coord_le_one b.1 ((hmem v).1 hWitness), fun j => ⟨(hmem _).2 (hIdLeOne j),
    fun a => valuation_dot_product_le_one b.1 (fun k => hXiLeOne a k) (hIdLeOne j)⟩, by simp, by simp⟩, fun v hWitness => ?_, ?_, hNonvanish⟩
  · rw [map_mul]
    exact mul_le_one' (valuation_dot_product_le_one b.1 hκ ((hmem v).1 hWitness)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [size2], ?_⟩, fun q _ _ _ => by simp [weightedDivisorSum],
      fun q _ _ _ => by simp [weightedDivisorSum], fun q _ _ _ => by simp [weightedDivisorSum]⟩
    have hH : IsUnitBounded b.1 V := fun a ha => (hV _).2 ⟨y.ordGe_zero_algebraMap hC.valZero a, by
      rw [y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]; exact ha⟩
    simp only [map_one, one_mul]
    exact (hNonvanish V hH).2.2.ge

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
