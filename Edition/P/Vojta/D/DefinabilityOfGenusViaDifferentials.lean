/- Reading edition
Expresses the genus as the dimension of a Riemann–Roch type space attached to a
differential frame, and uses spanning characterizations to show membership, spans, and
genus are uniformly definable in families.
-/

import P.Vojta.D.DefinabilityOfPlaceOrderConditions
noncomputable section
namespace ArithmeticCore.Vojta.ZeroDivisorSums
open ValuedFunctionFields Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem derivative_uniformizer_ne_zero (L : FunctionFieldInputs) (X : Frame ℂ K) (P : Place5 ℂ K) {u : K} (hu : P.order3 u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.valMul2 ℂ K u (ne_algebraMap_of_order_eq_one L P hu)
  have e := L.valInv ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem ge_zero_div_deriv_pow_indep (L : FunctionFieldInputs) (X : Frame ℂ K) (P : Place5 ℂ K) {u t : K} (hu : P.order3 u = 1)
    (ht : P.order3 t = 1) (w : ℕ) (φ : K) : P.OrderAtLeast3 0 (φ / X.D u ^ w) ↔ P.OrderAtLeast3 0 (φ / X.D t ^ w) := by
  by_cases hPhiZero12 : φ = 0
  · simp [hPhiZero12, Place5.OrderAtLeast3]
  · have du := pow_ne_zero w (derivative_uniformizer_ne_zero L X P hu)
    have dt := pow_ne_zero w (derivative_uniformizer_ne_zero L X P ht)
    have e : P.order3 (X.D u) = P.order3 (X.D t) := by
      have := L.valSub2 ℂ K X P u hu
      have := L.valSub2 ℂ K X P t ht
      omega
    rw [upper_tail_iff_le_order P (div_ne_zero hPhiZero12 du), upper_tail_iff_le_order P (div_ne_zero hPhiZero12 dt), order_div8 L P hPhiZero12 du,
      order_div8 L P hPhiZero12 dt, order_pow14 L P (derivative_uniformizer_ne_zero L X P hu), order_pow14 L P (derivative_uniformizer_ne_zero L X P ht), e]

theorem exists_frame_degree_le_twice_genus_add_one (L : FunctionFieldInputs) (fd : frameDifferentialAxiomsHold) : ∃ X : Frame ℂ K, functionDegree ℂ X.x ≤ 2 * genus2 ℂ K + 1 := by
  have := L.liftExt ℂ K
  obtain ⟨P⟩ : Nonempty (Place5 ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.valMul2 ℂ K t (ne_algebraMap_of_order_eq_one L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem exists_basis_of_genus (L : FunctionFieldInputs) (fd : frameDifferentialAxiomsHold) (X : Frame ℂ K) {g : ℕ} (hg : genus2 ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.finiteDim ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem genus_eq_iff_exists_frame_basis (L : FunctionFieldInputs) (fd : frameDifferentialAxiomsHold) (g : ℕ) : genus2 ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := exists_frame_degree_le_twice_genus_add_one L fd (K := K)
    exact ⟨X, exists_basis_of_genus L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem span_eq_iff {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {φ : ∀ π x, (C π x).K}

theorem definable_mem_riemannRoch (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : UniformlyFilteredDefinable Γ C)
    (hX : definableFunctionFamily Γ C fun π x => (X π x).x) (hWeight27 : ShiftChainCondition w) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine definable_forall_place dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.forallScalar (fun π => 2 * g (ρ.par π) + 1) hc' ((two_mul_add_one_shiftChain tg).comp ρ.components2) ?_ fun Γ'' ρ' u hu =>
    dl.and (definable_order_eq_one L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (definable_ge_zero L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.exists_dualising_nodal_derivation2 (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((hWeight27.comp ρ.components2).comp ρ'.components2))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : genus2 ℂ (ρ.pullback5 C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (ge_zero_div_deriv_pow_indep L _ _ hu ht _ _).1 h⟩

theorem definable_span_eq_riemannRoch (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : UniformlyFilteredDefinable Γ C) (hX : definableFunctionFamily Γ C fun π x => (X π x).x) (hWeight27 : ShiftChainCondition w) (hIndexJ : IsAdmissible8 J)
    (hφ : uniformlyDefinableFunctions Γ C J φ') :
    UniformlyDefinable Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, hExMem, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => span_eq_iff (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.forallIndex hIndexJ fun Γ' ρ j =>
    definable_mem_riemannRoch L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (hWeight27.comp ρ.components2) (hφ.pullback4 ρ j)) ?_
  refine kl.existsScalar (fun π => w π * (2 * g π + 2 * ex π)) hc
    (hWeight27.mul (((ShiftChainCondition.const 2).mul tg).add ((ShiftChainCondition.const 2).mul hExMem))) ?_ fun Γ' ρ f hf =>
      dl.imp (definable_mem_riemannRoch L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (hWeight27.comp ρ.components2) hf)
        (kl.span (hc.pull ρ) (hIndexJ.comp ρ.components2) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : functionDegree ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem definable_genus_eq (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces)
    {g : Γ.P → ℕ} (hc : UniformlyFilteredDefinable Γ C) (hShiftChain4 : ShiftChainCondition g) : UniformlyDefinable Γ fun π x => genus2 ℂ (C π x).K = g π := by
  obtain ⟨gb, hGenusBound2, hgb⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => genus_eq_iff_exists_frame_basis L fd (g π)
  refine kl.shiftChain (fun π => 2 * gb π + 1) hc (two_mul_add_one_shiftChain hGenusBound2) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (genus_eq_iff_exists_frame_basis L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := exists_frame_degree_le_twice_genus_add_one L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), exists_basis_of_genus L fd X' hgen⟩
  · obtain ⟨ex, hExMem, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((ShiftChainCondition.const 2).mul hGenusBound2).comp ρ.components2).add ((ShiftChainCondition.const 2).mul hExMem)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (IsAdmissible8.fin ((hShiftChain4.comp ρ.components2).comp ρ'.components2)) hφ)
          (definable_span_eq_riemannRoch L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (IsAdmissible8.fin ((hShiftChain4.comp ρ.components2).comp ρ'.components2)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : genus2 ℂ (ρ.pullback5 C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : functionDegree ℂ (X π x).x ≤ ex π := hex π x
    omega

end ArithmeticCore.Vojta.ZeroDivisorSums
