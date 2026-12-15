/- Reading edition
Relates unit valuations under pulled back valuation subrings and assembles refinement,
centre and restriction steps to produce smooth models of intermediate fields compatible
with the ambient model.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace smooth_subfield_model_exists

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem comap_valuation_eq_one_iff4 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := comap_valuation_le_iff7 φ O a 1
  have h2 := comap_valuation_le_iff7 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end smooth_subfield_model_exists

theorem smooth_subfield_model_exists : SmoothSubfieldModelStep := by
  intro initialEstimate trdeg centre localData finiteSupport restriction refine finiteSpecialization restrictionData
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, hTSpec, hT⟩ := restrictionData L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | IsModelCenter X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => hTSpec (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, hValNeOne⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, hValNeOne⟩
  let coordChoice : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : IsDivisorial2 L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, IsDivisorial2 L p (O.comap (algebraMap E K)) →
      HasIndependentResidues L (O.comap (algebraMap E K)) (coordChoice O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : coordChoice O = Classical.choose h.2.2 := by simp only [coordChoice, h, dite_true]
    rw [he]
    exact hs
  let coordSet : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (coordChoice O)
  obtain ⟨Y₁, hYOne3, hY1Spec⟩ := refine L E Y₀ coordSet
  obtain ⟨Y, hY, hYSpec17⟩ := initialEstimate L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have hOProp := localData L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hOProp.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have hChartMem : ∀ a ∈ Y.chart2 b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (mem_local_ring_of_mem_chart q ha)
  obtain ⟨b₁, hb₁⟩ := hYSpec17 b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, hZero51⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := hYOne3 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (smooth_subfield_model_exists.comap_valuation_eq_one_iff4 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine finiteSpecialization L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop hChartMem ?_ ?_
    · intro P hP
      rw [smooth_subfield_model_exists.comap_valuation_eq_one_iff4, ← MvPolynomial.aeval_algebraMap_apply]
      exact hZero51 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (coord_ratio_mem_chart Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (coord_ratio_mem_chart Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have hOMem : O ∈ {O : ValuationSubring K | IsModelCenter X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have hZero51 := hzf O (restriction L K E n p O hn hp hOProp htop)
    refine finiteSpecialization L E Y p b _ (coordChoice O) hp hY htop hChartMem hZero51 fun i => ?_
    have hmem : coordChoice O i ∈ coordSet := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 hOMem, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (coordChoice O i) = 1 := by
      have := hZero51 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases hY1Spec b₁ _ hmem with h | h
    · exact ⟨coordChoice O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (coordChoice O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end ArithmeticCore.PluriformRegularity
