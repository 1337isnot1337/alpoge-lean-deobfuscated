/- Reading edition
For a nodal dualising derivation with nonzero image, finds an element whose image has
valuation at most that of its nonzero derivative image.
-/

import P.Arithmetic.S.SpecializationValueCalculus

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly
open FrameCrossProducts

namespace NodalDerivationEstimate

theorem exists_valuation_le_derivation {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : IsDualising2 δ) (h' : IsNodal2 δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := copy_family_assembly.localGenerators2 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end NodalDerivationEstimate

theorem exists_bounded_admissible_log_width (h : HypWithUpperEstimate) : AdmissibleLogWidthValuationBound := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.existsGamma K L Φ d S
  obtain ⟨y, n⟩ := centre2 S hU
  obtain ⟨ν, O, P, a, top, r⟩ := local_unit_cover_holds copy_family_assembly pointed_family_compatibility (unramified_local_equations copy_family_assembly (derivation_nonvanishing copy_family_assembly) pointed_family_compatibility)
    Φ.toPointedFamily2
  obtain ⟨j, hyMem⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, hyMemU, alt⟩ := r j
  have hxInO := n.1.mem_open (O j).2 hyMem
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, HasValueAt S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub hxInO)
  have ul := (copy_family_assembly.localEquation Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => mem_of_support_monomials_mem2 (n.2 _ (ul b y (sub hyMem)).1) (hρ b)
  have hUnitMul := mul_unit2 ((P j).unit y (sub hyMem)) (isUnit_of_valuation_eq_one3 (hyMemU y hyMem))
  obtain ⟨w, hw⟩ := ex (isUnitAt_of_specializes n.1 hUnitMul).2.1
  have hUnitMulAct := mul_unit2 (hyMemU _ hxInO) (((pointed_family_compatibility Φ.toPointedFamily2).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (weight_ne_zero (pointed_family_compatibility _).1 _)] at hUnitMulAct
  have a0 := (ne_zero_iff_isUnitAt3 (hρ (a j))).2 hUnitMulAct
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [valuation_derivation_eq g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      valuation_eq_one6 n hUnitMul hw, mul_one]
    have := hUnitMulAct.1
    have := weight_ne_zero (pointed_family_compatibility Φ.toPointedFamily2).1 y
    have := (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 y).1
    congr 1
    rw [PointedFamily2.chartRatio]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((copy_family_assembly.smoothChartProperties Φ.toNodalFamily2).2.2 (P j).toGaussianRayAgreement _ (sub hxInO)).1 S.smooth
    obtain ⟨u, u0, huSpec⟩ := NodalDerivationEstimate.exists_valuation_le_derivation (P j).δ (P j).dualising (P j).nodal U ρ m b
      ((ne_zero_iff_isUnitAt3 (hρ _)).2 ((ul _ _ (sub hxInO)).2.2 hb))
    have k := key u
    rw [valuation_eq_one6 n (c y hyMem) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, valuation_eq_one6 n (c y hyMem) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end ArithmeticCore.Pipeline.Localization5
