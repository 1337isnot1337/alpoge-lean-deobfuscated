/- Reading edition
Derives a relation between maximal coordinate valuations from scaled cross-product
identities and integral frames containing unit coordinates, then applies it to general
position.
-/

import P.Arithmetic.S.SpecializationValueCalculus

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace FrameCrossProducts

theorem isMaxValuationRatio_of_cross_eq {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : IsMaxValuationRatio U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end FrameCrossProducts
open FrameCrossProducts

theorem general_position_of_frame_relations (_h : HypWithCentreChoice) : ExistenceOfCompatibleLogValues := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := exists_wittWeight_unit S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (pointed_family_compatibility Φ.toPointedFamily2).2.1
  have ne := weight_ne_zero co
  have : ∀ y, ∃ w, pointImage S.q ⤳ y → w ≠ 0 ∧ HasValueAt S.q (e₀ * (Φ.chartRatio y / Φ.chartRatio (pointImage S.q))⁻¹) w := fun y => by
    by_cases h : pointImage S.q ⤳ y
    · have u := mul_unit2 u₀ (isUnit_of_valuation_eq_one3 (unit_ratio_of_specialization co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(ne_zero_iff_isUnitAt3 hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, hPresentation⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (ne_zero_iff_isUnitAt3 (ha i₀)).2 (isUnitAt_of_specializes h us)
  have hBMemJ := (ne_zero_iff_isUnitAt3 (hb j₀)).2 (isUnitAt_of_specializes h hPresentation)
  have key : ∀ f e f' e', Φ.HasDifferentialCoefficient (Φ.chartRatio y) f e → HasValueAt S.q f f' → HasValueAt S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.chartRatio y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have hWyProp := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ hWyProp)]
    ring
  have hRatioNeZero : d t / w y ≠ 0 := fun z => S.hANe3 (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hBMemJ)
  have t0 : d t ≠ 0 := fun z => hRatioNeZero (by rw [z, zero_div])
  refine ⟨hRatioNeZero, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.chartRatio y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.chartRatio y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (pointImage S.q)
    convert mul (hw z h').2 (inv2 (hw y h).2 hWyProp) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.hBNeZero4
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, hPresentation.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have hAMem := fun i => mem_of_support_monomials_mem2 (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have hBMem := fun j => mem_of_support_monomials_mem2 (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact isMaxValuationRatio_of_cross_eq hRatioNeZero k₁ hAMem hBMem (valuation_eq_one_of_mem_inv_mem3 a0 (hAMem _) (mem_of_support_monomials_mem2 (m _ (.inl rfl)) (inv2 (ha _) a0)))
      (valuation_eq_one_of_mem_inv_mem3 hBMemJ (hBMem _) (mem_of_support_monomials_mem2 (m _ (.inr (.inl rfl))) (inv2 (hb _) hBMemJ)))

end ArithmeticCore.Pipeline.Localization5
