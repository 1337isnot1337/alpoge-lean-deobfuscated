/- Reading edition
Establishes algebraicity over intermediate fields containing a base, finite ranges of cone
generators, and supremum reindexing over images, then proves an integrality alternative
for algebraic models of complex sequences.
-/

import P.Vojta.C.CoordinateRatioHeightEstimates

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial ValuedFunctionFields BogomolovMiyaokaYauTheory SearchHeights2 CoordinateRatioHeights
open BogomolovMiyaokaYauTheory.HasDefinableGraph (valuationToAbsoluteValue)
open scoped Classical Pointwise NNReal

namespace IntegralityAlternative

theorem isAlgebraic_over_containing_base {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : IntermediateField ℚ K) (h : ∀ c, algebraMap F K c ∈ A) : Algebra.IsAlgebraic A K := by
  let : Algebra F A := ((algebraMap F K).codRestrict A h).toAlgebra
  have : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) A

theorem exists_alg_closed_field_over_coordinates (x : ℕ → ℂ) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (σ : K →+* ℂ)
    (y : ℕ → K), (∀ u, x u = σ (y u)) ∧ ∀ A : IntermediateField ℚ K, (∀ u, y u ∈ A) → Algebra.IsAlgebraic A K := by
  let F := Subfield.closure (Set.range x)
  have gen : ∀ (K : Type) [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K] (A : IntermediateField ℚ K),
      (∀ u, algebraMap F K ⟨x u, Subfield.subset_closure ⟨u, rfl⟩⟩ ∈ A) → Algebra.IsAlgebraic A K := by
    intro K _ _ _ _ A h
    refine isAlgebraic_over_containing_base (F := F) A fun ⟨c, hc⟩ => ?_
    have : F ≤ (A.toSubfield.comap (algebraMap F K)).map F.subtype := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨_, h u, rfl⟩
    obtain ⟨c', h1, rfl⟩ := this hc
    exact h1
  let σ : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨AlgebraicClosure F, _, inferInstance, inferInstance, σ, _, fun u => (σ.commutes ⟨x u, _⟩).symm,
    gen (AlgebraicClosure F)⟩

theorem iSup_image_univ_eq {K ι : Type} [Fintype ι] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  unfold iSup
  congr 1
  ext t
  simp

theorem valuation_le_pow_of_mem_finset_pow {K : Type} [Field K] (β : Valuation K ℝ≥0) {S : Finset K} {c : ℝ≥0} (h : ∀ s ∈ S, β s ≤ c) (a : ℕ) :
    ∀ t ∈ S ^ a, β t ≤ c ^ a := by
  induction a with
  | zero => intro t ht; rw [pow_zero, Finset.mem_one] at ht; simp [ht]
  | succ a ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih s hs) (h s' hs')

theorem coneGenerators_range_finite {K : Type} [Field K] (r : ℕ) (y : ℕ → K) (i j : ℕ) : (Set.range (coneGenerators r y i j)).Finite := by
  refine (((Set.finite_Iio (4 * r + 2)).image (coneGenerators r y i j)).insert 0).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : u < 4 * r + 2
  · exact Or.inr ⟨u, hu, rfl⟩
  · left
    unfold coneGenerators
    split_ifs
    · rw [truncateCoordinates, ite_eq_right (by omega), zero_div]
    · rw [prepend_truncate_eq_zero_of_lt y (by omega), zero_div]

theorem invariance_under_change_of_realization {K k k' : Type} [Field K] [Field k] [Field k'] (σ : K →+* k) (ι : K →+* k') (y : ℕ → K) :
    MutuallyComparable (fun u => σ (y u)) fun u => ι (y u) := by
  intro p
  have h1 : aeval (fun u => σ (y u)) p = σ (aeval y p) := (comp_aeval_apply y σ.toIntAlgHom p).symm
  have h2 : aeval (fun u => ι (y u)) p = ι (aeval y p) := (comp_aeval_apply y ι.toIntAlgHom p).symm
  rw [h1, h2, map_eq_zero σ, map_eq_zero ι]

end IntegralityAlternative

open IntegralityAlternative in
theorem integrality_alternative : EvenDominanceImplication := by
  intro hHyp hInt hC r m x ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩
  refine or_iff_not_imp_right.2 fun hNotRight => ?_
  rw [not_not] at hNotRight
  obtain ⟨K, _, _, _, σ, y, hy, halg⟩ := exists_alg_closed_field_over_coordinates (truncateCoordinates r x)
  have hx : ∀ u < 2 * r, x u = σ (y u) := fun u hu => by rw [← hy, truncateCoordinates, ite_eq_left hu]
  let S : Finset K := Finset.univ.image fun i : Fin r => y (2 * i)
  let T : Finset K := Finset.univ.image fun i : Fin r => y (2 * i + 1)
  let H : Finset K := Finset.univ.image fun j : Fin (2 * r + 1) => prepend 1 y j
  have hOddMemT : ∀ l < r, y (2 * l + 1) ∈ T := fun l hl => Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨f, n, hf, hD⟩ := hHyp K S T H m (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
    ⟨y (2 * i₀), Finset.mem_image.2 ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩, fun h => hs₀ (by
      rw [hx _ (by omega), h, map_zero])⟩
    ⟨y (2 * l₀ + 1), hOddMemT _ hl₀, fun h => ht₀ (by rw [hx _ (by omega), h, map_zero])⟩
    (halg _ fun u => by
      by_cases hu : u < 2 * r
      · exact IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u + 1, by omega⟩, Finset.mem_univ _, rfl⟩))
      · have : y u = 0 := by rw [← map_eq_zero σ, ← hy, truncateCoordinates, ite_eq_right hu]
        rw [this]
        exact zero_mem _)
    (fun L Ω _ _ _ t ht ι => by
      have := hNotRight L Ω t ht (fun u => ι (y u)) (by rw [funext hy]; exact invariance_under_change_of_realization σ ι y)
      have e (c : Fin r → K) : (fun b : NormalizedPlace L t => Real.log (HasDefinableGraph.ValuedPoint.max3 ⟨Ω, ι, valuationToAbsoluteValue b.1⟩ (Finset.univ.image c))) =
          fun b : NormalizedPlace L t => Real.log (⨆ i, (b.1 (ι (c i)) : ℝ)) :=
        funext fun b => congrArg Real.log (iSup_image_univ_eq (fun a => (b.1 (ι a) : ℝ)) c)
      rw [e, e]
      exact this)
  have key : ∀ p : Fin r × Fin (2 * r + 1) × Fin r, ∃ N, y (2 * p.1) * prepend 1 y p.2.1 = 0 ∨
      ApproximationCondition N (f * y (2 * p.2.2 + 1) ^ (m * n + 1) / (y (2 * p.1) ^ (m * n) * prepend 1 y p.2.1 ^ n))
        (coneGenerators r y p.1 p.2.1) := by
    rintro ⟨i, j, l⟩
    dsimp only
    by_cases h0 : y (2 * i) * prepend 1 y j = 0
    · exact ⟨0, .inl h0⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have := hInt K (coneGenerators_range_finite r y i j).toFinset
      (f * y (2 * l + 1) ^ (m * n + 1) / (y (2 * i) ^ (m * n) * prepend 1 y j ^ n)) fun β hβ hz => by
        have hz' (u) : β (coneGenerators r y i j u) ≤ 1 := hz _ ((Set.Finite.mem_toFinset _).2 ⟨u, rfl⟩)
        have p1 : 0 < β (y (2 * i)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h1)
        have p2 : 0 < β (prepend 1 y j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h2)
        have hS : ∀ s ∈ S, β s ≤ β (y (2 * i)) := fun s hs => by
          obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * i')
          rwa [coneGenerators, ite_eq_left (by omega), truncateCoordinates, ite_eq_left (by omega), map_div₀, div_le_one₀ p1] at this
        have hH : ∀ s ∈ H, β s ≤ β (prepend 1 y j) := fun s hs => by
          obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * j' + 1)
          rwa [coneGenerators, ite_eq_right (by omega), show (2 * j' + 1) / 2 = (j' : ℕ) by omega, prepend_truncate_eq_of_le y (by omega), map_div₀,
            div_le_one₀ p2] at this
        obtain ⟨t, ht, le⟩ := hD β hβ _
          (Finset.mul_mem_mul (Finset.mem_singleton_self f) (Finset.pow_mem_pow (hOddMemT l l.2)))
        obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
        rw [map_div₀, map_mul β (_ ^ _), map_pow β (y (2 * i)), map_pow β (prepend 1 y j), div_le_one₀ (by positivity)]
        rw [map_mul β s] at le
        exact le.trans (mul_le_mul' (valuation_le_pow_of_mem_finset_pow β hS _ s hs) (valuation_le_pow_of_mem_finset_pow β hH _ s' hs'))
    rw [Set.Finite.coe_toFinset] at this
    obtain ⟨N, hN⟩ := (hC.ex _ _).1 this
    exact ⟨N, .inr hN⟩
  choose N hN using key
  refine ⟨n, Finset.univ.sup N, slot_index_iff_exists_nonzero_witness.2 ⟨σ f, (map_ne_zero σ).2 hf, (map_ratio_witness_iff σ hC hx).2 fun i hi j hj l hl => ?_⟩⟩
  exact (hN (⟨i, hi⟩, ⟨j, by omega⟩, ⟨l, hl⟩)).imp_right (hC.mono (Finset.le_sup (Finset.mem_univ _)))

end ArithmeticCore.Vojta
