/- Reading edition
Proves the search termination statement by splitting on a positive witness or a field
extension case, transferring a twisted ratio witness and an odd integrality certificate
to a common field, and detecting zero through a relation.
-/

import P.Vojta.C.CommonFieldsAndRatioWitnesses
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable RatioWitnessTransfer
open scoped Classical

theorem search_termination_statement_holds : searchTerminationStatement := by
  intro T hHeightComp hRegularity hThetaBound PB hPBAux hZeroDetected E r m x hP hL
  rcases PB r m x hL with hpos | hBadCard
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [forallDownwardClosedFields, not_forall, not_le] at hBadCard
  obtain ⟨L, Ω, iL, hAlg, iA, τ, hB, x', hS, hlt⟩ := hBadCard
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hZeroIff : ∀ j, truncateCoordinates r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : HasNonzeroEvenAndOddCoordinates r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (hZeroIff (2 * i)).2 h
      simpa [truncateCoordinates, show 2 * i < 2 * r by omega] using this
    · have := (hZeroIff (2 * j + 1)).2 h
      simpa [truncateCoordinates, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := hPBAux L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := hHeightComp.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := exists_common_field_realization _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have hPhiF : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : TwistedRatioWitness r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← map_ratio_witness_iff2 hThetaBound φ, ha, hg, ht, hPhiF]
    exact hneg
  have hOddCert : oddIntegralityCertificate r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (map_ratio_witness_iff2 hThetaBound ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← hPhiF, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : MutuallyComparable (truncateCoordinates r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, aeval_comp_int, aeval_comp_int, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨EventuallyPeriodicSet, -, hProjIff⟩ := hZeroDetected.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : HasAuxiliarySolution (EventuallyPeriodicSet (E, r)) (truncateCoordinates r x) := (hProjIff (E, r) _).1 ((proj_truncate_iff E r x).2 hP)
    exact (hProjIff (E, r) _).2 (hHeightComp.shadow _ _ _ hS'' h1)
  have hNondeg : HasNonzeroEvenAndOddCoordinates r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, hNeg⟩ := hZeroDetected.neg
  obtain ⟨W, -, hW⟩ := hRegularity
  obtain ⟨p, hpW, ⟨t0, ht0⟩, hPW⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have hAuxSol : HasAuxiliarySolution (EN (E, r, n, N)) (prepend (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (hNeg (E, r, n, N) _).1 ⟨_, hP'', hNondeg, hOddCert⟩
  have hPNe : p.val (prepend (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (prepend (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [map_val5, comp_prepend2]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (prepend Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (prepend Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (prepend (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [map_val5, map_val5, comp_prepend2, comp_prepend2, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have hPZero : p.val (prepend Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have hPZeroG : p.val (prepend Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (prepend Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (prepend Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [map_val5, map_val5, comp_prepend2, comp_prepend2]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [hPZero, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply ht0
    have hEvalComp : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (prepend Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (prepend t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [map_val5, comp_prepend2]
      congr 2
      · simp
      · funext i
        simp
    rw [← hEvalComp, hPZeroG, map_zero]
  rcases hPW with hA | hB'
  · exact absurd (hA _ hAuxSol) hPNe
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, ht0⟩, fun s hs => ?_⟩⟩
  have hAuxSolGen : HasAuxiliarySolution (EN (E, r, n, N)) (prepend s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨witness, h1, h2, h3⟩ := (hNeg (E, r, n, N) _).2 hAuxSolGen
  exact ⟨witness, h1, h2, ratio_condition_mono hThetaBound (le_max_left _ _) h3⟩

end ArithmeticCore.Vojta
