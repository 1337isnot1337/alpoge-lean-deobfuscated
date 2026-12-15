/- Reading edition
Shows that constants reduce to constants and combines genus comparisons, dimension
preservation and reduced pole bounds to establish the step cancellation condition.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace ReductionPreservesGenus

open IsLocalRing

theorem paramBound (M : ImportedModel) (Γ : RelativeHeightBounds M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.residueField4 Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have hAlgebraMapLift : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.residueField4 Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (hAlgebraMapLift 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (hAlgebraMapLift b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (hAlgebraMapLift _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, hAlgebraMapLift b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end ReductionPreservesGenus

theorem step_cancellation_of_genus_bound : StepCancellationOfGenusBound := by
  intro _ hFG hESpec hPD hDL hExistence hDetermined sum_decomp hFAuxiliary hGEstimate M Γ g hg
  have hModel8 := hFAuxiliary M Γ
  obtain ⟨g', hg'⟩ : ∃ g', HasRiemannRochGenus M.residueField4 Γ.L g' :=
    ⟨_, ((hFG M.residueField4 Γ.L).1 _).2 ⟨hModel8, rfl⟩⟩
  have hle := hGEstimate M Γ g g' hg hg'
  have hFunFieldL : IsOneVariableFunctionField M.residueField4 Γ.L := hModel8.1
  have hFunFieldK : IsOneVariableFunctionField M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, hKAux⟩ := hg
  obtain ⟨hAlgebraMapEq, hEmbed4, hPolyAux⟩ := hKAux ψ hψ
  obtain ⟨Z⟩ := hDetermined M Γ ψ hAlgebraMapEq
  obtain ⟨hsum, hSumRest⟩ := sum_decomp M Γ ψ Z hAlgebraMapEq
  have := hEmbed4
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with hnDef
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, hyTranscendental, hyStep, hyComb⟩ := hESpec M.residueField4 Γ.L hFunFieldL hModel8 _ _ Z.divisor hS
  rw [hsum] at hyStep
  obtain ⟨eventualIndex, hN1⟩ := Filter.eventually_atTop.1 hPolyAux
  obtain ⟨-, -, hEventually⟩ := hg'.2 y (hnr y hyTranscendental)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 hEventually
  set d := Module.finrank (IntermediateField.adjoin M.residueField4 {y}) Γ.L with hdDef
  set m := eventualIndex + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨hPsiPole, -, -⟩ := hPD M.F M.K hFunFieldK ψ (e * m) hAlgebraMapEq
  obtain ⟨hYPole, hYPoleAux, -⟩ := hPD M.residueField4 Γ.L hFunFieldL y m hyTranscendental
  obtain ⟨E', hExtension, hFinrankE⟩ := hExistence M Γ _ hPsiPole
  have hEPrimeLe : E' ≤ polePowerSpace M.residueField4 y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [hExtension] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [hyComb]
    exact hSumRest (e * m) f hf
  have hAB := Submodule.finrank_mono hEPrimeLe
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ hyStep
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have hMulEq : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have hEPrimeEq : E' = polePowerSpace M.residueField4 y m := Submodule.eq_of_le_of_finrank_eq hEPrimeLe (by omega)
  have hYPowMem : y ^ m ∈ polePowerSpace M.residueField4 y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.residueField4 {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.residueField4 {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ hyTranscendental.ne_zero)]
      exact isIntegral_one
  rw [← hEPrimeEq] at hYPowMem
  have hYPowMemE : y ^ m ∈ (E' : Set Γ.L) := hYPowMem
  rw [hExtension] at hYPowMemE
  obtain ⟨φ, hPhiMem, hφ⟩ := hYPowMemE
  have hφt : Transcendental M.residueField4 (Γ.ρ φ) := hφ ▸ hyTranscendental.pow hm0
  obtain ⟨liftElem, hfd⟩ := hDL M.F M.K M.residueField4 Γ.L Γ.V Γ.ρ φ Γ.surjective_to_field (ReductionPreservesGenus.paramBound M Γ) hφt
  obtain ⟨-, hPhiAux14, -⟩ := hKAux φ.1 (hnr _ liftElem)
  have h1 := (hfd hPhiAux14).2
  have h2 := (hPD M.F M.K hFunFieldK ψ (e * m) hAlgebraMapEq).2.2 φ.1 hPhiMem liftElem
  have h3 := hYPoleAux hm0
  rw [← hφ] at h3
  rw [← hnDef] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans hMulEq).ge)⟩

end ArithmeticCore.SmoothCurveData
