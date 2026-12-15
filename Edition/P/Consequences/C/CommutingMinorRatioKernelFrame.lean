/- Reading edition
Uses involutive kernel closure and closed cotangent generators to select forms whose dual
derivations annihilating the minor ratios commute and preserve all form evaluations on the
frame.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
public import P.Consequences.F.FormalCotangentMinorsAndRatios
public import P.Consequences.D.DualBasisAndNormalizedMinorIdentities
public import P.Consequences.I.InvariantBasisForStableSubmodules
public import P.Consequences.A.AlgebraicityDetectedByDerivations
public import P.Consequences.I.IndependentFormsWithSameKernel
public import P.Consequences.I.InvertibleMinorOfIndependentForms
public import P.Consequences.D.DimensionOfMinorRatioKernel
public import P.Consequences.C.CommutingDerivationsFromClosedForms


@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem exists_commuting_ratio_kernel_frame (hMain36 : InvolutiveKernelClosure) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {Rel2 : Type} {ρ : Rel2 → MvPolynomial (Fin (r + 1)) k} {deg : Rel2 → ℕ}
    (hHomog26 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ) (hω : ω.Closed2) (Z : NormalizedFunctionField k r)
    (hRhoVanish2 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.ratio_const_of_sq_eq ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.ratio_const_of_sq_eq ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_const_of_sq_eq ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.ratio_const_of_sq_eq ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.ratio_const_of_sq_eq ω I₀ I) = 0) →
        (∀ i j, Z.tripleForm ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.tripleForm ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, hDetFormula, hDetRatio⟩ := exists_dual_derivation_basis2 Z.D (Z.tripleFormLinear ω) I₀ hI₀
  have hDual : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have hRatioDet : ∀ I, Z.ratio_const_of_sq_eq ω I₀ I = (Matrix.of fun i p => Z.tripleForm ω (I i) (δ p)).det := hDetFormula
  have hTripleRatio : ∀ a p, Z.tripleForm ω a (δ p) = Z.ratio_const_of_sq_eq ω I₀ (Function.update I₀ p a) :=
    fun a p => (hDetRatio a p).trans (hRatioDet _).symm
  set N := derivationAnnihilator (fun p => δ p) fun pair11 : Fin ω.g × Fin Z.n => Z.tripleForm ω pair11.1 (δ pair11.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h pair11 => h pair11.1 pair11.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (NormalizedFunctionField.lie_dual_basis_eq_zero hHomog26 hω hRhoVanish2 δ hDual p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v hvMem u hu
    rw [hmem] at hvMem hu ⊢
    exact hMain36 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.tripleForm ω t (δ q)) hcomm
      (fun t p q => NormalizedFunctionField.dual_basis_tripleForm_symm hHomog26 hω hRhoVanish2 δ hDual t p q) v u hvMem hu
  obtain ⟨m, e, σ, heN, hSpecE, hSigma, hSigmaSpec⟩ := exists_invariant_coordinate_basis (fun p => δ p) N hN
  have hKerCrit : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => hSigma u ((hmem u).2 hu)
  have hfin := NormalizedFunctionField.finrank_ratio_kernel_of_entry_basis δ hRatioDet hTripleRatio e σ (fun s => (hmem _).1 (heN s)) hSpecE hKerCrit
  obtain ⟨c, R, hcSpec, hRSpec⟩ :=
    exists_independent_forms_same_kernel fun I => derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I)
  have hKerEq : (⨅ i, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, derivationEval_apply] at hX ⊢
    · exact hRSpec X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := exists_basis_split_det_ne_zero Z.D
    (fun i => derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ (R i))) hcSpec (by rw [hKerEq, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => hRSpec X hX I, fun P V hV hCond => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine isAlgebraic_of_derivations_vanish _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (NormalizedFunctionField.kills_adjoin_iff_kills_ratios I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact NormalizedFunctionField.commute_and_annihilate_triple_forms hHomog26 hω hRhoVanish2 δ hDual e σ hKerCrit
      (fun u hu => hSigmaSpec u ((hmem u).2 hu)) P V
      (fun j => (NormalizedFunctionField.kills_ratios_iff_kills_entries δ hRatioDet hTripleRatio (V j)).1 (hV j)) hCond

end ArithmeticResults.GeneratedCotangent2
