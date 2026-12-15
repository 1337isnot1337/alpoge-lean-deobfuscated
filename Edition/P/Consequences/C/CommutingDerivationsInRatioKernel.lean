/- Reading edition
Uses closedness of differential forms and a dual derivation basis to establish commutation
and constancy properties for normalized derivations annihilating determinant ratios.
-/

module
public import P.Consequences.C.CommutingMinorRatioKernelFrame

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial GeneratedCotangent2

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Rel2 : Type}
  {ρ : Rel2 → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ} {Z : NormalizedFunctionField k r}

theorem dual_basis_lie_eq_zero
    (hBracketLaw : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.tripleForm ω a δ') - δ' (Z.tripleForm ω a δ) = Z.tripleForm ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [NormalizedFunctionField.eq_sum_tripleForm_smul δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hBracketLaw]
  simp only [hδ]
  split_ifs <;> simp

theorem dual_basis_form_deriv_symm
    (hBracketLaw : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.tripleForm ω a δ') - δ' (Z.tripleForm ω a δ) = Z.tripleForm ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.tripleForm ω a (δ q)) = δ q (Z.tripleForm ω a (δ p)) := by
  have h := hBracketLaw a (δ p) (δ q)
  have h0 : Z.tripleForm ω a 0 = 0 := by simp [NormalizedFunctionField.tripleForm]
  rw [dual_basis_lie_eq_zero hBracketLaw δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem derivation_apply_eq_sum_dual_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.tripleForm ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (NormalizedFunctionField.eq_sum_tripleForm_smul δ hδ X)

private theorem triple_form_eq_sum_dual_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.tripleForm ω a X = ∑ p, Z.tripleForm ω (I₀ p) X * Z.tripleForm ω a (δ p) := by
  have h := congrArg (Z.tripleFormLinear ω a) (NormalizedFunctionField.eq_sum_tripleForm_smul δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, NormalizedFunctionField.tripleFormLinear_apply] using h

theorem kernel_commutes_and_values_constant
    (hBracketLaw : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.tripleForm ω a δ') - δ' (Z.tripleForm ω a δ) = Z.tripleForm ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hExpansion36 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (hKernel20 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.tripleForm ω a (δ q)) = 0)
    (hDual16 : ∀ i j, Z.tripleForm ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.tripleForm ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.tripleForm ω (I₀ p) (V j) * δ p (Z.tripleForm ω a (δ q)) = 0 := fun j a q => by
    rw [← derivation_apply_eq_sum_dual_basis δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.tripleForm ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.tripleForm ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.tripleForm ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.tripleForm ω (P i) (δ p), fun _ _ => rfl⟩
  have hTripleExpand : ∀ j p, Z.tripleForm ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hExpansion36 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have hHGammaOne : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hDual16 i j, triple_form_eq_sum_dual_basis δ hδ (P i) (V j)]
    simp only [hH, hTripleExpand, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hVeZero : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [derivation_apply_eq_sum_dual_basis δ hδ]
    exact hKernel20 _ (hu c) s p
  have hVHZero : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, hVeZero, hV]
  have hVGammaZero : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_left_inverse_entry_eq_zero (V c) (mul_eq_one_comm.mp hHGammaOne) (hVHZero c) s j
  have hVTripleZero : ∀ i j a, V i (Z.tripleForm ω a (V j)) = 0 := fun i j a => by
    rw [triple_form_eq_sum_dual_basis δ hδ a (V j)]
    simp [hTripleExpand, Finset.sum_mul, Derivation.leibniz, hVGammaZero, hVeZero, hV]
  refine ⟨fun i j => ?_, hVTripleZero⟩
  rw [NormalizedFunctionField.eq_sum_tripleForm_smul δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← hBracketLaw (I₀ p) (V i) (V j), hVTripleZero, hVTripleZero, sub_zero, zero_smul]

theorem exists_ratio_minor_and_kernel_control (hMain36 : InvolutiveKernelClosure)
    (hBracketLaw : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.tripleForm ω a δ') - δ' (Z.tripleForm ω a δ) = Z.tripleForm ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.selectedRowDet (fun a i => Z.tripleForm ω a (Z.D i)) I₀ ≠ 0)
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
      (dual_basis_lie_eq_zero hBracketLaw δ hDual p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v hvMem u hu
    rw [hmem] at hvMem hu ⊢
    exact hMain36 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.tripleForm ω t (δ q)) hcomm
      (fun t p q => dual_basis_form_deriv_symm hBracketLaw δ hDual t p q) v u hvMem hu
  obtain ⟨m, e, σ, heN, hSpecE, hExpansion36, hKernel20⟩ := exists_invariant_coordinate_basis (fun p => δ p) N hN
  have hKerCrit : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => hExpansion36 u ((hmem u).2 hu)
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
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => hRSpec X hX I, fun P V hV hDual16 => ?_⟩
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine isAlgebraic_of_derivations_vanish _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationEval2 (Z.ratio_const_of_sq_eq ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (NormalizedFunctionField.kills_adjoin_iff_kills_ratios I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact kernel_commutes_and_values_constant hBracketLaw δ hDual e σ hKerCrit
      (fun u hu => hKernel20 u ((hmem u).2 hu)) P V
      (fun j => (NormalizedFunctionField.kills_ratios_iff_kills_entries δ hRatioDet hTripleRatio (V j)).1 (hV j)) hDual16

end ArithmeticResults.LogCotangent2
