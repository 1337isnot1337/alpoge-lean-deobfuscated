/- Reading edition
Shows comparison relations transfer along compatible equivalences and force nonnegative
tolerance, that nested stacks equal a single stack, computes a square-root sum, and
transfers stage bounds to swapped outputs.
-/

module

public import P.Zeta.S.SumComponentSwap

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SumSwap.ComparisonTransport

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility AuxiliaryTheory.PrimeCoordinates.Locality

variable {w : ZeroEstimates.Setup2}

theorem le_of_equiv {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {compositeMap : StructuralData w Γ'} {y' : StructuralData w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : SampleDomain → Γ', Uniform2 A → compositeMap.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : SampleDomain → Δ', Uniform2 X → y'.Y X = y.Y fun o => f (X o)) : Le act' compositeMap y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X hPairNondeg => ?_⟩
  have hMappedPairNondeg : Uniform2 fun o => (e (A o), f (X o)) :=
    ZetaTheory.TransferCertificate.nondegenerate_comp_balanced (ZetaTheory.TransferCertificate.uniform_fibers_equiv (e.prodCongr f)) _ hPairNondeg
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : Uniform2 A := Uniform2.toPaired (E := A) (E' := X) hPairNondeg
  have hX : Uniform2 X := Uniform2.snd (E := A) (E' := X) hPairNondeg
  have hg' : Uniform2 fun o => (act' (A o) (X o), X o) :=
    ZetaTheory.TransferCertificate.nondegenerate_comp_balanced (ZetaTheory.TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective g hg)) _ hPairNondeg
  have hA' : Uniform2 fun o => act' (A o) (X o) := Uniform2.toPaired (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have hActEquiv : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [hActEquiv]
  exact h.2 _ _ hMappedPairNondeg

theorem nonneg_of_le2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := exists_disjoint_uniform_copy (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem stack_stack_eq_stack {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, StructuralData w (Γ k)) (X : SampleDomain → ∀ k, Γ k) (hX : Uniform2 X) :
    (StructuralData.stack fun l : Fin N => StructuralData.stack fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (StructuralData.stack F).Y X := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, InFixedPolar ((F k).Y fun ω => X ω k) ∧ Invariant2 (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI hx
  have hp := hK.finsetBoxSum_prod hmem
  have hc := hK.cone_sum_comm (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrt_sum_const_sq2 (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end ZetaTheory.SieveParams.Sieve.SumSwap.ComparisonTransport

namespace ZetaTheory.SieveParams.Sieve.SumSwap

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.Sieve.RepeatedExpansion

variable {w : ZeroEstimates.Setup2}

theorem swapped_stage_bounds {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → WeightSystem}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (hExpansionConditions : CappedProfileApproximationData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.VanishingWeights sc (Q k) (boundedStepFamily h η P k.1),
          Le DigitMap.addLeftCoordinates (StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData)
            (repeatFamily N (swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, CellStableFamily w sc (2 ^ e₃) (boundedStepFamily h η P k.1), (∀ k, PrimePowerApproximation.CellApproximationBounds (ζ k)) →
        Le (shiftResidues (DigitMap.extendByZero10 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (repeatFamily N (swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y)) (StructuralData.stack fun k => (ζ k).toStructuralData)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => boxSumSwapEquiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (boxSumSwapEquiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' hDeltaPrime
    rw [ComparisonTransport.sqrt_sum_const_sq2]
    rcases hDeltaPrime with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have hDeltaPrimeAux : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have hSigmaNonempty : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ hSigmaNonempty
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ hQLower hQCondition J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le addRightCoordinates (StructuralData.stack fun i => (J (i, l)).toRationalApproximantFamily.toStructuralData) hExpansionConditions.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      hExpansionConditions.admissibleMultiplicityFamilies (fun i => Q (i, l)) (fun i => hQLower (i, l)) (fun i => hQCondition (i, l)) (fun i => J (i, l))
    have hP := TransferCertificate.le_stack hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ComparisonTransport.le_of_equiv hP c f
      (act' := DigitMap.addLeftCoordinates) (compositeMap := StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData)
      (y' := repeatFamily N (swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y))
      (fun a d => rfl)
      (fun A hA => (ComparisonTransport.stack_stack_eq_stack N (fun k => (J k).toRationalApproximantFamily.toStructuralData) A hA).symm)
      (fun X _ => rfl)
    exact TransferCertificate.le_mono_error2 hT (hbound δ (hDeltaPrimeAux δ fun l _ => ComparisonTransport.nonneg_of_le2 (hl l)))
  · have hl : ∀ l : Fin N, Le shiftRightCoordinates hExpansionConditions.st.y (StructuralData.stack fun i => (ζ (i, l)).toStructuralData)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      hExpansionConditions.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := TransferCertificate.le_stack hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ComparisonTransport.le_of_equiv hP f c
      (act' := shiftResidues (DigitMap.extendByZero10 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (compositeMap := repeatFamily N (swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y))
      (y' := StructuralData.stack fun k => (ζ k).toStructuralData)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (ComparisonTransport.stack_stack_eq_stack N (fun k => (ζ k).toStructuralData) X hX).symm)
    exact TransferCertificate.le_mono_error2 hT (hbound δ₁ (hDeltaPrimeAux δ₁ fun l _ => ComparisonTransport.nonneg_of_le2 (hl l)))

end ZetaTheory.SieveParams.Sieve.SumSwap
