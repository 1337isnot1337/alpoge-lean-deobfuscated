/- Reading edition
Selects a transcendence basis from base field generators and constructs additional
derivations giving a common nonzero scaling factor for embedded logarithmic Jacobians.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.L.LogJacobianChangeOfDerivations

@[expose] public section

namespace ArithmeticCore.V.Vojta.Field

open ArithmeticCore.V.LogJacobianBounds ArithmeticCore.V.LogJacobianBounds.ChangeOfDerivations

private theorem exists_trans_basis_of_finite_gen {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htSpec, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset htSpec
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => htSpec (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem basis_extension_of_dual_derivations : BasisExtensionOfDualDerivations := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n shiftDerivation T₀ hT
  classical
  obtain ⟨t0, hTranscendenceBasis⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val hTranscendenceBasis
  have hDIndependent : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D_one_pos : Derivation ℚ K₀ K₀ => D_one_pos (i : K₀)) hg
    simpa [sum_smul_derivation_apply, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis shiftDerivation
  have : Finite t0 := hDIndependent.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis shiftDerivation] using hDIndependent.fintype_card_le_finrank
    · have hDSpanTop : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D_one_pos => ?_
        have hD0 : D_one_pos = ∑ l : t0, D_one_pos (l : K₀) • d l := Derivation.ext fun x => by
          rw [sum_smul_derivation_apply]
          simpa using derivation_map_eq_sum_dual ext (RingHom.id K₀) Subtype.val hTranscendenceBasis d hd D_one_pos x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hDSpanTop, finrank_top, Module.finrank_eq_card_basis shiftDerivation, Fintype.card_fin] at h
  obtain ⟨m, j, τ, hTauAux, hτ⟩ := exists_trans_basis_of_finite_gen X.κ c hκ
  have hτ' := (isTranscendenceBasis_bot_iff_rat _).2 hτ
  obtain ⟨hDegreeNegSum, hDerivZero⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have hAbsAux : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (isTranscendenceBasis_bot_iff_rat _).2 hAbsAux
  obtain ⟨D2, hBoundD⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have hDInl : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := derivation_map_eq_sum_dual ext (RingHom.id X.K) B hB D2 hBoundD (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have hDInr : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => hBoundD.2 (Sum.inr b)
  have hpres : ∀ b, PreservesBaseField X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := derivation_map_eq_sum_dual ext (algebraMap X.κ X.K) τ hτ' hDegreeNegSum hDerivZero (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using hDInr b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (hDegreeNegSum b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasis_bot_iff_rat _).1 hTranscendenceBasis).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', hRangeSubset4, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨definableMapFamily, hDiff2⟩ := dual X.K ⊥ B' Subtype.val ((isTranscendenceBasis_bot_iff_rat _).2 hB')
  let SubmoduleReindexing : t0 → Derivation ℚ X.K X.K := fun l => definableMapFamily ⟨ι l, hRangeSubset4 ⟨l, rfl⟩⟩
  have hELocal : ∀ l l' : t0, SubmoduleReindexing l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := hDiff2.2 ⟨ι l, hRangeSubset4 ⟨l, rfl⟩⟩ ⟨ι l', hRangeSubset4 ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have hIndep43 : (⟨ι l, hRangeSubset4 ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', hRangeSubset4 ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, hIndep43, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have hExp : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := derivation_map_eq_sum_dual ext (RingHom.id X.K) B hB D2 hBoundD E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have hSpan : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hWitness : v = ∑ l, v l • V (SubmoduleReindexing l) := by
      funext l
      simp [V, hELocal, Finset.sum_apply]
    rw [hWitness]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hExp]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, hDInl, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        derivation_map_eq_sum_dual ext ι Subtype.val hTranscendenceBasis d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, hEqOn, hli⟩ := exists_independent_completion W hWl hSpan
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hEqOn
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr hEqOn)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (shiftDerivation.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, shiftDerivation.repr (d l) i * shiftDerivation i x := fun l x => by
    conv_lhs => rw [← shiftDerivation.sum_repr (d l)]
    exact sum_smul_derivation_apply _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (shiftDerivation i x) := fun r x => by
    rw [derivation_map_eq_sum_dual ext ι Subtype.val hTranscendenceBasis d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, hDInl]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := hTauAux
  refine ⟨k, m, e, δ, _, j, det_ne_zero_of_independent_evals ι e shiftDerivation _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => logJacobian_map_eq_det_mul ι e shiftDerivation _ M hM u⟩
  · convert hAbsAux.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using hDInr (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, hDInr, hb]

end ArithmeticCore.V.Vojta.Field
