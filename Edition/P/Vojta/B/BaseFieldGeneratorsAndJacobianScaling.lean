/- Reading edition
Extracts a transcendence basis from finitely many base field generators and uses dual
derivations to establish the logarithmic Jacobian scaling identity.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.L.LogJacobianChangeOfDerivations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open LogJacobianBounds LogJacobianBounds.ChangeOfDerivations

namespace BasisExtensionOfDualDerivations

theorem exists_trans_basis_of_generators {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let hCardLe7 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have hMapEq12 : (IntermediateField.adjoin ℚ (Set.range hCardLe7)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range hCardLe7) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range hCardLe7)).map (gen c).val := by
      rw [hMapEq12]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have hYY : y' = y := Subtype.ext he
    exact hYY ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range hCardLe7)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htSpec, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range hCardLe7)
  have := ((Set.finite_range hCardLe7).subset htSpec).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (htSpec (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (htSpec (e b).2).choose_spec).symm

end BasisExtensionOfDualDerivations

open BasisExtensionOfDualDerivations in
theorem basis_extension_of_dual_derivations : BasisExtensionOfDualDerivations := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n shiftDerivation T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := exists_trans_basis_of_generators X.κ c hκ
  have hτ' := (isTranscendenceBasis_bot_iff_rat _).2 hτ
  obtain ⟨hDegreeNegSum, hDerivZero⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (isTranscendenceBasis_bot_iff_rat _).2 hB
  obtain ⟨D2, hBoundD⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have hCardFun2 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hRestrict2 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (hCardFun2 g)
  have hDInr : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := derivation_map_eq_sum_dual ext (RingHom.id X.K) B hB' D2 hBoundD (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, hRestrict2, X.dual] using h.symm
  have hpres : ∀ b, PreservesBaseField X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := derivation_map_eq_sum_dual ext (algebraMap X.κ X.K) x hτ' hDegreeNegSum hDerivZero (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := hBoundD.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (hDegreeNegSum b ⟨y, hy⟩).2
  have hVanish27 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using hBoundD.2 (Sum.inl b) (Sum.inr i)
  have hValueAux4 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := hBoundD.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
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
        have hD0 : D_one_pos = ∑ l : t0, D_one_pos (l : K₀) • d l := Derivation.ext fun y => by
          rw [sum_smul_derivation_apply]
          simpa using derivation_map_eq_sum_dual ext (RingHom.id K₀) Subtype.val hTranscendenceBasis d hd D_one_pos y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hDSpanTop, finrank_top, Module.finrank_eq_card_basis shiftDerivation, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasis_bot_iff_rat _).1 hTranscendenceBasis).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨indexSet2, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨definableMapFamily, hDiff2⟩ := dual X.K ⊥ indexSet2 Subtype.val ((isTranscendenceBasis_bot_iff_rat _).2 hsup)
  let SubmoduleReindexing : t0 → Derivation ℚ X.K X.K := fun l => definableMapFamily ⟨ι l, hsub ⟨l, rfl⟩⟩
  have hELocal : ∀ l l' : t0, SubmoduleReindexing l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := hDiff2.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have hNonzero : (⟨ι l, hsub ⟨l, rfl⟩⟩ : indexSet2) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, hNonzero, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have hExp : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := derivation_map_eq_sum_dual ext (RingHom.id X.K) B hB' D2 hBoundD E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [hDInr]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hSpan : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hWitness : v = ∑ l, v l • V (SubmoduleReindexing l) := by
      funext l'
      simp [V, hELocal, Finset.sum_apply]
    rw [hWitness]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hExp]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have hDT : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have hDBaseZero : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        derivation_map_eq_sum_dual ext ι Subtype.val hTranscendenceBasis d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hDT, hi] using h2
  obtain ⟨k, σ, hEqOn, hli⟩ := exists_independent_completion W hWl hSpan
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hEqOn
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr hEqOn)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (shiftDerivation.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, shiftDerivation.repr (d l) i * shiftDerivation i y := fun l y => by
    conv_lhs => rw [← shiftDerivation.sum_repr (d l)]
    exact sum_smul_derivation_apply _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (shiftDerivation i y) := fun r y => by
    rw [derivation_map_eq_sum_dual ext ι Subtype.val hTranscendenceBasis d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, det_ne_zero_of_independent_evals ι e shiftDerivation _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, hVanish27 _, hValueAux4 _⟩, fun u => logJacobian_map_eq_det_mul ι e shiftDerivation _ M hM u⟩

end ArithmeticCore.V.Vojta.Field
