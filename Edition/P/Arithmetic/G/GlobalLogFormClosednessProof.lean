/- Reading edition
Restricts models to intermediate base fields and transcendence subbases, and proves that
forms integral at every valuation ring containing the base give vanishing wedge sums.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace global_log_form_closedness_proof

open ArithmeticCore.V.SchemeSetting2

def restrictToIntermediateField {L K : Type} [Field L] [Field K] [Algebra L K] (E : IntermediateField L K)
    (X : ImportedModel L K) : ImportedModel E K where
  M := X.M
  x := X.x
  x_zero := X.x_zero
  x_ne := X.x_ne
  coordinatesGenerateField := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.coordinatesGenerateField ▸ trivial
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤
        (IntermediateField.adjoin E (Set.range X.x)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)
    exact hle hz

theorem isTranscendenceBasis_adjoin_compl {L K : Type} [Field L] [Field K] [Algebra L K] {n p : ℕ} (τ : Fin n → K)
    (hτ : IsTranscendenceBasis L τ) (J : Fin p → Fin n) (hIndexJ : Function.Injective J) :
    IsTranscendenceBasis (IntermediateField.adjoin L (τ '' (Set.range J)ᶜ)) (τ ∘ J) := by
  set E := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
  have hind : AlgebraicIndependent E (τ ∘ J) := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl (Set.range J)).mp hτ.1).2
    have h' : AlgebraicIndependent E (fun i : Set.range J => τ i) :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    have hc : (fun i : Set.range J => τ i) ∘ Equiv.ofInjective J hIndexJ = τ ∘ J := by
      funext k
      simp
    exact (algebraicIndependent_equiv' (Equiv.ofInjective J hIndexJ) hc).mpr h'
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun x => ?_⟩
  have hle : Algebra.adjoin L (Set.range τ) ≤
      (Algebra.adjoin E (Set.range (τ ∘ J))).restrictScalars L := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    by_cases hi : i ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hi
      have hk : τ (J k) = (τ ∘ J) k := rfl
      rw [hk]
      exact Algebra.subset_adjoin (Set.mem_range_self k)
    · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
      have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
      rw [← h2]
      exact Subalgebra.algebraMap_mem _ _
  exact (hτ.isAlgebraic.1 x).tower_top_of_subalgebra_le hle

end global_log_form_closedness_proof

theorem global_log_form_closedness_proof : globalClosednessStep := by
  intro trdeg algebraic dual transport extend embed complexifyPolynomial closed L K _ _ _ _ t p c y hX hHoloLog
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨n, τ, hτ⟩ := trdeg L K hX
  obtain ⟨D, hD⟩ := (dual L K n τ).1 hτ
  have key : ∀ J : Fin (p + 1) → Fin n, Function.Injective J →
      ∑ a, jacobianDet7 (D ∘ J) (Fin.cons (c a) (y a) : Fin (p + 1) → K) = 0 := by
    intro J hIndexJ
    classical
    set E : IntermediateField L K := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
    obtain ⟨X⟩ := hX
    obtain ⟨e⟩ := embed L K E ⟨X⟩
    let _ : Algebra E ℂ := e.toAlgebra
    obtain ⟨K', _, _, φ, hφ, hX', hPhiCompat⟩ :=
      complexifyPolynomial E K (p + 1) (τ ∘ J) ⟨global_log_form_closedness_proof.restrictToIntermediateField E X⟩ (global_log_form_closedness_proof.isTranscendenceBasis_adjoin_compl τ hτ J hIndexJ)
    obtain ⟨D', hD'⟩ := (dual ℂ K' (p + 1) (φ ∘ τ ∘ J)).1 hPhiCompat
    have hbase : ∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap ℂ K') := by
      intro a
      have h := hφ (algebraMap L E a)
      rw [← IsScalarTower.algebraMap_apply] at h
      exact ⟨_, h.symm⟩
    have hComplexProp : IsGlobalLogForm (wedgeSum ℂ (φ ∘ c) (fun a => φ ∘ y a)) := by
      intro O' hOPrime
      obtain ⟨t', c', y', hc', heq⟩ := hHoloLog (O'.comap φ) (fun a => by
        obtain ⟨b, hb⟩ := hbase a
        show φ _ ∈ O'
        rw [← hb]
        exact hOPrime b)
      refine ⟨t', φ ∘ c', fun a => φ ∘ y' a, fun a => hc' a, ?_⟩
      rw [transport L K ℂ K' φ p t t' c y _ y' hbase heq]
      congr 1
      funext a
      simp [map_div₀, map_prod]
    have hsrc := closed p K' t (φ ∘ c) (fun a => φ ∘ y a) D' (φ ∘ τ ∘ J) hX' ⟨_, hPhiCompat⟩ hComplexProp hD'
    have hDCommPhi : ∀ j w, D' j (φ w) = φ (D (J j) w) := by
      intro j w
      rw [extend L K ℂ K' φ n D τ (D' j) w hbase hD]
      rw [Finset.sum_eq_single (J j)]
      · rw [show φ (τ (J j)) = (φ ∘ τ ∘ J) j from rfl, hD'.1 j j]
        simp
      · intro i _ hi
        by_cases hRange32 : i ∈ Set.range J
        · obtain ⟨k, rfl⟩ := hRange32
          have hkj : j ≠ k := fun h => hi (h ▸ rfl)
          rw [show φ (τ (J k)) = (φ ∘ τ ∘ J) k from rfl, hD'.1 j k]
          simp [hkj]
        · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, hRange32, rfl⟩
          have h := hφ ⟨τ i, hmem⟩
          have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
          rw [h2] at h
          rw [h, Derivation.map_algebraMap, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hDetCommPhi : ∀ v : Fin (p + 1) → K, φ (jacobianDet7 (D ∘ J) v) = jacobianDet7 D' (φ ∘ v) := by
      intro v
      unfold jacobianDet7
      rw [RingHom.map_det]
      congr 1
      ext a i
      simp [hDCommPhi]
    apply φ.injective
    rw [map_sum, map_zero]
    unfold wedgeDerivativeEvaluation at hsrc
    rw [← hsrc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hDetCommPhi]
    congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  have h := ((algebraic L K (p + 1)).2 t 0 (fun _ => 1) (fun a => Fin.cons (c a) (y a))
    Fin.elim0 Fin.elim0).2 n D τ hD (fun J hIndexJ => by simpa using key J hIndexJ)
  simpa [wedgeSum] using h

end ArithmeticCore.imports
