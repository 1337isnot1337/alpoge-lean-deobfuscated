/- Reading edition
Shows cofinite properties are closed under finite conjunction and that dot products of
integral vectors stay integral, then proves the log summability statement.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace DualBoundOfLocalShift

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem cofinite_mono {p q : NormalizedPlace L t → Prop} (hp : AlmostEverywhereOnPlaces p) (h : ∀ b, p b → q b) : AlmostEverywhereOnPlaces q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem cofinite_forall_finset2 (hM : MeanValueAxioms L t) {ι : Type} (s : Finset ι) (p : ι → NormalizedPlace L t → Prop)
    (hp : ∀ i, AlmostEverywhereOnPlaces (p i)) : AlmostEverywhereOnPlaces fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine cofinite_mono (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem sum_smul_single_eq2 {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem dotProduct_valuation_le_one {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (hWitness : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (hWitness i)

end DualBoundOfLocalShift

open DualBoundOfLocalShift in
theorem log_summable_proof : LogSummableStep := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.degreeSub.mean L Ω t hB
  have hD := k.degreeSub.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have hSpanTop : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, hBasisSpec⟩ := hD.basis ν r e (hSpanTop ▸ hν) hli
  obtain ⟨N', hNN', hLevelSpec5, -⟩ := hM.level N (Finset.univ.image κ)
  have htNeZero : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => IsOrthonormal2 b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ hBasisSpec (hM.both _ _ ⟨t, htNeZero, fun b hb => hb⟩ (cofinite_forall_finset2 hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', hConjEq9⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v hWitness => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← sum_smul_single_eq2 v, hon v] at hWitness
      exact fun i => Finset.sup_le_iff.1 hWitness i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact dotProduct_valuation_le_one b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v hWitness => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (hConjEq9 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [sum_smul_single_eq2] at hR
    have hNuLe : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := sum_smul_single_eq2 (fun i => γ (v i))
      rw [← this, ← hR]
      exact hWitness
    have key := hc b' (fun i => γ (v i)) hNuLe
    have htMem : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have hcMem : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t htMem, hfix _ hcMem]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (hLevelSpec5 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
