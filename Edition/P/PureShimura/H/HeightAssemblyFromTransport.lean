/- Reading edition
Combines parallel transport uniqueness, pullback compatibility, integrality and finite
growth inputs to derive an assembled statement whose meaning depends on undefined
predicates.
-/

import P.PureShimura.F.FrobeniusFixedConjugateData
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.B.BoundedDataInstancesForMatrices
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.F.FrobeniusDataFromAnalyticInputs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Db
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.Witness PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K Filter
open PureShimura2.LatticeModel.A hiding coe_add_le_add2
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
theorem height_assembly_from_transport (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) : finalAssemblyImplication := by
  intro S fib _ output _ fb red hFirstStage hPowerDepth hStageSelect hDefinable hAuxStep hgt hIntConj hEmbedRel D selectionMatrix hPackedStages g ζ z
  obtain ⟨c1, -, h1⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D _ g selectionMatrix
  obtain ⟨hFirstLower, -, h5⟩ := hFirstStage D _ g selectionMatrix
  obtain ⟨hPowerLower, -, hDepthExpLower⟩ := hPowerDepth D _ g selectionMatrix
  obtain ⟨c2, h2⟩ := hgt D g selectionMatrix (hStageSelect D selectionMatrix hPackedStages)
  obtain ⟨intConj, m, h3⟩ := hIntConj g.toTaggedSlotIndex
  have hGlConj := g.local_spec_transfer.2.2.2
  have := hGlConj.fin.2.1
  choose n hNBoundReal c quarterMin r hNormSmul h0 using fun a : normProduct.GlobalChartModel (S.C D) g.s g.K₁ g.N₀ => PureShimuraBounds2.QuantitativeReduction.truncatedExp (fib g.toTaggedSlotIndex a z)
  choose slotLabels hCostBound h4 using fun n => (hEmbedRel n).ex
  obtain ⟨c₀, hc⟩ := PureShimuraBounds2.QuantitativeReduction.upperBound_of_finite_family (S := (PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 ((PureShimuraBounds2.Y.Condition g).conj2 (PureShimuraBounds2.Y.Condition ζ)))) hGlConj.fin.1 (fun a => ((c a + c2 + 2) * (intConj + 1) + 1) * slotLabels (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + hFirstLower + hPowerLower).factorial + 0) + 1 + intConj * c a) fun _ m => PureShimuraBounds2.QuantitativeReduction.generator_bounded (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de hLast => ?_⟩
  obtain ⟨a, haMem, x, F, o⟩ := hGlConj.gen y i.1
  replace hc := hc ⟨a, haMem, rfl⟩
  obtain ⟨k', hScaled, hCapacity, hIndexCard, hCostLe⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, hLSpec⟩ := h2 a haMem x y F k η U t B o i ho ge de hLast
  obtain ⟨q, hBoundedDef, hqSpec, Λ, -, q0, hqLast⟩ := hDefinable D g.toTaggedSlotIndex F y (productCoeff_zero_iff_frame.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, hUnitSpec⟩ := g.hH.1.exists_good_ring_bound
  have γ := (hUnitSpec _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have hoFirst := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, hEtaLe⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have hTwoLePow := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast hIndexCard : _ ≤ (c a : ℝ) * _).trans (nat_mul_le_pow_add t1 (d0 _) t2)
  obtain ⟨k₂, b, hNondegAll, hDeltaPow, hPowerMap, hPowerAux, q', fourCoordTensor, hJacobianDef, hBoundedEquiv⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q hBoundedDef hCapacity (le_pow_of_le_pow_of_exp_le t1 hTwoLePow (by omega))
    (fun l i j => HasBoundedDenominator2.le (l1 l i j) (le_pow_of_le_pow_of_exp_le t1 le_rfl (by omega))) (fun σ u z v => (hLSpec _).1 (hAuxStep D g selectionMatrix a haMem x y F U t σ o ge
      (hNormSmul a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (hCostLe (some i)).1) z ((hLSpec z).2 v))) hqSpec fun z => by
      rw [← hLSpec, ← hqLast]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G hBoundedDef).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (intConj + (c a + 1)) := (by exact_mod_cast hPowerMap : _ ≤ (intConj : ℝ) * _).trans (nat_mul_le_pow_add t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ HasBoundedDenominator2 (T ^ ((c a + c2 + 2) * (intConj + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨hNondegAll (hCostLe i).1, HasBoundedDenominator2.le (hCostLe i).2 (le_pow_of_le_pow_of_exp_le t1 (nat_mul_le_pow_add t1 (by linarith) hEtaLe) (by nlinarith))⟩, fun i => ⟨(hPowerAux i).1, HasBoundedDenominator2.le (hPowerAux i).2
      (le_pow_of_le_pow_of_exp_le t1 (pow_le_pow_mul2 (by positivity) (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ intConj.le_succ))⟩⟩
  obtain ⟨r₀, binaryEquiv, hrPos, r1, r2, hImageEq⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) hDeltaPow (le_pow_of_le_pow_of_exp_le t1 hTwoLePow (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have hFactPos := (c1 + hFirstLower + hPowerLower).factorial_pos
  refine ⟨r₀ * _, _, binaryEquiv, mul_pos hrPos hFactPos, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (hScaled.trans hNondegAll)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans hPowerMap).trans ((Nat.mul_le_mul_left _ hIndexCard).trans
      (mul_assoc intConj _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact le_pow_of_le_pow_of_exp_le t1 (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 (r1.trans (pow_le_pow_mul2 (by positivity) (add_le_pow_succ2 t1 (le_pow_of_le_pow_of_exp_le t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (le_pow_of_le_pow_of_exp_le t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (nat_mul_le_pow_add t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl hNotDvd fx
  have l : c1 + hFirstLower + hPowerLower < p := not_le.1 fun u => hNotDvd ((fact_prime.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := hImageEq p e.v fun u => hNotDvd (u.mul_right _)
  have hDepthOne := hDepthExpLower p e rfl (by omega) 1
  simp only [pow_one] at hDepthOne
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have hbMem : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.hMemIff14 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (frobenius_fixed_conjugate_data (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((hDepthOne P).2 P' u).1 P Q' v).1 eq_refl2, ((hDepthOne P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) haMem o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (hNormSmul a (A.comap x) fun i => hbMem (.inl (some i))) (growthSubring_mono (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => hbMem (.inr i))) fourCoordTensor)
    hJacobianDef).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G (mem_top4 fourCoordTensor)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((hLSpec w).trans (hBoundedEquiv w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.mem_lieAut_of_mem_G (mem_top4 fourCoordTensor)).1).eq_iff
end PureShimura2.TangentSymplecticCorrespondence.Db
