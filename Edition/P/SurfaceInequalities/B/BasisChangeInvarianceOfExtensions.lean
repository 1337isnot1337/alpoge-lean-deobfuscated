/- Reading edition
Proves that extension data stays valid after an invertible change of basis, using
linearity of residue maps, cofinite vanishing of residues and inverse matrix identities.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace BasisChangeInvariance

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] {ρ r : ℕ}

theorem residue_zero2 (hL : residueLinear) (X : Frame Ω F) (P : Place5 Ω F) : X.residue4 P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem residue_sum2 (hL : residueLinear) (X : Frame Ω F) (P : Place5 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.residue4 P (∑ i ∈ s, f i) = ∑ i ∈ s, X.residue4 P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using residue_zero2 hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem residueMap_smul (hL : residueLinear) (X : Frame Ω F) (P : Place5 Ω F) (c : Ω) (f : F) :
    X.residue4 P (c • f) = c * X.residue4 P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem exists_finite_residue_vanishing (hT : residueTheorem) (hL : residueLinear) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (Place5 Ω F), ∀ P ∉ S, ∀ i l, E.X.residue4 P (E.localCorrection2 P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.localCorrection2
  split_ifs
  · rw [zero_mul]
    exact residue_zero2 hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [IsCurveFunctionField Ω F] in
theorem finsum_eq_sum_of_support_subset3 {g : Place5 Ω F → Ω} (S : Finset (Place5 Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem inv_mul_entry_sum (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem mul_inv_entry_sum (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem inv_mul_sum_cancel (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, inv_mul_entry_sum m hm]
  simp

omit [IsCurveFunctionField Ω F] in
theorem logHeight_selectBlock_eq_inv_sum (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.changeBasis m).localCorrection2 V i = ∑ k, m⁻¹ k i • E.localCorrection2 V k := by
  dsimp only [Ext.localCorrection2, Ext.changeBasis]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem residue_vanishing_scaled_basis (k : GaloisBasis) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (Place5 Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.residue4 P (E.localCorrection2 P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.residue4 P (η l * E.a P.uniformizer5 / E.X.D P.uniformizer5) = 0 := by
  intro P hP l
  have hL := k.saturated_of_lift_base.basisData3
  have hM := k.saturated_of_lift_base.existence3
  have hη : P.OrderAtLeast3 (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.saturated_of_lift_base.spaceMono Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have hUpperTail : P.OrderAtLeast3 (-(E.X.K P)) (η l * (E.a P.uniformizer5 / E.X.D P.uniformizer5 - ∑ j, E.κ j • E.localCorrection2 P.R j)) :=
    P.bounded_mono232 (by linarith) (P.bounded_mul67 hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.localCorrection2 P.R j * η l) = η l * ∑ j, E.κ j • E.localCorrection2 P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.uniformizer5 / E.X.D P.uniformizer5 =
      η l * (E.a P.uniformizer5 / E.X.D P.uniformizer5 - ∑ j, E.κ j • E.localCorrection2 P.R j) +
        ∑ j, E.κ j • (E.localCorrection2 P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.saturated_of_lift_base.basisSpec Ω F E.X P _ hUpperTail, residue_sum2 hL]
  simp [residueMap_smul hL, hS P hP]

theorem is_change_of_basis (k : GaloisBasis) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.changeBasis m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.saturated_of_lift_base.basisData3
  obtain ⟨S, hS⟩ := exists_finite_residue_vanishing k.saturated_of_lift_base.normFull hL E η
  have hLift := residue_vanishing_scaled_basis k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← inv_mul_sum_cancel m hm η j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ l, ∑ i, g i * m i l = 0 := by
      have h0 : ∑ l, (∑ i, g i * m i l) • η l = 0 := by
        rw [← hg]
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact Fintype.linearIndependent_iff.1 hE.ind _ h0
    intro i
    calc g i = ∑ l, (∑ j, g j * m j l) * m⁻¹ l i := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, mul_inv_entry_sum m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.residue4 P (E.localCorrection2 P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, finsum_eq_sum_of_support_subset3 S fun P hP => hS P hP k l]
    have hsum : ∀ P : Place5 Ω F, E.X.residue4 P ((E.changeBasis m).localCorrection2 P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.residue4 P (E.localCorrection2 P.R k * η l) := by
      intro P
      rw [logHeight_selectBlock_eq_inv_sum, Finset.sum_mul_sum, residue_sum2 hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [residue_sum2 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.localCorrection2 P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.localCorrection2 P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, residueMap_smul hL]
    show ∑ᶠ P : Place5 Ω F, E.X.residue4 P ((E.changeBasis m).localCorrection2 P.R i * ∑ l, m j l • η l) = _
    rw [finsum_eq_sum_of_support_subset3 S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.residue4 P (E.localCorrection2 P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.residue4 P (E.localCorrection2 P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [mul_inv_entry_sum m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, derivationResidueSum E.X E.a (η l) = ∑ P ∈ S, E.X.residue4 P (η l * E.a P.uniformizer5 / E.X.D P.uniformizer5) :=
      fun l => finsum_eq_sum_of_support_subset3 S fun P hP => hLift P hP l
    have hsum : ∀ P : Place5 Ω F, E.X.residue4 P ((∑ l, m j l • η l) * E.a P.uniformizer5 / E.X.D P.uniformizer5) =
        ∑ l, m j l * E.X.residue4 P (η l * E.a P.uniformizer5 / E.X.D P.uniformizer5) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, residue_sum2 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, residueMap_smul hL]
    show (m *ᵥ E.κ) j = derivationResidueSum E.X E.a (∑ l, m j l • η l)
    unfold derivationResidueSum
    rw [finsum_eq_sum_of_support_subset3 S fun P hP => by rw [hsum]; simp [hLift P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, inv_mul_entry_sum m hm]
      simp
    have e : ∑ j, (E.changeBasis m).κ j • (E.changeBasis m).localCorrection2 y.R j = ∑ k, E.κ k • E.localCorrection2 y.R k := by
      simp_rw [logHeight_selectBlock_eq_inv_sum]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.localCorrection2 y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.forms2, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end BasisChangeInvariance

theorem basis_change_invariance_holds : BasisChangeStep := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  BasisChangeInvariance.is_change_of_basis k E η ξ hE m hm

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
