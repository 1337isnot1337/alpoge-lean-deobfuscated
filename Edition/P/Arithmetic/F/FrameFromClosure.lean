/- Reading edition
Proves the frame property from the closure bundle, using finiteness of the places attached
to a transcendental function.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.T.TraceDiscriminantValuationUnit

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial IntermediateField Module TraceDiscriminantUnit

theorem frame_of_closure (h : HypClosure) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (residualTranscendenceLocus W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_over_parameter hf
  obtain ⟨Λ⟩ := transfer_basis_nonempty h hW hf
  have hcard := card_residueBasisLift_eq_finrank h hW hf Λ
  let latticeBasis := Basis.mk (linear_independent_of_cover h hW hf Λ) (span_residueBasisLift_eq_top h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := latticeBasis.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, latticeBasis]
  have hBetaMem : ∀ a, β a ∈ hScaleBound10 W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have hReprMem : ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∀ a, ∀ V ∈ residualTranscendenceLocus W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (latticeBasis.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← latticeBasis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact coeff_mem_of_sum_mem h hW hf Λ (a := fun i => (latticeBasis.repr x i : L)) (fun i => (latticeBasis.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, val_lt_one_of_trace_coeffs_small h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (hBetaMem a) (hBetaMem a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have hDetEq : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨hVProp, hV0⟩ := cl.2.1
  have u := trace_discriminant_valuation_eq_one h hW hf β hBetaMem hReprMem hVProp hV0
  rw [← hDetEq] at u
  have hW' := (aeval_mem_iff_coeff_mem2 h hW hV0 _).1 ((hVProp.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((val_aeval_lt_one_iff h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, hBetaMem, fun a a' => hp a a', ⟨c0, (valuation_eq_one_iff_mem_inv_mem W c0).1 v1⟩, hReprMem⟩

end ArithmeticCore.Pipeline
