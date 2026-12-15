/- Reading edition
Uses the ground axioms, local ring existence and the arithmetic action on places to
establish an invariance step for indices fixed by an inverse condition, passing through
the reduction model structure.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem invariant_index_step_of_action : EquivariantSymmetryStep := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  choose p hp using hinv
  have hpInj : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, hIndexSpec, hIndexMem, hlen, hbij, hValEq⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp hpInj)) hp
  have hvComp : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 hIndexSpec
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, hvComp i⟩, fun β => ⟨rfl, hIndexSpec β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * size2 (b.1 c) = M.branchLength (I.mapBranch β) at hc
  change IsGaussValuation2 b.1 m' (M.par (I.mapBranch β) / _) at hg
  change ∀ a ∈ M.CoordPolynomial (I.mapBranch β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.mapBranch γ).1 (j.σ f) = M.v γ.1 f := fun γ => hvComp γ.1
  have tr : ∀ x', M.Over x' (I.mapBranch β) → ∃ x, M.Over x β ∧ ∀ a, x'.order3 (j.σ a) = x.order3 a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (Place5.transport_bijective j).2 x'
    exact ⟨x, (hIndexMem x β).mp h, fun a => (hC.inertiaBase _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.CoordPolynomial β, j.σ a ∈ M.CoordPolynomial (I.mapBranch β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← hIndexSpec, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.mapBranch β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have hvLe := (hv' β _).trans x0
  have hValLe := (hValEq β _ x0.le).trans (hM.par β).2.1
  have hRedZero : ∀ x', M.Over x' (I.mapBranch β) → x'.order3 (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.mapBranch β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, hvLe, div_one]
  have hGammaZero : γ.2.order3 (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.red_div hvLe.le x1, γ.2.order_div9 hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero hvLe.le).mp hvLe) ((hV.val_eq_one_iff_reduce_ne_zero x1.le).mp x1),
      hValLe, (hM.par γ).2.1, sub_self]
  have hValIff := (γ.2.val_ne_zero_iff2 hC ((hV.val_eq_one_iff_reduce_ne_zero u1.le).mp u1) (.inr hGammaZero.ge)).mpr hGammaZero
  have l1 := γ.2.sub_val_upperTail_one hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr hGammaZero.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at hValIff l1
  have lb := b.valuation_algebra_map_eq_one15 (inv_ne_zero hValIff)
  have hInvNe : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero hValIff)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero hInvNe, x.order_div9 hC.existence3 (nz hvLe) (nz x1), hRedZero x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.val_smul3, lb, u1, one_mul]) (by
      have := γ.2.bounded_mul67 hC.existence3 (γ.2.ordGe_zero_algebraMap hC.valZero l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ hValIff, map_one, ← hV.reduce_algebraMap_smul lb.le u1.le] at this)
  have hInd := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.mem_coordinateRing
  rw [γ.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at hInd
  have g1 := (hg.of_close (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.apply_eq_one, mul_one]
    exact hInd)).smul_of_unit (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ hInvNe, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
