/- Reading edition
Assembles many structural hypotheses including operator words, transcendental generators
and interleaving into the final target statement for the valued function field setting.
-/

import P.Arithmetic.C.CoefficientFunctionalsAtPlaces
import P.Arithmetic.D.DivisorPushforwardToNodalComponents
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem main_theorem_assembly : NormBoundStep := by
  intro cl hZeroAddShift hRationalPhase co lo operatorWordProduct kl progression rc gatherAt reduceQuotientByDerivPow interleave L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := progression L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := interleave L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.exists_dualising_nodal_derivation2 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have hApprox : ∀ q ∈ X.R 2 0, gaussSupNorm X 2 b.1 q ≤ 1 → LocalCondition2 b.1 (derivationResidueSum X a₀ q) (∑ x ∈ D, (M.sp x).2.laurentCoeff
      (reducedParameter M (M.sp x)) (-1) (M.reduceQuotientByDerivPow X 2 q _ / (S.X _).D (reducedParameter M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (centeredParameter2 M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, operatorWordProduct Ω F X d a D _ N hI.lift hI.finite_poles2 q hq]
    refine reduces_to_sum _ fun x hx => ?_
    obtain ⟨-, c2, hCompat72, -, hRcSpec, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have hSpApprox := (norm_le_iff_component_norms_le hM hRationalPhase ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le hSpApprox
    rw [← (par _ 2 q).2 hSpApprox, ← hM.addLe _ _ _ v1 ((le _ _).trans hCompat72.le), c2, ← zpow_ofNat]
    refine hRcSpec _ (hM.toIsReductionModel.val_mul_le_one2 v1 ((le _ _).trans hCompat72.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((hZeroAddShift.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (mem_graded_piece_iff_order_bounds cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.order_uniformizer cl.valNeZero)).2.1
      (hI.finite_poles2.2 y fun h => hy (hD.1 h hx e)) (centeredParameter2 M x)).1
      (y.bounded_sub8 cl.existence3 cl.dualSpan ((hM.par _).1.1 y (Or.inl e)) (y.ordGe_zero_algebraMap cl.valZero _))
    simpa using y.bounded_mul67 cl.existence3 r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.differentialNorm X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : gaussSupNorm X 2 b.1 q = b.1 c := by rw [(hRationalPhase L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (hZeroAddShift.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show derivationResidueSum X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (hApprox _ (Submodule.smul_mem _ c⁻¹ hq) ((norm_le_iff_component_norms_le hM hRationalPhase ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [normalizedVal_smul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (norm_le_iff_component_norms_le hM hRationalPhase ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (reduceQuotientByDerivPow L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((hZeroAddShift.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (push_zero M ▸
      ((hRationalPhase L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((norm_le_iff_component_norms_le hM hRationalPhase ht hg (by omega) hq 1).1 h1))).1
    choose T T1 hMulLe17 using fun i => cl.normFull L _ (S.X i) (M.reduceQuotientByDerivPow X 2 q i * reducedVectorCoeff M a i)
    have := hApprox q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).residue4 (M.sp x).2 (M.reduceQuotientByDerivPow X 2 q _ * reducedVectorCoeff M a _)),
      ← Finset.sum_image (f := fun β : S.ComponentPlace => (S.X _).residue4 β.2 (M.reduceQuotientByDerivPow X 2 q _ * reducedVectorCoeff M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [hMulLe17, LocalCondition2] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (mem_graded_piece_iff_order_bounds cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← order_shift_mul_differential co (sp β).1] at h2
      refine cl.basisSpec L _ _ _ _ (β.2.bounded_mono232 (le_of_eq ?_) (β.2.bounded_mul67 cl.existence3 h3 h2))
      simp [(hZeroAddShift.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, hCompat72, hRcBound, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv _ (sp (M.sp x)).1
      rw [(gatherAt L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ hCompat72.le, hRcBound,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end ArithmeticCore.ValuedFunctionFields.Conjugation
