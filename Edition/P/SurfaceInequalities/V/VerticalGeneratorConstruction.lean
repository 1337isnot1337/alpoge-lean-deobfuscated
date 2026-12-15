/- Reading edition
Builds branch generators from scalars times powers of local parameters and computes their
valuations, point orders, branch orders, component degrees and sizes, which verifies the
vertical expansion property.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace vertical_generators_valid

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}

theorem valuation_par_eq_one (hM : IsPreModel b M) (β : S.ComponentPlace) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero h1.2.1]
  intro h0
  rw [h0, Place5.valuation_order_zero] at h2
  exact zero_ne_one h2

theorem par_ne_zero (hM : IsPreModel b M) (β : S.ComponentPlace) : M.par β ≠ 0 := by
  intro h0
  have h := valuation_par_eq_one hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem cross_valuations_of_par_mul_eq (hM : IsPreModel b M) {β : S.ComponentPlace} {c : Ω}
    (hc : M.par β * M.par (S.other4 β) = algebraMap Ω F c) :
    M.v (S.other4 β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.other4 β)) = b c := by
  have e1 := congrArg (M.v (S.other4 β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.toIsReductionModel.ext, valuation_par_eq_one hM (S.other4 β), mul_one] at e1
  rw [map_mul, hM.toIsReductionModel.ext, valuation_par_eq_one hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem eq_of_dim_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x = size2 y) : x = y :=
  le_antisymm ((negLog_le_iff hy hx).mp h.ge) ((negLog_le_iff hx hy).mp h.le)

theorem exponent_symmetry_and_scaling (hM : IsPreModel b M) (s : S.ι → Ω) (k : S.ComponentPlace → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.nodeSupport2, size2 (b (s (S.other4 β).1)) - size2 (b (s β.1)) = k β * M.branchLength β)
    {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.other4 β) = algebraMap Ω F c) :
    k (S.other4 β) = -k β ∧ b (s (S.other4 β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := cross_valuations_of_par_mul_eq hM hc
  have hcNe9 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have hResidueCountEq : M.branchLength β = size2 (b c) := by unfold GaussianRayAgreement.branchLength; rw [e1]
  have hResidueCountShift : M.branchLength (S.other4 β) = size2 (b c) := by unfold GaussianRayAgreement.branchLength; rw [S.mapEq, e2]
  have hpos : 0 < size2 (b c) := (negLog_pos_iff hcNe9).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.other4 β) (S.swap_mem_branches_iff.mpr hβ)
  rw [S.mapEq, hResidueCountShift] at h2
  rw [hResidueCountEq] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.other4 β) + k β : ℤ) : ℝ) * size2 (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.other4 β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.other4 β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.other4 β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine eq_of_dim_eq hj (mul_ne_zero hi (zpow_ne_zero _ hcNe9)) ?_
    rw [neg_log_mul hi (zpow_ne_zero _ hcNe9), neg_log_zpow]
    linarith

theorem order_zpow5 (Kv : M.toReductionData5.GaloisBasis b) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.normalizedReductionOrder Ω β (a ^ n) = n * M.normalizedReductionOrder Ω β a := by
  have h1 : M.normalizedReductionOrder Ω β 1 = 0 := by simpa using Kv.constZero β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.normalizedReductionOrder Ω β (a ^ m) = m * M.normalizedReductionOrder Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.addMul β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.addMul β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section GeneratorData

variable {s : S.ι → Ω} {k : S.ComponentPlace → ℤ} {G : S.ComponentPlace → F}

theorem generator_ne_zero_of_smul_par_pow (hM : IsPreModel b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (β : S.ComponentPlace) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (par_ne_zero hM β)
  · exact one_ne_zero

theorem valuation_vertical_generator (hM : IsPreModel b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (β : S.ComponentPlace) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.toIsReductionModel.val_smul3]
  split_ifs
  · rw [map_zpow₀, valuation_par_eq_one hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem pointOrder_vertical_generator_eq_zero [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (hM : IsPreModel b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) {x : Place5 Ω F}
    {β : S.ComponentPlace} (hx : M.Over x β) : x.order3 (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.other4 β)).1.1 x (M.over_swap_iff.mpr hx)
    rw [x.upperTail_iff_of_ne_zero (par_ne_zero hM β)] at g1
    rw [x.upperTail_iff_of_ne_zero (par_ne_zero hM (S.other4 β))] at g2
    have e := congrArg x.order3 hc
    rw [hC.existence3 Ω F x _ _ (par_ne_zero hM _) (par_ne_zero hM _), hC.valZero Ω F x c hc0] at e
    rw [x.order_zpow2 hC.existence3 (par_ne_zero hM β)]
    have h0 : x.order3 (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.order_one13 hC.existence3

theorem generator_ratio_mem [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (hM : IsPreModel b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.nodeSupport2, size2 (b (s (S.other4 β).1)) - size2 (b (s β.1)) = k β * M.branchLength β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (β : S.ComponentPlace) :
    G (S.other4 β) / G β ∈ M.CoordPolynomial β := by
  by_cases hβ : β ∈ S.nodeSupport2
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨denomS, hbs⟩ := exponent_symmetry_and_scaling hM s k hs hk hβ hc0 hc1 hc
    have hp := par_ne_zero hM β
    have hq : M.par (S.other4 β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.other4 β) / G β = algebraMap Ω F (s (S.other4 β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.other4 β), hG β, ite_eq_left (S.swap_mem_branches_iff.mpr hβ), ite_eq_left hβ, denomS, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β (le_of_eq ?_)
    have hcNe9 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ hcNe9), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.not_mem_branches_iff.mp hβ
    rw [ho, div_self (generator_ne_zero_of_smul_par_pow hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β (by rw [map_one])

theorem order_vertical_generator (hM : IsPreModel b M) (Kv : M.toReductionData5.GaloisBasis b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (β : S.ComponentPlace) :
    M.normalizedReductionOrder Ω β (G β) = if β ∈ S.nodeSupport2 then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.addMul β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (par_ne_zero hM β)),
      Kv.constZero β _ (hs _), zero_add, order_zpow5 Kv β (par_ne_zero hM β)]
    have h1 : M.normalizedReductionOrder Ω β (M.par β) = 1 := by
      rw [Kv.reduceUnit β (M.par β) 1 (by rw [one_smul]; exact valuation_par_eq_one hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.constZero β _ (hs _)]

theorem componentDegree_vertical_generator (hM : IsPreModel b M) (Kv : M.toReductionData5.GaloisBasis b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (i : S.ι) :
    componentDegree M G i = -∑ β ∈ S.nodeSupport2 with β.1 = i, k β := by
  set T := S.nodeSupport2.filter (fun β : S.ComponentPlace => β.1 = i) with hT
  have hf : ∀ P, -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then k ⟨i, P⟩ else 0) := fun P => by
    rw [order_vertical_generator hM Kv hs hG]
  have hsub : Function.support (fun P => -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => Place5 L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => Place5 L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have hWeightEq : ∀ P, componentDivisor M G i P = -(if (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then k ⟨i, P⟩ else 0) :=
    fun P => by unfold componentDivisor; rw [Divisor2.assemble_apply _ hfin, hf]
  have hsupp : (componentDivisor M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => Place5 L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, hWeightEq, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => Place5 L (S.K j)) i)
        sigma_mk_injective.injOn,
      componentDivisor M G i P = (fun β : S.ComponentPlace => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [hWeightEq, ite_eq_left hP.1]
  unfold componentDegree Divisor2.indexWeight
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.ComponentPlace => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem componentGeneratorSize_vertical (hC : FunctionFieldInputs) (hM : IsPreModel b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) (i : S.ι) :
    componentGeneratorSize M G i = b (s i) := by
  have := hC.liftExt L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => valuation_vertical_generator hM hG ⟨i, P⟩
  unfold componentGeneratorSize
  simp only [h]
  exact ciSup_const

end GeneratorData

end vertical_generators_valid

theorem vertical_generators_valid : LocalFormulaOfInputs := by
  intro baseField _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := baseField.saturated_of_lift_base
  have Kv := baseField.underlying_model_of_model hB hM
  have hz : ∀ x : Place5 Ω F, -x.order3 (G (M.sp x)) = 0 := fun x => by
    rw [vertical_generators_valid.pointOrder_vertical_generator_eq_zero hC hM hs hG (M.over_sp x), neg_zero]
  refine ⟨⟨vertical_generators_valid.generator_ne_zero_of_smul_par_pow hM hs hG, vertical_generators_valid.generator_ratio_mem hC hM hs hk hG,
    fun i P P' => (vertical_generators_valid.valuation_vertical_generator hM hG ⟨i, P⟩).trans (vertical_generators_valid.valuation_vertical_generator hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (vertical_generators_valid.pointOrder_vertical_generator_eq_zero hC hM hs hG (M.over_sp x))⟩,
    ?_, fun i => ⟨vertical_generators_valid.componentGeneratorSize_vertical hC hM hG i, vertical_generators_valid.componentDegree_vertical_generator hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : Place5 Ω F => -x.order3 (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold negativeWeightDivisor
  rw [Divisor2.assemble_apply _ hfin, hz]
  simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
