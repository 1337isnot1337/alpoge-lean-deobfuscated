/- Reading edition
Builds frame functions from node correction terms plus polar sums over chosen points,
computes their swap behaviour and orders, and evaluates their residues at polar points and
at nodes.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.FramesExistence

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : NodalConfiguration L}
  (X : Frame Ω F) (M : GaussianRayAgreement Ω F S)

def nodeCorrectionTerm (β : S.ComponentPlace) : F := M.gen X β / (M.par β * (M.par β - M.par (S.other4 β)))

def polarSumTerm (D : Finset (Place5 Ω F)) (cs : Place5 Ω F → Ω) (β : S.ComponentPlace) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def correctedGenerator {ρ : ℕ} (P : Finset S.ComponentPlace) (io : S.ComponentPlace → Fin ρ) (D : Finset (Place5 Ω F))
    (cs : Fin ρ → Place5 Ω F → Ω) (β : S.ComponentPlace) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β then nodeCorrectionTerm X M β else 0) + polarSumTerm X M D (cs j) β

theorem polarSumTerm_eq_zero_of_node {D : Finset (Place5 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.nodeSupport2) (cs : Place5 Ω F → Ω)
    {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2) : polarSumTerm X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem polarSumTerm_at_point {D : Finset (Place5 Ω F)} (hinj : Set.InjOn M.sp D) (cs : Place5 Ω F → Ω)
    {y : Place5 Ω F} (hy : y ∈ D) : polarSumTerm X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold polarSumTerm
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' hNonzero
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) hNonzero

theorem nodeCorrectionTerm_swap {β : S.ComponentPlace} (hg : M.gen X (S.other4 β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.other4 β) ≠ 0) (hxy : M.par β - M.par (S.other4 β) ≠ 0) :
    nodeCorrectionTerm X M (S.other4 β) = nodeCorrectionTerm X M β + M.gen X β / (M.par β * M.par (S.other4 β)) := by
  unfold nodeCorrectionTerm
  rw [S.mapEq, hg]
  have hyx : M.par (S.other4 β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem frameFunction_swap {ρ : ℕ} {P : Finset S.ComponentPlace} (hsub : P ⊆ S.nodeSupport2) {io : S.ComponentPlace → Fin ρ}
    (hIoInv : ∀ β, io (S.other4 β) = io β) {D : Finset (Place5 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.nodeSupport2)
    (cs : Fin ρ → Place5 Ω F → Ω)
    (hn : ∀ β ∈ S.nodeSupport2, M.gen X (S.other4 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.other4 β) ≠ 0 ∧
      M.par β - M.par (S.other4 β) ≠ 0) (β : S.ComponentPlace) (j : Fin ρ) :
    correctedGenerator X M P io D cs (S.other4 β) j = correctedGenerator X M P io D cs β j +
      if (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.other4 β)) else 0 := by
  by_cases hβ : β ∈ S.nodeSupport2
  · have hβ' : S.other4 β ∈ S.nodeSupport2 := S.swap_mem_branches_iff.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) ∧ j = io (S.other4 β)) ↔
        ((β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β) := by
      rw [S.mapEq, hIoInv, or_comm]
    unfold correctedGenerator
    rw [polarSumTerm_eq_zero_of_node X M hD _ hβ, polarSumTerm_eq_zero_of_node X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, nodeCorrectionTerm_swap X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.other4 β = β := S.not_mem_branches_iff.1 hβ
    have h : ¬((β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem gen_ne_zero_of_normalized {β : S.ComponentPlace} (h : M.differentialNorm X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [GaussianRayAgreement.differentialNorm, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure GoodLocalFrame (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : GaussianRayAgreement Ω F S) : Prop where
  coneGenerators : ∀ β x, M.Over x β → x.order3 (M.gen X β) = X.K x
  genNeZero : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.nodeSupport2, ∀ x, M.Over x β → x.order3 (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.order3 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.nodeSupport2, M.gen X (S.other4 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.other4 β) ≠ 0 ∧
    M.par β - M.par (S.other4 β) ≠ 0
  parMem : ∀ β, M.par β ∈ M.CoordPolynomial β
  parValOne : ∀ β, M.v β.1 (M.par β) = 1
  otherParValLtOne : ∀ β ∈ S.nodeSupport2, M.v β.1 (M.par (S.other4 β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem good_frame_of_is_model [Algebra L Ω] [IsCurveFunctionField Ω F] (k : GaloisBasis) {t : Ω} (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t)
    (M : GaussianRayAgreement Ω F S) (hM : IsAdaptedModel X b.1 M) : GoodLocalFrame X b.1 M := by
  have hpre := hM.pre
  have hLocalInput3 := k.loc.coneGenerators L Ω F t hB X b S M hpre
  have hCoord5 := k.loc.coord L Ω F t hB X b S M hpre
  have hParBound : ∀ β ∈ S.nodeSupport2, M.par β * M.par (S.other4 β) ≠ 0 ∧ M.v β.1 (M.par (S.other4 β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.other4 β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(hCoord5 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (hLocalInput3 β).1 x hx, fun β => gen_ne_zero_of_normalized X M (hLocalInput3 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((hCoord5 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (hCoord5 β).2.2.1,
    fun β hβ => (hParBound β hβ).2, fun β x hx => ((hCoord5 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (hCoord5 β).2.1 _ ((hCoord5 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := hParBound β hβ
    refine ⟨(k.loc.jetData L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (hCoord5 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [IsCurveFunctionField Ω F]

theorem frameFunction_order_ge_away (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} (hF : GoodLocalFrame X b M) {ρ : ℕ} {P : Finset S.ComponentPlace} (hsub : P ⊆ S.nodeSupport2)
    {io : S.ComponentPlace → Fin ρ} {D : Finset (Place5 Ω F)} (cs : Fin ρ → Place5 Ω F → Ω) {Y Y' : S.ComponentPlace → Place5 Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.order3 (M.par β - M.par (S.other4 β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : Place5 Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.OrderAtLeast3 (X.K x) (correctedGenerator X M P io D cs (M.sp x) j) := by
  have hM := hC.existence3
  refine hC.dualSpan Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.nodeSupport2 := h.1.elim (fun h => hsub h) fun h => S.swap_mem_branches_iff.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.order3 (M.par (M.sp x) - M.par (S.other4 (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.over_sp x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.other4 (M.sp x)) =
              -(M.par (S.other4 (M.sp x)) - M.par (S.other4 (S.other4 (M.sp x)))) := by
            rw [S.mapEq]
            ring
          rw [e, x.order_neg10 hM, hY _ h1 x (M.over_swap_iff.2 (M.over_sp x)),
            ite_eq_right (by simpa using hx _ h1)]
      have hNonzero : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.other4 (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [nodeCorrectionTerm, x.upperTail_iff_of_ne_zero (div_ne_zero (hF.genNeZero _) hNonzero), x.order_div9 hM (hF.genNeZero _) hNonzero,
        hM Ω F x _ _ hpx hxy, hF.coneGenerators _ x (M.over_sp x), hF.clear _ hβ x (M.over_sp x), hd]
      simp
    · exact x.upperTail_zero2 _
  · refine x.bounded_sum27 hC.dualSpan _ _ _ fun y hy => ?_
    obtain ⟨hyMem, hSpEq⟩ := Finset.mem_filter.1 hy
    have hOver : M.Over y (M.sp x) := by
      rw [← hSpEq]
      exact M.over_sp y
    have hNonzero : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.over_sp x) hOver (sub_eq_zero.1 e)]
      exact hyMem)
    have hParDiff : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.valZero Ω F x _ hNonzero
    have hz : x.order3 (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [hParDiff, x.order_add_eq_left_of_lt2 hC ((map_ne_zero _).2 hNonzero) (by rw [hc0, hF.coord _ x (M.over_sp x)]; norm_num),
        hc0]
    by_cases hDiffNe7 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [hDiffNe7, div_zero, mul_zero]
      exact x.upperTail_zero2 _
    have h2 : x.OrderAtLeast3 (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.upperTail_iff_of_ne_zero (div_ne_zero (hF.genNeZero _) hDiffNe7), x.order_div9 hM (hF.genNeZero _) hDiffNe7, hF.coneGenerators _ x (M.over_sp x),
        hz, sub_zero]
    simpa using x.bounded_mul67 hM (x.ordGe_zero_algebraMap hC.valZero (cs j y)) h2

theorem residue_frameFunction_at_polar (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} (hF : GoodLocalFrame X b M) {ρ : ℕ} {P : Finset S.ComponentPlace} (hsub : P ⊆ S.nodeSupport2)
    {io : S.ComponentPlace → Fin ρ} {D : Finset (Place5 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.nodeSupport2) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → Place5 Ω F → Ω) {y : Place5 Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.OrderAtLeast3 (-(2 * X.K y)) q) :
    X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.existence3
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.other4 (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.not_mem_branches_iff.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold correctedGenerator
  rw [ite_eq_right hc, zero_add, polarSumTerm_at_point X M hinj _ hy, mul_assoc,
    (hC.basisData3 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have hCoord := hF.coord _ y (M.over_sp y)
  have hDiffNe7 : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.valuation_order_zero] at hCoord
    exact zero_ne_one hCoord
  have h1 : y.OrderAtLeast3 (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.upperTail_iff_of_ne_zero (div_ne_zero (hF.genNeZero _) hDiffNe7), y.order_div9 hM (hF.genNeZero _) hDiffNe7, hF.coneGenerators _ y (M.over_sp y), hCoord]
  rw [hC.basisBound Ω F X y _ _ hCoord (y.bounded_mono232 (le_of_eq (by ring)) (y.bounded_mul67 hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [GaussianRayAgreement.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.genNeZero (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem residue_frameFunction_at_node (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} (hF : GoodLocalFrame X b M) {ρ : ℕ} {P : Finset S.ComponentPlace} (hsub : P ⊆ S.nodeSupport2)
    {io : S.ComponentPlace → Fin ρ} (hIoInv : ∀ β, io (S.other4 β) = io β) {D : Finset (Place5 Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.nodeSupport2) (cs : Fin ρ → Place5 Ω F → Ω) {β : S.ComponentPlace} (hβ : β ∈ P) {y : Place5 Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.OrderAtLeast3 (-(2 * X.K y)) q) :
    X.residue4 y (correctedGenerator X M P io D cs (M.sp y) j * q) = if j = io β then X.residue4 y (nodeCorrectionTerm X M β * q) else 0 := by
  have hM := hC.existence3
  have hMem := hsub hβ
  have hSwapMem := S.swap_mem_branches_iff.2 hMem
  have hUpperZero : X.residue4 y 0 = 0 := by simpa using (hC.basisData3 Ω F X y 0 0 0).2
  rcases M.eq_or_eq_partner_of_over hy (M.over_sp y) with e | e
  · unfold correctedGenerator
    rw [e, polarSumTerm_eq_zero_of_node X M hD _ hMem, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, hUpperZero]
  · have hc : ((S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) ∧ j = io (S.other4 β)) ↔ j = io β := by
      rw [S.mapEq, hIoInv]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold correctedGenerator
    rw [e, polarSumTerm_eq_zero_of_node X M hD _ hSwapMem, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β hMem
      have hxy0 : M.par β * M.par (S.other4 β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.OrderAtLeast3 (X.K y) (M.gen X β / (M.par β * M.par (S.other4 β))) := by
        rw [y.upperTail_iff_of_ne_zero (div_ne_zero (hF.genNeZero β) hxy0), y.order_div9 hM (hF.genNeZero β) hxy0, hM Ω F y _ _ hx hy',
          hF.coneGenerators β y hy, hF.clear β hMem y hy, hF.clear _ hSwapMem y (M.over_swap_iff.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, nodeCorrectionTerm_swap X M hg hx hy' hxy, add_mul,
        (hC.basisData3 Ω F X y _ _ 0).1,
        hC.basisSpec Ω F X y _ (y.bounded_mono232 (le_of_eq (by ring)) (y.bounded_mul67 hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, hUpperZero]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.FramesExistence
