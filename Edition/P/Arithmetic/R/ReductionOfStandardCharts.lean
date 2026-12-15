/- Reading edition
Proves the reduction to standard charts by unpacking the structural data of a nodal
configuration and checking membership conditions on each component of the configuration.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem reduction_of_standard_charts_holds : ReductionImplication2 := by
  intro hC hS hB hF L _ S hSSpec
  obtain ⟨hd, hcu, hgen, hIdentity, hStructure, hSection, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : Place5 L (S.K i), P.OrderAtLeast3 (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.spaceMono L _ _ y]
  have hNodeBinary : ∀ i P, S.indicatorDivisor i P = 0 ∨ S.indicatorDivisor i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.nodeSupport2, S.indicatorDivisor β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.nodeSupport2, ∀ n y, β.2.OrderAtLeast3 n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.OrderAtLeast3 (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [Place5.OrderAtLeast3]
    have hNeZero88 := zpow_ne_zero 2 (hgen β).1
    rw [β.2.upperTail_iff_of_ne_zero h0, β.2.upperTail_iff_of_ne_zero (mul_ne_zero h0 hNeZero88), hC.existence3 _ _ _ _ _ h0 hNeZero88,
      β.2.order_zpow2 hC.existence3 (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.indicatorDivisor i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.nodeSupport2, β.2.OrderAtLeast3 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.ComponentPlace → L), ∀ q ∈ U, ∀ β ∈ S.nodeSupport2,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.ComponentPlace → L)
      ⟨⟨fun q β => if β ∈ S.nodeSupport2 then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.val_smul2 hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.gluedDifferentials 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.nodeSupport2, r q β = r q (S.other4 β) := fun q => by
    rw [hSection 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.swap_mem_branches_iff.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.swap_mem_branches_iff.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.nodeSupport2, r q β = 0 ↔ β.2.OrderAtLeast3 (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.val_eq_zero_iff hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have hLocalMem : ∀ i (E : Divisor2 L (S.K i)), (∀ P, E P ≤ 2 * S.indicatorDivisor i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.nodeSupport2, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.bounded_mono232 (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.bounded_mono232 (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.nodeSupport2, S.gen β ^ (2 : ℤ) = (β.2.uniformizer5 / (S.X β.1).D β.2.uniformizer5) ^ 2 := fun β h => by
    rw [NodalConfiguration.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.positiveDegreeBranches, β ∈ S.nodeSupport2 := fun β h => (mem_filter.1 h).1
  have hf := fun β h => hIdentity β (hn β h) ((hStructure hSSpec β (hn β h)).2 h).1
  have hfe := fun β h => ((hStructure hSSpec β (hn β h)).2 h).2
  have one : ∀ β ∈ S.positiveDegreeBranches, ∃ q ∈ U, ∀ γ ∈ S.nodeSupport2, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, hYMem37, y2⟩ := hF L _ (S.X i) (S.indicatorDivisor i) (hNodeBinary i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := hLocalMem i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.indicatorDivisor i Q = 1 from h1]
      · rcases hNodeBinary i Q with c | c <;> simp [c, h]) y hYMem37
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases hNodeBinary i Q with c | c <;> simp [c, this]
  have hBoolSym : ∀ β ∈ S.positiveDegreeBranches, (∀ q ∈ U, r q (S.other4 β) = r q (S.other4 (S.proximity2 β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.nodeSupport2, r q γ = if γ = S.other4 β ∨ γ = S.other4 (S.proximity2 β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, hBetaNe⟩ := hf β h
    have n1 := S.swap_mem_branches_iff.2 (hn β h)
    have hNode := S.swap_mem_branches_iff.2 a1
    have hw := (hBetaNe _ hNode).2 (.inr rfl)
    have d0 := (hSSpec.2 _ n1).2 (by rw [S.mapEq]; exact (mem_filter.1 h).2)
    have ne : S.other4 β ≠ S.other4 (S.proximity2 β) := fun h => a2 (S.swap_injective2 h).symm
    generalize S.other4 β = A, S.other4 (S.proximity2 β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, hYMem37, y2, hyNe⟩ := (hB L _ (S.X w') P Q ((hSSpec.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.indicatorDivisor w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.nodeSupport2 ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (hBetaNe _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at hYMem37
    obtain ⟨s1, s2⟩ := hLocalMem w' _ (fun _ => le_rfl) y (hYMem37 ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ hNode
    rw [← g2 _ n1] at y2
    rw [← g2 _ hNode] at hyNe
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hYMem37.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ hNode, ← hc, smul_mul_assoc, smul_mul_assoc, P.val_smul2 hC c r1, Q.val_smul2 hC c r2,
        y2, hyNe]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((hBetaNe γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.ComponentPlace → L) := .pi fun β => if β ∈ S.positiveDegreeBranches then .proj β ∘ₗ r else 0
  have hfDef : ∀ q β, f q β = if β ∈ S.positiveDegreeBranches then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [hfDef]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have hrZero : ∀ β ∈ S.positiveDegreeBranches, r q β = 0 := fun β h => by simpa [hfDef, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.nodeSupport2
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (hrZero _) fun h' => (m _ h).trans (hrZero _ ?_))
      exact by_contra fun h'' => h' ((hStructure hSSpec _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := hLocalMem i _ (fun P => by have := hNodeBinary i P; omega) y hy
    have hSubtree := fun γ hγ => s2 γ hγ fun P _ => by have := hNodeBinary i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (hSubtree β h).trans (hSubtree _ (S.swap_mem_branches_iff.2 h)).symm⟩, funext fun β => ?_⟩
    exact (hfDef _ β).trans (ite_eq_right_iff.2 fun h => hSubtree β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.saturated_of_lift_base S.pos.some).charZero3
    have e1 : ∑ β ∈ S.positiveDegreeBranches, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [hfDef, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.positiveDegreeBranches, r q β • Pi.single (S.proximity2 β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.proximity2 S.proximity2 hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (hBoolSym β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨monoLeft, u1, r1⟩ := one β h
    obtain ⟨monoRight, hUnitRight, r2⟩ := one _ (hfe β h)
    obtain ⟨hEvalAdNeg, hMonodromyZero, hImageEq⟩ := (hBoolSym β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.ComponentPlace, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨monoLeft + monoRight + hEvalAdNeg, (sec _).2 ⟨add_mem (add_mem u1 hUnitRight) hMonodromyZero, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.swap_mem_branches_iff.2 hγ
      have hInvolutionIff : ∀ A, S.other4 γ = A ↔ γ = S.other4 A := fun A => S.swap_involutive.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, hImageEq _ hγ, r1 _ h', r2 _ h', hImageEq _ h', hInvolutionIff, S.mapEq,
        sp _ _ _ ne, sp _ _ _ (S.swap_injective2.ne ne)]
      ring
    · rw [hfDef]
      split_ifs with hγ
      · have hNe65 : γ ≠ S.other4 β := fun e => (hStructure hSSpec β (hn β h)).1.1 h (e ▸ hγ)
        have hNeSwap : γ ≠ S.other4 (S.proximity2 β) := fun e => (hStructure hSSpec _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), hImageEq _ (hn _ hγ), hNe65, hNeSwap, Pi.single_apply]
        congr!
      · have hNe65 : γ ≠ β := fun e => hγ (e ▸ h)
        have hNeSwap : γ ≠ S.proximity2 β := fun e => hγ (e ▸ hfe β h)
        simp [hNe65, hNeSwap]
  · have hNeZero88 := (hSSpec.1 i).2 hi
    rw [NodalConfiguration.d, Divisor2.degree_add3, hC.degreeAdd, hNeZero88] at hi
    rw [componentSubmodule, Frame.R, hC.weightGluing _ _ _ (by rw [Divisor2.degree_add3, Divisor2.degree_zsmul, hC.degreeAdd, hNeZero88]; omega),
      Submodule.map_bot]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
