/- Reading edition
Uses the saturation fact and local filling construction to show that the input and an
auxiliary hypothesis yield a conditional step property for each index.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem fill_implies_step : PreliminariesStep := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, hCoordBound, hCoordEq, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
  have hHalfAbsOne : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.valuation_algebra_map_eq_one15 (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have hValEq := congrArg (M.v (S.other4 β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at hValEq
  obtain ⟨ξ, rfl⟩ := hB.exists_pow_eq2 c two_pos
  have hXiNeZero : ξ ≠ 0 := fun h => c0 (by simp [h])
  have hXiLtOne : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have hParMem : M.par (S.other4 β) ∈ M.ring hC β := by
    have := (hM.par (S.other4 β)).1
    rwa [M.local_ring_swap_eq] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.other4 β) * a') = ζ * l (a + a') := fun ζ hZetaEq hMapEq => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨hMapEq ▸ hXiLtOne, fun _ => by
      rw [hValEq, hMapEq, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hXiNeZero)) hXiLtOne⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.OrderAtLeast3 0 a}, hC.dualSpan Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.bounded_mul67 hC.existence3 (p.ordGe_zero_algebraMap hC.valZero e) h⟩
    have va := fun {a a'} => p.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (a := a) (b := a')
    have hValMul := fun {a a'} => p.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.val_smul2 hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have hValParEq : p.val (M.par (S.other4 β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← hZetaEq, h])) <| by
      rw [← sq, hZetaEq, ← p2, ← hValMul (x1.1 p p1) (hParMem.1 p p1), c2, p.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.val_one2 hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem hParMem h'), hValMul (x1.1 p p1) (h.1 p p1),
      hValMul (hParMem.1 p p1) (h'.1 p p1), p2, hValParEq, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, hlBound⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, hmBound⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.valuation_algebra_map_le_one12 (M.ev β a))
  have hDiffLe : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, hWitness, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu hWitness
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.other4 β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.other4 β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (hlBound u hu).2 v hWitness, (hmBound u hu).2 v hWitness, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (hlBound _ k).1) (le m _ (hmBound _ k).1))
  have hAvgLe : ∀ a, inBranchIdeal M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, hWitness, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (hlBound u hu).2 v hWitness, (hmBound u hu).2 v hWitness, smul_eq_mul, map_mul, hHalfAbsOne,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (hDiffLe _ ((M.ring hC β).add_mem hu hWitness)) _
  have hAvgOne : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), hAvgOne, fun a h => ⟨?_, hValEq ▸ ⟨hAvgLe a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, hHalfAbsOne, one_mul]
    exact b.1.map_add_lt (hlBound a h).1 (hmBound a h).1
  · obtain ⟨e, -, u, hu, v, hWitness, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (hAvgLe _ ⟨u, hu, v, hWitness, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, hAvgOne, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.other4 β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem hParMem
      (M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, hWitness, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
