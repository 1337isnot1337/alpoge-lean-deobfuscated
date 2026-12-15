/- Reading edition
Constructs split data at a node for each admissible tower constant, using projective line
indexing and the mid valuation characterization
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem split_data_exists_holds : SplitDataStep := by
  intro G K hL hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c hc
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have cp := zero_le.trans_lt (hc.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S M hM β c c0 hc
  obtain ⟨R, V, hW, hz⟩ := (G.taylorGaussNorm L Ω F t hB b m _ hm.1).2.2.2
  obtain ⟨i⟩ := R.pos
  obtain ⟨rfl, hEq⟩ := hz i
  have hFrame := (hW.frame i).2
  rw [hEq] at hFrame
  let E := IntermediateField.adjoin L {(R.X i).x}
  let A : Submonoid F :=
    { carrier := {a | ∃ e : Ω, V.v i (e • a) = 1 ∧ V.red i (e • a) ∈ E}
      one_mem' := ⟨1, by simp, by rw [one_smul, hW.red_one]; exact one_mem E⟩
      mul_mem' := fun ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => ⟨e * e', by rw [← smul_mul_smul_comm, map_mul, h1, h3, one_mul], by
        rw [← smul_mul_smul_comm, hW.addLe _ _ _ h1.le h3.le]
        exact mul_mem h2 h4⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    rintro a ⟨e, h1, h2⟩ j
    have e1 : e ^ j • a ^ j = (e • a) ^ j := by rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    exact ⟨e ^ j, by rw [e1, map_zpow₀, h1, one_zpow], by rw [e1, hW.red_zpow h1]; exact zpow_mem h2 j⟩
  have hMemA : ∀ (e : Ω) a, V.v i (e • a - 1) < 1 → a ∈ A := fun e a h =>
    have h1 := ValuationNearOne.apply_eq_one_of_close_one _ h
    ⟨e, h1, by rw [(hW.red_eq_red_iff h1.le (map_one _).le).mpr h, hW.red_one]; exact one_mem E⟩
  have lin : ∀ ξ, M.par β - algebraMap Ω F ξ ∈ A := fun ξ => by
    rcases le_or_gt (b.1 (ξ / c)) 1 with h | h
    · obtain ⟨l, hl⟩ := hR.residue b _ h
      have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = M.par β / algebraMap Ω F c - algebraMap Ω F (ξ / c) := by
        rw [Algebra.smul_def, map_inv₀, map_div₀]
        field_simp
      refine ⟨c⁻¹, by rw [e1, (hm.1 _).2, max_eq_left h], ?_⟩
      rw [e1, hW.red_sub hm.1.apply_eq_one.le ((hW.ext i _).le.trans h), hFrame, hW.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self L _) (E.algebraMap_mem l)
    · have hXiNe : algebraMap Ω F ξ ≠ 0 := (map_ne_zero _).mpr fun e => by simp [e] at h
      refine hMemA (-ξ⁻¹) _ ?_
      rw [show (-ξ⁻¹) • (M.par β - algebraMap Ω F ξ) - 1 = (-(ξ / c)⁻¹) •     (M.par β / algebraMap Ω F c) by
        simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀]
        field_simp
        ring, hW.val_smul3, hm.1.apply_eq_one, mul_one, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨pt, hPt⟩ := hL L (R.K i) (R.X i).x (eq_top_iff.mpr fun y _ => by
    obtain ⟨f, hf, rfl⟩ := hW.evaluate3 i y
    rcases hf.eq_or_lt with h | h
    swap
    · exact (hW.regularMem i f hf).mpr h ▸ zero_mem _
    obtain ⟨e, k, n, u, he, -, -, hu, huSpec, -⟩ := K.factor L Ω F t hB X b S M hM β f fun e => by simp [e] at h
    have u1 := (hI L Ω F t hB X b S M hM β c _ c0 hc hm).1 u hu.mem_coordinateRing
    rw [β.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (c := 1) (by simpa using (hu.2 β (.inl rfl)).2),
      map_one, map_one] at u1
    obtain ⟨d, h1, h2⟩ : f ∈ A := by
      rw [huSpec, Algebra.smul_def]
      exact A.mul_mem (hMemA e⁻¹ _ (by simp [Algebra.smul_def, he])) (A.mul_mem (A.mul_mem
        (zp _ (by simpa using lin 0) k) (A.prod_mem fun ξ _ => zp _ (lin ξ) _)) (hMemA 1 u (by rwa [one_smul])))
    obtain ⟨l, hlMem, -, hl⟩ := hW.exists_const_residue_mul hR (e := d) (by rwa [hW.val_smul3, h, mul_one] at h1) hf
    simpa [hl, hlMem] using mul_mem (E.algebraMap_mem l⁻¹) h2)
  choose! r hr using hR.residue b
  refine ⟨⟨R.K i, R.X i, pt, hPt, V.v i, V.red i, V.z i, fun x => if b.1 c < b.1 (x.val (M.par β)) then none
    else some (r (x.val (M.par β) / c))⟩, hc, hm, ⟨fun _ => hW.ext i, fun _ _ _ => rfl, fun _ => hW.mulLe i,
      fun _ => hW.addLe i, fun _ => hW.chartRegular i, fun _ => hW.regularMem i, fun _ => hW.evaluate3 i,
      fun _ => hW.frame i⟩, hEq, fun x _ => by simp, fun x _ l => ?_⟩
  dsimp only
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    have := b.1.map_add_le h1.le (b.valuation_algebra_map_le_one12 l)
    rw [sub_add_cancel, map_div₀, div_le_one₀ cp] at this
    exact this.not_gt h
  · have h1 := hr (x.val (M.par β) / c) (by rw [map_div₀, div_le_one₀ cp]; exact not_lt.mp h)
    refine ⟨fun e => Option.some.inj e ▸ h1, fun h2 => congrArg some (not_not.mp fun e => ?_)⟩
    have := b.1.map_sub_lt h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub, b.valuation_algebra_map_eq_one15 (sub_ne_zero.mpr e)] at this
    exact lt_irrefl _ this

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
