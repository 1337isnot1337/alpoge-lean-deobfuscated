/- Reading edition
Identifies the divisor cut out by a family of sections from pointwise order bounds,
relates canonical cube sections to orders at places, and proves the section divisor
reduction.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.sectionDivisorClasses

open Module ValuedFunctionFields
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem minimal_divisor_eq_of_bounds {ι : Type} [Fintype ι] (s : ι → F) (D : Divisor2 Ω F)
    (hUpperTail8 : ∀ (P : Place5 Ω F) i, P.OrderAtLeast3 (-(D P)) (s i))
    (hex : ∀ P : Place5 Ω F, ∃ i, s i ≠ 0 ∧ P.order3 (s i) ≤ -(D P)) : poleDivisor Ω s = D := by
  have hLowEq : ∀ P : Place5 Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases hUpperTail8 P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases hUpperTail8 P i with h | h
      · exact absurd h hi
      · exact h
  have hNegLowEq : (fun P => -low s P) = ⇑D := by
    funext P
    rw [hLowEq P, neg_neg]
  unfold poleDivisor
  rw [hNegLowEq]
  ext P
  exact Divisor2.assemble_apply _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem order_eq_of_valuation_eq (hC : FunctionFieldInputs) (P : Place5 Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.order3 a = P.order3 b := by
  have h1 := (place_valuation_le_iff_order hC P hb).1 h.le
  have h2 := (place_valuation_le_iff_order hC P ha).1 h.ge
  rw [P.upperTail_iff_of_ne_zero ha] at h1
  rw [P.upperTail_iff_of_ne_zero hb] at h2
  omega

theorem order_bounds_of_sup_valuation_cube (hC : FunctionFieldInputs) (P : Place5 Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.order3 w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.order3 (g i) = e) ∧ ∀ i ∈ d, P.OrderAtLeast3 e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have hValIdentity := order_eq_of_valuation_eq hC P (pow_ne_zero 3 hj0) hw h
  rw [P.order_pow18 hC.existence3 hj0, hwe] at hValIdentity
  have hGjVal : P.order3 (g j) = e := by push_cast at hValIdentity; omega
  refine ⟨⟨j, hj, hj0, hGjVal⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← hGjVal]
  exact (place_valuation_le_iff_order hC P hj0).1 hle

theorem divisor_eq_and_mem_of_order_bounds (hC : FunctionFieldInputs) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : Divisor2 Ω F)
    (hP : ∀ P : Place5 Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.order3 (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.OrderAtLeast3 (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ poleDivisor Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ riemannRochSpace2 Ω (m • K + 0) := by
  have : Infinite (Place5 Ω F) := hC.liftExt Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place5 Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, hsNe12, -⟩ := (hP P₀).1
    intro h
    exact hsNe12 (congrFun h ⟨i, hi⟩)
  · apply minimal_divisor_eq_of_bounds
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, hsNe12, hiSpec⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, hsNe12, by simp [hiSpec]⟩
  · intro i hi
    rw [hC.spaceMono]
    intro P
    simpa using (hP P).2 i hi

theorem exists_ne_zero_valuation_lt_one {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : NormalizedPlace L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, size2 (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, size2])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, size2])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [IsCurveFunctionField Ω F] in
theorem exists_ne_zero_smul_norm_le_one (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : NormalizedPlace L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ gaussSupNorm X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_valuation_lt_one b
  by_cases hB : BddAbove {s | ∃ w z, IsGaussValuation2 b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold gaussSupNorm
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold gaussSupNorm
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem canonical_cube_section_orders (k : GaloisBasis) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : FunctionFieldBase L t)
    (hg : 2 ≤ genus2 Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : IsDerivationDivisor L t X l m) (P : Place5 Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.order3 q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.OrderAtLeast3 (-(3 * X.K P)) q := by
  have hC := k.saturated_of_lift_base
  obtain ⟨b, -⟩ := exists_of_cofinite k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : Place5 Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have hUpperTail8 : ∀ q ∈ l, P.OrderAtLeast3 (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.spaceMono Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, hUpperTail8⟩
  set E : Divisor2 Ω F := (3 : ℤ) • X.K + 0 with hEEq
  have hDegBound : 2 * (genus2 Ω F : ℤ) ≤ E.indexWeight := by
    have hK := hC.degreeAdd Ω F X
    have h0 : (0 : Divisor2 Ω F).indexWeight = 0 := by simp [Divisor2.indexWeight]
    rw [hEEq, Divisor2.degree_add3, Divisor2.degree_zsmul, hK, h0]
    have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.weightSpec2 Ω F E P hDegBound
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hSpaceNe : riemannRochSpace2 Ω (E - Finsupp.single P 1) ≠ riemannRochSpace2 Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, hvMem, hvNotMem⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (riemann_roch_space_mono hC.spaceMono hle) hSpaceNe)
  have hNotUpperTail : ¬ P.OrderAtLeast3 (-(E P) + 1) v := by
    intro h
    apply hvNotMem
    rw [hC.spaceMono]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : Divisor2 Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : Divisor2 Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.spaceMono Ω F E v).1 hvMem Q
  have hvNe : v ≠ 0 := fun h => hNotUpperTail (Or.inl h)
  have hvValLe : P.order3 v ≤ -(E P) := by
    rw [P.upperTail_iff_of_ne_zero hvNe] at hNotUpperTail
    omega
  obtain ⟨c, hc0, hcSpec2⟩ := exists_ne_zero_smul_norm_le_one X 3 b v
  have hcvMem : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c hvMem
  obtain ⟨hLMem, -, hsum⟩ := (hl b).2 (c • v) hcvMem (hcSpec2.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hTailAll : ∀ q ∈ l, P.OrderAtLeast3 (-(3 * X.K P) + 1) (hLMem q • q) := by
    intro q hq
    have hqTail : P.OrderAtLeast3 (-(3 * X.K P) + 1) q := by
      by_cases hqMem34 : q = 0
      · exact Or.inl hqMem34
      · have h1 := hUpperTail8 q hq
        rw [P.upperTail_iff_of_ne_zero hqMem34] at h1 ⊢
        have h2 := hno q hq hqMem34
        omega
    rw [Algebra.smul_def]
    simpa using P.bounded_mul67 hC.existence3 (P.ordGe_zero_algebraMap hC.valZero (hLMem q)) hqTail
  have hs := P.bounded_sum27 hC.dualSpan l _ _ hTailAll
  rw [← hsum, Algebra.smul_def, P.upperTail_iff_of_ne_zero (mul_ne_zero ((map_ne_zero _).2 hc0) hvNe),
    P.order_const_mul hC.existence3 hC.valZero hc0] at hs
  rw [hE] at hvValLe
  omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.sectionDivisorClasses

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open ValuedFunctionFields sectionDivisorClasses

theorem section_divisor_reduction_proof : sectionDivisorReduction := by
  unfold sectionDivisorReduction sectionDivisorClasses ForAllValidExtensions
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.saturated_of_lift_base
  have hcan := canonical_cube_section_orders k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := divisor_eq_and_mem_of_order_bounds hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have hCanonical : ∀ P : Place5 Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.order3 i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.OrderAtLeast3 (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.order3 i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.OrderAtLeast3 (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, hqMem34, hqVal⟩, hUpperTail8⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (place_valuation_le_iff_order hC P hqMem34).2 (by rw [hqVal]; exact hUpperTail8 q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨hSecVal, hsg, -⟩ := hA.sec P.R P.algebraMapMem
    rw [hsup, ← map_pow] at hSecVal hsg
    refine ⟨order_bounds_of_sup_valuation_cube hC P d GeneratorDatum.s (pow_ne_zero n hqMem34) _ ?_ hSecVal,
      order_bounds_of_sup_valuation_cube hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) hqMem34) _ ?_ hsg⟩
    · rw [P.order_pow18 hC.existence3 hqMem34, hqVal]
      ring
    · rw [P.order_pow18 hC.existence3 hqMem34, hqVal]
      push_cast
      ring
  obtain ⟨hs1, hsSpec⟩ := divisor_eq_and_mem_of_order_bounds hC GeneratorDatum.s d n E.X.K fun P => (hCanonical P).1
  obtain ⟨hg1, hg2⟩ := divisor_eq_and_mem_of_order_bounds hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (hCanonical P).2
  exact ⟨hs1, hg1, fun i hi => ⟨hsSpec i hi, hg2 i hi⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
