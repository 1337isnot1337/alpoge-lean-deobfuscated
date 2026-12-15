/- Reading edition
Shows that a small Gauss norm section times a power of a model generator lies in the Witt
coordinate ring with controlled reduction and leading coefficient, then proves the
reduction step.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.C.CoefficientFunctionalsAtPlaces
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Height

open Conjugation
open scoped Classical NNReal

theorem RationalPhase.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}
    {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {X : Frame Ω F} (cl : FunctionFieldInputs) (main_statement : Approximation3) (co : LaurentExpansionAxioms)
    (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (hM : IsAdaptedModel X b.1 M) (x : Place5 Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : gaussSupNorm X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.CoordPolynomial (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.reduceQuotientByDerivPow X n q _ * M.reduceQuotientByDerivPow X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.OrderAtLeast3 (j - n * X.K x) q → x.OrderAtLeast3 j (q * M.gen X (M.sp x) ^ n) ∧ x.laurentCoeff x.uniformizer5 j (q * M.gen X (M.sp x) ^ n) =
        differentialCoeff X n x.uniformizer5 x j q * x.val (M.gen X (M.sp x) * X.D x.uniformizer5) ^ n := by
  obtain ⟨-, f2, hPhase2, -⟩ := main_statement L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := hPhase2 (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have hGNeZero : g ≠ 0 := fun h => by simp [h, GaussianRayAgreement.differentialNorm] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have hCrit := (norm_le_iff_component_norms_le hM main_statement ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.differentialNorm X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', GaussianRayAgreement.differentialNorm] at h
  have hValLeOne : ∀ i, M.differentialNorm X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact hCrit i
  have hOverVal : ∀ y, M.Over y (M.sp x) → y.OrderAtLeast3 (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.order_zpow2 cl.existence3 hGNeZero, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.bounded_mul67 cl.existence3 ((mem_graded_piece_iff_order_bounds cl).1 hq y) (hOverVal y hy), hValLeOne _ v1, hValLeOne _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.bounded_mul67 cl.existence3 hj (hOverVal x (M.over_sp x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.addLe _ _ _ (hCrit _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.toIsReductionModel.red_zpow v1]
    rfl
  · have hEvalNe53 := x.order_uniformizer cl.valNeZero
    obtain ⟨d0, hd0Spec⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 x hEvalNe53
    obtain ⟨-, -, -, -, -, -, a7, hRegular56, hAckBound, -⟩ := co Ω F X x _ hEvalNe53
    have u0 := mul_ne_zero hGNeZero d0
    have ou : x.order3 (g * X.D x.uniformizer5) = 0 := by rw [cl.existence3 Ω F x _ _ hGNeZero d0, f2 x (M.over_sp x), hd0Spec, neg_add_cancel]
    have hValZero : x.OrderAtLeast3 0 ((g * X.D x.uniformizer5) ^ n) := Or.inr (by rw [x.order_zpow2 cl.existence3 u0, ou, mul_zero])
    have := hRegular56 j 0 _ _ ((hAckBound n j q).1 hj) hValZero
    rwa [add_zero, ← a7 _ hValZero, x.val_zpow cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem local_jet_norm_bound : JetCoeffBoundStep := by
  intro cl hClAux main_statement co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, hPhase2, hFinOrder, -⟩ := main_statement L Ω F t ht hg X b S M hM
  have hEvalNe53 := x.order_uniformizer cl.valNeZero
  have d0 := X.derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv x hEvalNe53
  obtain ⟨-, -, -, -, hCoordA, hCoordB, a7, hRegular56, -⟩ := co Ω F X x _ hEvalNe53
  have reg : ∀ y, M.Over y (M.sp x) → y.OrderAtLeast3 0 (M.gen X (M.sp x) * X.D y.uniformizer5) := fun y hy =>
    (order_shift_mul_differential co (y.order_uniformizer cl.valNeZero) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.differentialNorm X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.exists_dualising_nodal_derivation2 i (scaledDerivation2 X _) (by simp) (by simpa [GaussianRayAgreement.differentialNorm] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.CoordPolynomial (M.sp x), x.OrderAtLeast3 j h → b.1 (x.laurentCoeff x.uniformizer5 j h) * localCotangentNorm M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact LocalCondition2.le ((hM.value _ h hh).2 x (M.over_sp x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.OrderAtLeast3 j (X.D h / X.D x.uniformizer5) := (hCoordA _ _).2 fun l hl => by
        rw [hCoordB, (hCoordA _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.uniformizer5 * (M.gen X (M.sp x) * X.D x.uniformizer5) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.order_uniformizer cl.valNeZero)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (hPhase2 _).1 h).trans hh.2.1,
        (le _ (hPhase2 _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.bounded_mul67 cl.existence3 h1 (reg x (M.over_sp x)))
      have e2 := hRegular56 _ _ _ _ h1 (reg x (M.over_sp x))
      rw [add_zero, ← e, hCoordB, ← a7 _ (reg x (M.over_sp x))] at e2
      rw [e2, map_mul, map_mul, (reduces_to_intCast (b := b) _).valuation_eq_one_of_residue_ne_zero (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.OrderAtLeast3 (j - n * X.K x) q → gaussSupNorm X n b.1 q ≤ 1 →
      b.1 (differentialCoeff X n x.uniformizer5 x j q) * localCotangentNorm M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := RationalPhase.gen cl main_statement co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.differentialNorm X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : gaussSupNorm X n b.1 q = b.1 c := by rw [hFinOrder n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (hClAux.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← coeffLinear_apply X co hEvalNe53]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (upper_tail_smul cl _ h0)
    ((norm_le_iff_component_norms_le hM main_statement ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [normalizedVal_smul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (norm_le_iff_component_norms_le hM main_statement ht hg hn hq _).1 e.le i)
  rwa [← coeffLinear_apply X co hEvalNe53, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end ArithmeticCore.ValuedFunctionFields.Height
