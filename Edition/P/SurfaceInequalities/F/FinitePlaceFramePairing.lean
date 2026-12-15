/- Reading edition
Studies places of a curve function field relative to a frame, proving finiteness of poles,
order computations, an upper companion linear functional, and surjectivity of the
resulting trace pairing.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.ExtensionExistenceWithKernelInclusion

open Module ArithmeticCore.ValuedFunctionFields
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem finite_poles3 (hC : FunctionFieldInputs) (f : F) : {P : Place5 Ω F | ¬P.OrderAtLeast3 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, Place5.OrderAtLeast3]
  · exact (hC.finiteSupport2 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [IsCurveFunctionField Ω F] in
theorem x_ne_algebra_map2 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem coeff_zero_of_order_one (hC : FunctionFieldInputs) (P : Place5 Ω F) {z : F} (hz : P.order3 z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.laurentCoeff z i 1 = 0 := by
  have h := (hC.latticeSpec Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.upperTail_zero2 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem order_shifted_coordinate_eq_one (hC : FunctionFieldInputs) (X : Frame Ω F) (P : Place5 Ω F) (hx : P.OrderAtLeast3 0 X.x) (hK : X.K P = 0) :
    P.order3 (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have hZNe4 : z' ≠ 0 := sub_ne_zero.2 (x_ne_algebra_map2 X _)
  have h1 : 1 ≤ P.order3 z' := (P.sub_val_upperTail_one hC hx).resolve_left hZNe4
  by_contra hNonzero
  have hz : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hC.valNeZero
  obtain ⟨hPointLeft, hPointRight⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  have hDz : P.order3 (X.D P.uniformizer5) = 0 := by omega
  obtain ⟨-, hDerivRight⟩ := hC.latticeFrame Ω F P P.uniformizer5 (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := hDerivRight z' (P.order3 z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, coeff_zero_of_order_one hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.order3 z' - 1 + 1 - P.order3 z') = {0} := by
    rw [show P.order3 z' - 1 + 1 - P.order3 z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.latticeWitness Ω F P P.uniformizer5 (X.D P.uniformizer5) hz hPointLeft).2
  have c2 := (hC.latticeWitness Ω F P P.uniformizer5 z' hz hZNe4).2
  rw [hDz] at c1
  have hOrderCastNeZero : ((P.order3 z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
    rw [show P.order3 z' - 1 - 0 + 1 = P.order3 z' by ring]
    exact_mod_cast (show P.order3 z' ≠ 0 by omega)
  rw [show P.order3 z' - 1 - 0 + 1 = P.order3 z' by ring] at e hOrderCastNeZero
  exact mul_ne_zero (mul_ne_zero c1 hOrderCastNeZero) c2 e.symm

theorem derivation_integral_off_finite (hC : FunctionFieldInputs) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ExtendsDerivation d a) : ∃ B : Finset (Place5 Ω F), ∀ P, P ∉ B → P.OrderAtLeast3 0 (a P.uniformizer5) := by
  refine ⟨(finite_poles3 hC X.x).toFinset ∪ (finite_poles3 hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := order_shifted_coordinate_eq_one hC X P hx hK
  obtain ⟨hDerivLeft, -⟩ := hC.latticeFrame Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.hMemIff]
    exact P.bounded_sub8 hC.existence3 hC.dualSpan hax (P.ordGe_zero_algebraMap hC.valZero _)
  have hLocalParamMem : P.uniformizer5 ∈ P.R :=
    (hC.hMemIff Ω F P _).2 (Or.inr (by rw [P.order_uniformizer hC.valNeZero]; omega))
  exact (hC.hMemIff Ω F P _).1 (hDerivLeft.2 hmem _ hLocalParamMem)


def upperCompanionLinear (hC : FunctionFieldInputs) (X : Frame Ω F) (P : Place5 Ω F) : F →ₗ[Ω] Ω where
  toFun := X.residue4 P
  map_add' f g := (hC.basisData3 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.basisData3 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem upperCompanionLinear_apply (hC : FunctionFieldInputs) (X : Frame Ω F) (P : Place5 Ω F) (f : F) : upperCompanionLinear hC X P f = X.residue4 P f :=
  rfl

def pair2 (hC : FunctionFieldInputs) (X : Frame Ω F) (S : Finset (Place5 Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, upperCompanionLinear hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem pair_apply_eq_sum (hC : FunctionFieldInputs) (X : Frame Ω F) (S : Finset (Place5 Ω F)) (h : F) (q : X.R 2 0) :
    pair2 hC X S h q = ∑ P ∈ S, X.residue4 P (h * q) :=
  rfl

theorem bounded_div_derivative_param (hC : FunctionFieldInputs) (X : Frame Ω F) (P : Place5 Ω F) {u : F} (hu : P.OrderAtLeast3 0 u) :
    P.OrderAtLeast3 (X.K P) (u / X.D P.uniformizer5) := by
  obtain ⟨hD0, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P (P.order_uniformizer hC.valNeZero)
  have hi : P.OrderAtLeast3 (X.K P) (X.D P.uniformizer5)⁻¹ := Or.inr (by rw [P.valuation_order_inv hC.existence3 hD0]; omega)
  simpa [div_eq_mul_inv] using P.bounded_mul67 hC.existence3 hu hi

theorem exists_pairing_ne_zero (hC : FunctionFieldInputs) (X : Frame Ω F) (S : Finset (Place5 Ω F)) {P : Place5 Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.residue4 Q (h * q) ≠ 0 := by
  have hM := hC.existence3
  set z := P.uniformizer5
  have hz : P.order3 z = 1 := P.order_uniformizer hC.valNeZero
  have hZNe4 : z ≠ 0 := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hD0, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  set m : ℤ := -X.K P - 1 - P.order3 q
  obtain ⟨h, hh⟩ := hC.diffFull Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.order3 q)
  refine ⟨h, ?_⟩
  have hPowNe4 : z ^ m ≠ 0 := zpow_ne_zero _ hZNe4
  have hOrderZPow : P.order3 (z ^ m) = m := by rw [P.order_zpow2 hM hZNe4, hz, mul_one]
  have hOrderH : P.order3 h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, hOrderZPow]
    · rw [← hsum, P.order_add_eq_left_of_lt2 hC hPowNe4 (by omega), hOrderZPow]
  have hhNeZero : h ≠ 0 := by
    intro e
    rw [e, Place5.valuation_order_zero] at hOrderH
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact hPowNe4 e'
    · simp only [ite_true, e, zero_sub, P.order_neg10 hM, hOrderZPow] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.OrderAtLeast3 (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q hhNeZero hq, hOrderH]; omega)
    rw [hC.basisBound Ω F X P z (h * q) hz hg]
    have hNonzero : h * q * z / X.D z ≠ 0 := by
      simp [hhNeZero, hq, hZNe4, hD0]
    have hQuotOrderZero : P.order3 (h * q * z / X.D z) = 0 := by
      rw [P.order_div9 hM (by simp [hhNeZero, hq, hZNe4]) hD0, hM Ω F P _ _ (mul_ne_zero hhNeZero hq) hZNe4,
        hM Ω F P h q hhNeZero hq, hOrderH, hz]
      omega
    exact (P.val_ne_zero_iff2 hC hNonzero (Or.inr hQuotOrderZero.ge)).2 hQuotOrderZero
  · intro Q hQ hQP
    apply hC.basisSpec Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.bounded_mul67 hM e (Or.inr le_rfl : Q.OrderAtLeast3 (Q.order3 q) q)
    exact Q.bounded_mono232 (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem range_pair_eq_top_of_mem (hC : FunctionFieldInputs) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (Place5 Ω F))
    {P : Place5 Ω F} (hP : P ∈ S) : LinearMap.range (pair2 hC X S) = ⊤ := by
  have hW : (LinearMap.range (pair2 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := exists_pairing_ne_zero hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (pair2 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.ExtensionExistenceWithKernelInclusion

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ArithmeticCore.ValuedFunctionFields ExtensionExistenceWithKernelInclusion
open scoped Classical Matrix

theorem finite_place_step_proof : extensionExistenceReduction := by
  intro k hIgnore L Ω F _ _ _ _ _ _ t hB hg C r ξ d a hThetaQuotientDerivCoords hDegreeBound hlift hModelCoordinateBounds
  have hC : FunctionFieldInputs := k.saturated_of_lift_base
  have hM := hC.existence3
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.finiteDim Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => derivationResidueSum X a (η j) with hκ
  have hKappaEqTheta : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (finite_poles3 (Ω := Ω) hC X.x).toFinset with hS4
  have hS : ∀ P : Place5 Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [hS4, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.hMemIff]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.liftBound2 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.hMemIff] at this
    exact x_ne_algebra_map2 X c hc
  have hCoordExists : ∀ i, ∃ h, pair2 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (pair2 hC X S) := by
      rw [range_pair_eq_top_of_mem hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using hCoordExists
  obtain ⟨B, hBSpec⟩ := derivation_integral_off_finite hC X hlift
  set T := S ∪ B with hT
  set localCorrection : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with hDef12
  set g : Place5 Ω F → F := fun P => a P.uniformizer5 / X.D P.uniformizer5 - ∑ j, κ j • localCorrection P.R j with hg'
  have hCorrectionZero : ∀ P j, P ∉ S → localCorrection P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [localCorrection, hP]
  have hon : ∀ P j, P ∈ S → localCorrection P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [localCorrection, hP]
  have hDual : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.residue4 P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have hLocalQBound : ∀ P : Place5 Ω F, P.OrderAtLeast3 (-(2 * X.K P)) q := fun P => by
      have := (hC.spaceMono Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.residue4 P (g P * q) = X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5) -
        ∑ j, κ j * X.residue4 P (localCorrection P.R j * q) := fun P => by
      rw [← upperCompanionLinear_apply hC, ← upperCompanionLinear_apply hC]
      have : g P * q = q * a P.uniformizer5 / X.D P.uniformizer5 - ∑ j, κ j • (localCorrection P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [upperCompanionLinear_apply]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5) = derivationResidueSum X a q := by
      rw [derivationResidueSum, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra hNotMem79
      apply hP
      apply hC.basisSpec Ω F X P
      have h1 := P.bounded_mul67 hM (hLocalQBound P) (bounded_div_derivative_param hC X P (hBSpec P fun hb => hNotMem79 (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.bounded_mono232 (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.residue4 P (localCorrection P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [hCorrectionZero P j hP, zero_mul, ← upperCompanionLinear_apply hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, pair_apply_eq_sum]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← hKappaEqTheta]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, hfLocal, hfOutside⟩ := (hC.diffAux Ω F X (-X.K) T g).2 hDual
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : ExtendsDerivation d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, derivationResidueSum X a' q = derivationResidueSum X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := hIgnore.indexWitness L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.elimination4 L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, hThetaQuotientDerivCoords, hDegreeBound, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : Place5 Ω F, X.residue4 y (localCorrection y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← pair_apply_eq_sum hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra hPIn
      apply hP
      simp [hCorrectionZero P i hPIn, ← upperCompanionLinear_apply hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 y (y.order_uniformizer hC.valNeZero)
    have he : a' y.uniformizer5 / X.D y.uniformizer5 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, localCorrection, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.OrderAtLeast3 (X.K y) (a' y.uniformizer5 / X.D y.uniformizer5 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.bounded_neg7 hM (hfLocal y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have hyNotMemB : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.uniformizer5 / X.D y.uniformizer5 := by simp [g, hCorrectionZero y _ hyS]
      have hf := hfOutside y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.bounded_sub8 hM hC.dualSpan (bounded_div_derivative_param hC X y (hBSpec y hyNotMemB)) hf
  ·
    intro v hv
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := hModelCoordinateBounds (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← hKappaEqTheta] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
