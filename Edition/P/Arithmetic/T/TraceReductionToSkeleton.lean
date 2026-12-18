/- Reading edition
Computes local coefficients of single-pole basis vectors and gives an affine trace formula
on skeleton families. Shows that traces reduce compatibly to the skeleton and that reduced
bases remain independent and spanning.
-/

import P.Arithmetic.P.PoleTraceVariantStatements
import P.Arithmetic.V.VariantStatementsForWeightedFamilies
import P.Arithmetic.D.DivisorPushforwardToNodalComponents
import P.Arithmetic.R.ResidueReductionCalculus
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

open Module Conjugation
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem localCoeff_single_pole_basis (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) {L : Type} [Field L] {S : NodalConfiguration L} {z : ∀ β : S.ComponentPlace, S.K β.1}
    (hz : ∀ β : S.ComponentPlace, β.2.order3 (z β) = 1) {β : S.ComponentPlace} {e : ℕ → S.K β.1} (he : IsPrincipalPartFamilyWithException (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.ComponentPlace) (i : ℕ) : reducedPolarCoeff S 1 z γ (negativeSucc i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [reducedPolarCoeff] using principal_coeff_succ_eq_delta (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [reducedPolarCoeff, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← coeffLinear_apply _ co (hz _),
      map_zero]

theorem mem_coefficient_space_of_component_sections (cl : FunctionFieldInputs) (transportEntropy2 : ModelProperties) {L : Type} [Field L] {S : NodalConfiguration L} {E : ∀ i, Divisor2 L (S.K i)}
    (hE : ∀ β ∈ S.nodeSupport2, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.gluedDifferentials 1 E := by
  obtain ⟨-, hSkel, ge, -⟩ := transportEntropy2.skel L S
  refine Submodule.subset_span ⟨fun i => graded_piece_mono _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, hSkel]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.nodeSupport2, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.OrderAtLeast3 1 (f γ.1 * S.gen γ) := γ.2.bounded_mono232 (by rw [hSkel, if_pos hγ, hE γ hγ]; omega)
        (γ.2.bounded_mul67 cl.existence3 ((mem_graded_piece_iff_order_bounds cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.val_eq_zero_iff cl (γ.2.bounded_mono232 zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.swap_mem_branches_iff.2 hβ), mul_zero]

theorem exists_trace_formula_family (fl : FiniteRankTraceAxioms) (hLaurentCoord : LaurentCoordinateAxioms) (cc : ChartFormsDifferByUnit) (wi : TauCommutatorFormula) (cl : FunctionFieldInputs) (transportEntropy2 : ModelProperties)
    (co : LaurentExpansionAxioms) (la : DerivationLiftAxioms) (hVertJac : LocalFormula) (hGenerators9 : ProductLaurentFrameRealization) (sg : ReducedGlobalDataExists) {L ι : Type} [Field L] (S : NodalConfiguration L)
    {f : ∀ i, S.K i} {π : ι → S.ComponentPlace} {D : Finset ι} {z : ∀ β : S.ComponentPlace, S.K β.1} {N : ℕ} (hD : IsSeparatingComponentCover S π D)
    (hp : ReducedPoleConditions S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      IsBasisOf L q (S.gluedDifferentials n 0) → ((∀ x ∈ D, IsReducedDualBasis S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        reducedPolarCoeff S 1 z β (negativeSucc i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → IsReducedTraceValue S n f π D z N e q τ →
      2 * τ = (mumfordCoeff n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.nodeSupport2, linearParameterCoeff S f z β := by
  have := (S.saturated_of_lift_base S.pos.some).charZero3
  let α : (∀ i, S.K i) → S.ComponentPlace → ℤ → L := fun g β i => β.2.laurentCoeff (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(cubicAlternatingPairing (α 1) (α (x * f)) + cubicAlternatingPairing (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := hGenerators9 L S n z fun β => (hp β).1
  choose T hT liftElem2 using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, reducedLieAction] using LinearApproximation.split la (S.X i) n (f i) (g i)
  have hBetaProp := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : IsTraceDecomposition (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [IsReducedTraceValue, IsTraceDecomposition, hY, hT, linearParameterCoeff, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, hGamma⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := hVertJac L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ hGamma (liftElem2 f) (liftElem2 1) (liftElem2 x) (liftElem2 (x * f)) sp
      (fun β i hi => hBetaProp β i (by convert hi)) ta
    simp only [linearParameterCoeff]
    push_cast at this ⊢
    linear_combination this / 6
  have hIndicator : ∀ β g (j : ℕ), (∀ γ i, reducedPolarCoeff S 1 z γ (negativeSucc i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.coordinateForm g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [Scheme2.polarPart_apply, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := twelve_trace_eq_splice_sum fl hLaurentCoord cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (mem_coefficient_space_of_component_sections cl transportEntropy2 (by simp) fun i =>
      (mem_graded_piece_iff_order_bounds cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show negativeSucc (-l - 1).toNat = l by rw [negativeSucc]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (exists_compatible_forms_one _ cl co (hp β).1).elim fun e he => ⟨_, hIndicator β _ j (localCoeff_single_pole_basis cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => hIndicator _ _ j (he x hx j), fun v => ?_⟩ (liftElem2 f) (liftElem2 1) (liftElem2 x) (liftElem2 (x * f)) sp
    (fun β i hi => hBetaProp β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show mumfordCoeff 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((mem_graded_piece_iff_order_bounds cl).1 ((((transportEntropy2.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (transportEntropy2.skel L S).2.1, negativeSucc]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.ComponentPlace) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem residue_eq_zero_of_single_pole (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {X : Frame k F} {x : Place5 k F} {z q : F} {m : ℤ} (hz : x.order3 z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    differentialCoeff X 1 z x (negativeSucc 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.normFull k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.basisSpec k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (mem_graded_piece_iff_order_bounds cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [differentialCoeff, zpow_one]

theorem exists_bounded_lifts_and_principal_parts (cl : FunctionFieldInputs) (transportEntropy2 : ModelProperties) (main_statement : Approximation3) (co : LaurentExpansionAxioms) (rc : ReductionOfLocalExpansion) (hPushLift : PushforwardSectionLift) :
    forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.nodeSupport2 →
      (∀ y ∈ S.gluedDifferentials 1 0, ∃ q ∈ X.R 1 0, gaussSupNorm X 1 b q ≤ 1 ∧ M.reduceQuotientByDerivPow X 1 q = y) ∧
      ∃ e, IsPrincipalPartFamilyWithException X 1 x (centeredParameter2 M x) e ∧ (∀ j i, M.differentialNorm X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        reducedPolarCoeff S 1 (reducedParameter M) β (negativeSucc i) (M.reduceQuotientByDerivPow X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨hFirst, -, -, -, -, hTraceBound5⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := hPushLift L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.gluedDifferentials 1 0 ≤ S.gluedDifferentials 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => graded_piece_mono _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, push_single, component_single_apply _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, hWitness, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (mem_graded_piece_iff_order_bounds cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (orderGe_iff_coeffs_vanish X co hFirst 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ negativeSucc 0 by rw [negativeSucc]; omega)).elim
          (fun h => (orderGe_iff_coeffs_vanish X co hFirst 1 _ q).1 ((mem_graded_piece_iff_order_bounds cl).1 hq P) l (by simpa [negativeSucc] using h))
          fun h => h ▸ residue_eq_zero_of_single_pole cl co hFirst hq
      · simpa [Finsupp.single_eq_of_ne c] using (mem_graded_piece_iff_order_bounds cl).1 hq P
    exact ⟨q, hq', (norm_le_iff_component_norms_le hM main_statement ht hg le_rfl hq' 1).2 hWitness, rfl⟩
  obtain ⟨y, hy⟩ := exists_compatible_forms_one (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := localCoeff_single_pole_basis cl co (z := reducedParameter M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.differentialNorm X 1 i q ≤ 1 ∧ M.reduceQuotientByDerivPow X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, differentialCoeff X 1 (centeredParameter2 M x) x (negativeSucc i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 e3 using ih
    obtain ⟨q, hq, hWitness, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [push_single]
      refine mem_coefficient_space_of_component_sections cl transportEntropy2 (fun β hβ => by rw [component_single_apply, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have hBound := fun i => hTraceBound5 1 q (hWitness _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (mem_graded_piece_iff_order_bounds cl).1 hq y) (negativeSucc i)
    simp only [hr, sp, true_and] at hBound
    have n1 : LocalCondition2 b.1 (differentialCoeff X 1 (centeredParameter2 M x) x (negativeSucc (j + 1)) q)⁻¹ (1 : L) := by
      simpa [LocalCondition2] using ValuationNearOne.inv_close_one b.1 (by simpa [LocalCondition2] using hBound (j + 1))
    have c0 : differentialCoeff X 1 (centeredParameter2 M x) x (negativeSucc (j + 1)) q ≠ 0 := fun h => by simp [LocalCondition2, h] at n1
    refine ⟨(differentialCoeff X 1 (centeredParameter2 M x) x (negativeSucc (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, differentialCoeff X 1 (centeredParameter2 M x) x (negativeSucc (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (graded_piece_mono X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := normalizedVal_sum_reduce hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using normalizedVal_smul_reduce hM (hBound (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := normalizedVal_sub_reduce hM (hWitness i) a1.1
      simpa [a2.2, a1.2, hr] using normalizedVal_smul_reduce hM n1 a2.1
    · rw [← coeffLinear_apply X co hFirst 1 (negativeSucc i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, coeffLinear_apply, e3 l (by simpa using hl)], coeffLinear_apply]
      rcases i with _ | i
      · simp [residue_eq_zero_of_single_pole cl co hFirst hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (orderGe_iff_coeffs_vanish X co hFirst 1 _ q).1 ((mem_graded_piece_iff_order_bounds cl).1 hq x) (negativeSucc (i + 1)) (by rw [Finsupp.single_eq_same, negativeSucc]; omega),
          mul_zero]
  choose e e1 e2 e3 using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e3 j)⟩]
  · rintro (_ | j) i
    exacts [by simp [GaussianRayAgreement.differentialNorm], (e2 j i).1]
  · rw [← sp, ← show M.reduceQuotientByDerivPow X 1 (e j) = _ from funext fun i => (e2 j i).2]

def TraceReductionCompatible : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place5 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    IsOrthonormal2 b (gaussSupNorm X n b) q → (∀ x ∈ D, IsPrincipalPartFamilyWithException X n x (centeredParameter2 M x) (e x) ∧ ∀ j i, M.differentialNorm X n i (e x j) ≤ 1) →
    IsLocalTraceValue X n a D (centeredParameter2 M) N e q τ → ∃ l, LocalCondition2 b τ l ∧
      IsReducedTraceValue S n (reducedVectorCoeff M a) M.sp D (reducedParameter M) N (fun x j => M.reduceQuotientByDerivPow X n (e x j)) (fun j => M.reduceQuotientByDerivPow X n (q j)) l

theorem trace_reduction_holds : FunctionFieldInputs → Approximation3 → LaurentExpansionAxioms → DerivationPoleBounds → ResidueAndSpecializationProperties → ReductionOfLocalExpansion → DerivationReductionCompatibility → IntegralReductionCompat → TraceReductionCompatible := by
  intro cl main_statement co lo hHeightInput8 rc hGatherAt reduceQuotientByDerivPow L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have hGatherSpec := fun i => (hGatherAt L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have hValLeOne16 : ∀ j i, M.differentialNorm X n i (q j) ≤ 1 := fun j => (norm_le_iff_component_norms_le hM main_statement ht hg hn (hq j) 1).1 ((orthonormal_unit_norm_and_coeff_le hon).1 j).le
  have hTraceBound5 : ∀ x ∈ D, ∀ h, (∀ i, M.differentialNorm X n i h ≤ 1) → (∀ y ∉ D, y.OrderAtLeast3 (-(n * X.K y)) h) → ∀ j,
      LocalCondition2 b.1 (differentialCoeff X n (centeredParameter2 M x) x j (weightedLieDerivative X n a h))
        (reducedPolarCoeff S n (reducedParameter M) (M.sp x) j (reducedLieAction S n (reducedVectorCoeff M a) (M.reduceQuotientByDerivPow X n h))) := fun x hx h hWitness hr j => by
    rw [← show M.reduceQuotientByDerivPow X n (weightedLieDerivative X n a h) = _ from funext fun i => (hGatherSpec i h (hWitness i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (hGatherSpec _ h (hWitness _)).1 (fun y hy e => ?_) j
    have hyNotMem4 : y ∉ D := fun hyNotMem4 => hy (hI.marks.1 hyNotMem4 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.order_uniformizer cl.valNeZero)).2.1 (hI.finite_poles2.2 y hyNotMem4) h).2 n (hr y hyNotMem4)
  have hTwistedBound := fun x hx j => hTraceBound5 x hx (q j) (hValLeOne16 j) fun y _ => by simpa using (mem_graded_piece_iff_order_bounds cl).1 (hq j) y
  have tail := fun j i => normalizedVal_sum_reduce hM (n := n) (i := i) D fun x hx => normalizedVal_sum_reduce hM (Finset.range N) fun l _ =>
    normalizedVal_smul_reduce hM (hTwistedBound x hx j (negativeSucc l)) ((he x hx).2 l i)
  have hLocalCond : ∀ j j', ∃ l : L, LocalCondition2 b.1 (m j j') l := fun j j' => by
    refine ((hHeightInput8 L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_unit_norm_and_coeff_le hon).2 (m j) j').trans ?_)
    rw [norm_le_iff_component_norms_le hM main_statement ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (normalizedVal_sub_reduce hM (hGatherSpec i _ (hValLeOne16 j i)).1 (tail j i).1).1
  choose m' hm' using hLocalCond
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (reduces_to_sum _ fun j _ => hm' j j).add (reduces_to_sum _ fun x hx => reduces_to_sum _ fun j _ =>
      (hTraceBound5 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).sub2
        (((reduceQuotientByDerivPow L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (reduces_to_intCast _)))
    have hyNeX : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne hyNeX] using (mem_graded_piece_iff_order_bounds cl).1 ((he x hx).1 j).1 y
  · have hd := normalizedVal_sum_reduce hM (n := n) (i := i) Finset.univ fun l _ => normalizedVal_smul_reduce hM (hm' j l) (hValLeOne16 l i)
    have := (normalizedVal_add_reduce hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (hGatherSpec i _ (hValLeOne16 j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem reduced_basis_independent (main_statement : Approximation3) (hHeightInput8 : ResidueAndSpecializationProperties) : forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.gluedDifferentials n 0, ∃ q ∈ X.R n 0, gaussSupNorm X n b q ≤ 1 ∧ M.reduceQuotientByDerivPow X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → IsOrthonormal2 b (gaussSupNorm X n b) q →
      IsBasisOf L (fun j => M.reduceQuotientByDerivPow X n (q j)) (S.gluedDifferentials n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have hqMem : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have hValLeOne16 : ∀ j i, M.differentialNorm X n i (q j) ≤ 1 := fun j =>
    (norm_le_iff_component_norms_le hM main_statement ht hg (by omega) (hqMem j) 1).1 ((orthonormal_unit_norm_and_coeff_le hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, LocalCondition2 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    normalizedVal_sum_reduce hM (n := n) (i := i) Finset.univ fun j _ => normalizedVal_smul_reduce hM (h j) (hValLeOne16 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (approx_self (b := b) (l j)).unique2 ?_
    rw [LocalCondition2, map_zero, sub_zero]
    refine ((orthonormal_unit_norm_and_coeff_le hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(main_statement L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hqMem l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => approx_self _) i
    exact (hM.regularMem i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [push_zero] using ((main_statement L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (hqMem j) (hValLeOne16 j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((hHeightInput8 L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_unit_norm_and_coeff_le hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end ArithmeticCore.ValuedFunctionFields.Assembly6
