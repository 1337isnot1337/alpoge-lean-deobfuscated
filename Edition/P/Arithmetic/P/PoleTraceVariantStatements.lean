/- Reading edition
Defines traces of a derivation on pole-adapted bases and states several trace laws:
proportionality to 6n²−6n+1, stability when the pole set grows, behavior under derivation
scaling, and basis change. Derives these laws from structural hypotheses.
-/

import P.Arithmetic.S.SaturatedTraceCommutatorIdentity
import P.Arithmetic.T.TwistedDerivationsUnderBasisChange
import P.Arithmetic.T.TwistedCoefficientsAndAtlasCommonality
import P.Arithmetic.C.CommutatorSplitOfNodeDerivations

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

open Module Conjugation
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def IsPrincipalPartFamilyWithException (n : ℤ) (P : Place5 k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, differentialCoeff X n z P (negativeSucc i) (e j) = if i = j then 1 else 0)

def hasPoleTrace (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place5 k F)) (z : Place5 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, IsPrincipalPartFamilyWithException X n P (z P) (e P)) ∧ IsLocalTraceValue X n a D z N e q τ

variable [IsCurveFunctionField k F]

theorem localCoeff_monomial (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) (X : Frame k F) {P : Place5 k F} {z : F} (hz : P.order3 z = 1)
    (n i l : ℤ) : differentialCoeff X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [differentialCoeff, mul_div_assoc, div_self (zpow_ne_zero n (X.derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem exists_compatible_forms_one (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) : ∃ e, IsPrincipalPartFamilyWithException X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, differentialCoeff X 1 z P (negativeSucc i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.diffAux k F X X.K {P} fun _ => z ^ negativeSucc (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.liftBound2 k F q fun Q => by simpa using (mem_graded_piece_iff_order_bounds cl).1 hq Q
      have := localCoeff_monomial cl co X hz 1 (-1) (negativeSucc (j + 1))
      rw [if_neg (by rw [negativeSucc]; omega), differentialCoeff, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.basisData3 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, differentialCoeff X 1 z P l f = if l = negativeSucc (j + 1) then 1 else 0 := fun l hl => by
      have := (orderGe_iff_coeffs_vanish X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← coeffLinear_apply X co hz, map_sub, sub_eq_zero, coeffLinear_apply, coeffLinear_apply, localCoeff_monomial cl co X hz] at this
    refine ⟨f, (mem_graded_piece_iff_order_bounds cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (orderGe_iff_coeffs_vanish X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [negativeSucc]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [negativeSucc]; omega)]
      simp only [negativeSucc, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem principal_coeff_succ_eq_delta (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) {n : ℤ} {z : Place5 k F → F} (hz : ∀ P : Place5 k F, P.order3 (z P) = 1)
    {P : Place5 k F} {e : ℕ → F} (he : IsPrincipalPartFamilyWithException X n P (z P) e) (j : ℕ) (Q : Place5 k F) (i : ℕ) :
    differentialCoeff X n (z Q) Q (negativeSucc i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (orderGe_iff_coeffs_vanish X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (mem_graded_piece_iff_order_bounds cl).1 (he (j + 1)).1 Q) _
      (by rw [negativeSucc]; omega)

theorem exists_trace_of_parametrization (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) (la : DerivationLiftAxioms) (lo : DerivationPoleBounds) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (Place5 k F)} {z : Place5 k F → F} {N : ℕ} {e : Place5 k F → ℕ → F}
    {q : Fin r → F} (ha : ExtendsDerivation d a) (hp : DerivationLocalBound a D z N) (he : ∀ P ∈ D, IsPrincipalPartFamilyWithException X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, IsLocalTraceValue X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = weightedLieDerivative X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X 1 (z x) x (negativeSucc j) (weightedLieDerivative X 1 a (q i)) • e x j := fun i => by
    have hPlaceVal : ∀ P : Place5 k F, P.OrderAtLeast3 (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (mem_graded_piece_iff_order_bounds cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : Place5 k F) (c : Place5 k F → ℕ → k), P.OrderAtLeast3 (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.bounded_sum27 cl.dualSpan _ _ _ fun x hx => P.bounded_sum27 cl.dualSpan _ _ _ fun j _ => upper_tail_smul cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (mem_graded_piece_iff_order_bounds cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((mem_graded_piece_iff_order_bounds cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have hPC := (hp.1 P c).1
      have d0 := X.derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv P hPC
      have hEvalZero : differentialCoeff X 1 (z P) P (negativeSucc 0) (weightedLieDerivative X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, hAckBound, hIterAckLe, -, -, hGroundDominates, -⟩ := co k F X P _ hPC
        have h1 := (((lo k F X d _ (lift_add_vectorField (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ hPC).2.1
          (Or.inl (by simp [d0])) _).1 ((hGroundDominates 1 0 _).1 (hPlaceVal P))
        rw [differentialCoeff, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + scaledDerivation2 X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, hIterAckLe,
          (hAckBound _ _).1 h1 _ (by decide)]
        simp [negativeSucc]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.bounded_sub8 cl.existence3 cl.dualSpan ((orderGe_iff_coeffs_vanish X co hPC 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = negativeSucc i' := ⟨(-l - 1).toNat, by rw [negativeSucc]; omega⟩
      rw [← coeffLinear_apply X co hPC, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then differentialCoeff X 1 (z P) P (negativeSucc j) (weightedLieDerivative X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [hEvalZero], by simp [coeffLinear_apply, h]], Finset.sum_ite_eq, coeffLinear_apply]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (orderGe_iff_coeffs_vanish X co hPC 1 (-N) _).1 (P.bounded_mono232 (by omega)
          ((((lo k F X d a ha).2 P _ hPC).1 N (hp.1 P c).2 _ _ (hPlaceVal P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [negativeSucc]
        omega
    · refine P.bounded_sub8 cl.existence3 cl.dualSpan ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.order_uniformizer cl.valNeZero)).2.1 (hp.2 P c) _).2 1 (by simpa using hPlaceVal P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def TraceProportionalToWeight : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ f (D : Finset (Place5 k F)) z N, D.Nonempty →
  DerivationLocalBound (scaledDerivation2 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, IsBasisOf k q (X.R n 0) →
    hasPoleTrace X n (scaledDerivation2 X f) D z N q τ → τ = (mumfordCoeff n : k) * σ

def TraceStableUnderEnlargement : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place5 k F)) z z'
  (N N' : ℕ), ExtendsDerivation d a → DerivationLocalBound a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.order3 (z' P) = 1) →
    DerivationLocalBound a D' z' N' ∧ ∀ n (e e' : Place5 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', IsPrincipalPartFamilyWithException X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → IsLocalTraceValue X n a D z N e q τ →
        IsLocalTraceValue X n a D' z' N' e' q τ

def TraceChangeUnderScaledDerivation : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place5 k F)) z z' N N', ExtendsDerivation d a → ExtendsDerivation (u • d) a' → DerivationLocalBound a D z N → DerivationLocalBound a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', IsBasisOf k q (X.R n 0) →
      hasPoleTrace X n a D z N q τ → hasPoleTrace X n a' D' z' N' q τ' → τ' = u * τ + (mumfordCoeff n : k) * σ

def TraceBasisChangeFormula : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place5 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, ExtendsDerivation d a → (∀ P ∈ D, P.order3 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → hasPoleTrace X n a D z N q τ →
      hasPoleTrace X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open TranscendenceBasisChange in
theorem trace_basis_change_holds : FunctionFieldInputs → LaurentExpansionAxioms → DetLogDerivTrace → TraceBasisChangeFormula := by
  intro _ hC hSpec k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, hmSpec2, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at hmSpec2 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := exists_linear_map_eq_local_coeff hC X x (hz x hx) n (negativeSucc j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (coeff_negIndex_eq_zero_of_mem_R hC X x (hz x hx) n j (hq l))
      simp only [hL, twistedDeriv_sum_smul X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • weightedLieDerivative X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (hmSpec2 l)
    rw [hp, sum_smul_sum_smul_eq_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, twistedDeriv_sum_smul X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_smul_sum_smul_eq_mul g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, hSpec k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open AtlasCommon in
theorem trace_enlargement_holds : FunctionFieldInputs → LaurentExpansionAxioms → DerivationPoleBounds → TraceStableUnderEnlargement := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift hLiftAux hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.OrderAtLeast3 0 (a (z' P)) := by
    intro P hP hPProp
    have hp := P.order_uniformizer hL.valNeZero
    refine (((hO k F X d a hlift).2 P P.uniformizer5 hp).2.1 (hLiftAux.2 P hPProp) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => hLiftAux.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases hPProp : P ∈ D
    · rw [hz P hPProp]
      exact P.bounded_mono232 (by omega) (hLiftAux.1 P hPProp).2
    · exact P.bounded_mono232 (by omega) (hnew P hP hPProp)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.OrderAtLeast3 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      differentialCoeff X n (z' P) P l (weightedLieDerivative X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, hUpperTailIff, -, -, -, hShiftIff2, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases hPProp : P ∈ D
    · simp only [hPProp, ↓reduceIte] at hl
      exact coeff_eq_zero_of_orderGe X hUpperTailIff hShiftIff2 ((h1 N (by rw [hz P hPProp]; exact (hLiftAux.1 P hPProp).2) _ f hf).2 n) hl
    · simp only [hPProp, ↓reduceIte, Nat.cast_zero] at hl
      exact coeff_eq_zero_of_orderGe X hUpperTailIff hShiftIff2 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP hPProp) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      differentialCoeff X n (z' P) P (negativeSucc j) (weightedLieDerivative X n a (e' P j)) - P.laurentCoeff (z' P) 1 (a (z' P)) * ((negativeSucc j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨hFirstC, -, hshift, hconst, hUpperTailIff, -, -, -, hShiftIff2, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, weightedLieDerivative, negativeSucc, ← coeffLinear_apply X hC (hz' P hP)]
    have hreg := orderGe_sub_basis_monomial X (n := n) hFirstC hshift hconst hUpperTailIff hShiftIff2 hDz
      (e := fun l => if l = j then e' P j else z' P ^ negativeSucc l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, localCoeff_monomial hL hC X (hz' P hP), negativeSucc, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ negativeSucc j * X.D (z' P) ^ n) + z' P ^ negativeSucc j * X.D (z' P) ^ n := by ring
    rw [hsplit, AtlasCommon.twistedDeriv_add, differential_coeff_add X hFirstC, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (negativeSucc j) (negativeSucc j)]
    · simp
    · unfold negativeSucc
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place5 k F), P.OrderAtLeast3 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.spaceMono k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, hTauSpec⟩ := hτ
  unfold IsLocalTraceValue IsTraceDecomposition
  beta_reduce at hm1 hTauSpec ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, hTauSpec.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hNotMem73 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at hNotMem73; unfold negativeSucc; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold negativeSucc; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (e x j)) -
          x.laurentCoeff (z x) 1 (a (z x)) * ((negativeSucc j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (e' x j)) -
          x.laurentCoeff (z' x) 1 (a (z' x)) * ((negativeSucc j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (e' x j)) -
          x.laurentCoeff (z' x) 1 (a (z' x)) * ((negativeSucc j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hNotMem73 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using hNotMem73)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem trace_scaled_derivation_holds : FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → TraceStableUnderEnlargement → TraceProportionalToWeight → TraceChangeUnderScaledDerivation := by
  intro cl co la en hBase k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd hPairingNeZero
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.order3 (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, scaledDerivation2 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (good_approx_smul ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := hBase k F X f _ _ _ (hPairingNeZero.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', heMem, h'⟩ => ?_⟩
  have hDUnion : ∀ P ∈ D ∪ D', IsPrincipalPartFamilyWithException X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, heMem P (by simpa [c] using hP)]
  have hqMem : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, hmSpec⟩ := e1 n e _ r q τ (fun P h => if_pos h) hDUnion hqMem h
  obtain ⟨m', hmOne, hmRest⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) hDUnion hqMem h'
  have ap : ∀ g, scaledDerivation2 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, weightedLieDerivative X n (scaledDerivation2 X f) g = weightedLieDerivative X n a' g + (-u) • weightedLieDerivative X n a g := fun g => by
    simp only [weightedLieDerivative, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, differentialCoeff X n (if P ∈ D then z P else z' P) P i (weightedLieDerivative X n (scaledDerivation2 X f) g) = _ :=
    fun P hP i g => by rw [li, ← coeffLinear_apply X co (hz P hP), map_add, map_smul, coeffLinear_apply, coeffLinear_apply, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, hDUnion, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (hmOne i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [hmSpec, hmRest, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem trace_proportional_holds (fl : FiniteRankTraceAxioms) (hLaurentCoord : LaurentCoordinateAxioms) (cc : ChartFormsDifferByUnit) (wi : TauCommutatorFormula) :
    FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → LocalFormula → LaurentFrameRealization → TraceProportionalToWeight := by
  intro cl co la lin cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.charZero3
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place5 k F → F, (∀ P : Place5 k F, P.order3 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.uniformizer5 := by
    refine ⟨fun P => if P ∈ D then z P else P.uniformizer5, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.order_uniformizer cl.valNeZero
  let α : F → Place5 k F → ℤ → k := fun g P i => P.laurentCoeff (z' P) i (g * X.D (z' P))
  refine ⟨(cubicAlternatingPairing (α 1) (α (X.x * f)) + cubicAlternatingPairing (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT liftElem2 using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using LinearApproximation.split la X n f g
  have hAlphaZero : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : IsTraceDecomposition (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : Place5 k F × ℕ →₀ k, ∃ g, ∀ y : Place5 k F × ℕ, y.1 ∉ D.image id → Y.coordinateForm g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, mem_graded_piece_iff_order_bounds cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have hSingle : ∀ P e, IsPrincipalPartFamilyWithException X 1 P (z' P) e → ∀ j, Y.coordinateForm (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [Scheme2.polarPart_apply, hY, principal_coeff_succ_eq_delta X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := twelve_trace_eq_splice_sum fl hLaurentCoord cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show negativeSucc (-l - 1).toNat = l by rw [negativeSucc]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [negativeSucc]; omega),
      fun P j => (exists_compatible_forms_one X cl co (hz' P)).elim fun e he => ⟨_, hSingle P e he j⟩,
      fun x hx => hSingle x _ (hD x hx ▸ he x hx), ap'⟩ (liftElem2 f) (liftElem2 1) (liftElem2 X.x) (liftElem2 (X.x * f)) sp hAlphaZero ta
    rw [show mumfordCoeff 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := lin k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (liftElem2 f) (liftElem2 1) (liftElem2 X.x) (liftElem2 (X.x * f)) sp (fun P i hi => hAlphaZero P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (mem_graded_piece_iff_order_bounds cl).1 (he x hx j).1 P) _
        (by rw [negativeSucc]; omega)

end ArithmeticCore.ValuedFunctionFields.Assembly6
