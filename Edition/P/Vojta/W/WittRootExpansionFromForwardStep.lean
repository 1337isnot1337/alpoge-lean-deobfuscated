/- Reading edition
Combines a weight bound for evaluation at zeroth Witt coordinates with growth estimates to
derive the root expansion statement from the assumed root bound.
-/

module
public import P.Vojta.U.UniversalWittFrameRootAlgebraPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem eval_params_vars_mem_weight_at_most {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n) (c₀ : γ → PrimeFieldClosure p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evaluationHom2 (fun g => (C (c₀ g) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine mem_of_closure_induction
    (fun e : ℕ => {Q | Q ∈ weightAtMost p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weightAtMost p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PrimeFieldClosure p →+* CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) m]
    exact C_mem_weight_at_most _ le_rfl
  · have h := mul_mem_weightAtMost hQ hQ'
    change Q * Q' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact C_mem_weight_at_most _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := PeriodRepresentation.variable_mem_weight_at_most_coord_weight p (PrimeFieldClosure p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [coordWeight] using h

private theorem succ_pow_five_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le_iterate_of_le_self_map {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem root_expansion_bound_le_forward_step {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := succ_pow_five_le_growth hS.1
  have hmono := hS.1.1
  have hLeG : ∀ b, b ≤ G b := by
    intro b
    have hSuccPowLeFifth : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at hSuccPowLeFifth
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hGLeX : g ≤ X := le_trans (by omega) (hLeG (g + (2 * g + 1)))
  have hCTwoLeX : c₂ ≤ X := h₂.trans (hmono (by omega))
  have hProductLeSuccPowFive : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have hSuccSqLeFifth : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (hSuccSqLeFifth.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := hProductLeSuccPowFive.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := le_iterate_of_le_self_map hLeG 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem root_expansion_from_forward_step : SimpleRootToPowerBasisExpansion := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hC2, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hBSpec := hB.2.1
  have hWMem := hB.2.2.1
  have hElMem := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := root_expansion_bound_le_forward_step hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, basisLift, b₀, e₀, hLocal7⟩ := hC2
  by_cases hU : Nontrivial (UniversalRootRing 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hCoeffBound15 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := exists_specialization_of_is_point 𝓜 c hCoeffBound15
    exact absurd φ.domain_nontrivial hU
  obtain ⟨thetaLift, parameterSlot, hThetaPos, hTheta4⟩ := exists_witt_point_lifting_universal_root 𝓜 c hM hc
  set tU := universalWittVars 𝓜 c with hTU
  set cLift := liftedParams 𝓜 c with hcU
  set thetaZero := AdjoinRoot.root (localizedModelPolynomial 𝓜 c) with hθ₀
  set D := evaluationHom2 cLift tU 𝓜.dl with hDDef
  have hD : IsUnit D := hTheta4.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map (WittVector.constantCoeff (p := p) (R := UniversalRootRing 𝓜 c))
  set u : UniversalRootRing 𝓜 c := ↑hD0.unit⁻¹ with huEq
  have hUD : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (UniversalRootRing 𝓜 c) := fun o => o.elim (WittVector.teichmuller p thetaZero) tU with hx
  set y : Option (Option (Fin s)) → WittVector p (UniversalRootRing 𝓜 c) := fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hIntOne, hIntTwo, hsub⟩ := PeriodRepresentation.weighted_span_laws p (PrimeFieldClosure p) n _ (UniversalRootRing 𝓜 c) y
  have hTy' : ∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (tU l) := fun l =>
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y (some (some l))
  have hTeichZero : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p thetaZero) :=
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y (some none)
  have hTeichU2 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p u) :=
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y none
  have hThetaSpec2 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p thetaZero) := by
    rw [Nat.cast_one]; exact hTeichZero
  have huy : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hTeichU2
  have hCoeff3 : ∀ i, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (cLift i) := fun i => by
    have h := algebraMap_forward (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hTMul2 : ∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x 1 (tU l) := fun l =>
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n x (some l)
  have hcx : ∀ i, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x 1 (cLift i) := fun i => by
    have h := algebraMap_forward (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hInt5 : ∀ m : ℤ, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (m : WittVector p (UniversalRootRing 𝓜 c)) := fun m =>
    weighted_span_bound_mono2 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set mappedPoly := 𝓜.W.map (evaluationHom2 cLift tU) with hWAux
  have hMappedWDeg : mappedPoly.natDegree ≤ g := Polynomial.natDegree_map_le.trans hWMem.1
  have hCoeff5 : ∀ k, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ) (mappedPoly.coeff k) := fun k => by
    rw [hWAux, Polynomial.coeff_map]
    exact weighted_span_bound_mono2 (weight_eval_bounded y cLift tU hCoeff3 hTy' _ (hWMem.2 k).1) (by omega)
  have hMappedWEval : mappedPoly.eval thetaLift = 0 := by rw [hWAux, Polynomial.eval_map]; exact hTheta4.2.1
  have hPreserved : VanishesOnIdeal I cLift := vanishes_on_ideal_comp4 (WittVector.map (algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c))) hc
  obtain ⟨-, -, hValE⟩ := hLocal7 (WittVector p (UniversalRootRing 𝓜 c)) cLift tU thetaLift parameterSlot hPreserved hTheta4.1 hTheta4.2.1 hTheta4.2.2
  have hDerivativeCoeffInv : (parameterSlot e₀).coeff 0 * ((Polynomial.derivative mappedPoly).eval thetaLift).coeff 0 = 1 := by
    rw [hWAux, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (parameterSlot e₀ * evalCoeffPoly cLift tU thetaLift (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hValE, WittVector.one_coeff_zero]
  have hPolyEvalCoeff : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalCoeffPoly cLift tU thetaLift a').coeff 0 = (evalCoeffPoly cLift tU (WittVector.teichmuller p thetaZero) a').coeff 0 := by
    intro a'
    have e1 := map_eval_coeff_poly2 WittVector.constantCoeff cLift tU thetaLift a'
    have e2 := map_eval_coeff_poly2 WittVector.constantCoeff cLift tU (WittVector.teichmuller p thetaZero) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hThetaPos, WittVector.teichmuller_coeff_zero]
  have hCoeffZero7 : (parameterSlot e₀).coeff 0 =
      u * (evalCoeffPoly cLift tU (WittVector.teichmuller p thetaZero) (𝓜.el e₀)).coeff 0 := by
    rw [← hPolyEvalCoeff, ← hTheta4.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hUD, one_mul]
  have hWittApprox : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((parameterSlot e₀).coeff 0)) := by
    rw [hCoeffZero7, map_mul]
    have hz := weighted_span_bound_teichmuller_coeff_zero2 (weight_eval_of_bounded y cLift tU hCoeff3 hTy' (𝓜.el e₀) (hElMem e₀) hThetaSpec2)
    exact weighted_span_bound_mono2 (hIntTwo _ _ _ _ huy hz) (by omega)
  have hC1 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y c₁ thetaLift :=
    hR₁ p (PrimeFieldClosure p) _ (UniversalRootRing 𝓜 c) y mappedPoly thetaLift ((parameterSlot e₀).coeff 0) hMappedWDeg hCoeff5 hMappedWEval hDerivativeCoeffInv
      (by rw [hThetaPos]; exact weighted_span_bound_mono2 hThetaSpec2 (by omega)) hWittApprox
  set dInv : WittVector p (UniversalRootRing 𝓜 c) := ↑hD.unit⁻¹ with hTSq
  have hDMulInv : D * dInv = 1 := hD.mul_val_inv
  have hDInvCoeffZero : dInv.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hUD, ← WittVector.mul_coeff_zero, hDMulInv, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (UniversalRootRing 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hQDegLeOne : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hqCoeff2 : ∀ k, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (q.coeff k) := by
    intro k
    have hD2 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g D := weight_eval_bounded y cLift tU hCoeff3 hTy' _ hBSpec.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hD2
      · simpa using hInt5 0
    have hB' : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hInt5 1
      · simpa using hInt5 0
    exact (hIntOne g _ _ hA' (hIntOne g _ _ hB' hB').2).1
  have hQEvalDInv : q.eval dInv = 0 := by simp [hq, hDMulInv]
  have hUMulDerivativeCoeff : u * ((Polynomial.derivative q).eval dInv).coeff 0 = 1 := by
    simp [hq, mul_comm u, hUD]
  have hC2_2 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y c₂ dInv :=
    hR₂ p (PrimeFieldClosure p) _ (UniversalRootRing 𝓜 c) y q dInv u hQDegLeOne hqCoeff2 hQEvalDInv hUMulDerivativeCoeff
      (by rw [hDInvCoeffZero]; exact weighted_span_bound_mono2 huy hg1) (weighted_span_bound_mono2 huy hg1)
  have hvy : ∀ f, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (c₂ + (g + g * c₁) : ℕ) (parameterSlot f) := by
    intro f
    have e : parameterSlot f = dInv * evalCoeffPoly cLift tU thetaLift (𝓜.el f) := by
      rw [← hTheta4.2.2 f, ← mul_assoc, mul_comm dInv, hDMulInv, one_mul]
    rw [e]
    exact hIntTwo _ _ _ _ hC2_2 (weight_eval_of_bounded y cLift tU hCoeff3 hTy' (𝓜.el f) (hElMem f) hC1)
  have hPy : ev (PrimeFieldClosure p) _ parameterSlot P ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ parameterSlot _ g hvy ⟨P, hP, rfl⟩
  have hCoeff2 : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    weighted_span_bound_teichmuller_coeff_zero2 (weight_eval_bounded x cLift tU hcx hTMul2 _ hBSpec.1)
  have hClosed4 := PeriodRepresentation.clearInverseWeight_holds p (PrimeFieldClosure p) n (Option (Fin s)) (UniversalRootRing 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hUD hCoeff2 _ hPy
  set ω : Fin 𝓜.W.natDegree → CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) := fun k =>
    evaluationHom2 (fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hOmegaWeight : ∀ k, ω k ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 (eval_params_vars_mem_weight_at_most hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hWMem.2 k).1) hq'
  have hEvalConstCoeff : ∀ k : ℕ, ev (PrimeFieldClosure p) _ tU (evaluationHom2 (fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        evaluationHom2 (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, map_eval_params_vars4]
    have e1 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) tU : CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) →+* UniversalRootRing 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) = toUniversalRootRing2 𝓜 c ∘ residueParams c := by
      funext i; simp [residueParams, to_universal_root_ring_C]
    have e2 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) tU : CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) →+* UniversalRootRing 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) = toUniversalRootRing2 𝓜 c ∘ residueVars p s := by
      funext l
      simp [ev, tU, universalWittVars, residueVars]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : thetaZero ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PrimeFieldClosure p) _ tU (ω k) * thetaZero ^ (k : ℕ) := by
    have h0 := eval_coeff_poly_at_universal_root 𝓜 c
    rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hEvalConstCoeff]
    rw [← Finset.sum_range (fun k => evaluationHom2 (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s)
      (𝓜.W.coeff k) * thetaZero ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hAEq⟩ := exists_witt_relation ω hOmegaWeight hθ hClosed4
  refine ⟨A, fun j => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 (hA j) d hd).trans ?_, fun S _ _ T Θ v hCoeffBound15 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := char_p_of_residue_closure_hom3 (algebraMap (PrimeFieldClosure p) S)
  obtain ⟨φ, hφ, hComp8⟩ := exists_specialization_of_is_point 𝓜 c hCoeffBound15
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hSRel
  have hf : ∀ k, φ (algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c) k) = algebraMap (PrimeFieldClosure p) S k := fun k => by
    rw [← to_universal_root_ring_C, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cLift = cS := by
    funext g; ext j; simp [cLift, liftedParams, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ tU = T := by
    funext i; ext j; simp [tU, universalWittVars, WittVector.map_coeff, hφ]
  have hS2 := is_point_map3 𝓜 (WittVector.map φ) hTheta4
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ thetaLift = Θ := by
    refine witt_root_unique_of_unit_derivative2 (𝓜.W.map (evaluationHom2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hCoeffBound15.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hThetaPos, hComp8]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcSLe : VanishesOnIdeal I cS := vanishes_on_ideal_comp4 (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcSLe hCoeffBound15.1 hCoeffBound15.2.1 hCoeffBound15.2.2).1).map
        WittVector.constantCoeff
  have hMapEqV : (fun f => WittVector.map φ (parameterSlot f)) = v := by
    funext f
    apply hCoeffBound15.1.mul_left_cancel
    rw [hCoeffBound15.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (evaluationHom2 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, hDDef, map_eval_params_vars4, hP', hC]
  have key := congrArg φ hAEq
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hComp8, ← ev_map_algHom φ hf parameterSlot P, hMapEqV] at key
  simp only [← ev_map_algHom φ hf tU, show (fun l => WittVector.map φ (tU l)) = T from hC] at key
  exact key

end ArithmeticCore.V.FourPointHypotheses
