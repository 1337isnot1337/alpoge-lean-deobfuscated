/- Reading edition
Combines Witt representation reduction, local value estimates and bounded certificates to
transfer rational bounds to schemes with explicit size parameters.
-/

module
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds
public import P.Arithmetic.R.RingFiltrationsAndPolynomialBounds
public import P.Arithmetic.W.WittCertificatesWithCommonDenominators
public import P.Arithmetic.I.IntegerPolynomialSpecializationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.Sized2
open coreReductionFromLocalInputs AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core

theorem scheme_bound_of_witt_reduction (hWittTransfer : universalWittCertificateTransfer) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) {δ n growthBound5 integerShift k extraDeg extraBound k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (hWDeg3 : 𝒜.W.natDegree ≤ δ)
    (hAux32 : ∀ f i, (𝒜.secondaryRate f i).natDegree ≤ δ) (hMono34 : wittRepresentationReduction δ n growthBound5)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ}
    (hAuxPoly : ∀ f, LocalCertificate (universalFrameScheme 𝒜 δ f) (growthBound5 * integerShift) (k2 growthBound5 integerShift k) (D' f) (N f) (b' f))
    (hF : ∀ g, finitePlaceAuxiliaryValues 𝒜 δ k (growthBound5 * integerShift) (N (some g)) g (D' (some g)) (b' (some g)) extraDeg)
    (hI : archimedeanAuxiliaryValues 𝒜 δ k (N none) (D' none) (b' none) extraBound) (hk' : 2 * k + 2 * k2 growthBound5 integerShift k + 2 + extraDeg + extraBound ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * integerLogHeight (c g) ≤ J) → SmallHeight k' Q' J (evalParameters c X (scaledDenominator D' N)) ∧
      (∀ f w, SmallHeight k' Q' J (evalParameters c X (scaledBlockCoefficients D' N M b' f w))) ∧ ∀ w, SmallHeight k' Q' J (evalParameters c X (scaledBaseCoefficients D' N M w)))
    (hTower13 : rationalPointCriterion σ (ExtendedVariableIndex ν ζ φ δ) (CombinedCoefficientIndex σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * extraBound + 1 ≤ J₀)
    (hQ : 2 * Q' * extraBound + 1 ≤ Q) : Height4.schemeTranslationBoundAt 𝒜 δ n (δ * (δ + 1) ^ 4 * (growthBound5 + 1)) integerShift k κ m J₀ Q := by
  classical
  let polyOf : Option (Option φ) → CombinedCoefficientIndex σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ := fun o =>
    o.elim (scaledBlockCoefficients D' N M b' none) fun o' => o'.elim (scaledBaseCoefficients D' N M) fun g => scaledBlockCoefficients D' N M b' (some g)
  let weightOf : Option (Option φ) → ExtendedVariableIndex ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t hEntrywise hIndexJ hc hThetaType hProd hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ hGalois hWs hFamilySplits hComparisonStep hbv hPs hProdEq hFilterSpec hyv hValNe
    hTrace4 hScaledEq2
  replace hS := hS J c hIndexJ hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans hIndexJ
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = qBound3 at hc hyv hValNe hQ'
  have hJ0Nonneg : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have hQRowNonneg : (0 : ℝ) ≤ Q' * extraBound := by positivity
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hQLower : 1 ≤ qBound3 := by linarith
  have hQPos : 0 < qBound3 := by linarith
  have hCoeffBound : ∀ g, integerLogHeight (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) hQLower) (hc g)
  have hData : SpecializationBounds 𝒜 δ k J c t L ϑ := ⟨⟨hWDeg3, hAux32⟩, ⟨hJ1, hCoeffBound, hProd⟩, ⟨hThetaType, hD0, hsep⟩, ⟨hGalois, hWs, hFamilySplits, hComparisonStep⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w hData
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      hProdEq) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact hFilterSpec q hq')
  choose sample3 hHeightLe54 hNeBot3 hValBound30 hInside using hY
  set h := J / qBound3 with hh
  have hHNonneg : 0 ≤ h := div_nonneg hJNonneg hQPos.le
  obtain ⟨chainIndex, hAuxDeg, hAuxNonzero, hAuxSpec, hAuxBound⟩ := hI J c t L ϑ τ h hData hHNonneg (fun i => le_exp_of_mul_log_max_le hQPos (hyv i))
    (fun i => le_exp_of_mul_log_max_le hQPos (hValNe i))
  let t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim chainIndex sample3 s.2))
  have htComp : t' ∘ to_combined_input = t := by funext l; rcases l with l | l <;> rfl
  have hBranchNe : ∀ f, evalParameters c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (hAuxBound t' htComp fun _ => rfl).1
    | some g => exact (hInside g t' htComp fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : evalParameters c t' (scaledDenominator D' N) ≠ 0 := by
    rw [eval_common_denominator3, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (hBranchNe f)
  have hWDegPos : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at hComparisonStep
      simp [evalConstraintExpr] at hComparisonStep
    · exact h0
  have hkLe : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine hTower13 J t' (evalParameters c X (scaledDenominator D' N)) (fun o w => evalParameters c X (polyOf o w)) weightOf
    (fun q => if q ∈ Ps then some (cls q) else none) hEntrywise ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (hProd (.inl l)).trans (mul_le_mul_of_nonneg_right hkLe hJNonneg)
    · exact (hProd (.inr l)).trans (mul_le_mul_of_nonneg_right hkLe hJNonneg)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (hAuxDeg v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : extraBound ≤ k')) hJNonneg)
    · exact (hHeightLe54 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : extraDeg ≤ k')) hJNonneg)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [aeval_eval_parameters]
    exact hden
  · rintro (_ | _ | g)
    · exact hAuxNonzero
    · exact one_ne_zero
    · exact hNeBot3 g
  · intro q w'
    rw [aeval_eval_parameters, aeval_eval_parameters]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBlockCoefficients D' N M b' (some (cls q)) (.inl s)) / evalParameters c t' (scaledDenominator D' N))
        rw [eval_coordinate_numerator_div D' N M b' c t' hu hBranchNe]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hInside (cls q) t' htComp fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (evalParameters c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (evalParameters c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBaseCoefficients D' N M (.inr (.inl l))) / _)
        rw [eval_base_numerator_div D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBaseCoefficients D' N M (.inr (.inr ()))) / _)
        rw [eval_unit_numerator_div D' N M c t' hu hden]
        simp
  · have hTwoQLe : 2 * ((Q' : ℝ) * extraBound) ≤ qBound3 := by linarith
    have e2 : h * qBound3 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (extraBound * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left hTwoQLe hHNonneg]
    intro w'
    rw [aeval_eval_parameters, aeval_eval_parameters]
    have hbound : |((evalParameters c t' (polyOf none w') / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ Real.exp (extraBound * (h + 1)) := by
      rcases w' with s | l
      · show |((evalParameters c t' (scaledBlockCoefficients D' N M b' none (.inl   s)) / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ _
        rw [eval_coordinate_numerator_div D' N M b' c t' hu hBranchNe]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hAuxBound t' htComp fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((evalParameters c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((evalParameters c t' (polyOf none w')      / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ Real.exp (extraBound * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((evalParameters c t'          (polyOf none w') / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)|)
        ≤ Q' * (extraBound * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (extraBound * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (weightOf (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (sample3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have hPsBound : ∀ q ∈ Ps, (normalizedValue2 (w q) q (𝒜.normalizedBe c t ϑ (cls q)) - 1 -
        if 𝒜.isActive2 (cls q) then ((δ * (δ + 1) ^ 4 * (growthBound5 + 1) : ℕ) : ℝ) * (integerShift + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (sample3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := hValBound30 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (conditionalDegreeBound δ (𝒜.isActive2 (cls q)) : ℝ) * (((growthBound5 * integerShift : ℕ) : ℝ) + 1) ≤
          if 𝒜.isActive2 (cls q) then ((δ * (δ + 1) ^ 4 * (growthBound5 + 1) : ℕ) : ℝ) * (integerShift + 1) else 0 := by
        unfold conditionalDegreeBound
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ growthBound5 := Nat.cast_nonneg _
          have hKappaNonneg : (0 : ℝ) ≤ integerShift := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd hKappaNonneg]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum hPsBound
    have hNormPos : 0 < ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have hAbsPos : 0 < |(chainIndex (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast hAuxNonzero)
    have hLogAbsLe : Real.log |(chainIndex (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero hNormPos.ne']
      exact Real.log_le_log hAbsPos hAuxSpec
    have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
    have hTwoKLe : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have hTwoKLeJ : 2 * (k : ℝ) ≤ J := by linarith
    have hDivLe : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left hJNonneg (by positivity) hTwoKLe
    have hHalfEq : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((chainIndex (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right hkLe hJNonneg)
  · intro p _ hp hpM
    obtain ⟨Q₀, R, hQNonneg, hQCondition, hR⟩ := hScaledEq2 p (by omega) hpM
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω] [CharP Ω p]
        (x : CoordinateFamily p (σ ⊕ ExtendedVariableIndex ν ζ φ δ) Ω) (r : CoordinateFamily p (Fin (M f)) Ω), (evalParameters c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, evalParameters c x (D' f) ^ N f * r a = evalParameters c x (b' f a)) →
        ∃ R' ∈ weightAtMost p (fun _ : Fin (M f) => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 ((2 * k2 growthBound5 integerShift k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (auxiliaryVariable f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hMono34 γ σ ν η ζ φ 𝒜 integerShift k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn hWDegPos (fun i => hAux32 _ i) (hAuxPoly f) hThetaType (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * k2 growthBound5 integerShift k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k2 growthBound5 integerShift k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have hExistsR : ∀ o : Option (Option φ), ∃ R' ∈ weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ),
        wittCertificateIdentity p n (evalParameters c X (scaledDenominator D' N)) (fun w => evalParameters c X (polyOf o w)) (weightOf o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := exists_rescaled_witt_certificate D' N M b' c hWittTransfer n hn none Q₀ _ (hprime none)
        exact ⟨R', mem_weight_at_most_of_le31 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_identity_witt_certificate D' N M c hWittTransfer n hn Q₀ k hQCondition
        exact ⟨R', mem_weight_at_most_of_le31 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_rescaled_witt_certificate D' N M b' c hWittTransfer n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', mem_weight_at_most_of_le31 hK1 h1, h2⟩
    choose hQ0Spec hWeightSpec4 using hExistsR
    exact ⟨Q₀, hQ0Spec, hQNonneg, mem_weight_at_most_of_le31 hkLe hQCondition, hWeightSpec4⟩

theorem polynomial_bound_specialize_int {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : Height4.Bounded2 s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (hIndexJ : T ≤ J)
    (hc : ∀ x, T * integerLogHeight (c x) ≤ J) : SmallHeight s Q J (evalParameters c X F) := by
  refine ⟨(total_degree_specialize_le3 c F).trans hF.1, fun a => ?_⟩
  have hLogNonneg : ∀ x, 0 ≤ integerLogHeight (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, integerLogHeight (c x) := Finset.sum_nonneg fun x _ => hLogNonneg x
  have h₁ : integerLogHeight ((evalParameters c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, integerLogHeight (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((abs_coeff_specialize_le c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, integerLogHeight, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have hJNonneg2 : 0 ≤ J := (Nat.cast_nonneg T).trans hIndexJ
  have h₂ : T * ∑ x, integerLogHeight (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) hJNonneg2
  have h₃ : 2 * Q * s * ∑ x, integerLogHeight (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem bounded_X {ι : Type} (v : ι) : Height4.Bounded2 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (PolyNorms.coeff_l1_norm_monomial _ _).trans_le (by norm_num)⟩

theorem bounded_rename_of_le {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : Height4.Bounded2 g P) :
    Height4.Bounded2 G (rename f P) := by
  refine (intMvPolynomialFiltration ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (PolyNorms.coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, PolyNorms.coeff_l1_norm_monomial]

theorem universal_frame_scheme_bounded {γ σ ν η ζ φ : Type} {𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : Height4.schemeDataBounded g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (universalFrameScheme 𝒜 δ f).Bounded2 G := by
  obtain ⟨h1, h2, h3, h4, h5, hUniform, h7⟩ := h
  have up : ∀ {q}, Height4.BoundedCoeffPoly g q → Height4.BoundedCoeffPoly G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (to_combined_input (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact bounded_rename_of_le _ (by omega) (hq.2 k)⟩
  have var : ∀ v, Height4.Bounded2 G (X v : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) := fun v =>
    (intMvPolynomialFiltration _).mono (bounded_X v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ),
      Height4.BoundedCoeffPoly G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (intMvPolynomialFiltration _).mono ((intMvPolynomialFiltration _).val_sum_le_log_card (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [bounded_X _, (intMvPolynomialFiltration _).topPath 1]⟩
  exact ⟨⟨bounded_rename_of_le _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (hUniform _ i), up (h7 _ i), new _, new _⟩⟩

variable (growthBound5 : ℕ → ℕ → ℕ) (extraDeg extraBound ce : ℕ → ℕ)

def schemeTransferCost (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (growthBound5 δ n + 1)
def frameSchemeInputSize (g : ℕ) : ℕ := growthBound5 g g * g + k2 (growthBound5 g g) g g + g + 1
def certificateSpecializationSize (g : ℕ) : ℕ :=
  (g + 1) * ((ce (frameSchemeInputSize growthBound5 g) + 1) * ce (frameSchemeInputSize growthBound5 g)) + 2 * ce (frameSchemeInputSize growthBound5 g) + 2
def combinedLocalInputSize (g : ℕ) : ℕ :=
  2 * frameSchemeInputSize growthBound5 g + extraDeg (frameSchemeInputSize growthBound5 g) + extraBound (frameSchemeInputSize growthBound5 g) + certificateSpecializationSize growthBound5 ce g
def explicitSizeBound (g : ℕ) : ℕ :=
  2 * combinedLocalInputSize growthBound5 extraDeg extraBound ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (frameSchemeInputSize growthBound5 g) + 6 * g + 4

variable {growthBound5 extraDeg extraBound ce}

theorem rational_to_scheme_transfer (hWittTransfer : universalWittCertificateTransfer) (hP : ∀ δ n, wittRepresentationReduction δ n (growthBound5 δ n)) (hMono34 : ∀ δ n g, δ ≤ g → n ≤ g → growthBound5 δ n ≤ growthBound5 g g)
    (hF : uniformFinitePlaceValues extraDeg) (hI : uniformArchimedeanValues extraBound) (hC : CertificateFamily ce) :
    Height4.rationalToSchemeTransfer (schemeTransferCost growthBound5) (explicitSizeBound growthBound5 extraDeg extraBound ce) := by
  classical
  intro ackBound dyadicThreshold hPAux3 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 integerShift k g m hn hk hWDeg3 hAux32 hg hA
  have c1 := hMono34 δ n g (by omega) (by omega)
  have c2 : growthBound5 δ n * integerShift ≤ growthBound5 g g * g := Nat.mul_le_mul c1 (by omega)
  have hOffsetMono : k2 (growthBound5 δ n) integerShift k ≤ k2 (growthBound5 g g) g g := by
    unfold k2
    gcongr <;> omega
  simp only [Height4.rescaledThreshold, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = explicitSizeBound growthBound5 extraDeg extraBound ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = combinedLocalInputSize growthBound5 extraDeg extraBound ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = certificateSpecializationSize growthBound5 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = frameSchemeInputSize growthBound5 g := ⟨_, rfl⟩
  rw [← hS]
  rw [explicitSizeBound, ← hK, ← hG] at hS
  rw [combinedLocalInputSize, ← hs, ← hG] at hK
  rw [certificateSpecializationSize, ← hG] at hs
  rw [frameSchemeInputSize] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, Height4.BoundedCoeffPoly g q → Height4.BoundedCoeffPoly G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (intMvPolynomialFiltration _).mono (h.2 i) (by omega)⟩
  have hA' : Height4.schemeDataBounded G 𝒜 := ⟨(intMvPolynomialFiltration _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' hAuxPoly hM hN hD hb using fun f : Option φ => hC _ η ζ (universalFrameScheme 𝒜 δ f) (growthBound5 δ n * integerShift) (k2 (growthBound5 δ n) integerShift k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (universal_frame_scheme_bounded hA (by omega) (by omega) f)
  have hCardOption : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have hFactorLe : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have hTower13 := hPAux3 σ (ExtendedVariableIndex ν ζ φ δ) (CombinedCoefficientIndex σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ hCardOption)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize dyadicThreshold S m = T at hTower13 ⊢
  have t1 : T * (2 * extraBound G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < k2 (growthBound5 δ n) integerShift k := Nat.succ_pos _
  refine scheme_bound_of_witt_reduction hWittTransfer 𝒜 hn hk hWDeg3 hAux32 (hP δ n) hAuxPoly
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (hAuxPoly _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (hAuxPoly _)) (by omega) (fun J c hIndexJ hc => ?_) hTower13
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have hBranchBound : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ}, (intMvPolynomialFiltration _).F a F → a ≤ K → SmallHeight K T J (evalParameters c X F) :=
    fun h ha => polynomial_bound_specialize_int ((intMvPolynomialFiltration _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) hIndexJ hc
  have prod : ∀ t : Finset (Option φ), (intMvPolynomialFiltration _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (intMvPolynomialFiltration _).abelianProd _ _ ((Finset.card_le_univ t).trans hCardOption) fun f _ =>
      (intMvPolynomialFiltration _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (intMvPolynomialFiltration _).mul (bounded_X scaleVariable) (prod Finset.univ)
  refine ⟨hBranchBound den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [scaledBlockCoefficients, Sum.elim_inl]
      split_ifs
      · exact hBranchBound ((intMvPolynomialFiltration _).mul ((intMvPolynomialFiltration _).mul ((intMvPolynomialFiltration _).mul (bounded_X _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact hBranchBound ((intMvPolynomialFiltration _).topPath 0) K.zero_le
    · exact hBranchBound ((intMvPolynomialFiltration _).topPath 0) K.zero_le
  · rintro (w | w | w)
    exacts [hBranchBound ((intMvPolynomialFiltration _).topPath 0) K.zero_le, hBranchBound ((intMvPolynomialFiltration _).mul den (bounded_X _)) (by omega),
      hBranchBound (prod _) (by omega)]

end ArithmeticCore.UniformSelection.Loc.Sized2
