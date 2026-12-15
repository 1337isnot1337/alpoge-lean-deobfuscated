/- Reading edition
Proves finite dimensionality over the coordinate field after adjoining a radical to a
hyperelliptic field and combines the supplied inputs for the genus two reduction.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

theorem mem_valuationSubring_of_pow_mem {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem finiteDimensional_radical_over_x {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have hPhiMem : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have hIotaX : ι x = φ := rfl
  have hIotaY : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, hPhiMem⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, hPhiMem⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← hIotaY, ← map_pow, hy, ← aeval_algHom_apply, hIotaX]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have hMemAdjoin : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, hIotaX, hIotaY] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have hAdjoinFinite := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, hPhiMem⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (hMemAdjoin f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have hAdjoinTop : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, hPhiMem⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (hMemAdjoin z))
    have hwMem : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 hwMem
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => hAdjoinTop z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem genus_two_reduction : SexticCoverPowerAndGenusFromInputs := by
  intro b exists_control_assignment auxStatement theta_matrix_congruence_shift coordinate_count_function κ K K' _ _ _ _ _ _ _ n t x y hCurveEq hn hnd hH
  have hSixNeZero : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : HasRiemannRochGenus κ K 2 := b.derivation2 κ K 2 (sexticFamily t) x y ((b.extensionData κ t hSixNeZero).1 ht) hH
  obtain ⟨⟨i, j, hijSpec, hoff⟩, q, ⟨s, hs⟩, hCharBoundZero, hCharBoundOne⟩ := coordinate_count_function κ K t x y hnd hH
  set f := quarticRationalFunction (algebraMap κ K t) x y with hf
  have hnPos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, hPointMapEq, hAuxProp, hInclusionSpec⟩ := hijSpec
    have hfNeZero : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have hHNeZero : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact hfNeZero (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have hOrderRel : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have hValJ2 := hOrderRel j
    have hiProp := hOrderRel i
    rw [hPointMapEq] at hValJ2
    rw [hif] at hiProp
    push_cast at hValJ2 hiProp
    set ordJ := (j h).order
    set ordI := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast hnPos
    have hdPos : (0 : ℤ) < d := by exact_mod_cast hd
    have hdLtCast : (d : ℤ) < n := by exact_mod_cast hdn
    have hMulNegFourD : (n : ℤ) * ordJ = -4 * d := by linarith
    have hMulFourD : (n : ℤ) * ordI = 4 * d := by linarith
    have hsum : ordI = -ordJ := by
      have : (n : ℤ) * (ordI + ordJ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : ordJ < 0 := by nlinarith
    have hgt : -4 < ordJ := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi hjAux2
      refine ⟨mem_valuationSubring_of_pow_mem P h (2 * n) (by omega) ?_,
        mem_valuationSubring_of_pow_mem P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (hAuxProp P hP hPi hjAux2) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (hInclusionSpec P hP hPi hjAux2) _
    have hPL := (b.place_properties κ K 2 i hK hi1).2
    have hjProperty : IsRegularAwayFromCenter j h := by
      intro P hP hjAux2
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi hjAux2).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h hjProperty
    have h3 : ordJ = -3 := by omega
    have hg : IsRegularAwayFromCenter j (f * h⁻¹) := by
      intro P hP hjAux2
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (hAuxProp P hP hPi hjAux2) (hPf P hP hPi hjAux2).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero hfNeZero (inv_ne_zero hHNeZero)))
          ((map_ne_zero i).2 hHNeZero)
        rw [← map_mul, inv_mul_cancel_right₀ hHNeZero, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero hfNeZero (inv_ne_zero hHNeZero)))
      ((map_ne_zero j).2 hHNeZero)
    rw [← map_mul, inv_mul_cancel_right₀ hHNeZero, hPointMapEq] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', hjPrime2, -, -⟩ := auxStatement κ K K' n f w q 1 hn hw one_ne_zero hCharBoundZero (by rw [hCharBoundOne, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [hjPrime2, hs]⟩
    have hfd := finiteDimensional_radical_over_x (sexticFamily t) x y f w n hnPos hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := exists_control_assignment κ K' (algebraMap K K' x) j' hfd hunif
    have he := theta_matrix_congruence_shift κ K K' 2 g' n 4 f w i j hCurveEq hn hK hijSpec hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end ArithmeticCore.MilnorWood2.Algebra3
