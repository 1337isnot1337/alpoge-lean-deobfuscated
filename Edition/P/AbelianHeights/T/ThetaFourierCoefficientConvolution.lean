/- Reading edition
Shows that the level M Fourier coefficient of a product of two admissibly expanded forms
equals a finite convolution over admissible frequency splittings, using trace bounds on
admissible frequencies and multiplicativity of theta terms.
-/

module
public import P.AbelianHeights.S.SiegelFourierCoefficientRecovery
public import P.AbelianHeights.F.FourierCoefficientVanishing
public import P.AbelianHeights.F.FourierExpansionProductClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex

variable {g M : ℕ}

private theorem abs_frequency_entry_le_trace {m : SymmetricIndex g → ℤ} (hm : isAdmissibleFrequency m) (p : SymmetricIndex g) :
    |m p| ≤ frequencyTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagonalSymmetricIndex j) := fun j => by
    have h := hm (diagonalSymmetricIndex j)
    change 2 * |m (diagonalSymmetricIndex j)| ≤ m (diagonalSymmetricIndex j) + m (diagonalSymmetricIndex j) at h
    linarith [abs_nonneg (m (diagonalSymmetricIndex j)), le_abs_self (m (diagonalSymmetricIndex j))]
  have hle : ∀ j, m (diagonalSymmetricIndex j) ≤ frequencyTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonalSymmetricIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem frequency_trace_add (m m' : SymmetricIndex g → ℤ) :
    frequencyTrace (m + m') = frequencyTrace m + frequencyTrace m' := by
  simp [frequencyTrace, Finset.sum_add_distrib]

private theorem fourier_term_add_eq_mul (d d' : ℕ) (m m' : SymmetricIndex g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    homogeneousFourierTerm M (d + d') (m + m') x = homogeneousFourierTerm M d m x * homogeneousFourierTerm M d' m' x := by
  simp only [homogeneousFourierTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem fourierCoeff_mul_eq_convolution (hM : 0 < M) {F G : SiegelChartAlgebra g} {d d' : ℕ} (hF : hasAdmissibleFourierExpansion ⊤ M F)
    (hG : hasAdmissibleFourierExpansion ⊤ M G) (hFHom : isHomogeneousInScale d F) (hGHom : isHomogeneousInScale d' G) (m : SymmetricIndex g → ℤ)
    (s : Finset (SymmetricIndex g → ℤ))
    (hs : ∀ m₁, isAdmissibleFrequency m₁ → isAdmissibleFrequency (m - m₁) → m₁ ∈ s) :
    fourierCoeffFunctional M (d + d') m (F * G) = ∑ m₁ ∈ s, fourierCoeffFunctional M d m₁ F * fourierCoeffFunctional M d' (m - m₁) G := by
  let T : Set ((ℕ × (SymmetricIndex g → ℤ)) × (ℕ × (SymmetricIndex g → ℤ))) :=
    {p | isAdmissibleFrequency p.1.2 ∧ isAdmissibleFrequency p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ frequencyTrace (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have hFiniteSet := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : SymmetricIndex g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((hFiniteSet.prod hFiniteSet).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := frequency_trace_nonneg h₁
    have t₂ := frequency_trace_nonneg h₂
    rw [frequency_trace_add] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((abs_frequency_entry_le_trace h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((abs_frequency_entry_le_trace h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : siegelChartOpen g,
      HasSum (fun i : T => fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * fourierCoeffFunctional M i.1.2.1 i.1.2.2 G *
        homogeneousFourierTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * fourierCoeffFunctional M i.1.2.1 i.1.2.2 G *
        homogeneousFourierTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨hFAtX, hFn⟩ := hF.has_sum_fourier_coeff_expansion hM x
    obtain ⟨hGAtX, hGStep⟩ := hG.has_sum_fourier_coeff_expansion hM x
    let fF : ℕ × (SymmetricIndex g → ℤ) → ℂ := fun q => fourierCoeffFunctional M q.1 q.2 F * homogeneousFourierTerm M q.1 q.2 x.1
    let fG : ℕ × (SymmetricIndex g → ℤ) → ℂ := fun q => fourierCoeffFunctional M q.1 q.2 G * homogeneousFourierTerm M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (SymmetricIndex g → ℤ)) × (ℕ × (SymmetricIndex g → ℤ)) => fF p.1 * fG p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := fF) (g := fG) hFAtX hGAtX (summable_mul_of_summable_norm (f := fF) (g := fG) hFn hGStep)
    have hnorm : Summable fun p : (ℕ × (SymmetricIndex g → ℤ)) × (ℕ × (SymmetricIndex g → ℤ)) => ‖fF p.1 * fG p.2‖ :=
      Summable.mul_norm (f := fF) (g := fG) hFn hGStep
    have hsupp : Function.support
        (fun p : (ℕ × (SymmetricIndex g → ℤ)) × (ℕ × (SymmetricIndex g → ℤ)) => fF p.1 * fG p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change fourierCoeffFunctional M p.1.1 p.1.2 F * homogeneousFourierTerm M p.1.1 p.1.2 x.1 * fG p.2 = 0
        rw [hF.fourier_coeff_eq_zero_of_inadmissible hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change fF p.1 * (fourierCoeffFunctional M p.2.1 p.2.2 G * homogeneousFourierTerm M p.2.1 p.2.2 x.1) = 0
        rw [hG.fourier_coeff_eq_zero_of_inadmissible hM _ h, zero_mul, mul_zero]
    have hTermEq : ∀ i : T, fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * fourierCoeffFunctional M i.1.2.1 i.1.2.2 G *
        homogeneousFourierTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = fF i.1.1 * fG i.1.2 := by
      intro i
      simp only [fF, fG]
      rw [fourier_term_add_eq_mul]
      ring
    have hMulApply : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [hTermEq, hMulApply]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [fourier_coeff_eq_tsum_matching (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (SymmetricIndex g → ℤ)) × (ℕ × (SymmetricIndex g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      fourierCoeffFunctional M p.1.1 p.1.2 F * fourierCoeffFunctional M p.2.1 p.2.2 G else 0
  have hSupportSubset2 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.fourier_coeff_eq_zero_of_inadmissible hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.fourier_coeff_eq_zero_of_inadmissible hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : isAdmissibleFrequency m₁
          · by_cases a₂ : isAdmissibleFrequency m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.fourier_coeff_eq_zero_of_inadmissible hM _ a₂, mul_zero]
          · rw [hF.fourier_coeff_eq_zero_of_inadmissible hM _ a₁, zero_mul]
        · rw [fourier_coeff_eq_zero_of_other_degree hM hG hGHom h₂, mul_zero]
      · rw [fourier_coeff_eq_zero_of_other_degree hM hF hFHom h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          fourierCoeffFunctional M i.1.1.1 i.1.1.2 F * fourierCoeffFunctional M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset hSupportSubset2
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
