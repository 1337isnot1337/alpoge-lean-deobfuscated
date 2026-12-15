/- Reading edition
Combines upper and lower dimension estimates to identify the degree of the reduced pole
divisor with the field extension degree and establish the reduction bound.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace reduced_pole_divisor_degree

open Module IntermediateField

theorem bound (hE : LocalPoleEquationProperties) {M : ImportedModel} (Γ : RelativeHeightBounds M) (ψ : M.K) (Z : LocalGermData Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ polePowerSpace M.F ψ m) :
    Γ.ρ f ∈ weightedPoleSpace M.residueField4 (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : LocalFinrankBound) {M : ImportedModel} (Γ : RelativeHeightBounds M) (ψ : M.K) (Z : LocalGermData Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have hOverS : ∀ Q ∈ Z.S, Over M.residueField4 Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (hOverS Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (hOverS Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (hOverS Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (hOverS Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem finrank_le_sum_reduction_degrees (hRootAux7 : FieldArithmeticInputs) (hShift32 : SeparatingDifferentialBasis) (hG : RiemannRochUpperBound) (hP : PoleSpaceDegreeBounds)
    (hModel30 : ModelValuationProperties) (hE : LocalPoleEquationProperties) (hExistence : ReductionPreservesDimension) {M : ImportedModel} (Γ : RelativeHeightBounds M) (ψ : M.K)
    (Z : LocalGermData Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) := by
  have hFunctionField : IsOneVariableFunctionField M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (hShift32 M.F M.K hFunctionField).1 ψ hψ
  obtain ⟨c, hc⟩ := hRootAux7.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.residueField4 Γ.L (hModel30 M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (polePowerSpace M.F ψ m) := (hP M.F M.K hFunctionField ψ m hψ).1
    obtain ⟨E', hEPrimeSub, hEPrimeBound⟩ := hExistence M Γ (polePowerSpace M.F ψ m) hfd
    obtain ⟨hDivisorBound, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ weightedPoleSpace M.residueField4 (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [hEPrimeSub] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (polePowerSpace M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast hEPrimeBound ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end reduced_pole_divisor_degree

theorem reduced_pole_divisor_degree : ReducedBoundsOfDimensionPreservation := by
  intro hRootAux7 hShift32 hG hP hModel30 hE hD hExistence M Γ ψ Z hψ
  exact ⟨le_antisymm (reduced_pole_divisor_degree.le hD Γ ψ Z hψ)
      (reduced_pole_divisor_degree.finrank_le_sum_reduction_degrees hRootAux7 hShift32 hG hP hModel30 hE hExistence Γ ψ Z hψ),
    fun m f hf => reduced_pole_divisor_degree.bound hE Γ ψ Z hψ m f hf⟩

end ArithmeticCore.SmoothCurveData
