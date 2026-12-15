/- Reading edition
Shows the explicit bound built from auxiliary constant functions is computable when each
ingredient is, and assembles this into a computable version of the frame height bound.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.H.HeightAndWeightFiltrationLemmas

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Height Module AtlasAssembly
  HeightWeightLemmas

private theorem exists_nonvanishing_reduction_witness {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (hSpanEq30 : Ideal.span (polys4 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : GeneratorEquationsEquivalent) (hsplit : splittingRootsExist) (hGenerators5 : rootGivesConePoint)
    (hTransfer53 : NormLiftFrobeniusCompatible) (hnz : NormLiftNonvanishing)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
        ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P ∧
          ∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
        ∀ c : Bool, ∃ R, IsNormLiftPoly (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : AtlasAssembly 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, InComponent true l → τ l = τ₀) (hTauNonneg10 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AtlasAssembly 𝒞 d₀ d' => 2),
      P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧ P ∈ weightAtMost p _ _ τ (a' * τ₀) ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
        (∀ j, aeval x (generatorEquations (d₀ := d₀) (d' := d') polys4 g e a a' j) = 0) →
        IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 2)) * R) := by
  classical
  set x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p) := integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ζ with hx
  have hEqns : ∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_integer_witt_point2, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_integer_witt_point2, int_cast_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p _).mp h)
  have hDivisible : (X (den true) : CoordPoly 𝒞 d₀ d') ∣
      nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold nondegeneracyPoly
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hMinpolyProp : homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (coordinatePolynomial2 true) (𝒞.Δ α))) ∣ nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold nondegeneracyPoly
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := is_unit_aeval_coeff_zero_of_dvd hDivisible x hunit
    rwa [aeval_X] at this
  have hΔ := is_unit_aeval_coeff_zero_of_dvd hMinpolyProp x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (PrimeCoordinates.PrimeFieldClosure p) x hunit
  have hEvalAll : ∀ σ, ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.IsPoint2 (copyPointAt true x (ρ σ)) := fun σ =>
    hGenerators5 𝒞 d₀ d' g α p (PrimeCoordinates.PrimeFieldClosure p) x (ρ σ) (fun i => hEqns (Sum.inl (true, i))) hden hΔ
      (hEvalAll σ)
  obtain ⟨P, hPConditions, hPSpec⟩ := hp₁ p (by omega) (fun σ => copyPointAt true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P hPConditions true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P hPConditions false
  have hkLarge : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, wittFrobeniusSubstitution p _ _ (X (stageFactor 4)) * wittFrobeniusSubstitution p _ _ (X (stageFactor 3)) * R' +
    wittFrobeniusSubstitution p _ _ (X (stageFactor 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_weight_at_most_mono8 (by linarith) hR.1
  · have h4 := frobenius_lift_X_mem_weight_at_most_one6 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 4 : AtlasAssembly 𝒞 d₀ d')
    have h3 := frobenius_lift_X_mem_weight_at_most_one6 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 3 : AtlasAssembly 𝒞 d₀ d')
    have h5 := frobenius_lift_X_mem_weight_at_most_one6 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 5 : AtlasAssembly 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact mem_weight_at_most_mono8 (by linarith)
        (HeightWeightLemmas.mul_mem_weightAtMost (HeightWeightLemmas.mul_mem_weightAtMost h4 h3) hR'.1)
    · exact mem_weight_at_most_mono8 (by linarith) (HeightWeightLemmas.mul_mem_weightAtMost h5 hR.1)
  · rw [mul_comm]
    exact mem_weight_at_most_of_const_on_vars hR.1 hR.2.1 hτ hTauNonneg10
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P hPConditions R hR x ρ hEqns hunit hρ hPSpec
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have hyEqns : ∀ j, aeval y (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α polys4 hSpanEq30).2 p S y hUy).mpr hy'
    have hCompat := hTransfer53 𝒞 d₀ d' g e b a a' a₀ α p hab' P hPConditions R R' hR hR' S y hyEqns hUy
    have h1 := hyEqns (Sum.inr (Sum.inr 1))
    have h2 := hyEqns (Sum.inr (Sum.inr 2))
    simp only [allEquations, stageEquation, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have hCoeffEq38 : (y (stageFactor 0)).coeff 0 = (y (stageFactor 2)).coeff 0 * (y (stageFactor 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (stageFactor 4)).coeff 0 * (y (stageFactor 1)).coeff 0 +
        (y (stageFactor 5)).coeff 0 * (y (stageFactor 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have hCoeffEq : ((y (stageFactor 4)).coeff 0) ^ p * ((y (stageFactor 1)).coeff 0) ^ p +
        ((y (stageFactor 5)).coeff 0) ^ p * ((y (stageFactor 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (stageFactor 0)).coeff 0) ^ p =
        ((y (stageFactor 2)).coeff 0) ^ p * ((y (stageFactor 3)).coeff 0) ^ p := by
      rw [hCoeffEq38, mul_pow]
    simp only [map_mul, map_add, ev_frobenius_X] at hCompat ⊢
    linear_combination (-(ev (PrimeCoordinates.PrimeFieldClosure p) _ y R)) * hCoeffEq +
      ((y (stageFactor 4)).coeff 0) ^ p * hCompat +
      ((y (stageFactor 4)).coeff 0) ^ p * (ev (PrimeCoordinates.PrimeFieldClosure p) _ y R') * h0p

private structure BoundConstants2 where
  baseExponent4 : ℕ → ℕ
  liftBound3 : ℕ → ℕ → ℕ → ℕ → ℕ
  splitDegree : ℕ → ℕ → ℕ
  growth10 : ℕ → ℕ → ℕ
  stepBound6 : ℕ → ℕ → ℕ → ℕ
  recursionBound : ℕ → ℕ → ℕ
  offset4 : ℕ → ℕ


private def BoundConstants2.initialBoundSucc (K : BoundConstants2) (n : ℕ) : ℕ := K.baseExponent4 n + 1

private def BoundConstants2.additionBound (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.splitDegree (N + d) (K.initialBoundSucc n)

private def BoundConstants2.thetaComparisonBoundSucc (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) + 1

private def BoundConstants2.size (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.stepBound6 (N + d) (K.initialBoundSucc n) (K.additionBound N d n)

private def BoundConstants2.aggregateSizeBound (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  1 + K.initialBoundSucc n * N + K.additionBound N d n + 2 + N + K.growth10 (N + d) (K.initialBoundSucc n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def BoundConstants2.totalSize2 (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.aggregateSizeBound N d n + K.size N d n

private def BoundConstants2.scaledThetaComparisonPred (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  64 * K.thetaComparisonBoundSucc N d n * (n + 1) - 1

private def BoundConstants2.combinedComparisonBound (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.recursionBound (K.totalSize2 N d n) (K.scaledThetaComparisonPred N d n) +
    4 * (n + 1) * K.additionBound N d n * K.thetaComparisonBoundSucc N d n + 1

private def BoundConstants2.bound (K : BoundConstants2) (N d n : ℕ) : ℕ :=
  K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) +
    N * (N * K.combinedComparisonBound N d n + K.offset4 N)

private theorem BoundConstants2.bound_computable (K : BoundConstants2)
    (h₁ : Computable K.baseExponent4)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.liftBound3 x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.splitDegree) (hp : Computable₂ K.growth10)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.stepBound6 x.1 x.2.1 x.2.2))
    (hIndexJ : Computable₂ K.recursionBound) (hc : Computable K.offset4) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have hAddComp : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.initialBoundSucc x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have countable_subfield_closure2 : Computable (fun x : ℕ × ℕ × ℕ => K.additionBound x.1 x.2.1 x.2.2) := ha.comp hAddComp cpow
  have hComp : Computable (fun x : ℕ × ℕ × ℕ =>
      K.liftBound3 (x.1 + x.2.1) x.2.2 (K.initialBoundSucc x.2.2) (K.additionBound x.1 x.2.1 x.2.2)) :=
    hC.comp (hAddComp.pair (cn.pair (cpow.pair countable_subfield_closure2)))
  have hComputableSucc : Computable (fun x : ℕ × ℕ × ℕ => K.thetaComparisonBoundSucc x.1 x.2.1 x.2.2) := add.comp hComp (cc 1)
  have hermitianHeight_mono : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (hAddComp.pair (cpow.pair countable_subfield_closure2))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.growth10 (x.1 + x.2.1) (K.initialBoundSucc x.2.2)) :=
    hp.comp hAddComp cpow
  have hComputableIntermediate : Computable (fun x : ℕ × ℕ × ℕ => K.aggregateSizeBound x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) countable_subfield_closure2) (cc 2)) cN) cp) hermitianHeight_mono) (mul.comp hermitianHeight_mono (add.comp hermitianHeight_mono (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.totalSize2 x.1 x.2.1 x.2.2) :=
    add.comp hComputableIntermediate hermitianHeight_mono
  have hComputableBound : Computable (fun x : ℕ × ℕ × ℕ => K.scaledThetaComparisonPred x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) hComputableSucc) (add.comp cn (cc 1))) (cc 1)
  have translated_power_chart : Computable (fun x : ℕ × ℕ × ℕ => K.combinedComparisonBound x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (hIndexJ.comp cls hComputableBound)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) countable_subfield_closure2) hComputableSucc)) (cc 1)
  exact add.comp hComp (mul.comp cN (add.comp (mul.comp cN translated_power_chart) (hc.comp cN)))


private theorem false_of_slope_bounds {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (hHeightNonneg20 : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (hVLe7 : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (hTrace4 : c * l + a * J / (2 * (n + 1)) ≤ v)
    (hIndexJ : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at hVLe7
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at hTrace4
  rw [hB] at hVLe7
  have hw0 : 0 ≤ w := div_nonneg hHeightNonneg20 (by positivity)
  have hTwoW : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have hJEq : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem false_of_height_exceeds (K : BoundConstants2)
    (hJ₀ : heightGapBound K.recursionBound)
    (hgp : GeneratorEquationsEquivalent) (hF : GeneratorEquationsBoundedBy K.stepBound6)
    (hsplit : splittingRootsExist) (hNormBound44 : NormLiftPolyExistsWith K.splitDegree K.growth10)
    (hTransfer53 : NormLiftFrobeniusCompatible) (hnz : NormLiftNonvanishing)
    (hGenerators5 : rootGivesConePoint) (hDegreeBound28 : MarkedPointHeightBoundsWith K.baseExponent4 K.liftBound3)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.HasComplexityAtMost N) (hg : 0 < g) (hGLe20 : g ≤ N)
    (heN : e ≤ N) (hBLe16 : b ≤ N) (hPrimeAdmissible : 𝒞.RegularFunctionsWithPrimeBound g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (hIndexJ : (K.combinedComparisonBound N d n : ℝ) < logHeight t / finrank ℚ L)
    (hWitness : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have hRankPos3 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hTopRankPos : 0 < finrank ℚ L' := Module.finrank_pos
  have hRankLe12 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have hHeightNonneg20 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hRankPos3.le
  obtain ⟨polys4, q, hSpanEq30, hcard, hEntry, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.HasComplexityAtMost (N + d) := isBounded_mono2 hN (Nat.le_add_right _ _)
  obtain ⟨ζ, hZetaZero, hEvalNeZero, hZetaMem, hZetaUpper, hZetaEstimate, hZetaBound⟩ :=
    hDegreeBound28 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.initialBoundSucc n)
      (by unfold BoundConstants2.initialBoundSucc; omega) (finrank ℚ L) (finrank ℚ L') (K.additionBound N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ hWitness
  have hBound : isBoundedPolynomialFamily (generatorEquations (d₀ := finrank ℚ L) (d' := finrank ℚ L') polys4 g e
        (K.initialBoundSucc n) (K.additionBound N d n)) (K.size N d n) ∧
      (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.initialBoundSucc n) (K.additionBound N d n) a₀ α polys4
      (by omega) (fun G hG => ⟨(hEntry G hG).1.trans (by omega),
        fun m => ((hEntry G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have hDvd : ∀ l, (X l : CoordPoly 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply hEvalNeZero
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.initialBoundSucc n) (K.additionBound N d n) a₀ α polys4
    hSpanEq30).1 ζ
    (hDvd _ (by unfold nondegeneracyPoly; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (hDvd _ (by unfold nondegeneracyPoly; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (hDvd _ (by unfold nondegeneracyPoly; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp hZetaZero
  set J := logHeight t / finrank ℚ L with hJDef2
  set thetaBound : ℝ := (K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) : ℝ) with hMaxDef
  set C' : ℝ := (K.thetaComparisonBoundSucc N d n : ℝ) with hScaleDef2
  have hC' : C' = thetaBound + 1 := by
    rw [hScaleDef2, hMaxDef]; simp only [BoundConstants2.thetaComparisonBoundSucc]; push_cast; ring
  have hBNonneg : 0 ≤ thetaBound := Nat.cast_nonneg _
  have hCPrimePos : 0 < C' := by linarith
  have hHeightLe : ∀ l, ArithmeticCore.integerLogHeight (ζ l) ≤ C' * (J + 1) := fun l =>
    (hZetaUpper l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with hJDef5
  have hJ1 : 0 < J + 1 := by linarith
  have hJPrimePos : 0 < J' := by positivity
  set τ₀ : ℝ := (ArithmeticCore.integerLogHeight (ζ (den true)) + C') / J' with hTauZeroDef
  have hTauMul : τ₀ * J' = ArithmeticCore.integerLogHeight (ζ (den true)) + C' := div_mul_cancel₀ _ hJPrimePos.ne'
  have hHeightNonneg := integerLogHeight_nonneg (ζ (den true))
  have hTauNonneg : 0 ≤ τ₀ := div_nonneg (by linarith) hJPrimePos.le
  set τ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if InComponent true l then τ₀ else 1 / 8 with hTauDef2
  have hab : K.initialBoundSucc n * b ≤ K.initialBoundSucc n * N := Nat.mul_le_mul_left _ hBLe16
  have hCJNonneg : 0 ≤ C' * J := mul_nonneg hCPrimePos.le hHeightNonneg20
  have hVLe7 := hJ₀ (AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (GeneratorEquationIndex 𝒞 (finrank ℚ L') polys4)
    (generatorEquations (d₀ := finrank ℚ L) (d' := finrank ℚ L') polys4 g e (K.initialBoundSucc n)
      (K.additionBound N d n)) (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.totalSize2 N d n) (K.aggregateSizeBound N d n) (K.scaledThetaComparisonPred N d n)
    (relationsBounded_mono hBound.1 (Nat.le_add_left _ _)) (hBound.2.1.trans (Nat.le_add_left _ _))
    (fun m => (hBound.2.2 m).trans (by unfold BoundConstants2.totalSize2; omega))
    (by unfold BoundConstants2.aggregateSizeBound; omega) (Nat.le_add_right _ _)
    J' ζ τ (stageFactor 2) (K.additionBound N d n * τ₀)
    (eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ hZetaMem
    (mul_nonneg (Nat.cast_nonneg _) hTauNonneg) hEvalNeZero dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.recursionBound (K.totalSize2 N d n) (K.scaledThetaComparisonPred N d n) ≤
        K.combinedComparisonBound N d n := by unfold BoundConstants2.combinedComparisonBound; omega
    have hCoeffEq38 : (K.recursionBound (K.totalSize2 N d n) (K.scaledThetaComparisonPred N d n) : ℝ) ≤
        K.combinedComparisonBound N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [hJDef5]; nlinarith
    linarith
  · intro l
    by_cases hl : InComponent true l
    · simp only [hTauDef2, hl, ↓reduceIte]
      refine ⟨?_, hTauNonneg, ?_⟩
      · rw [hTauMul]; linarith [hZetaEstimate l hl]
      · rw [div_le_iff₀ hJPrimePos, hJDef5]; linarith [hHeightLe (den true)]
    · simp only [hTauDef2, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [hJDef5]; linarith [hHeightLe l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have hHeightEval := integer_log_height_eval_le2 (nondegeneracyPoly  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB hHeightLe
    have hSizeBound := log_coeff_sum_le_of_bounded2
      (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      hBound.1.1 hBound.2.1 hBound.2.2
    have hDegBound : ((nondegeneracyPoly (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast hBound.2.1
    have hSizeLe : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.aggregateSizeBound N d n := by
      unfold BoundConstants2.aggregateSizeBound; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.aggregateSizeBound N d n := by
      exact_mod_cast hSizeLe
    have hJPrimeLarge : C' * (J + 1) ≤ J' := by rw [hJDef5]; nlinarith
    have hOneLeJPrime : 1 ≤ J' := by rw [hJDef5]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul hDegBound hJPrimeLarge hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) hOneLeJPrime
    have hMulLe := mul_le_mul_of_nonneg_right hk hJPrimePos.le
    linarith
  · intro p _ hkp hPeriod2
    exact exists_nonvanishing_reduction_witness (a' := K.additionBound N d n) hSpanEq30 hgp hsplit hGenerators5 hTransfer53 hnz
      (exists_forms_of_large_prime_le hPrimeAdmissible hd hTopRankPos)
      (hNormBound44 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.initialBoundSucc n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ hZetaZero τ τ₀ (fun l hl => by simp only [hTauDef2, hl, ↓reduceIte]) hTauNonneg
      (k := K.aggregateSizeBound N d n) (by unfold BoundConstants2.aggregateSizeBound; omega)
      (by unfold BoundConstants2.aggregateSizeBound; omega)
      (le_trans hab (by unfold BoundConstants2.aggregateSizeBound; omega))
      (by unfold BoundConstants2.aggregateSizeBound; omega) p hkp hPeriod2
  have hn' : ((K.scaledThetaComparisonPred N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.thetaComparisonBoundSucc N d n * (n + 1) := by
      unfold BoundConstants2.thetaComparisonBoundSucc; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.scaledThetaComparisonPred N d n + 1 = 64 * K.thetaComparisonBoundSucc N d n * (n + 1) := by
      unfold BoundConstants2.scaledThetaComparisonPred; omega
    rw [hScaleDef2]; exact_mod_cast h
  rw [hn', integer_log_height_of_pos hZetaMem] at hVLe7
  have hOneLePower : (1 : ℝ) ≤ K.initialBoundSucc n := by
    have : 1 ≤ K.initialBoundSucc n := by unfold BoundConstants2.initialBoundSucc; omega
    exact_mod_cast this
  have hRecursion : (K.combinedComparisonBound N d n : ℝ) =
      K.recursionBound (K.totalSize2 N d n) (K.scaledThetaComparisonPred N d n) +
        4 * (n + 1) * K.additionBound N d n * C' + 1 := by
    rw [hScaleDef2]; simp only [BoundConstants2.combinedComparisonBound]; push_cast; ring
  rw [hRecursion] at hIndexJ
  exact false_of_slope_bounds hCPrimePos hHeightNonneg20 (Nat.cast_nonneg n) hOneLePower (Nat.cast_nonneg _) hVLe7 hZetaBound hIndexJ

private theorem height_bound_of_constants (K : BoundConstants2) (hJ₀ : heightGapBound K.recursionBound)
    (hgp : GeneratorEquationsEquivalent) (hF : GeneratorEquationsBoundedBy K.stepBound6)
    (hsplit : splittingRootsExist) (hNormBound44 : NormLiftPolyExistsWith K.splitDegree K.growth10)
    (hTransfer53 : NormLiftFrobeniusCompatible) (hnz : NormLiftNonvanishing)
    (hGenerators5 : rootGivesConePoint) (hDegreeBound28 : MarkedPointHeightBoundsWith K.baseExponent4 K.liftBound3)
    (hRestComputable2 : WeightHeightBoundWith K.offset4)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.HasComplexityAtMost N) (hg : 0 < g) (hGLe20 : g ≤ N)
    (heN : e ≤ N) (hBLe16 : b ≤ N) (hPrimeAdmissible : 𝒞.RegularFunctionsWithPrimeBound g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have hRankPos3 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hTopRankPos : 0 < finrank ℚ L' := Module.finrank_pos
  have hRankLe12 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have hHeightNonneg20 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hRankPos3.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) hRankPos3.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hHeightNonneg2 : 0 ≤ logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) : ℝ) +
        N * (N * (K.combinedComparisonBound N d n : ℝ) + K.offset4 N) := by
    simp only [BoundConstants2.bound]; push_cast; ring
  have hThetaNonneg : (0 : ℝ) ≤ (K.liftBound3 (N + d) n (K.initialBoundSucc n) (K.additionBound N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases hIndexJ : logHeight t / finrank ℚ L ≤ K.combinedComparisonBound N d n
  · have h1 := hRestComputable2 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hgEq, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast hgEq
    have hgLeN : (g : ℝ) ≤ N := by exact_mod_cast hGLe20
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.combinedComparisonBound N d n :=
      mul_le_mul hk₁ hIndexJ hHeightNonneg20 (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.combinedComparisonBound N d n + K.offset4 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.combinedComparisonBound N d n + K.offset4 N) :=
      mul_le_mul hgLeN h3 hHeightNonneg2 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) hHeightNonneg20
    have hProdNonneg := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at hIndexJ
    by_contra hNoPair
    push Not at hNoPair
    have h7 : (0 : ℝ) ≤ N * (N * (K.combinedComparisonBound N d n : ℝ) + K.offset4 N) := by positivity
    rw [hbound] at hNoPair
    exact false_of_height_exceeds K hJ₀ hgp hF hsplit hNormBound44 hTransfer53 hnz hGenerators5 hDegreeBound28 hN hg hGLe20 heN hBLe16 hPrimeAdmissible hp₀
      L L' hd t y hadj hrel hα ha₀ hIndexJ (by linarith)

theorem computable_explicit_height_bound : RegularFunctionBoundFromInputs := by
  intro hL hgp hsize hsplit hnorm hTransfer53 hnz hGenerators5 hInput hgen hcone
  obtain ⟨J₀, hJ0Prop, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, hNormScale2, hNormParam, hNormBound44⟩ := hnorm
  obtain ⟨a₁, C, hScaleParam2, hCProp, hDegreeBound28⟩ := hInput
  obtain ⟨hConeAux, hRestComputable, hRestComputable2⟩ := hcone
  let K : BoundConstants2 := ⟨a₁, C, a', p₀, F, J₀, hConeAux⟩
  refine ⟨K.bound, K.bound_computable hScaleParam2 hCProp hNormScale2 hNormParam hFc hJ0Prop hRestComputable, ?_⟩
  intro 𝒞 g e b N hNLarge hN hg hGLe20 heN hBLe16 hPrimeAdmissible d n hDim
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact height_bound_of_constants K hJ₀ hgp hF hsplit hNormBound44 hTransfer53 hnz hGenerators5 hDegreeBound28 hRestComputable2 hN hg hGLe20 heN hBLe16 hPrimeAdmissible hDim
    L L' hd' t y hadj hrel hα ha₀

end ArithmeticCore.AbelianHeights2
