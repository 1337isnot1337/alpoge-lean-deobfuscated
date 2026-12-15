/- Reading edition
Proves patch morphisms preserve chart units, base maps and scalar actions, transports
graded elements and forms along them, and deduces that compatible form data remains
compatible under morphisms.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

private theorem graded_piece_le_span_list_multi_index {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    gradedPiece B y m ≤ Submodule.span B (Set.range (indexedProduct y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [gradedPiece, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [indexedProduct]⟩)
  | succ m ih =>
    rw [gradedPiece, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [indexedProduct, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : PolynomialFrameModel F B} {π' : PolynomialFrameModel F B'} {𝒟 : PatchDatum F B T} {TargetDatum : PatchDatum F B' T'}
  {φ : 𝒟.LiftedMorphism TargetDatum}

private theorem onFun_chartUnit (hφ : IsCompatibleTransition π π' φ) (a : F.Source2) :
    φ.onFun (chartUnit F B T a) = chartUnit F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (coordRatioUnit B F.genericCoord_ne_zero F.origin a : ratioAlgebra B F.coord)) =
    (1 : T') ⊗ₜ (coordRatioUnit B' F.genericCoord_ne_zero F.origin a : ratioAlgebra B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem baseMap_algebraMap (hs : π.IsNormalized 𝒟) (hs' : π'.IsNormalized TargetDatum) (b : B) :
    φ.onBase2 (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.base_onBase b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem onFun_smul (t : T) (z : T ⊗[B] ratioAlgebra B F.coord) :
    φ.onFun (t • z) = φ.onBase2 t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.mapAlgebraMap, ← Algebra.smul_def]

variable (π π' φ) in
private def formsTransported (t : T ⊗[B] gradedPiece B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] gradedPiece B' F.coord (F.order + 2),
    gradedToChartBase F B' T' _ t' = φ.onFun (gradedToChartBase F B T _ t) ∧
      ∀ l, baseChangeForm B' T' (π'.form l) t' = φ.onBase2 (baseChangeForm B T (π.form l) t)

private theorem formsTransported.add {t s : T ⊗[B] gradedPiece B F.coord (F.order + 2)}
    (ht : formsTransported π π' φ t) (hs : formsTransported π π' φ s) : formsTransported π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem formsTransported_all (hφ : IsCompatibleTransition π π' φ) (hs : π.IsNormalized 𝒟)
    (hs' : π'.IsNormalized TargetDatum) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] gradedPiece B F.coord (F.order + 2)) : formsTransported π π' φ t := by
  have hle : Submodule.span B (Set.range (indexedProduct F.coord : (Fin (F.order + 2) → _) → K)) ≤
      gradedPiece B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (monomialProduct_mem_gradedPiece B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, hsMem⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, formsTransported π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (graded_piece_le_span_list_multi_index F.coord _ hsMem) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.onBase2 r ⊗ₜ ⟨indexedProduct F.coord γ, monomialProduct_mem_gradedPiece _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [baseChangeForm, π.mapCompat3, π'.mapCompat3, Algebra.smul_def,
          baseMap_algebraMap hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : gradedPiece B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem exists_minor_smul_eq_sum_forms (hData18 : isGoodPatch F B T) (hs : π.IsNormalized 𝒟) (ω : 𝒟.forms2)
    (E : Fin g → F.Target5) (j : Fin g) :
    ∃ t, algebraMap B T (π.polynomial2.minor π.base) • gradedToChartBase F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i ∈
      𝒟.poleBoundedSubmodule2 (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((hData18.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.minorUnit.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem transported_minor_relation (hF : minorIdentities) (hφ : IsCompatibleTransition π π' φ)
    (hs : π.IsNormalized 𝒟) (hs' : π'.IsNormalized TargetDatum)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.forms2)
    (E : Fin g → F.Target5) (j : Fin g) {t : T ⊗[B] gradedPiece B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] gradedPiece B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.polynomial2.minor π.base) • gradedToChartBase F B T _ t =
      ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (ω : Fin g → T ⊗[B] ratioAlgebra B F.coord) i)
    (ht' : gradedToChartBase F B' T' _ t' = φ.onFun (gradedToChartBase F B T _ t)) :
    algebraMap B' T' (π'.polynomial2.minor π'.base) • gradedToChartBase F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.weightedReplacementMinor E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] ratioAlgebra B' F.coord) b := by
  have hMinorEq : ∀ E, φ.onBase (π.polynomial2.minor E) = π'.polynomial2.minor E := fun E => by
    rw [π.minorEq, hR, π'.minorEq]
  have hw : ∀ i, φ.onBase (π.lossWeight i) = firstOrScalar (π'.polynomial2.minor π.base) i := by
    intro i
    simp only [PolynomialFrameModel.lossWeight, firstOrScalar]
    split_ifs <;> simp [hMinorEq]
  have hHomRel := fun b i => hφ.2.2 b i
  simp only [PolynomialFrameModel.weightedReplacementMinor, map_mul, hMinorEq, hw] at hHomRel
  have h := congrArg φ.onFun ht
  simp only [onFun_smul, map_sum, ← ht', baseMap_algebraMap hs hs', PolynomialFrameModel.weightedReplacementMinor, map_mul, hMinorEq,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.polynomial2.minor π.base)) := by
    simpa [hMinorEq] using (π.minorUnit.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [DifferentialReductionData.Morphism2.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hInjAux := (hF B' K F.Source2 F.Target5 g F.coord π'.polynomial2 π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, hInjAux, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [PolynomialFrameModel.weightedReplacementMinor, map_mul]
  linear_combination (-algebraMap B' T' (π'.polynomial2.minor (Function.update E j (π'.base b))))
    * hHomRel b a

theorem formsCompatibleReduction_holds : formsCompatibleReduction := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 TargetDatum μ μ' φ hData18 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => onFun_chartUnit hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := exists_minor_smul_eq_sum_forms hData18 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := formsTransported_all hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (transported_minor_relation hF hφ hs hs' hR ω E j ht ht'₁)]

end ArithmeticCore.AbelianHeights2.LogChartPatching
