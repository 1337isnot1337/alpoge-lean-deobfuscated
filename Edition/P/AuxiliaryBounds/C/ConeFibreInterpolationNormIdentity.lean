/- Reading edition
Computes the squared norm of a fibre interpolation of combined cone supports along
projective forms as an explicit integral of the profiles plus the squared norm of the base
interpolation.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.AuxiliaryBounds.L.LogarithmicMeasureUniqueness
public import P.AuxiliaryBounds.F.FibreInterpolationNormSquaredIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace Admissibility

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W)

theorem norm_sq_fibre_interp_eq {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => (D.digitCone (d v) (projectiveForm e e' v) ⊞₂ (D.digitCone (c v) e ⊞₂ D.digitCone (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        norm2 (fibreInterp p N y s) ^ 2 := by
  classical
  set E : Fin 2 → SampleDomain → ZMod p := ![e, e']
  have hFamilyNondegenerate : Uniform2 fun ω α => E α ω := by
    have h := Locality.nondegenerate_comp_equiv he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, pair2]
  obtain ⟨B, hBRepresentative, hBBlocks⟩ := Uniform2.exists_representative_of_blocks he hDataZ
  have hB : B.Is fun ω α => E α ω := by
    unfold SignedDigitExpansion.Is at hBRepresentative ⊢
    rw [← hBRepresentative]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ pair2 e e' a = pair2 e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.exists_transported_family_of_signed_digits hFamilyNondegenerate hB
  have hProjectiveVectorSupport : ∀ v : OnePoint (ZMod p), supportBelow p 2 (projectiveVector v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [projectiveVector, AuxiliaryTheory.PrimeCoordinates.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have hProjectiveFormEq : ∀ γ, isAdmissibleWeight p γ → ∀ v, B'.F γ (projectiveVector v) = D.digitCone γ (projectiveForm e e' v) := by
    intro γ hγ v
    rw [hF γ (projectiveVector v) hγ (projective_vector_ne_zero v) (hProjectiveVectorSupport v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [projectiveVector, projectiveForm, Fin.sum_univ_two, E, AuxiliaryTheory.PrimeCoordinates.e]
    | coe s => simp [projectiveVector, projectiveForm, Fin.sum_univ_two, E, AuxiliaryTheory.PrimeCoordinates.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, isAdmissibleWeight p γ → ImportedGap.V B' γ = D.digitCone γ e ⊞₂ D.digitCone γ e' := by
    intro γ hγ
    unfold ImportedGap.V
    have i0 : supportBelow p 2 (AuxiliaryTheory.PrimeCoordinates.e p 0) := by
      intro l hl
      simp [AuxiliaryTheory.PrimeCoordinates.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have hBasisSupport : supportBelow p 2 (AuxiliaryTheory.PrimeCoordinates.e p 1) := by
      intro l hl
      simp [AuxiliaryTheory.PrimeCoordinates.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (e_ne_zero2 0) i0, hF γ _ hγ (e_ne_zero2 1) hBasisSupport]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, AuxiliaryTheory.PrimeCoordinates.e]
  have hunif : ∀ s : OnePoint (ZMod p), Uniform2 (projectiveForm (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact Locality.nondegenerate_snd_of_pair he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := Uniform2.comp he (uniform_fibers_surjective_add_hom f hf)
      convert h using 1
      funext ω
      simp [f, projectiveForm, pair2]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, isAdmissibleWeight p γ →
      InFixedPolar (D.digitCone γ (projectiveForm e e' s)) ∧ B.On2 (D.digitCone γ (projectiveForm e e' s)) := by
    intro s γ hγ
    have hu : Uniform2 fun ω (_ : Unit) => projectiveForm (p := p) e e' s ω := by
      have h := Locality.nondegenerate_comp_equiv (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => projectiveForm (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, Invariant2.on hx.2 ?_⟩
    unfold SignedDigitExpansion.refinesBlock
    rw [← hBRepresentative]
    intro a b hab
    change pair2 e e' a = pair2 e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => projectiveForm (p := p) e e' s a) = fun _ : Unit => projectiveForm (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [projectiveForm, h2]
    | coe s => simp [projectiveForm, h1, h2]
  have hFormSupportAndNeZero : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → projectiveForm2 s (Finsupp.single l 1) = 0) ∧ projectiveForm2 s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [projectiveForm2, coordForm2, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [projectiveForm2, coordForm2, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (projectiveForm_vector_eq_zero_iff (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (projectiveForm_vector_eq_zero_iff (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, isAdmissibleWeight p γ → ImportedGap.SlotIndex B' γ (y v) := by
    intro v hVIn γ hγ s
    have hoff : B.IsAdapted W (y v) := Invariant2.agreeOff (hy v hVIn) hBBlocks
    constructor
    · have h := hon s γ hγ
      change 0 ≤ pairing2 (y v) (B'.F γ (projectiveVector s))
      rw [hProjectiveFormEq γ hγ s, inner_comm, gram_eq_zero_of_on_adapted h.1 h.2 hoff]
    · have h := hH γ (projectiveForm2 s) hγ (hFormSupportAndNeZero s).1 (hFormSupportAndNeZero s).2
      change 0 ≤ pairing2 (y v) (B'.H γ (projectiveForm2 s))
      rw [inner_comm, gram_eq_zero_of_on_adapted h.1 h.2 hoff]
  have hFibreInterpEq : fibreInterp p N (fun v => (D.digitCone (d v) (projectiveForm e e' v) ⊞₂ (D.digitCone (c v) e ⊞₂ D.digitCone (c v) e')) ⊞₂ y v) s =
      fibreInterp p N (fun v => (ImportedGap.ratio_scalar_descends B' (d v) v ⊞₂ ImportedGap.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (projectiveVector v) ⊞₂ _) ⊞₂ y v
    rw [hProjectiveFormEq (d v) (hd v) v]
  rw [hFibreInterpEq, fibre_interp_shift_norm_sq B' N d c hd hc hpos s, hm]

end ZeroEstimates.Cone
