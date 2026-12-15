/- Reading edition
Verifies the reduction identity for lifted matrix sums and derives joint nondegeneracy
properties of modular differences and transformed families.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.D.DigitEncodingBijections

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem matrix_lift_reduction_of_dvd (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {copyCount3 multiplicity2 : ι → ℕ}
    [∀ i, NeZero (copyCount3 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
    (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ copyCount3 i)
    (hD : ∀ i, E.P ^ r ∣ multiplicity2 i) (i : ι) :
    E.upper_companion r (shiftByMatrix E G (hGApprox E G r D H) (fun l => subCastVal (X l) (D l)) i) = E.matrixCombine G r X i :=
  DigitEncoding.lifted_matrix_reduction_eq E G r X D H hr hX i

theorem matrix_lift_nondegeneracy_properties (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {copyCount3 multiplicity2 : ι → ℕ} [∀ i, NeZero (copyCount3 i)] [∀ i, NeZero (multiplicity2 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i))
    (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ multiplicity2 i) (hG : G.det = 1)
    (h : Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, Uniform2 (subCastVal (X i) (D i))) ∧ E.jointlyNondegenerate (shiftByMatrix E G (hGApprox E G r D H) (fun l => subCastVal (X l) (D l))) ∧
      Uniform2 (fun ω => ((fun i => subCastVal (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      Uniform2 (fun ω => ((fun i => subCastVal (X i) (D i) ω),
        (fun i => shiftByMatrix E G (hGApprox E G r D H) (fun l => subCastVal (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := Locality.nondegenerate_comp_equiv h
    (DigitEncoding.subtractLowDigits (D := E.w.D) (copyCount3 := copyCount3) (multiplicity2 := multiplicity2) (Y := ι → ResidueVector E.w.D (E.complementModulus r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : isBalancedMap (((Pi.evalAddMonoidHom (fun l => ResidueVector E.w.D (copyCount3 l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, ResidueVector E.w.D (multiplicity2 l)) × (ι → ResidueVector E.w.D (E.complementModulus r))))) :
        _ → ResidueVector E.w.D (copyCount3 i)) := by
      refine uniform_fibers_surjective_add_hom _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, ResidueVector E.w.D (copyCount3 l))).prodMap
      ((DigitEncoding.matrixReduction E G r hD).prodMap (AddMonoidHom.id (ι → ResidueVector E.w.D (E.complementModulus r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((DigitEncoding.matrix_reduction_surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (uniform_fibers_surjective_add_hom Φ hΦ)
    have h3 := Locality.nondegenerate_comp_equiv h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (DigitEncoding.digitPairEncode_bijective E ι hr)))
    have h4 := Locality.nondegenerate_comp_equiv h3 (DigitEncoding.addSndEquiv (fun y : ∀ l, ResidueVector E.w.D (copyCount3 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold ZeroDensityData2.jointlyNondegenerate
    convert h5 using 1
    funext o i j
    simp only [shiftByMatrix, hGApprox, DigitEncoding.matrixReduce_eq_hom E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, ResidueVector E.w.D (copyCount3 l))).prodMap
      ((DigitEncoding.matrixReduction E G r hD).prodMap (AddMonoidHom.id (ι → ResidueVector E.w.D (E.complementModulus r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((DigitEncoding.matrix_reduction_surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (uniform_fibers_surjective_add_hom Φ hΦ)
    have h3 := Locality.nondegenerate_comp_equiv h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (DigitEncoding.digitPairEncode_bijective E ι hr)))
    have h4 := Locality.nondegenerate_comp_equiv h3 (DigitEncoding.addSndEquiv (fun y : ∀ l, ResidueVector E.w.D (copyCount3 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [shiftByMatrix, hGApprox, DigitEncoding.matrixReduce_eq_hom E G r hD]
    rfl

end Moduli

end ZetaTheory.ZeroDensityData2

end
