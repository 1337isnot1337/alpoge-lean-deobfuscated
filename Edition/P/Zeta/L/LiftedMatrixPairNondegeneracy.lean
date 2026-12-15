/- Reading edition
Shows that a determinant one matrix construction preserves joint nondegeneracy of the
lifted family paired with coordinatewise modular differences.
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

namespace LiftedPairNondegeneracy

theorem nondegenerate_lifted_difference_pair : ∀ E : ZeroDensityData2 L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (copyCount3 multiplicity2 : ι → ℕ) [∀ i, NeZero (copyCount3 i)]
      [∀ i, NeZero (multiplicity2 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
      (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ multiplicity2 i) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      Uniform2 (pair2 (fun ω i => Moduli.hGApprox E G r D H i ω) (fun ω i => Moduli.subCastVal (X i) (D i) ω)) := by
  intro E ι _ _ r G copyCount3 multiplicity2 _ _ X D H hH hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hH.trans ((pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := Locality.nondegenerate_comp_equiv h
    (Moduli.DigitEncoding.subtractLowDigits (D := E.w.D) (copyCount3 := copyCount3) (multiplicity2 := multiplicity2) (Y := ι → ResidueVector E.w.D (E.complementModulus r)))
  let Φ := (AddMonoidHom.id (∀ l, ResidueVector E.w.D (copyCount3 l))).prodMap
    ((Moduli.DigitEncoding.matrixReduction E G r hD).prodMap (AddMonoidHom.id (ι → ResidueVector E.w.D (E.complementModulus r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((Moduli.DigitEncoding.matrix_reduction_surjective_of_det_one E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (uniform_fibers_surjective_add_hom Φ hΦ)
  have h3 := Locality.nondegenerate_comp_equiv h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (Moduli.DigitEncoding.digitPairEncode_bijective E ι hr)))
  have h4 := Locality.nondegenerate_comp_equiv h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [Moduli.hGApprox, Moduli.DigitEncoding.matrixReduce_eq_hom E G r hD]
  rfl

end LiftedPairNondegeneracy

end ZetaTheory.ZeroDensityData2

end
