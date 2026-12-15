/- Reading edition
Proves that the exponential of the Artin log series for the index-weighted indicator of a
normal Galois subgroup equals the Dedekind zeta function of its fixed field when Re s > 1.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.F.FrobeniusAverageTowerLift
public import P.Zeta.T.TrivialCharacterDedekindZeta
public import P.Zeta.R.RegularArtinLogSeriesReduction
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.NormalSubgroupZeta

open NumberField

open scoped Classical in
theorem exp_artinLogSeries_normal_eq_zeta {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (artinLogSeries (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
      dedekindZeta (IntermediateField.fixedField H) s := by
  have hmem : ∀ g : Gal(M/F),
      g ∈ H ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g = 1 := by
    intro g
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField]
  have hidx : (H.index : ℂ) = (Module.finrank F (IntermediateField.fixedField H) : ℂ) := by
    have h1 : H.index = Nat.card Gal(IntermediateField.fixedField H/F) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank]
  have hIndexIndicatorEq : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have hIndexIndicatorEval : artinLogSeries (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      artinLogSeries (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [hIndexIndicatorEq]
    unfold artinLogSeries
    congr 1
    funext vj
    unfold artinLogTerm
    rw [LocalFactors.averageFrobeniusValue_tower_lift (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [hIndexIndicatorEval, RegularArtinLogSeries.artinLogSeries_regular_eq_trivial hs,
    LocalFactors.exp_artinLogSeries_trivial_eq_dedekindZeta (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end ZetaTheory.AuxiliaryInterpolation.NormalSubgroupZeta
