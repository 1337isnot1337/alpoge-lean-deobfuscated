/- Reading edition
Packages three families into one indexed by a doubly optional type, with the matching
modulus assignment, nonvanishing instances, and preservation of nondegeneracy under the
shift and correction constructions.
-/

module
public import P.Zeta.M.MixedRadixShiftedAssembly
public import P.Zeta.R.ReductionCompatibility

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.ZeroDensityData2.ReductionCompat2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionModulus2 {ι : Type} (firstMod secondMod hEquivariant6 : ℕ) : Option (Option ι) → ℕ
  | none => firstMod
  | some none => secondMod
  | some (some _) => hEquivariant6

instance neZero_optionModulus {ι : Type} {firstMod secondMod hEquivariant6 : ℕ} [NeZero firstMod] [NeZero secondMod] [NeZero hEquivariant6] :
    ∀ i : Option (Option ι), NeZero (optionModulus2 firstMod secondMod hEquivariant6 i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def optionFamily {D ι : Type} {firstMod secondMod hEquivariant6 : ℕ} (U : SampleDomain → ResidueVector D firstMod) (Y : SampleDomain → ResidueVector D secondMod) (T : ι → SampleDomain → ResidueVector D hEquivariant6) :
    ∀ i : Option (Option ι), SampleDomain → ResidueVector D (optionModulus2 firstMod secondMod hEquivariant6 i)
  | none => U
  | some none => Y
  | some (some z) => T z

def prodEquivPiOptionOption (D ι : Type) (firstMod secondMod hEquivariant6 : ℕ) :
    (ResidueVector D firstMod × ResidueVector D secondMod × (ι → ResidueVector D hEquivariant6)) ≃ ∀ i : Option (Option ι), ResidueVector D (optionModulus2 firstMod secondMod hEquivariant6 i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem nondegenerate_optionFamily {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {firstMod secondMod hEquivariant6 : ℕ}
    [NeZero firstMod] [NeZero secondMod] [NeZero hEquivariant6] (U : SampleDomain → ResidueVector D firstMod) (Y : SampleDomain → ResidueVector D secondMod) (T : ι → SampleDomain → ResidueVector D hEquivariant6)
    (h : Uniform2 fun ω => (U ω, Y ω, fun z => T z ω)) : Uniform2 fun ω i => optionFamily U Y T i ω := by
  have h' := nondegenerate_comp_equiv h (prodEquivPiOptionOption D ι firstMod secondMod hEquivariant6)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem castHom_cast_val {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem nondegenerate_shift_triple (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {firstPoint hSymm thirdDim : ℕ}
    [NeZero firstPoint] [NeZero hSymm] [NeZero thirdDim] (X : SampleDomain → ResidueVector E.w.D firstPoint) (Y : SampleDomain → ResidueVector E.w.D hSymm)
    (H H' : SampleDomain → ResidueVector E.w.D thirdDim) (T : ι → SampleDomain → ResidueVector E.w.D hSymm)
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    Uniform2 fun ω => (E.addLiftedResidues X Y ω, Y ω, fun z => T z ω) := by
  let e : ((ResidueVector E.w.D firstPoint × ResidueVector E.w.D hSymm × ResidueVector E.w.D thirdDim × (ι → ResidueVector E.w.D hSymm)) × ResidueVector E.w.D thirdDim) ≃
      ((ResidueVector E.w.D firstPoint × ResidueVector E.w.D hSymm × (ι → ResidueVector E.w.D hSymm)) × (ResidueVector E.w.D thirdDim × ResidueVector E.w.D thirdDim)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod firstPoint), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod firstPoint), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := nondegenerate_comp_equiv hU e
  exact nondegenerate_fst_of_pair (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem nondegenerate_corrected_triple (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    Uniform2 fun ω => (E.addLiftedResidues X Y ω,
      E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : SampleDomain → ResidueVector E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, castHom_cast_val d]
    abel
  let e₂ : ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, castHom_cast_val d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := nondegenerate_comp_equiv hU e₂
  have h₂ : Uniform2 fun ω => (E.addLiftedResidues X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    nondegenerate_fst_of_pair (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := ShiftedAssembly.nondegenerate_add_assembled E r e (E.addLiftedResidues X Y) Y₀ H' T hReEq4 h₂
  have hr : E.liftWithHighMod r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have hDvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hReEq4
    have hres : E.upper_companion r Y₀ = E.upper_companion r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [reduce_eq_castHom2 E r hDvd, reduce_eq_castHom2 E r (hDvd.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.upper_companion r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.upper_companion r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end ZetaTheory.ZeroDensityData2.ReductionCompat2

end
