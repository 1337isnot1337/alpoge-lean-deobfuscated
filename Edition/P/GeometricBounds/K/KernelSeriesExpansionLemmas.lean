/- Reading edition
Shows that regular functions admit scaled unit representatives, and that compatible
Laurent expansions have rescalings with coefficients in the integer ring and reductions
landing in the reduced regular algebra.
-/

import P.GeometricBounds.F.FrobeniusConstantReduction
import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace FrobeniusPointReduction
variable (D : FrobeniusPointReduction F K g)

def IsCompatibleExpansion (j : K →ₐ[F] F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) : Prop :=
  ∀ f : D.V, IsRegularAwayFromCenter j f.1 → IsRegularAwayFromCenter j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

variable {D} {j : K →ₐ[F] F⸨X⸩} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩}

variable (D) in
private theorem exists_smul_valuation_one_regular_off (hRegular54 : LocalAlgebraProperties) {f : K} (hf : IsRegularAwayFromCenter j f) (h0 : f ≠ 0) :
    ∃ a ≠ (0 : F), ∃ h : D.V, h.1 = a • f ∧ D.V.valuation h.1 = 1 ∧ IsRegularAwayFromCenter j h.1 := by
  obtain ⟨a, ha⟩ := (hRegular54 F K g D).2.2.1 f
  have hValNe : D.V.valuation f ≠ 0 := (map_ne_zero _).2 h0
  have h1 : D.V.valuation (a⁻¹ • f) = 1 := by
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ hValNe]
  refine ⟨a⁻¹, inv_ne_zero (by rintro rfl; simp [ha] at hValNe), ⟨_, (D.V.valuation_le_one_iff _).1 h1.le⟩, rfl, h1,
    fun P hP h => ?_⟩
  change a⁻¹ • f ∈ P
  rw [Algebra.smul_def]
  exact P.mul_mem _ _ (hP _) (hf P hP h)

theorem IsCompatibleExpansion.exists_nonzero_smul_supported (hE : D.IsCompatibleExpansion j Φ τ j') (hRegular54 : LocalAlgebraProperties) {f : K} (hf : IsRegularAwayFromCenter j f) :
    ∃ a ≠ (0 : F), SupportedIn (algebraMap D.O F).range (a • Φ (j f)) := by
  obtain rfl | h0 := eq_or_ne f 0
  · exact ⟨1, one_ne_zero, fun n => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, h, e, -, hh⟩ := exists_smul_valuation_one_regular_off D hRegular54 hf h0
  obtain ⟨-, y, hy, -⟩ := hE h hh
  refine ⟨a, ha, fun n => ⟨y.coeff n, ?_⟩⟩
  rw [← algEquiv_smul, ← map_smul9, ← e, ← hy]
  rfl

theorem IsCompatibleExpansion.map_mem_of_generators (hE : D.IsCompatibleExpansion j Φ τ j') (hRegular54 : LocalAlgebraProperties) (hτ : Function.Surjective τ) {f : K} (hf : IsRegularAwayFromCenter j f)
    {y : D.O⸨X⸩} (hy : y.map D.O.subtype = Φ (j f)) : y.map τ ∈ regularOff2 j' := by
  by_cases hV : f ∈ D.V
  · obtain ⟨h1, z, hz, e⟩ := hE ⟨f, hV⟩ hf
    obtain rfl : y = z := HahnSeries.ext (funext fun n =>
      Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) (hy.trans hz.symm)))
    exact e ▸ Algebra.subset_adjoin ⟨_, h1, rfl⟩
  obtain ⟨a, ha, h, e, h1, hh⟩ := exists_smul_valuation_one_regular_off D hRegular54 hf (by rintro rfl; exact hV D.V.zero_mem)
  have hn : a⁻¹ ∉ D.O := fun H => hV <| by
    have := D.V.mul_mem _ _ ((D.algebra_map_mem_iff2 _).2 H) h.2
    rwa [e, ← Algebra.smul_def, inv_smul_smul₀ ha] at this
  have haMemO : a ∈ D.O := (D.algebra_map_mem_iff2 a).1 <| (D.V.mem_or_inv_mem _).resolve_right fun H =>
    hn ((D.algebra_map_mem_iff2 _).1 (by rwa [map_inv₀]))
  have hTauZero : τ ⟨a, haMemO⟩ = 0 := by_contra fun H => by
    obtain ⟨b, hb⟩ := ((map_ne_zero_iff_isUnit hτ _).1 H).exists_right_inv
    exact hn (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb) ▸ b.2)
  obtain ⟨-, z, hz, e'⟩ := hE h hh
  rw [e, map_smul9, algEquiv_smul, ← hy] at hz
  refine absurd ((D.reduce_eq_zero_iff_valuation_lt_one h).1 ((map_eq_zero j').1 (e' ▸ HahnSeries.ext (funext fun n => ?_)))) h1.not_lt
  have : z.coeff n = ⟨a, haMemO⟩ * y.coeff n := Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) hz)
  change τ (z.coeff n) = 0
  rw [this, map_mul, hTauZero, zero_mul]

end FrobeniusPointReduction

end ArithmeticCore.MilnorWood2.Field
