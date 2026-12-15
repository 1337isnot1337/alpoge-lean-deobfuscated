/- Reading edition
Transfers reduction and coordinate realizations between two formulations of abelian
varieties to establish arithmetic bounds, search soundness and conditional enumeration
guarantees.
-/

import P.AdditionalResults.C.ComputableAbelianVarietyEnumeration
import P.AdditionalResults.A.AbelianVarietySearchSoundness
import P.AdditionalResults.A.AbelianVarietySearchFromEffectiveBounds
import P.AdditionalResults.A.AbelianVarietyArithmeticAndEnumeration
import P.Periods.U.UniquePeriodEncodingEnumeration
import P.Periods.P.PeriodEncodingSearchSoundness
import P.Periods.G.GoodReductionCharacterization

namespace NumberFieldHeights4

open CategoryTheory NumberField Module PeriodLatticeRealization PeriodEncodingEnumeration
open AbelianVarietyEnumeration (enumerationBound)

def IntegralAndThueCorollaries : Prop := CMFieldProperties2 ∧ ∀ e C, (HeightFunctions.EliminationBound e C → IsWeightedPerturbation (pairedDimensionHeightBound e C) ∧
  TorsionCountBound (torsionDimBound e C) ∧ Count2 (enumerationBound e C) ∧ EnumerationSpecification (fun T => periodEncodings T e C) Exists ∧
    EnumerationSpecification (fun T δ => enumeratePeriodEncodings T δ e C) ExistsUnique) ∧ (EnumerationSpecification (fun T => periodEncodings T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (pairedDimensionHeightBound e C) ∧ Computable₂ (torsionDimBound e C) ∧ Computable₂ (enumerationBound e C))

variable {K : Ground2} {A : AbelianVariety2 K} {b m : ℕ}

abbrev AbelianVariety2.toEnumerationVariety {F : Type} [Field F] (A : AbelianVariety2 F) : AbelianVarietyEnumeration.AbelianVariety2 F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev toAbelianVariety7 (A : AbelianVarietyEnumeration.AbelianVariety2 K) : AbelianVariety2 K := ⟨A.toGrp, A.proper, A.integral⟩

theorem tangent_realization_iff_enumeration {o : Fin m → _} {Z} : A.TangentRealization o Z ↔ A.toEnumerationVariety.TangentRealization o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem good_reduction_iff_enumeration {w} : A.GoodReduction3 w ↔ A.toEnumerationVariety.GoodReduction3 w :=
  (AbelianVarietyEnumeration.good_reduction_iff_enumeration.trans (good_reduction_iff_model_condition K A.toEnumerationVariety.toAbelianVarietyData w)).symm

theorem good_reduction_away_iff_enumeration {δ} : A.GoodReductionAwayFrom b δ ↔ A.toEnumerationVariety.GoodReductionAwayFrom b δ :=
  and_congr_right' (forall₂_congr fun _ _ => good_reduction_iff_enumeration)

theorem cmFieldPropertiesProof : CMFieldProperties2 := by
  obtain ⟨h₁, h₂⟩ := AbelianVarietyEnumeration.cmFieldPropertiesProof
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => AbelianVarietyEnumeration.exists_nat_krull_dim A.toEnumerationVariety,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.toEnumerationVariety
    exact ⟨AbelianVarietyEnumeration.krull_dim_eq_dimension A.toEnumerationVariety, fun _ => good_reduction_iff_enumeration, a.subset fun w => mt good_reduction_iff_enumeration.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.toEnumerationVariety).1 m o Z (tangent_realization_iff_enumeration.1 h) (tangent_realization_iff_enumeration.1 k), fun ⟨f⟩ =>
        tangent_realization_iff_enumeration.2 (AbelianVarietyEnumeration.tangent_realization_of_group_iso (A := B.toEnumerationVariety) (B := A.toEnumerationVariety) f.symm (tangent_realization_iff_enumeration.1 h))⟩,
      fun b δ f k => good_reduction_away_iff_enumeration.2 ((c B.toEnumerationVariety).2 b δ f (good_reduction_away_iff_enumeration.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, toAbelianVariety7 A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, toAbelianVariety7 A, d, w, mt good_reduction_iff_enumeration.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, toAbelianVariety7 A, h⟩

theorem sound (e C) : EnumerationSpecification (fun T => periodEncodings T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = basisCombination2 β := funext fun v => by
    rw [basisCombination2, Basis.equivFun_symm_apply]
  have e₂ : basisCombination2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := period_search_soundness e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨toAbelianVariety7 (AbelianVarietyEnumeration.toAbelianVariety6 A), good_reduction_away_iff_enumeration.2
    (AbelianVarietyEnumeration.good_reduction_away_iff_enumeration.2 k.1), tangent_realization_iff_enumeration.2 (AbelianVarietyEnumeration.QuotientRepresentation.of_period_encoding k.2)⟩, fun _ _ => trivial⟩

theorem integral_thue_of_pipeline : IntegralAndThueCorollaries := by
  refine ⟨cmFieldPropertiesProof, fun e C => ⟨fun h => ?_, sound e C, (AbelianVarietyEnumeration.integral_thue_of_pipeline.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (AbelianVarietyEnumeration.integral_thue_of_pipeline.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.toEnumerationVariety S σ Λ k fun w hw => good_reduction_iff_enumeration.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.toEnumerationVariety, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map toAbelianVariety7, (l.length_map _).trans_le hl, fun A good =>
      (k A.toEnumerationVariety (good_reduction_away_iff_enumeration.1 good)).elim fun B k => ⟨toAbelianVariety7 B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := AbelianVarietyEnumeration.candidate_search_of_effective_bounds h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.toEnumerationVariety).1 (good_reduction_away_iff_enumeration.1 good)).imp fun _ => And.imp_right tangent_realization_iff_enumeration.2⟩
  · obtain ⟨p, q⟩ := AbelianVarietyEnumeration.search_property_of_effective_bounds unique_enumeration_of_height_bounds h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨toAbelianVariety7 A, good_reduction_away_iff_enumeration.2 ((p x hx).2 A k).1, tangent_realization_iff_enumeration.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' tangent_realization_iff_enumeration).2 (q A.toEnumerationVariety (good_reduction_away_iff_enumeration.1 good))⟩

end NumberFieldHeights4
