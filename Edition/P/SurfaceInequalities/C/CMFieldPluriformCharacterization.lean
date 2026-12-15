/- Reading edition
Shows scaling a power of a differential is bijective and characterizes when scaled
pluriforms are regular or logarithmic. It deduces the height-equivalence input from these
span characterizations.
-/

import P.SurfaceInequalities.D.DerivationChartsAndLatticeInputs
import P.SurfaceInequalities.T.TranscendentalPluriformReduction
import P.SurfaceInequalities.P.ParameterChangeReductionProof

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal TensorProduct

namespace height_equivalence_input_holds
variable {E : Type} [Field E] [NumberField E] (C : SmoothCurveData E) {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_smul_power_differential (k : GaloisBasis) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • power2 E m (D E _ t) :=
  have := (k.separable2 E C.field (k.curveFieldComparison E C).1.1).1 t ht
  (k.powers E C.field (k.curveFieldComparison E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem curveFieldComparison (k : GaloisBasis) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • power2 E m (D E _ t) ∈ C.pluriforms2 ∅ m ↔ IsRegular3 d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (IsLogarithmic2 (φ • power2 E m (D E _ t)) v ↔ IsLocallyIntegralLogForm d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.transcendental_pluriform_reduction_proof k.toSchemeInputs E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.transcendental_pluriform_reduction_proof.power_smul2, smul_smul, div_eq_inv_mul]⟩

theorem span_eq_pluriforms_iff_coefficients (k : GaloisBasis) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • power2 E m (D E _ t)) = C.pluriforms2 ∅ m ↔
      ∀ φ, IsRegular3 d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := bijective_smul_power_differential C k ht m
  have h : ∀ φ, φ • power2 E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • power2 E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (curveFieldComparison C k ht d1 m φ).1]; exact iff_comm

end height_equivalence_input_holds
open height_equivalence_input_holds

theorem height_equivalence_input_holds : HeightEquivalenceInput := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((span_eq_pluriforms_iff_coefficients C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.basicInput ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((curveFieldComparison C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.parameter_change_reduction_proof k.toSchemeInputs E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (span_eq_pluriforms_iff_coefficients C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (curveFieldComparison C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
