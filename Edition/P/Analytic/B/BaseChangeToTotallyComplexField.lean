/- Reading edition
Constructs, for an extension field with only complex places, a Hecke character whose
modulus is the extended modulus and whose values are the original character evaluated at
relative norms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.N.NormOfCongruenceToOne
import P.Analytic.N.NormPositivityOfTotallyPositiveElement

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_hecke_character_comp_rel_norm {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (hK' : ∀ w : InfinitePlace K', w.IsComplex) (c : HeckeCharacter K) :
    ∃ e : HeckeCharacter K', e.modulus = c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) ∧
      ∀ I : Ideal (𝓞 K'), e.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) := RingOfIntegers.algebraMap.injective K K'
  have hcop : ∀ I : Ideal (𝓞 K'), IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus ↔
      IsCoprime I (c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))) := by
    intro I
    rw [Ideal.isCoprime_iff_exists, Ideal.isCoprime_iff_exists]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨algebraMap (𝓞 K) (𝓞 K') x, Ideal.relNorm_le_comap (𝓞 K) I hx,
        algebraMap (𝓞 K) (𝓞 K') y, Ideal.mem_map_of_mem _ hy, ?_⟩
      rw [← map_add, hxy, map_one]
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, by ring⟩
      · rw [← Ideal.spanNorm_eq]
        exact Ideal.intNorm_mem_spanNorm (𝓞 K) hx
      · have h1 : x - 1 ∈ c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) := by
          have : x - 1 = -y := by rw [← hxy]; ring
          rw [this]
          exact Submodule.neg_mem _ hy
        have h2 := Deduction2.RayNormReciprocity.intNorm_sub_one_mem_of_sub_one_mem c.modulus h1
        have : 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x = -(Algebra.intNorm (𝓞 K) (𝓞 K') x - 1) := by ring
        rw [this]
        exact Submodule.neg_mem _ h2
  refine ⟨{
    toFun := fun I => c.toFun (Ideal.relNorm (𝓞 K) I)
    modulus := c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))
    realSignPlaces := ∅
    modulus_ne_bot := by
      intro h
      exact c.modulus_ne_bot ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
    map_top := by
      show c.toFun (Ideal.relNorm (𝓞 K) ⊤) = 1
      rw [Ideal.relNorm_top]
      exact c.map_top
    map_mul := by
      intro I J
      show c.toFun (Ideal.relNorm (𝓞 K) (I * J)) = _
      rw [map_mul]
      exact c.map_mul _ _
    norm_le_one := fun I => c.norm_le_one _
    eq_zero_iff := by
      intro I hI
      have hN : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
      show c.toFun (Ideal.relNorm (𝓞 K) I) = 0 ↔ _
      rw [c.eq_zero_iff _ hN, hcop I]
    map_span := by
      intro a ha haCond
      simp only [Finset.prod_empty]
      rw [Ideal.relNorm_singleton]
      have hb : Algebra.intNorm (𝓞 K) (𝓞 K') a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
      rw [c.map_span _ hb (Deduction2.RayNormReciprocity.intNorm_sub_one_mem_of_sub_one_mem c.modulus haCond)]
      refine Finset.prod_eq_one fun v _ => ?_
      have hx : ((a : 𝓞 K') : K') ≠ 0 := by
        intro h0
        exact ha (RingOfIntegers.coe_eq_zero_iff.mp h0)
      have hpos := Deduction2.RayNormReciprocity.norm_pos_of_totally_positive (K := K) (E := K') hx
        (fun w hw => absurd hw (not_isReal_iff_isComplex.mpr (hK' w))) v.1 v.2
      have hN : ((Algebra.intNorm (𝓞 K) (𝓞 K') a : 𝓞 K) : K) = Algebra.norm K ((a : 𝓞 K') : K') :=
        Algebra.algebraMap_intNorm a
      rw [hN]
      unfold complexSign
      simp [hpos] }, rfl, fun I => rfl⟩

end

end Deduction2.ZetaDivisibility
