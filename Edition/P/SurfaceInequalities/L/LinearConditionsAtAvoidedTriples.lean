/- Reading edition
Derives a target statement from three assumed inputs by building linear conditions indexed
by integer triples whose first coordinate avoids the prescribed values b.
-/

import P.SurfaceInequalities.F.FrameIndependenceAndGrowthParameters

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem linear_conditions_avoided_triples : VanishingMomentsStep := by
  intro _ hBase hAux k K _ _ _ _ X s b hb z w r f hf
  have lin (J : ℕ × ℕ × ℕ) (hIndexJ : (J.1 : k) ∉ Set.range b) (f : Fin r → K) (hf : IsSectionBasis X w f) (a : Fin r → k) :
      weightedFiberMoment X z J (∑ i, a i • f i) = ∑ i, a i * weightedFiberMoment X z J (f i) := by
    obtain ⟨μ, hμ⟩ := hBase k K X s b hb z J w hIndexJ
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (IsSectionBasis.mem_of_inputs hf i), smul_eq_mul]
  refine ⟨fun hz => ?_, fun J hIndexJ hd => ⟨?_, fun f' hf' h => hd ?_, fun φ hφ ψ hψ h => ?_⟩⟩
  · let C : Set (Fin r → k) := {c | ∃ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b ∧ c = fun i => weightedFiberMoment X z J (f i)}
    have top : Submodule.span k C = ⊤ := by
      by_contra h
      obtain ⟨l, hlNeZero, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
        (hAux k K X s b hb z w hz _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs hf i))
          fun J hIndexJ => by
            have := hl (Submodule.subset_span ⟨J, hIndexJ, rfl⟩)
            rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
            rw [lin J hIndexJ f hf]
            exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
      exact hlNeZero (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
    have ex := Submodule.exists_fun_fin_finrank_span_eq k C
    rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
    obtain ⟨g, g1, -, g2⟩ := ex
    choose J hIndexJ hg using g1
    refine ⟨J, hIndexJ, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
    convert g2 using 1
    exact funext fun j => (hg j).symm
  · refine ⟨_, IsSectionBasis.mul hf (c := (Matrix.of fun i j => weightedFiberMoment X z (J j) (f i))⁻¹) ?_, fun i j => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [lin _ (hIndexJ j) f hf, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hd.isUnit]
      rfl
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hf'.2 ▸ IsSectionBasis.mem_of_inputs hf i)
    have : (Matrix.of fun i j => weightedFiberMoment X z (J j) (f i)) = Matrix.of g * Matrix.of fun i j => weightedFiberMoment X z (J j) (f' i) := by
      ext i j
      rw [Matrix.of_apply, ← hg, lin _ (hIndexJ j) f' hf']
      rfl
    rw [this, Matrix.det_mul, h, mul_zero]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hφ)
    obtain ⟨a', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hψ)
    have : a - a' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd (by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact funext fun j => (lin _ (hIndexJ j) f hf a).symm.trans ((h j).trans (lin _ (hIndexJ j) f hf a')))
    rw [sub_eq_zero.mp this]

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
