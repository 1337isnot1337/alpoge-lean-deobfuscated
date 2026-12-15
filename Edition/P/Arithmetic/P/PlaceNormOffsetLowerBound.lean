/- Reading edition
Uses simultaneous approximation and a minimality hypothesis to show that some infinite
place detects a large offset for any module vector outside the distinguished line.
-/

module
public import P.Arithmetic.R.ReducedBasisComponentStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem PlaceNorm.map_zero5 (N : PlaceNorm K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem PlaceNorm.nonneg2 (N : PlaceNorm K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, PlaceNorm.map_zero5] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem exists_place_offset_lower_bound : offsetLowerBound := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl hMin2 s hs hMulEvalBound t
  obtain ⟨q, hqLower, hqLeQ, α, hα⟩ := hQ t
  have hxM : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine hMulEvalBound (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := hMin2 _ hxM hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have hqLeQ2 : (q : ℝ) ≤ Q := by exact_mod_cast hqLeQ
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact PlaceNorm.nonneg2 N w f
    · exact hα w
    · exact hfl w
  have hd := PlaceNorm.nonneg2 N w (s - t w • f)
  nlinarith

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
