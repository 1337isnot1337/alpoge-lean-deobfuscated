/- Reading edition
Shows that an imported point operation on Weierstrass curves commutes with the point map
induced by an algebra homomorphism between base change fields.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

theorem point_op_comm_baseChange_map : NormalizedTorsionProductMap := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : importedTwoCubic (W.baseChange K') (f x) = f (importedTwoCubic (W.baseChange K) x) := by
    simp [importedTwoCubic, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : importedTwoCubic (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (importedTwoCubic (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [normalizedTorsionProduct, map_div₀, map_pow, map_prod, hk, hΔ]

end ArithmeticResults
