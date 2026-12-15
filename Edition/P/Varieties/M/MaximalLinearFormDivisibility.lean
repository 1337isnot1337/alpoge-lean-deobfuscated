/- Reading edition
Combines bounded torsion exponents with the good reduction inputs to find an integral
normalizing matrix such that every linear form saturated modulo the uniformizer has
coefficients divisible by it.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.L.LinearFormsAndHomogeneousStrips
set_option autoImplicit false

namespace ProjectiveVarieties2.F
open MvPolynomial ProjectiveVarieties2.F.SpecializedFormCriteria

theorem integralNormalization_of_goodReduction : GoodReductionInputs → BoundedTorsionExponent → IntegralNormalizationStatement := by
  intro _ hLevel N n K _ _ O π I hIdeal pi scaleChain st hom s' pr
  have hPiNe : π.1 ≠ 0 := fun z => pi.ne_zero (Subtype.ext z)
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ hom_isSaturated (I.comap (map O.subtype) ⊔ Ideal.span {C π}) := not_forall.1 fun h => pr.ne_top ((Ideal.eq_top_iff_one _).2 fun l =>
    (h l l).elim fun e q => ⟨e + 1, by rwa [mul_one, pow_succ]⟩)
  obtain ⟨j₀, h⟩ := hLevel N n K O π I hIdeal pi scaleChain st hom s' _ ⟨pr, fun f q m l => (q l).imp fun e p => by
      obtain ⟨j, c, a, -, b⟩ := homogeneousComponent_mem_sup_span hom p (e + m)
      rw [← homogeneousComponent_mul_of_isHomogeneous6 (isHomogeneous_X_pow l e), b]
      exact add_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩)),
    fun f q l => ⟨0, by rwa [pow_zero, one_mul]⟩, ⟨l, hl⟩, 0, fun _ => 1, fun l => ⟨isHomogeneous_one _ _, by rw [pow_zero, sub_self]; exact zero_mem _,
      fun f q => by rwa [one_mul]⟩⟩ 1
  obtain ⟨P, -, p1, p2⟩ := scaleChain.integral K (RingHom.id K)
  obtain ⟨g, g1, g2, hGBound⟩ := exists_normalizing_matrix (pow_ne_zero j₀ hPiNe) fun a => bound (l := l) pi hom
    (fun f q => p2 f ((p1 f).2 fun l => ⟨0, by rw [pow_zero, one_mul]; exact (congrArg (· ∈ _) (map_id f)).mp (Ideal.mem_map_of_mem _ q)⟩))
    fun f e j u v => h f _ j u v fun w => hl (pr.mem_of_pow_mem e w)
  exact ⟨g, ⟨g1, g2⟩, fun a q i => ⟨⟨_, hGBound _ (saturated_linearForm_rescale hPiNe hom g1 g2 q) i⟩, Subtype.ext (mul_inv_cancel_left₀ hPiNe _).symm⟩⟩

end ProjectiveVarieties2.F
