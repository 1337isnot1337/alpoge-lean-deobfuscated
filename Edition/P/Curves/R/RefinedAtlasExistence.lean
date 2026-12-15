/- Reading edition
Produces a refined atlas from given covering data, keeping the original opens and charts
while verifying the required local membership conditions on each piece.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2

theorem refined_atlas_exists : ScaleCoverFromChartBounds := by
  intro b _ R p k Φ
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, P, hU, fun j => ⟨(h j).1, fun m hm => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ localRing2 z := fun z hz s => ((b.localEquation Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / (Φ.chartRatio z ^ (m + 1) * Φ.f z) ∈ localRing2 z →
      η * (P j).ι (a j) ^ m / (P j).e ^ (m + 1) ∈ localRing2 z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have hDenNeZero := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 (m + 1))) (pow_mem (u z hz).2.1 m) using 1
    rw [PointedFamily2.chartRatio, inv_div, div_pow, div_pow, div_pow, pow_succ (Φ.f z)]
    field_simp
  rcases c with c | c
  · refine ⟨_, p _ (P j) (U j) _ le, fun η => ⟨((((Set.finite_range _).union (Set.finite_range _)).union
      ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, k _ (P j) (U j) (a j) _ hm le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | rfl)
    · exact r z hz _
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 (m + 1))
      rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

end ArithmeticCore.SmoothCurveData.MainAssembly
