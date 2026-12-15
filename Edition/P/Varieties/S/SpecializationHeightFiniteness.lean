/- Reading edition
Combines a simple-root specialization lift and finiteness of bounded rational functions to
show that tuples in a finitely generated characteristic-zero field with uniformly bounded
specialization heights form a finite set.
-/

import P.Varieties.A.AnalyticInputPackage
import P.Hypersurfaces.N.NumberFieldHeightAndSizeComparisons
import P.Varieties.I.IntegralSizeArithmetic
set_option autoImplicit false

open ArithmeticCore ProjectiveVarieties2.B MvPolynomial
namespace ProjectiveVarieties2.D
open IntegralSizeCalculus
theorem finite_bounded_height_of_specialization : DirectionsIncluded → ImportedLogarithmicSpecialAck.SimpleRootSpecializationLift → ImportedLogarithmicSpecialAck.BoundedRationalFunctionFiniteness → BoundedHeightFiniteness3 := by
  intro _ hFinite hCount K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, hP, hLocal, forwardShearFamily, mQ, totalCost, h0, dehomogenize, ja, ex⟩ := exists_primitive_presentation K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := pow_bound_le_counting_bound SmoothHypersurfaces2.height_size_comparisons P.natDegree mQ C
  refine ((hCount q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ ht2 n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := separable_map_of_dvd_derivative dehomogenize _ n.1
  refine he t₀ _ s (hP.natDegree_map _) ((Polynomial.map_dvd _ totalCost).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := hFinite K M q t θ P _ η tb.1 top hP hLocal forwardShearFamily r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (ht2 (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := embed2 ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end ProjectiveVarieties2.D
