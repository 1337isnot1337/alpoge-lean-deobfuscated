/- Reading edition
Embeds each function regular at a point in a finite family satisfying quadratic equations
with a uniformizer factor and shows that algebra maps preserve these equations.
-/

import P.Arithmetic.R.ResidueDerivationInvariantSystems

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace Polynomial6
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem map_quadratic_system {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : IsQuadraticRecursion u c q w) : IsQuadraticRecursion (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem sum_aeval_mul_mem_gen {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (mem_gen_of_mem (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebraMap_mem_gen trivial) (Subring.pow_mem _ (mem_gen_of_mem (by simp)) _)

theorem exists_quadratic_recursion [IsAlgClosed K] [hasGraphSizeBound K L] {x : Place2 K L} {u z : L} (hu : x.ord2 u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      IsQuadraticRecursion u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, Place2.ord2] at hu
  have hValUEqExp : x.1 u = exp (-1) := by rw [x.v_eq_sum_V u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.order_pos_iff_valuation_lt_one u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := exists_finite_local_generators (transcendental_of_order_one x hu) (separable_of_order_eq_one x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (ResidueDerivation.exists_quadratic_recursion_of_finset (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (gen_le_iff.2 ⟨fun a _ => valuation_constant_le_one x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (centerAt x y) < 1 := x.valuation_sub_ev_lt_one hy
    change x.1 (centerAt x y / u) ≤ 1
    rcases eq_or_ne (centerAt x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.order_pos_iff_valuation_lt_one e0).2 e
      rw [map_div₀, hValUEqExp, x.v_eq_sum_V e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, sum_aeval_mul_mem_gen c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact sum_aeval_mul_mem_gen c

end Polynomial6

theorem estimates_of_quadratic_systems (h : WithSystem) : CurveHeightHypotheses.Estimates15 := by
  intro K L _ _ _ _ _ _ x u J hJ z
  obtain ⟨e1, e2⟩ := h.hLaw2 K L x u
  have hu := e1.2 ⟨J, hJ⟩
  have e := e2 J hJ
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := Polynomial6.exists_quadratic_recursion hu hz
  have c' := Polynomial6.map_quadratic_system J c
  rw [hJ.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.hCharacterBound K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with hSum26 | hSum26
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [hSum26, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ hSum26

end ArithmeticCore.Pipeline.CurveHeightHypotheses
