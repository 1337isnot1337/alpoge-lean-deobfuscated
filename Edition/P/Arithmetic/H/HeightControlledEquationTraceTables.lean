/- Reading edition
Lifts trace and characteristic polynomials of regular rational families through a
generator change and assembles compatible equation trace tables over the height controlled
ring.
-/

module
public import P.Arithmetic.P.ProjectiveGeneratorChangeTraces
public import P.Arithmetic.E.EquationTraceTableBaseChange
public import P.Arithmetic.H.HeightControlledPolynomialDescent
public import P.Arithmetic.U.UniformFrameBasesAndTraceHeights
public import P.Arithmetic.H.HeightControlledRationalFunctionRing

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : PlaneCoordinateData κ (heightControlledRing F J)}
  {η : ∀ o, Frame (F o) (K o)}

open heightControlledRing


private theorem algebra_map_trace_congr {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem aeval_pi_eq_affine_coord {k K : Type} [Field k] [Field K] [Algebra k K] {L' : PlaneCoordinateData κ k}
    (hL : L'.GeneratorChangeConditions n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.coord2 x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.coord2 x₀ = algebraMap k K L'.leadingCoeff2 * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem trace_aevalAeval_change_generator {k K : Type} [Field k] [Field K] [Algebra k K] {L' : PlaneCoordinateData κ k}
    {x₀ y₀ : K} (hL : L'.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m) (h : IsPlaneModel x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.coord2 x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((iteratedPolynomialTrace n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← aeval_pi_eq_affine_coord hL x₀, ← h.trace_eq_iterated_polynomial_trace hL.hGSpec13 hn hm hL.hPiSpec5]
  exact algebra_map_trace_congr (hL.adjoin_coord_eq_adjoin_aeval x₀) _

private theorem tracePoly_aevalAeval_change_generator {k K : Type} [Field k] [Field K] [Algebra k K] {L' : PlaneCoordinateData κ k}
    {x₀ y₀ : K} (hL : L'.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m) (h : IsPlaneModel x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.coord2 x₀) :
    ζ.tracePoly (aevalAeval x₀ y₀ P) = (iteratedPolynomialTrace n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.tracePoly_eq_of_trace_eq (trace_aevalAeval_change_generator hL hn hm h P hζ)

private theorem trace_eq_aeval_tracePoly_of_param {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.IsIntegralOverParameter w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.tracePoly w) := by
  subst hζ
  exact hw.trace_eq_aeval_trace_poly

private theorem aeval_coordinateSubstitution (o : Ω) (p : (heightControlledRing F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.coordPoly3)).map (mapRingHom (value2 o))) =
      aeval ((L.filtrationRingMap (value2 o)).coord2 (x o)) (p.map (value2 o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← PlaneCoordinateData.coordinateSubstitution_map]
  rfl

private theorem exists_tracePoly_lift (hn : 0 < n) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (L.filtrationRingMap (value2 o)).G)
    (hη : ∀ o, (η o).T = (L.filtrationRingMap (value2 o)).coord2 (x o)) {u : ∀ o, K o} (hu : u ∈ rationalFamilyRing F J x y)
    (hreg : ∀ o, (η o).IsIntegralOverParameter (u o)) :
    ∃ q : (heightControlledRing F J)[X], ∀ o, q.map (value2 o) = (η o).tracePoly (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := exists_coordinate_denominator2 hn hm (G := L.G) hL.hGSpec13 hxy hL.hPiSpec5 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine exists_poly_of_fibrewise_quotient D ((iteratedPolynomialTrace n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (value2 o))) = 0 := (hxy o).aeval_eq_zero
  have hAevalEq := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (value2 o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at hAevalEq
  rw [show C L.leadingCoeff2 * (L.π - C L.b) = L.coordPoly3 from rfl, aeval_coordinateSubstitution, sub_eq_zero] at hAevalEq
  have hmul : aeval ((η o).T) (D.map (value2 o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (value2 o))) := by
    have h2 := (hPQ o).2
    rw [evalBivariateAt_eq, evalBivariateAt_eq] at h2
    rw [hη o, ← hAevalEq, Polynomial.map_mul, map_mul, ← h2]
    ring
  have hFrameMap := Frame.tracePoly_aeval_mul (hreg o) (D.map (value2 o))
  rw [hmul, tracePoly_aevalAeval_change_generator (hL.map (value2 o)) hn hm (hxy o) _ (hη o)] at hFrameMap
  rw [mul_comm, ← hFrameMap, Polynomial.map_comp, ← iterated_polynomial_trace_map (value2 o) hm hL.hGSpec13.monic3 hL.hPiSpec5]
  simp [PlaneCoordinateData.filtrationRingMap]

theorem tracePoly_coeff_mem (hn : 0 < n) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (L.filtrationRingMap (value2 o)).G)
    (hη : ∀ o, (η o).T = (L.filtrationRingMap (value2 o)).coord2 (x o)) {u : ∀ o, K o} (hu : u ∈ rationalFamilyRing F J x y)
    (hreg : ∀ o, (η o).IsIntegralOverParameter (u o)) (i : ℕ) :
    (fun o => ((η o).tracePoly (u o)).coeff i) ∈ heightControlledRing F J := by
  obtain ⟨q, hq⟩ := exists_tracePoly_lift hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, value_apply]
  exact (q.coeff i).2

private theorem frame_degree_eq_mul (hn : 0 < n) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (L.filtrationRingMap (value2 o)).G)
    (hη : ∀ o, (η o).T = (L.filtrationRingMap (value2 o)).coord2 (x o)) (o : Ω) : (η o).degree3 = n * m := by
  rw [Frame.degree3, hη o]
  exact (hL.map (value2 o)).finrank_eq_mul hn hm (hxy o)

theorem exists_charPoly_lift (hn : 0 < n) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (L.filtrationRingMap (value2 o)).G)
    (hη : ∀ o, (η o).T = (L.filtrationRingMap (value2 o)).coord2 (x o)) {u : ∀ o, K o} (hu : u ∈ rationalFamilyRing F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).HasPoleBound2 D (u o)) :
    ∃ χ : (heightControlledRing F J)[X][Y], ∀ o, χ.map (mapRingHom (value2 o)) = (η o).charPoly (u o) := by
  have hIndexWeightEq := frame_degree_eq_mul hn hm hL hxy hη
  have hc := Frame.char_poly_coeff_mem_of_trace_powers η hIndexWeightEq (fun o => (hreg o).1) fun j _ i =>
    tracePoly_coeff_mem hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := exists_bounded_bivariate_polynomial (fun o => (η o).charPoly (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.natDegree_charPoly, hIndexWeightEq o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).natDegree_charPoly_coeff_le j).trans (by
      rw [hIndexWeightEq o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem value_mem_coordinate_space (c : κ) :
    (fun o => (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c) ∈ rationalFamilyRing F J x y := by
  have h : (fun o => (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c) = fun o =>
      evalBivariateAt x y o (L.num c) / evalBivariateAt x y o (C (L.D.comp L.coordPoly3)) ^ L.wt c := by
    funext o
    rw [evalBivariateAt_eq, evalBivariateAt_eq, aeval_coordinateSubstitution]
    rfl
  rw [h]
  exact rationalFamilyRing.div_mem_regularSubalgebra (rationalFamilyRing.eval_mem2 _) (pow_mem (rationalFamilyRing.eval_mem2 _) _)

theorem exists_compatible_equation_trace_table [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.GeneratorChangeConditions n m)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (L.filtrationRingMap (value2 o)).G) (hD : ∀ o, (L.filtrationRingMap (value2 o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.filtrationRingMap (value2 o)).coord2 (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).HasPoleBound2 D ((L.filtrationRingMap (value2 o)).value2 (x o) (y o) c)) :
    ∃ t : EquationTraceTable κ N (heightControlledRing F J), ∀ o, (t.filtrationRingMap (value2 o)).TableCompatibility (L.filtrationRingMap (value2 o)) n m ∧
      (∀ c, (t.filtrationRingMap (value2 o)).χ c = (η o).charPoly ((L.filtrationRingMap (value2 o)).value2 (x o) (y o) c)) ∧
      ∀ γ, (t.filtrationRingMap (value2 o)).τ γ =
        (η o).tracePoly (∏ c, (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => exists_charPoly_lift hn hm hL hxy hη (value_mem_coordinate_space c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c ^ (γ c : ℕ)) ∈
      rationalFamilyRing F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c) ^ (γ c : ℕ)) ∈
        rationalFamilyRing F J x y := prod_mem fun c _ => pow_mem (value_mem_coordinate_space c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have hMonoProd : ∀ (γ : κ → Fin N) o,
      (η o).IsIntegralOverParameter (∏ c, (L.filtrationRingMap (value2 o)).value2 (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => exists_tracePoly_lift hn hm hL hxy hη (hmem γ) (hMonoProd γ)
  have hIndexWeightEq := frame_degree_eq_mul hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have hCoordSize : ∀ c, MonicOfDegree (n * m) ((η o).charPoly ((L.filtrationRingMap (value2 o)).value2 (x o) (y o) c)) := fun c =>
    monic_of_degree_of_natDegree_eq (Frame.charPoly_monic _) (by rw [Frame.natDegree_charPoly, hIndexWeightEq o])
  refine (EquationTraceTable.table_valid_iff (hL.map (value2 o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show MonicOfDegree _ ((χ c).map (mapRingHom (value2 o)))
    rw [hχ c o]
    exact hCoordSize c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (value2 o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.aevalAeval_charPoly_eq_zero
  · show _ = aeval _ ((τ γ).map (value2 o))
    rw [hτ γ o]
    exact trace_eq_aeval_tracePoly_of_param (hη o) (hMonoProd γ o)

end ArithmeticCore.FrobeniusProjectiveFiltration
