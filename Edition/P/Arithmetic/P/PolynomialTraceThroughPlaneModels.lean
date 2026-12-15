/- Reading edition
Defines traces using diagonal coefficients of polynomial remainders and combines two such
traces to compute field traces over a polynomial in the plane coordinate.
-/

module
public import P.Arithmetic.P.PolynomialDescentByJointDetection
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S]

def polynomialTrace (n : ℕ) (G P : R[X]) : R := ∑ j ∈ Finset.range n, ((P * X ^ j) %ₘ G).coeff j

def iteratedPolynomialTrace (n m : ℕ) (G : R[X][Y]) (π : R[X]) (P : R[X][Y]) : R[X] :=
  polynomialTrace m (π.map C - C X) ((polynomialTrace n G P).map C)

private theorem monic_map_sub_c_x {m : ℕ} (hm : 0 < m) {π : R[X]} (hπ : MonicOfDegree m π) :
    (π.map C - C X : R[X][X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  refine (hπ.monic3.map C).sub_of_left ?_
  rw [degree_C X_ne_zero, degree_map_eq_of_injective C_injective, degree_eq_natDegree hπ.monic3.ne_zero,
    hπ.natDegree_eq3]
  exact_mod_cast hm

theorem polynomial_trace_map (f : R →+* S) (n : ℕ) {G : R[X]} (hG : G.Monic) (P : R[X]) :
    polynomialTrace n (G.map f) (P.map f) = f (polynomialTrace n G P) := by
  simp only [polynomialTrace, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_map, map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem iterated_polynomial_trace_map (f : R →+* S) {n m : ℕ} (hm : 0 < m) {G : R[X][Y]} (hG : G.Monic) {π : R[X]}
    (hπ : MonicOfDegree m π) (P : R[X][Y]) :
    iteratedPolynomialTrace n m (G.map (mapRingHom f)) (π.map f) (P.map (mapRingHom f)) = (iteratedPolynomialTrace n m G π P).map f := by
  unfold iteratedPolynomialTrace
  have e1 : ((π.map f).map C - C X : S[X][X]) = (π.map C - C X).map (mapRingHom f) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, map_C, coe_mapRingHom, Polynomial.map_X,
      mapRingHom_comp_C]
  have e2 : ((mapRingHom f) (polynomialTrace n G P)).map C = ((polynomialTrace n G P).map C).map (mapRingHom f) := by
    rw [Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, Polynomial.map_map]
  rw [polynomial_trace_map (mapRingHom f) n hG P, e1, e2, polynomial_trace_map (mapRingHom f) m (monic_map_sub_c_x hm hπ),
    coe_mapRingHom]

theorem trace_aeval_eq_polynomial_trace {k K : Type} [Field k] [Field K] [Algebra k K] (pb : PowerBasis k K) (P : k[X]) :
    Algebra.trace k K (aeval pb.gen P) = polynomialTrace pb.dim (minpoly k pb.gen) P := by
  classical
  have hMonic82 := minpoly.monic pb.isIntegral_gen
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace, polynomialTrace, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).natDegree < pb.dim := by
    exact (natDegree_modByMonic_lt _ hMonic82 (minpoly.ne_one _ _)).trans_eq pb.natDegree_minpoly
  have hsum : aeval pb.gen P * pb.basis j =
      ∑ i : Fin pb.dim, ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.basis i := by
    have e : aeval pb.gen P * pb.gen ^ (j : ℕ) = aeval pb.gen ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, map_pow, aeval_X]
    simp only [pb.coe_basis]
    rw [e, aeval_eq_sum_range' hlt,
      Fin.sum_univ_eq_sum_range (fun i => ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.gen ^ i)]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hsum, Basis.repr_sum_self]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} {G : k[X][Y]} {n m : ℕ} {π : k[X]}

theorem IsPlaneModel.transcendental_aeval_of_monic (h : IsPlaneModel x y G) (hm : 0 < m) (hπ : MonicOfDegree m π) :
    Transcendental k (aeval x π) :=
  h.transcendental.aeval π (by rw [hπ.natDegree_eq3]; omega) (by rw [hπ.monic3.leadingCoeff]; exact one_mem _)

private theorem map_sub_c_x_at_adjoin_gen (x : K) (π : k[X]) :
    (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom =
      π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π)) := by
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · simp

private theorem aeval_sub_adjoin_gen_eq_zero (x : K) (π : k[X]) :
    aeval x (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) = 0 := by
  rw [map_sub, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]

private theorem irreducible_sub_adjoin_gen (hx : Transcendental k x) (hm : 0 < m) (hπ : MonicOfDegree m π) :
    Irreducible (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) := by
  set f : RatFunc k := algebraMap k[X] (RatFunc k) π with hf
  have hfC : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective k[X] (RatFunc k) hc)
    rw [natDegree_C, hπ.natDegree_eq3] at this
    omega
  let ι : RatFunc k →ₐ[k] K := (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hι : ι f = aeval x π := by
    simp [ι, hf, RatFunc.algEquivOfTranscendental_algebraMap]
  have hAdjoinMap : k⟮f⟯.map ι = k⟮aeval x π⟯ := by
    rw [adjoin_map, Set.image_singleton, hι]
  let φ : k⟮f⟯ ≃ₐ[k] k⟮aeval x π⟯ := (equivMap k⟮f⟯ ι).trans (equivOfEq hAdjoinMap)
  have hφ : ∀ u, (φ u : K) = ι u := fun u => rfl
  have hirr := (MulEquiv.irreducible_iff (mapEquiv φ.toRingEquiv).toMulEquiv).2 (f.irreducible_minpolyX hfC)
  have hnum : f.num = π := by rw [hf, RatFunc.num_algebraMap]
  have hden : f.denom = 1 := by rw [hf, RatFunc.denom_algebraMap]
  convert hirr using 1
  rw [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, mapEquiv_apply, RatFunc.minpolyX, hnum, hden,
    Polynomial.map_one, mul_one, Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · ext
    simp [hφ, ← hι]

private theorem minpoly_over_adjoin_aeval (hx : Transcendental k x) (hm : 0 < m) (hπ : MonicOfDegree m π) :
    minpoly k⟮aeval x π⟯ x = (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
  have hMonic82 := (monic_map_sub_c_x hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [map_sub_c_x_at_adjoin_gen] at hMonic82 ⊢
  exact (minpoly.eq_of_irreducible_of_monic (irreducible_sub_adjoin_gen hx hm hπ) (aeval_sub_adjoin_gen_eq_zero x π) hMonic82).symm

private theorem is_integral_over_adjoin_aeval (hm : 0 < m) (hπ : MonicOfDegree m π) : IsIntegral k⟮aeval x π⟯ x := by
  have hMonic82 := (monic_map_sub_c_x hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [map_sub_c_x_at_adjoin_gen] at hMonic82
  exact ⟨_, hMonic82, by rw [← aeval_def]; exact aeval_sub_adjoin_gen_eq_zero x π⟩

private theorem finrank_adjoin_over_aeval_eq_degree (hx : Transcendental k x) (hm : 0 < m) (hπ : MonicOfDegree m π) :
    finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ = m := by
  rw [adjoin.finrank (is_integral_over_adjoin_aeval hm hπ), minpoly_over_adjoin_aeval hx hm hπ,
    (monic_map_sub_c_x hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.natDegree_eq3]

private theorem restrict_adjoin_aeval_adjoin_self (x : K) (π : k[X]) :
    (k⟮aeval x π⟯⟮x⟯).restrictScalars k = k⟮x⟯ := by
  rw [adjoin_simple_adjoin_simple]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.subset_insert _ _))
  rintro _ (rfl | rfl)
  · rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  · exact mem_adjoin_simple_self k _

private def adjoinAevalTowerEquiv (x : K) (π : k[X]) : k⟮x⟯ ≃+* k⟮aeval x π⟯⟮x⟯ :=
  have hmem : ∀ a : K, a ∈ k⟮x⟯ ↔ a ∈ k⟮aeval x π⟯⟮x⟯ := fun a => by
    rw [← restrict_adjoin_aeval_adjoin_self x π, mem_restrictScalars]
  { toFun := fun a => ⟨a, (hmem a).1 a.2⟩
    invFun := fun b => ⟨b, (hmem b).2 b.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

private theorem IsPlaneModel.trace_aeval_aeval_over_adjoin_x (h : IsPlaneModel x y G) (P : k[X][Y]) :
    Algebra.trace k⟮x⟯ K (aevalAeval x y P) = aeval (AdjoinSimple.gen k x) (polynomialTrace G.natDegree G P) := by
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis
  rw [← aeval_map_adjoin_gen_eq_aevalAeval, ← hgen, trace_aeval_eq_polynomial_trace, hgen, h.minpoly_eq_map_aeval, hdim, polynomial_trace_map _ _ h.monic]
  rfl

private theorem IsPlaneModel.finrank_over_adjoin_aeval_adjoin_x (h : IsPlaneModel x y G) (hn : MonicOfDegree n G) :
    finrank k⟮aeval x π⟯⟮x⟯ K = n := by
  rw [← Algebra.finrank_eq_of_equiv_equiv (adjoinAevalTowerEquiv x π) (RingEquiv.refl K) (by ext; rfl),
    ← h.natDegree_eq, hn.natDegree_eq3]

theorem IsPlaneModel.finrank_over_adjoin_aeval (h : IsPlaneModel x y G) (hn : MonicOfDegree n G) (hnPos9 : 0 < n) (hm : 0 < m)
    (hπ : MonicOfDegree m π) : finrank k⟮aeval x π⟯ K = n * m := by
  have hE := h.finrank_over_adjoin_aeval_adjoin_x (π := π) hn
  rw [← Module.finrank_mul_finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ K, finrank_adjoin_over_aeval_eq_degree h.transcendental hm hπ,
    hE, mul_comm]

theorem IsPlaneModel.trace_eq_iterated_polynomial_trace (h : IsPlaneModel x y G) (hn : MonicOfDegree n G) (hnPos9 : 0 < n) (hm : 0 < m)
    (hπ : MonicOfDegree m π) (P : k[X][Y]) :
    algebraMap k⟮aeval x π⟯ K (Algebra.trace k⟮aeval x π⟯ K (aevalAeval x y P)) =
      aeval (aeval x π) (iteratedPolynomialTrace n m G π P) := by
  have hint := is_integral_over_adjoin_aeval (x := x) hm hπ
  have := adjoin.finiteDimensional hint
  have hE := h.finrank_over_adjoin_aeval_adjoin_x (π := π) hn
  have : FiniteDimensional k⟮aeval x π⟯⟮x⟯ K := Module.finite_of_finrank_pos (by rw [hE]; exact hnPos9)
  set Q := polynomialTrace n G P
  have : Module.Free k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free k⟮aeval x π⟯⟮x⟯ K := Module.Free.of_divisionRing _ _
  have hTraceEq : Algebra.trace k⟮aeval x π⟯⟮x⟯ K (aevalAeval x y P) =
      aeval (AdjoinSimple.gen k⟮aeval x π⟯ x) (Q.map (algebraMap k k⟮aeval x π⟯)) := by
    apply (algebraMap k⟮aeval x π⟯⟮x⟯ K).injective
    rw [Algebra.trace_eq_of_equiv_equiv (adjoinAevalTowerEquiv x π).symm (RingEquiv.refl K) (by ext; rfl),
      RingEquiv.symm_symm, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_map_algebraMap]
    change algebraMap k⟮x⟯ K _ = _
    rw [RingEquiv.refl_apply, h.trace_aeval_aeval_over_adjoin_x, hn.natDegree_eq3, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hQ : Q.map (algebraMap k k⟮aeval x π⟯) = (Q.map C).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp
  have hpb := trace_aeval_eq_polynomial_trace (adjoin.powerBasis hint) (Q.map (algebraMap k k⟮aeval x π⟯))
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, minpoly_over_adjoin_aeval h.transcendental hm hπ,
    (monic_map_sub_c_x hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.natDegree_eq3, hQ, polynomial_trace_map _ _ (monic_map_sub_c_x hm hπ)] at hpb
  rw [← Algebra.trace_trace (S := k⟮aeval x π⟯⟮x⟯), hTraceEq, hQ, hpb, ← AdjoinSimple.algebraMap_gen k (aeval x π),
    aeval_algebraMap_apply]
  rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
