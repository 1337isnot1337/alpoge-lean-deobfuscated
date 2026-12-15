/- Reading edition
Proves that every cone admits a nonzero bounded homogeneous denominator D and bounded
weighted-homogeneous numerators whose evaluations equal D times each parameter or
transcendental value.
-/

module

public import P.AbelianHeights.H.HomogeneousFactorizationToolkit
public import P.AbelianHeights.T.TranscendenceRankFacts

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone

open MvPolynomial ArithmeticCore.V.Vojta Fintype Specialization12.ModelDiscriminant ConeNumeratorRepresentation

public theorem transcendentalExtension : ConeNumeratorRepresentation := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨hMAux, hResult, -, -, hQuot, hSpan, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : IndependentParameterField := IndependentParameterField.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (primalityImpliesLift.transcendence_rank_facts E L Z hX).1
  set lt : Option ι → L := primalityImpliesLift.transcendentalExtension Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have hGLower : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have hPowMono : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hCubeExpand : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : AlgOfSize2 s E'.y 0 := by
    refine ⟨X none, fun h => ?_, bounded_mono (by omega) (bounded_X none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, AlgOfSize2 (G s) E'.y (E'.y i) := (hMAux E' s 0 0 h0 h0).2.2.2.2.1
  have hLtSize : ∀ o, AlgOfSize2 (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact alg_of_size_mono (hG.lowerTail s).le (algOfSize_map_option Z (hw.2.2 l))
  have hConeSize : ∀ j, AlgOfSize2 (G (G s)) E'.y (coneCoordinates cone j) := by
    intro j
    have hDegBound : ∀ q, Bounded2 (ρ + 3) (weightedTripleMonomial ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [weightedTripleMonomial]
      exact bounded_mono (by omega)
        (bounded_mul46 (bounded_mul46 (bounded_mul46 (bounded_X _) (bounded_X _)) (bounded_pow (bounded_X _) ρ))
          (bounded_X _))
    have hScaledDeg : ∀ q, Bounded2 (s + (ρ + 3)) (C (cone.ℓ j q) * weightedTripleMonomial ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      bounded_mul46 (bounded_const4 _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (hDegBound q)
    have hsum := ((polynomial_bound_properties2 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => hScaledDeg q).1
    refine (hResult E' (G s) (Option ι)).1 lt _ hLtSize ⟨_, 1, bounded_mono ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, hPowMono, hCubeExpand, hGLower]
    · simpa using bounded_const4 (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [coneCoordinates, primalityImpliesLift.forms2, weightedTripleMonomial, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have hPowSize : ∀ i ≤ s, AlgOfSize2 (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [hPowMono, hCubeExpand, hGLower]
    refine (hResult E' (G s) (Option ι)).1 lt _ hLtSize ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      bounded_mono his (bounded_pow cone.size.2.2.2.1 i), bounded_mono his (bounded_pow
        ((polynomial_bound_properties2 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.primal.1]
  set g2 := G (G s) with hg2
  have hsLeG2 : s + 2 ≤ g2 := hG.add_le_iterate 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.StructuralData g2 (coneCoordinates cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, hConeSize⟩
  have hBasisGood : E'.StructuralData g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => hPowSize i (by have := i.2; omega)⟩
  have hLtAlgSize2 : ∀ o, AlgOfSize2 g2 E'.y (lt o) := fun o => alg_of_size_mono (hG.lowerTail _).le (hLtSize o)
  obtain ⟨F', hFSpan, hFBound, hConeAux2⟩ := exists_monic_over_coordinate_field cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (coneCoordinates cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => mem_span_powers_of_mem_adjoin3 _ hFSpan hFBound hConeAux2 (cone.primal.2 o)
  choose a ha hx using fun o =>
    hSpan E' g2 (Fin (n + 2)) (Fin d) (coneCoordinates cone) _ (lt o) hFc hBasisGood (hLtAlgSize2 o) (hmem o)
  have hConeGood : E'.StructuralData (G g2) (coneCoordinates cone) := ⟨hFc.1.trans (hG.lowerTail _).le, hFc.2.1.trans (hG.lowerTail _).le,
    fun j => alg_of_size_mono (hG.lowerTail _).le (hFc.2.2 j)⟩
  choose p q hp hq hQEvalNeZero3 hpq using fun o j =>
    hQuot E' (G g2) (Fin (n + 2)) (coneCoordinates cone) (a o j) hConeGood (ha o j).2 (ha o j).1
  obtain ⟨D₀, hCommonSupport2, hSupportBound4, hSupportAux4, hD0Ne, hD0Spec⟩ := exists_common_support (coneCoordinates cone) cone.y lt a p q hp hq hQEvalNeZero3 hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [hPowMono, hCubeExpand, hGLower]
    exact h1.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  have hIterFour : G (G g2) = G^[4] s := rfl
  have hIterBound : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [hIterFour]
    exact hG.up (hG.val_add_le (hG.up (hG.val_prod_le_add hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.le_growth_iterate 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have hCompNe : homogeneousComponent m D₀ ≠ 0 := homogeneousComponent_totalDegree_ne_zero3 hD0Ne
  have hCompHomog : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have hCompDeg : (homogeneousComponent m D₀).totalDegree = m := hCompHomog.totalDegree hCompNe
  set κ : Fin (n + 2) → E.K := fun j => primalityImpliesLift.forms2 cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have hConeCoords : coneCoordinates cone = fun j => Z * algebraMap E.K L (κ j) := funext (cone_coordinates_eq_mul cone)
  refine ⟨homogeneousComponent m D₀, fun o => weightedHomogeneousComponent4 cone.wt (m + o.elim 1 fun _ => 0) (hCommonSupport2 o),
    bounded_mono hIterBound (bounded_homogeneousComponent2 hSupportBound4 m), fun o => ?_, hCompNe, by rw [hCompDeg]; exact hCompHomog,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := univariate_bound_weighted_slice (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (hSupportAux4 o)
    exact ⟨h1.1.trans hIterBound, fun k => bounded_mono hIterBound (h1.2 k)⟩
  · rw [coeff_weightedHomogeneousComponent2]
    split_ifs with hi
    · right
      exact ⟨_, by rw [hCompDeg, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have hLtEq : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, primalityImpliesLift.transcendentalExtension]
    have h1 := hD0Spec o
    rw [hConeCoords, hc0, hLtEq] at h1
    have h2 := weighted_slice_eval_component hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (hCommonSupport2 o) h1
    rw [evaluationHom2, hConeCoords, hc0, hLtEq]
    exact h2

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone
