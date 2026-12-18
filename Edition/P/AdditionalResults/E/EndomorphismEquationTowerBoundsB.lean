/- Reading edition
A parallel variant collecting the same degree and cardinality tower bounds and assembling
them into the envelope dimension condition, under a slightly different auxiliary
hypothesis set.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.V.ValuationBoundsForFormEvaluations
import P.AdditionalResults.S.SmallHeightSolutionsOfEquationSystem
import P.AdditionalResults.L.LinearMapHeightComparisons
set_option autoImplicit false

namespace ValuationHeights3.EndomorphismEquations
end ValuationHeights3.EndomorphismEquations
namespace DynamicalHeightDescent.EndomorphismEquations
open ValuationHeights3 ValuationHeights3.EndomorphismEquations
variable [HeightEliminationData]
open MvPolynomial Matrix BoundContext ArithmeticBackground DerivationHeights DerivationHeights.Compatibility SupplementaryConsequences Submodule
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
theorem permutationTags {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem degree4 {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .pairSub (h.trans ((Nat.add_le_add_left (by omega) j).trans (exponent_le_slotDegree 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact boostedConfig 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.pairSub (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem height_bound_of_offdiag {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .of_le2 (Fintype.card_prod _ _).le ((Le.pairSub n1).mul
    (.of_le2 (card_fin_fun_le_pow_self n1 ht (lt_of_lt_of_le (by norm_num) (large_T 14 j))) ((Le.pairSub (j := 0) le_rfl).pow (.pairSub le_rfl))))
  exact boostedConfig 24 14 (Le.add (r.mono.add ((Le.of_le2 (Fintype.card_prod _ _).le ((Le.pairSub n1).mul r)).mono.mul ((Le.pairSub (j := 0) le_rfl).T 20))) Le.discriminant_estimates_le_bound)

set_option maxHeartbeats 800000 in
theorem exists_fin_range_cover_of_encard_le (bounded_integral_coefficient_space : EffectiveNullstellensatz5) : LieEnvelopeDimensionCondition := fun M κ δ D k G ok j ε hMulEq hCenterAux hEntrywise ⟨A, B, Y, le, pCorrection, hMAux, down, hY⟩ => by
  have e1 := HeightEliminationData.one.trans hCenterAux
  obtain ⟨t, ht, G', hG⟩ := bounded_integral_coefficient_space M κ δ D k G ok
  have two := D.two
  have hOkLe := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := exists_generic_point_endomorphism D.prime (F := D.F) fun P =>
    ⟨Compatibility.hermitianDomain2 D.prime D.hom D.mapFilt (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (FinSuccPolynomial M Qbar ⧸ D.I) →ₗ[Qbar] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → FinSuccPolynomial M Qbar, ∀ a i, Ψ a i = linearCombination6 (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ homogeneous_linear_combination _ (A.hom a)
  have c : ∀ a, LinearIndependent Qbar (aeval x ∘ Ψ a) ∧
      span Qbar (Set.range (aeval x ∘ Ψ a)) = span Qbar (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, aeval_linear_combination2] at this ⊢
    exact segre_closed_of_polynomial_maps (hMAux a) this
  have hm : span Qbar (Set.range (aeval x ∘ Ψ 1)) = prob Qbar x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [pairing_indicator_eq, (c 0).2, (c 1).2, ← pairing_indicator_eq, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have hLinIndep : LinearIndependent Qbar x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (hEntrywise.1 (linearCombination6 v X) ((hx _).1 (by simpa only [aeval_linear_combination2, aeval_X] using z))
      (homogeneous_linear_combination _ (isHomogeneous_X Qbar)))
    simpa [eval_linearCombination_X] using this
  have hPhiX : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => exists_formCoeffs_of_homogeneous (D.mapFilt i) x
  choose g' hg' using fun i l => exists_formCoeffs_of_homogeneous ((hG i).2 l) x
  simp only [← hPhiX] at hf
  have hExtend : ∀ (y : UniformResiduesBelowDepth (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → Qbar) k,
      E ⟨0, A.ne⟩ (algebraMap Qbar L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (map_mem2 D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := equations_isHomogeneous_bound ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.mapFilt) k
    have a : ∀ z : ProjCoords M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (map_mem2 D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [map_equations, permutationTags]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← permutationTags x, ← map_equations, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, hzMem, hzSpec⟩ := down _ ⟨n, e, l.trans (degree4 (by omega) (by omega) (le_T_of_le_T ht)), h⟩
    exact hzSpec ((a z).symm.trans (m ⟨z, hzMem⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 hLinIndep hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', hPhiX] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, map_mem2 D.F z.1} : Set (ProjCoords M)), algebraicTupleLogHeight (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg algebraicTupleLogHeight (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (eval_linear_combination_eq_dotProduct _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (large_T 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (le_tower3 14)
  obtain ⟨y, hProdBound, hScaledLe, hTagCapacity⟩ := boundedHeightSubfield (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (le_tower3 14)) ((Fintype.card_fin _).trans_le (le_tower3 14))
    (le_tower3 14) (le_T_of_le_T ht) ((Fintype.card_coe Y).trans_le pCorrection) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (hExtend y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, hgSpec, s0, hu⟩ := exists_invertible_transform_endomorphism_eq φ h0 (c 1).1 hm hf (fun V => hEntrywise.2 L x φ V (Ideal.ext hx) top (_root_.funext hPhiX)) hProdBound
    fun k => (hExtend y k).2 fun z => hScaledLe z k
  have U : aeval x ∘ (fun i => linearCombination6 (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, aeval_linear_combination2, aeval_X] using (hu i).1
  have U' : ∀ z : ProjCoords M, aeval z ∘ (fun i => linearCombination6 (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => eval_linearCombination_X _ _
  have key : ∀ z : ProjCoords M, D.I ≤ defectIdeal Qbar z → δ * algebraicTupleLogHeight (g *ᵥ z) + 2 * HeightEliminationData.ω ≤ (T 40 j : ℕ) * ε + algebraicTupleLogHeight (g *ᵥ map_mem2 D.F z) := fun z hz => by
    have tr : ∀ P P' : FinSuccPolynomial M Qbar, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have hMulVecEq : g *ᵥ map_mem2 D.F z = s • singleScale y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (linearCombination6 (g i) X)) (C s * singleScale (C ∘ y) (fun i => linearCombination6 (g i) X) i) (by
        rw [← hφ, map_mul, map_imageForm, permutationTags, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, map_imageForm, permutationTags, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have hTagBound := mul_algebraicTupleLogHeight_le_of_pow_eq_sum hTagCapacity (u := g *ᵥ z) (v := singleScale y (g *ᵥ z)) fun i => by
      have := tr (linearCombination6 (g i) X ^ (t + δ)) (∑ l, dyadicPairEntry (C ∘ y) (fun i => linearCombination6 (g i) X) i l * singleScale (C ∘ y) (fun i => linearCombination6 (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, map_imageForm, map_powerForm, permutationTags, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, map_imageForm, map_powerForm, permutationTags, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have hCardLe := height_bound_of_offdiag n1 (le_T_of_le_T ht)
    have hCastMulLe := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hCardLe) (zero_le_one.trans e1)
    have hCardLeMul := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [hMulVecEq, affineHeight_smul3 _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at hCastMulLe
    linarith
  obtain ⟨C, hC⟩ := ValuationHeights3.G.affine_height_linear_forms_le_add_const (fun i => linearCombination6 (g i) X) fun i => homogeneous_linear_combination _ (isHomogeneous_X Qbar)
  refine ⟨g, hgSpec, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.relfinrank_bounds_of_orbit_card two (fun v => algebraicTupleLogHeight (g *ᵥ v)) fun v => (congrArg algebraicTupleLogHeight (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (large_T 40 j))) hCenterAux (zero_le_one.trans HeightEliminationData.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end DynamicalHeightDescent.EndomorphismEquations
