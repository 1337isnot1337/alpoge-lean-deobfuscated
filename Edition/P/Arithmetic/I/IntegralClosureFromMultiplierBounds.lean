/- Reading edition
Combines radical multiplier enlargement, chain stabilization and multiplier generator
bounds to prove the integral closure statement with controlled generator sizes.
-/

module
public import P.Arithmetic.I.IteratedEnlargementReachesIntegralClosure
public import P.Arithmetic.B.BoundedGeneratorsForModelOrders

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta ModelDiscriminant

attribute [local instance] ImportedModel.polyAlgebra5 ImportedModel.fracAlgebra

theorem integral_closure_of_multiplier_bounds : IntegralClosureOfMultiplierBounds := by
  intro hMLe hCS G G' hBound hS hExtension hValuation E g ι _ w hw
  have hG : Good G := hBound.1
  have hA : Size2.ArithmeticSizeBounds G := hS.1.1
  have hR : Size2.QuotientClosure G := hS.1.2.1
  have hQ : Size2.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := hExtension E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have hGTwo : 1000 ≤ G^[2] g := hG.thousand_le_iterate g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.val_add_le (hG.val_add_le h1 h1) (le_trans (by norm_num) hGTwo : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have hGThree : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.val_prod_le_add h1 h1
    exact hG.val_prod_le_add (le_trans (by norm_num) hGTwo : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have hMinDeg : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.growth_le_step h2) (by norm_num)
  have hdisc : ∀ k, Bounded2 (G^[k] (G^[6] g)) M.minimalResultant := fun k =>
    bounded_mono ((hG.up hGThree (by norm_num)).trans (hG.le_growth_iterate k _)) M.bounded_discriminant
  have hMapNeZero : map (algebraMap ℤ ℚ) M.minimalResultant ≠ 0 := fun h =>
    M.minimal_resultant_ne_zero (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have hStep : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.hasBoundedGenerators (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = multiplierSet (principalRadical O (map (algebraMap ℤ ℚ) M.minimalResultant)) →
      M.hasBoundedGenerators (G^[k + 1] (G^[6] g)) O' := fun k O O' hP hOPrime hOAux => by
    rw [Function.iterate_succ_apply']; exact M.hasBoundedGenerators_multiplier G hValuation (hdisc k) hP hOPrime hOAux
  have hchain : ∃ j ≤ M.powerBasis3.dim * (map (algebraMap ℤ ℚ) M.minimalResultant).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.hasBoundedGenerators (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    exists_integrally_closed_after_enlargement hMLe hCS G M.hasBoundedGenerators (G^[6] g) M.powerBasis3.dim M.powerBasis3.basis
      (map (algebraMap ℤ ℚ) M.minimalResultant) M.order M.poly_algebraMap_injective M.linear_independent_basis_over_polynomials M.order_eq_span_powerBasis hMapNeZero
      (fun _ hx => M.discr_smul_mem_order hx) M.order_primewise_saturated (M.hasBoundedGenerators_order G hR hdim hMinDeg hsize) hStep
  obtain ⟨j, hj, O, ⟨z, hz, hzSpec⟩, -, hfg, hSubO⟩ := hchain
  have hjLeIter : j + 8 ≤ G^[99] g := by
    have hTotDeg : (map (algebraMap ℤ ℚ) M.minimalResultant).totalDegree ≤ 8 * G g ^ 2 := M.totalDegree_discriminant_le2
    have hpd : M.powerBasis3.dim ≤ G g := by rw [M.powerBasis_dim2]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd hTotDeg)
    have hGFourProd : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.val_prod_le_add (hG.up h1 (by norm_num)) hGThree
    have hGFourGe : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) hGTwo : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.val_add_le (hj'.trans hGFourProd) hGFourGe).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hIterLeG : G^[j + 8] g ≤ G' g := by
    have := hBound.2 g
    rw [Function.iterate_one] at this
    exact (hG.iterate_growth_le_tower hjLeIter le_rfl).trans this
  have hIterAdd : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have hIterEight : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [hIterAdd, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have hIterateLe2 : G^[j] (G^[6] g) ≤ G' g := by
    rw [hIterAdd]; exact (hG.iterate_growth_le_tower (by omega) le_rfl).trans hIterLeG
  have hIterPos : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.lowerTail g)) ((hG.up h1 (by norm_num)).trans (hG.le_growth_iterate j _))
  have hgLeIter : g ≤ G^[j] (G^[6] g) := (hG.le_growth_iterate 6 g).trans (hG.le_growth_iterate j _)
  let zCycle : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ hIterPos⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have hzProp : ∀ k, AlgOfSize2 (G' g) E.y (z k : E.K) := fun k => by
    have hChainStep : M.baseParameterField.StructuralData (G^[j] (G^[6] g)) w := ⟨hzSpec.1, hw.2.1.trans hgLeIter, fun l => alg_of_size_mono
      ((hG.iterate_mono_step 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.le_growth_iterate j _)))
      (M.alg_of_size_generator_over_base G hA hG l)⟩
    have hq := hQ M.baseParameterField _ ι w (z k : E.K) hChainStep (hzSpec.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => alg_of_size_mono (hgLeIter.trans (hG.lowerTail _).le) (hw.2.2 l)) hq
    rw [hIterEight] at hr
    exact alg_of_size_mono hIterLeG hr
  refine ⟨zCycle, ⟨hw.1.trans (hgLeIter.trans hIterateLe2), (Fintype.card_fin _).le, fun i => hzProp _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.isIntegral_of_base_isIntegral (M.is_integral_coe (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have hxlMem : xl ∈ Subalgebra.toSubmodule O := hSubO xl (M.is_integral_of_coe (M.isIntegral_base_of_coords hx))
    rw [hz] at hxlMem
    have hxSpan : x ∈ (Submodule.span (rationalAdjoin M.baseValues2) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.span_coe_eq_image z]; exact ⟨xl, hxlMem, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hxSpan
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 hIterateLe2
    have hzf : zCycle ⟨k, hk⟩ = (z k : E.K) := by simp only [zCycle, Nat.mod_eq_of_lt k.2]
    have hSmulEq : c k • (z k : E.K) = (Subalgebra.inclusion M.rationalAdjoin_base_le (c k)) • zCycle ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [hSmulEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end ArithmeticCore.Specialization12
