/- Reading edition
Combines two complex coordinate families using a disjoint sum of their index sets and
applies the selected coordinate height bound.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.H.HomogeneousComponentVanishing
import P.AdditionalResults.A.AlgebraicDefinabilityOfProjectiveImages
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem CanonicalHeights2.P.composeLeft (height_bound_of_coordinate_selection : CanonicalHeights2.HomogeneousHeightComparison) : CanonicalHeights2.HolomorphicCoordinateHeightComparison := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb hCovering hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (hCovering z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : Transcendence.K.MultiCone (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      hAnalytic2 := fun _ => hf.hAnalytic2
      ne := fun u hu _ => hf.ne u hu
      hCompact2 := by
        obtain ⟨K, h1, h2, h3⟩ := hf.hCompact2
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      hFderivInj := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.hFderivInj u hu t c hc }
  obtain ⟨S₀, hSZeroSpec⟩ := Transcendence.K.MultiCone.exists_defining_polynomials_of_auxiliary (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => Transcendence.K.analyticOnNhd_of_differentiableOn2 isOpen_univ (CanonicalHeights2.P.HomogeneousComponentVanishing.differentiable_sum_elim ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := height_bound_of_coordinate_selection I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : Transcendence.K.VanishesOnScalings (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (CanonicalHeights2.P.HomogeneousComponentVanishing.eval_sigma_unit_rename m c y).trans ?_
      refine CanonicalHeights2.P.HomogeneousComponentVanishing.eval_smul_vanish_of_homogeneous_closure γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (hSZeroSpec (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (CanonicalHeights2.P.HomogeneousComponentVanishing.eval_sigma_unit_rename m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (hSZeroSpec (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (hCovering u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (hCovering u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (hCovering z).1
  · rw [← h1, ← h2]
    exact hP.2 z
