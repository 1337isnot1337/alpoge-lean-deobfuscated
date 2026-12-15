/- Reading edition
Combines the normalized number field height identity, positive definite form data, a
height comparison estimate, and auxiliary hypotheses to establish the required height
condition.
-/

import P.Heights.H.HomogeneousCoordinateChangesAndHeights
import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.Heights.H.HomogeneousIntegralityAndDimension
set_option autoImplicit false

open MvPolynomial Matrix CanonicalHeights2.P.HomogeneousCoordinateChanges in
open BoundContext (defectIdeal algebraicTupleLogHeight HeightElimination) in
open DerivationHeights (map_mem2) in
theorem CanonicalHeights2.P.height_condition_of_normalization (cellsFromWires : DynamicalHeightDescent.HeightDecreaseStatement) (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) (ql : CanonicalHeights2.QuadraticHeightLaws) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (hUniformHeight4 : CanonicalHeights2.CanonicalHeightComparison) : CanonicalHeights2.CoordinateHeightImprovement := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω hOmega hModP hF dg hDegBound lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨hLow, up⟩ := hUniformHeight4 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, hBetaLe⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have hMLeKappa : M + 4 ≤ κ := by omega
  have hBetaLeKappa : β ≤ κ := by omega
  have hTwoLeKappa : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, algebraicTupleLogHeight z = ht z := fun z =>
    (BoundContext.affineHeight_comp_embedding (HeightElimination.gen z) fun i => ⟨z i, HeightElimination.mem_gen2 z i⟩).trans (he _ _ (algebraMap (HeightElimination.gen z).F Q) fun i => ⟨z i, HeightElimination.mem_gen2 z i⟩).symm
  obtain ⟨F', f1, f2, hFSpec⟩ := chartData2 ε (y := fun a => g (x a)) hModP hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, map_mem2 F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have hNeZero : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.ResidueVector.ne a)
  obtain ⟨p1, p2, hFin⟩ := right_base_of_compatible_forms A m.right_base_of_compatible_forms
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (DerivationHeights.hFLe3 M Q), BoundContext.Hom I ∧ ∀ P, P ∈ I ↔ VanishesToOrder (A ∘ x) P :=
    ⟨DerivationHeights.IntegralChangeOfBasis.transfer_coefficient_sum_vanishing (Set.range (A ∘ x)), DerivationHeights.IntegralChangeOfBasis.homogeneous_component_mem_cone_ideal3 _, fun P => DerivationHeights.IntegralChangeOfBasis.mem_homogeneousVanishing_iff.trans Set.forall_mem_range⟩
  have hIdealLe : ∀ a (c : Q), I ≤ defectIdeal Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have hVanishImp : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    cut2 A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans hBetaLeKappa)
  have hContainImp : ∀ z, I ≤ defectIdeal Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => hVanishImp z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, hDegSpec⟩ := trdeg_eq_succ_of_no_linear_relations hI n1 li fun P a => (v P).2 fun z c => a _ (hIdealLe z c)
  have nd : ∀ z : ValuationHeights3.ProjCoords M, I ≤ defectIdeal Q z → map_mem2 F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := hContainImp z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (hNeZero _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : DynamicalHeightDescent.depth4 M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, hDegSpec, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (hIdealLe _ _ a)), nd⟩, rfl, rfl⟩
  have hSized : S.SubmodulesInCoordinateSpan := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := CanonicalHeights2.P.HomogeneousCoordinateChanges.exists_monic_relation_of_val_bound (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases hQZero2 : aeval x Q = 0
    · rw [hQZero2, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := hFin P Q n c (fun u => hQZero2 (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [defectIdeal, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ hQZero2]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ hQZero2, ← mul_assoc])))
    rw [(div_eq_iff hQZero2).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact DerivationHeights.ProjPolynomial.aeval_linear_mem_coord_span t1 x⟩
  let π : DynamicalHeightDescent.HeightEliminationData := ⟨⟨k₁, inferInstance⟩, ω, HomogeneousCoordinateChanges.one2 k₁ dg⟩
  have H := @cellsFromWires π M d 4 κ S hTwoLeKappa
  generalize ack 7 κ = B at H hDegBound lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, DynamicalHeightDescent.BoxRow (map_mem2 S.F) 4 l (c • A (x a)) ↔ l * canonicalHeight3 (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← certificateBoxes A hk ql hLow up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), Corresponds k₁ (g (x a)) → l * canonicalHeight3 (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (hNeZero a), hIdealLe _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨hMLeKappa, fun z h => by obtain ⟨a, c, rfl⟩ := hVanishImp z h; exact hIdealLe a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, DerivationHeights.Homogeneous3.defectIdeal_map_eq_push S.maps a.2.1, fun j => ⟨⟨_, hFSpec z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, DynamicalHeightDescent.BoxRow.topPath⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => DerivationHeights.IntegralChangeOfBasis.ev_smul c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.ResidueVector.ne hDegBound b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ hSized fun z a => by
    obtain ⟨b, c, rfl⟩ := hContainImp z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, BoundContext.affineHeight_smul3 _ c0, hh, hA, HomogeneousCoordinateChanges.withTensor hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := eq_of_comp_equiv_symm_eq A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
