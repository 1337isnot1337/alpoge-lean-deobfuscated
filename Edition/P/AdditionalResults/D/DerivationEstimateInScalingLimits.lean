/- Reading edition
Defines a vanishing condition for scaled number field discriminant errors and uses a
derivation estimate to obtain a corresponding bound in the scaling limit.
-/

import P.AdditionalResults.A.ArithmeticDerivationHeightEstimate

set_option autoImplicit false

noncomputable section
namespace SupplementaryConditions
open IntermediateField Filter BoundContext ArithmeticBackground ENNReal

def ShiftChainCondition (σ : InfiniteDepthScaling) (K : σ.I → HeightElimination) : Prop := ∀ C : ℕ, σ.ultralimitFiltration (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem LinearVojtaBound.limit_bound_of_derivation_estimate {Ω B : Type} [Field Ω] [Algebra Qbar Ω] [Fintype B] {n : ℕ} (hV : derivationHeightEstimate)
    (D : Fin n → Derivation Qbar Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, logJacobianDet2 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin Qbar (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (frameCoords y u))) ∧
      ∀ (σ : InfiniteDepthScaling) (z : ArithmeticCore.V.RationalPoint2 Ω σ.Q) (K : σ.I → HeightElimination), ShiftChainCondition σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.HasUltraPlaceBound (fun β => z.val (logJacobianDet2 D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.indicatorWeight fun o => z.val (frameCoords y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (frameCoords y u) fun β => logJacobianDet2 D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (frameCoords_ne_zero hy hu) hu
  have hxMemClosure : ∀ o, x o ∈ Subfield.closure (Set.range (frameCoords y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (frameCoords y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, hxMemClosure o, inv_mem (hxMemClosure o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * algebraicTupleLogHeight (fun o => σ.rep (z.val (frameCoords y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.ultralimit_add_le _ _).trans ?_⟩
  · obtain ⟨K', hRepMem, hEventuallyEq⟩ : ∃ K' : σ.I → HeightElimination, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else HeightElimination.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, HeightElimination.mem_gen2 (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [hEventuallyEq, σ.eventually_specialize_point z G' hz K' hRepMem] with i e ⟨z', _, hDvd28⟩
    rw [e]
    generalize K' i = K at z' hDvd28 ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [ArithmeticCore.V.RationalPoint2.val, dif_pos (hDvd28 _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (hDvd28 _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (logJacobianDet2 D (u β)), fun β k => z'.val (u β k), fun β => (hDvd28 _ (h3 (.inr β)).1).2.symm,
      fun β k => (hDvd28 _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (hDvd28 g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have hLogDiscNonneg : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (frameCoords y u o)) i) = fun o => (z'.val (frameCoords y u o) : Qbar) from
      funext fun o => (hDvd28 _ (h3 (.inl o)).1).2.symm, affineHeight_comp_embedding, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.mul_ultralimit_le_of_eventually_le_add (C := 0) (g := fun i => algebraicTupleLogHeight fun o => σ.rep (z.val (frameCoords y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end SupplementaryConditions
