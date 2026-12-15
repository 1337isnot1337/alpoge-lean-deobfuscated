/- Reading edition
Shows that r+1 vectors from a set whose span has rank at most r are dependent, and deduces
that pairing minors of size r+1 vanish over reduced base rings.
-/

module

public import P.AbelianHeights.D.DatumConstructionAndRankStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

private lemma not_linear_independent_of_rank_le {A M : Type} [Field A] [AddCommGroup M]
    [Module A M] {r : ℕ} (s : Set M) (hs : Module.rank A (Submodule.span A s) ≤ r)
    (v : Fin (r + 1) → M) (hWitness : ∀ j, v j ∈ s) : ¬LinearIndependent A v := fun h => by
  have hv' : LinearIndependent A fun j => (⟨v j, Submodule.subset_span (hWitness j)⟩ :
      Submodule.span A s) :=
    LinearIndependent.of_comp (Submodule.span A s).subtype h
  have := hv'.cardinal_le_rank.trans hs
  simp at this

theorem rank_bound_minors_vanish_reduced : rankBoundImpliesMinorsVanishReduced := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  set M := Matrix.of fun i j => μ.form (γ i) (𝒟.derivVector (z j))
  refine IsReduced.eq_zero _ ?_
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro (P : Ideal R) (hP : P.IsPrime)
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
  set y := algebraMap R P.ResidueField
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp <|
    not_linear_independent_of_rank_le _ (hrank P.ResidueField y)
      (fun j => μ.evalForm2 y (𝒟.derivVector (z j))) fun j => ⟨z j, rfl⟩
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hk (congrFun h k), ?_⟩
  funext i
  simpa [M, Matrix.mulVec, dotProduct, DifferentialReductionData.FormData.evalForm2, mul_comm] using congrFun hc (γ i)

end ArithmeticCore.AbelianHeights2.SlotRelation
