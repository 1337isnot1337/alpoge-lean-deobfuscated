import RationalAbc.LocalEstimate.SectionKernel

/-!
# A graph penalty controls an evaluation cut

At field level the relative value is finite. Here δ is any upper
bound for this value, with δ ≠ ⊤ so that δ.toReal gives a real
bound. Using an integral loss for δ requires a separate comparison
as in P.M32461:52–68. That comparison is an input in SectionCharges.

The comparison uses P.M66684:17–21,67–78 and P.M35098:70–79.
Monotonicity and the image inclusion give the subspace inclusions.
The graph matrix turns the image penalty into a bound for a cut,
without assuming that reduction commutes with taking a kernel.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
namespace SectionCosts
open LinearSystems LinearSystems.SubmoduleModel.Sub LinearSystems.ValuedSpace Matrix

variable {K : Type} [Field K] {M : ValuedSpace.{0} ℚ} {N : ValuedSpace.{0} K}
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pieces of field reduction at one prime used by the argument.
The field laws include an image inclusion for every integral matrix. -/
structure FieldReduction (M : ValuedSpace.{0} ℚ) (N : ValuedSpace.{0} K) where
  red : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  same : M.totalValue = N.totalValue
  length : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), subspaceLength (red ι S) = subspaceLength S
  blocks : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ),
    red (ι ⊕ κ) (S.blockSum T) = (red ι S).blockSum (red κ T)
  image : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red ι S).map (t.map (Int.castRingHom K)) ≤ red κ (S.map (t.map (Int.castRingHom ℚ)))

namespace FieldReduction
variable (D : FieldReduction M N)

/-- P.M40518:54–57 at an arbitrary integral constraint matrix. -/
theorem reduce_preimage (t : Matrix κ ι ℤ) (Λ : M.Sub κ) :
    D.red ι (Λ.comap2 (t.map (Int.castRingHom ℚ))) ≤
      (D.red κ Λ).comap2 (t.map (Int.castRingHom K)) := by
  apply map_le_iff_le_comap2.mp
  exact (D.image t _).trans ((D.red κ).monotone (map_le_iff_le_comap2.mpr le_rfl))

theorem image_loss (t : Matrix κ ι ℤ) (S : M.Sub ι) {δ : ℝ≥0∞} (finite : δ ≠ ⊤)
    (price : N.rel (D.red κ (S.map (t.map (Int.castRingHom ℚ))))
      ((D.red ι S).map (t.map (Int.castRingHom K))) ≤ δ) :
    subspaceLength (M := M) (S.map (t.map (Int.castRingHom ℚ))) -
      subspaceLength (M := N) ((D.red ι S).map (t.map (Int.castRingHom K))) ≤ δ.toReal := by
  have h := ENNReal.toReal_mono finite price
  rw [rel_toReal, ValuedLattice.rel, inf_eq_right.2 (D.image t S), val_eq_dim, val_eq_dim,
    D.length] at h
  exact h

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem graphMatrix_cast (F : Type) [Field F] (t : Matrix κ ι ℤ) :
    (graphMatrix t).map (Int.castRingHom F) = graphMatrix (t.map (Int.castRingHom F)) := by
  ext k (i | j) <;> simp [graphMatrix, one_apply]

/-- The only charged loss is that for the graph matrix. The evaluation
row contributes an inclusion and does not add a second penalty. -/
theorem evaluation_cut (t : Matrix κ ι ℤ) (Λ : M.Sub κ) (ev : Matrix Unit ι ℤ)
    {δ : ℝ≥0∞} (finite : δ ≠ ⊤)
    (price : N.rel
      (D.red κ (((⊤ : M.Sub ι).blockSum Λ).map ((graphMatrix t).map (Int.castRingHom ℚ))))
      ((D.red (ι ⊕ κ) ((⊤ : M.Sub ι).blockSum Λ)).map ((graphMatrix t).map (Int.castRingHom K))) ≤ δ) :
    ValuedLattice.rel
      (((D.red κ Λ).comap2 (t.map (Int.castRingHom K))).map (ev.map (Int.castRingHom K)))
      (D.red Unit ((Λ.comap2 (t.map (Int.castRingHom ℚ))).map (ev.map (Int.castRingHom ℚ)))) ≤
      δ.toReal := by
  refine cut_of_graph (t.map (Int.castRingHom ℚ)) Λ (t.map (Int.castRingHom K)) (D.red κ Λ)
    (ev.map (Int.castRingHom K)) D.same (D.length Λ).symm (D.length _) (D.reduce_preimage t Λ)
    (D.image ev _) ?_
  have drop := D.image_loss (graphMatrix t) ((⊤ : M.Sub ι).blockSum Λ) finite price
  rw [graphMatrix_cast, graphMatrix_cast, D.blocks] at drop
  refine le_trans (sub_le_sub_left ?_ _) drop
  exact length_strictMono.monotone (map_mono2 _ (prod_mono2 le_top le_rfl))

end FieldReduction
end SectionCosts
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
