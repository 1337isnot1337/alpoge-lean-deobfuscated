/- Reading edition
Shows that under small perturbations of a curve family, all branch points in a vertical
strip between strictly increasing thresholds stay below an upper height bound and match
the column-index fiber.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy.ColumnStripRootTracking
open _root_.ArithmeticCore.MilnorWood2.Order _root_.ArithmeticCore.MilnorWood2.Monodromy Complex

variable {k d : ℕ}

private theorem eq_of_mem_Ioo_strictMono {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem exists_roots_of_monic_natDegree {n : ℕ} {p : ℂ[X]} (hMonic76 : p.Monic) (hdeg : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMonic76
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem exists_eq_of_isRoot_prod_linear {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem eventually_strip_roots_eq_col_fiber (hCells : monicPolynomialRootFacts) (Q : GaloisBasis k (d + 2)) (u : ℂ → WeightedPlaneAndMonicCoefficients k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (hSpec82 : IsExceptionalStripPartition (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : Good k (d + 2)) col, w.1 = u s → IsMonotoneRootStripAssignment Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := hSpec82.1
  obtain ⟨hMonic76, hdeg, -, -, hPolySpec⟩ := hCells (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := exists_roots_of_monic_natDegree hMonic76 hdeg
  have hYRoot : ∀ j, (monicPolyOfCoeffs (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T hTLe4 hyT using fun j => hSpec82.2.2 (y j) (Or.inr (hYRoot j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact hSpec82.2.1 (T j) (hTLe4 j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨ballRadius, hRadiusPos4, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hRadiusPos4)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, hDeltaSpec, hDeltaMem⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (hPolySpec y hy δ hDeltaMem)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [RootTrackingData.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have hColAux := (hcol.2 i).2
  constructor
  · rintro ⟨hMem, -⟩
    exact eq_of_mem_Ioo_strictMono ha hColAux hMem
  · intro hci
    rw [hci] at hColAux
    refine ⟨hColAux, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.degreeSteps i) := by
      rw [← hy']
      have hp := Q.R.prod w.degreeSteps
      have h1 : (w.degreeSteps).1 = (u s).2 := by simp [Good.degreeSteps, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := exists_eq_of_isRoot_prod_linear hz
    have hYMemU : Q.R.y w.degreeSteps i ∈ U j := by
      refine hDeltaSpec j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have hTjEq : T j = t := eq_of_mem_Ioo_strictMono ha hYMemU.1 hColAux
    have hYjEq : y j = β t := by rw [hyT j, hTjEq]
    have := hYMemU.2
    rw [hYjEq] at this
    linarith

end ArithmeticCore.MilnorWood2.RootMonodromy.ColumnStripRootTracking
