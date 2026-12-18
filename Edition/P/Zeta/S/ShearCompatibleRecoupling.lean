/- Reading edition
`exists_shear_compatible_box` assumes `Uniform2` for the pair of `B'` and `Z`, a
`scaleGap` hypothesis, `2 ≤ denominator`, `100 ≤ T`, and a bound on each `N α`. It
constructs `B` with `Uniform2` for the pair of `B` and the sheared `Z`, and the shear
of a `liftAdd` sum equals the `liftAdd` of `B` with the sheared term at every index.
It also bounds the distance between the two `partitionValue` values by an entropy
based error in `denominator` and `T`. Note `hIndexJ` is the hypothesis
`2 ≤ denominator`, not an index.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.ShearCarryIndicators
public import P.Zeta.S.ShearOffsetCoordinateFormulas
public import P.Zeta.W.WraparoundCountingBounds
public import P.Zeta.L.LowerCarryProbabilityBound
public import P.Zeta.E.EntropySubadditivity
public import P.Zeta.B.BooleanEntropyBound
public import P.Zeta.E.EntropyErrorSqrtArithmetic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearRecoupling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

theorem exists_shear_compatible_box (w : ZeroEstimates.Setup2) {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {denominator T : ℝ} (hIndexJ : 2 ≤ denominator) (hT : 100 ≤ T) (hScaleGap : scaleGap e N (|u| * denominator) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (h : Uniform2 (pair2 B' Z)) :
    ∃ B : SampleDomain → Box Q, Uniform2 (pair2 B fun o => e.shearMatrix u (Z o)) ∧
      (∀ o, e.shearMatrix u (liftAdd (B' o) (Z o)) = liftAdd (B o) (e.shearMatrix u (Z o))) ∧
      dist (partitionValue w.A.toEquivariantModel B') (partitionValue w.A.toEquivariantModel B) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log denominator / denominator) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := hScaleGap π
    have hNNonneg : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * denominator :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha hNNonneg)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have hNLeQ : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have hOneLeT8 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have hNNonneg : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have hNotLo : ∀ π, ¬ e.IsUpperIndex (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [PairDecomposition.up, PairDecomposition.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), shearOffset e u b z = shearOffset e u b' z' →
      (∀ π, shearWraps e u z π = shearWraps e u z' π) → (∀ π, lowerCarries e b z π = lowerCarries e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [shearOffset_of_not_sheared e u b z _ (hNotLo π), shearOffset_of_not_sheared e u b' z' _ (hNotLo π)] at this
    funext α
    by_cases hα : e.IsUpperIndex α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [shearOffset_up_formula e u b z π (hu π) (hNLeQ _), shearOffset_up_formula e u b' z' π (hu π) (hNLeQ _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [shearOffset_of_not_sheared e u b z _ hα, shearOffset_of_not_sheared e u b' z' _ hα] at this
  have hBoxDetermined : ∀ (b : Box Q) (z z' : Box N), (∀ π, shearWraps e u z π = shearWraps e u z' π) →
      (∀ π, lowerCarries e b z π = lowerCarries e b z' π) → shearOffset e u b z = shearOffset e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.IsUpperIndex α
    · obtain ⟨π, rfl⟩ := hα
      rw [shearOffset_up_formula e u b z π (hu π) (hNLeQ _), shearOffset_up_formula e u b z' π (hu π) (hNLeQ _), hw π, hc π]
    · rw [shearOffset_of_not_sheared e u b z _ hα, shearOffset_of_not_sheared e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.shearMatrix u)).trans
      (Equiv.subRight (fun α => (((e.shearMatrix u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = shearOffset e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.shearMatrix u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => shearOffset e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (uniform_fibers_equiv Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [liftAdd, shearOffset, sub_add_cancel]
  have hBPrimeLoc : Loc B' := hloc Prod.fst
  have hLocShearOffset : Loc (fun o => shearOffset e u (B' o) (Z o)) := hloc fun p => shearOffset e u p.1 p.2
  have hLocPlanes : Loc (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) :=
    hloc fun p π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)
  have h1 : H (pair2 B' fun o => shearOffset e u (B' o) (Z o)) - H (fun o => shearOffset e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_measurable (hloc fun p => (shearOffset e u p.1 p.2, fun π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)))
      (Z' := pair2 B' fun o => shearOffset e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [pair2, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := joint_entropy_le_add hLocShearOffset hLocPlanes
    simp only [pair2] at hm hp ⊢
    linarith
  have h2 : H (pair2 B' fun o => shearOffset e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_measurable (hloc fun p => (p.1, fun π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)))
      (Z' := pair2 B' fun o => shearOffset e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [pair2, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, shearWraps e u (Z x) π = shearWraps e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, lowerCarries e (B' y) (Z x) π = lowerCarries e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact hBoxDetermined _ _ _ hw hc)
    have hp := joint_entropy_le_add hBPrimeLoc hLocPlanes
    simp only [pair2] at hm hp ⊢
    linarith
  have hDenominatorPos : (0 : ℝ) < denominator := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hInvLeHalf : 1 / denominator ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hIndexJ
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have hTPow8 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) hTPow8
  have hPlaneBound : ∀ π : Pl, H (fun o => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) ≤
      (1 / denominator) * Real.log (1 / (1 / denominator)) + 2 * (1 / denominator) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := entropy_bool_le_of_prob_le (hloc fun p => shearWraps e u p.2 π) (prob_shear_wraps_le_inv e u h.snd hDenominatorPos hScaleGap π) hInvLeHalf
    have hc := entropy_bool_le_of_prob_le (hloc fun p => lowerCarries e p.1 p.2 π) (prob_lower_carries_le e h hTPos hQ π) hpT
    have hp := joint_entropy_le_add (hloc fun p => shearWraps e u p.2 π) (hloc fun p => lowerCarries e p.1 p.2 π)
    simp only [pair2] at hp
    linarith
  have hΛ := entropy_pi_le_sum (fun (π : Pl) o => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π))
    (fun π => hloc fun p => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hPlaneBound π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hCardPlLeCardSigma : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [PairDecomposition.up] using hab
  have hnum := two_sqrt_entropy_bound_le hIndexJ hT (Nat.cast_nonneg _) hCardPlLeCardSigma (hΛ.trans hsum)
  have hd := dist_partition_element_le (W := w.A.toEquivariantModel) hBPrimeLoc hLocShearOffset
  have hs1 := Real.sqrt_le_sqrt h1
  have hSqrtLe := Real.sqrt_le_sqrt h2
  linarith

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearRecoupling
