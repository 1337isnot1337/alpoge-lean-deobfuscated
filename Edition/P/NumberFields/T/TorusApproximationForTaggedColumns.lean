/- Reading edition
Shows that scaling a Witt column updates one tagged coordinate and uses finite box sum
estimates to derive the corresponding torus approximation.
-/

import P.NumberFields.W.WittFrameGradingsFromOrbitLines

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace TransportedColumnApproximation

section Lattice
variable {L : Type} [CompleteValuedLattice L]

theorem aut_smul_filtration_smul (e : ValPreservingAut L) (t : ℝ≥0) (x : Filtration2 L) : e • (t • x) = t • (e • x) :=
  Filtration2.map_smul2 _ _ _ t x

theorem aut_smul_filtration_zero (e : ValPreservingAut L) : e • (0 : Filtration2 L) = 0 :=
  Filtration2.map_zero3 _ _ _

theorem aut_smul_finset_box_sum (e : ValPreservingAut L) {σ : Type} (s : Finset σ) (x : σ → Filtration2 L) :
    e • PrimeCoordinates.coneSum s x = PrimeCoordinates.coneSum s fun α => e • x α := by
  simp only [PrimeCoordinates.coneSum]
  induction s.toList with
  | nil => exact aut_smul_filtration_zero e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [ValPreservingAut.smul_box, ih]

theorem controlled_approx_smul {x y : Filtration2 L} {c : ℝ} (h : ControlledApprox x y c) (t : ℝ≥0) :
    ControlledApprox (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Filtration2.smul_eq_scaleFiltration, Filtration2.smul_eq_scaleFiltration, Filtration2.scale_zero, Filtration2.scale_zero, NNReal.coe_zero, zero_mul]
    exact ControlledApprox.refl2 _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht, key]
      exact h.1 _
    · rw [Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht, key]
      exact h.2 _

theorem controlled_approx_box_sum {σ : Type} (s : Finset σ) {x y : σ → Filtration2 L} {c : ℝ}
    (h : ∀ α, ControlledApprox (x α) (y α) c) :
    ControlledApprox (PrimeCoordinates.coneSum s x) (PrimeCoordinates.coneSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, ControlledApprox ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0)
      (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using ControlledApprox.refl2 (0 : Filtration2 L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [PrimeCoordinates.coneSum, Finset.length_toList] using lists s.toList
end Lattice

section EncodesPermutation
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem embed_row_apply_eq_sum (r : A → ResidueClosureWittVectors p) (n : ℕ) : taggedWittRow r n = ∑ k, if positiveIndex A k =
    n then r k else 0 := by
  unfold taggedWittRow
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem embed_row_positive_index2 (r : A → ResidueClosureWittVectors p) (k : A) : taggedWittRow r (positiveIndex A k) = r k := by
  rw [embed_row_apply_eq_sum, Finset.sum_eq_single k (fun k' _ hk' => by simp [(positiveIndex A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem embed_row_eq_zero_of_forall_ne (r : A → ResidueClosureWittVectors p) {n : ℕ} (hn : ∀ k, positiveIndex A k ≠ n) : taggedWittRow r n = 0 := by
  rw [embed_row_apply_eq_sum]
  simp [hn]

theorem positive_index_ne_zero2 (k : A) : positiveIndex A k ≠ 0 := by
  simp [positiveIndex]

theorem taggedRow_scaleWittColumn [DecidableEq A] {σ : Type} (l : A) (t : (PrimeFieldClosure p)ˣ)
    (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) :
    taggedWittRow (scaleWittColumn l t w α) = (taggedWittRow (w α)).update (positiveIndex A l)
      (WittVector.teichmuller p (t : PrimeFieldClosure p) * taggedWittRow (w α) (positiveIndex A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, positiveIndex A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [embed_row_positive_index2, (positiveIndex A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [scaleWittColumn]
    · simp [scaleWittColumn, hk]
  · push Not at hn
    rw [embed_row_eq_zero_of_forall_ne _ hn, embed_row_eq_zero_of_forall_ne _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem taggedRow_primitive_of_isFrame2 {σ : Type} {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨positiveIndex A l, by rw [embed_row_positive_index2]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem is_frame_scale_witt_column [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (PrimeFieldClosure p)ˣ)
    {w : Matrix σ A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) : IsFrame2 (scaleWittColumn l t w) := by
  let f : (A → PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (A → PrimeFieldClosure p) :=
    { toFun := fun v k => if k = l then (t : PrimeFieldClosure p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have hCoeffEq := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using hCoeffEq
    · simpa [f, hk] using hCoeffEq
  have hCoeffComp : (fun α k => (scaleWittColumn l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scaleWittColumn, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scaleWittColumn, hk]
  unfold IsFrame2
  rw [hCoeffComp]
  exact hw.map' f ker
end EncodesPermutation

end TransportedColumnApproximation

open TransportedColumnApproximation in
theorem tagged_column_torus_approximation : TransportedColumnApproximation := by
  intro rule move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZ hg0 hgh hl2 σ _ w a t hw
  set H := chooseBasisRenaming m Z with hHDef
  have hH := rule p m Z hZ
  let B : Matrix σ A (ResidueClosureWittVectors p) → R.Ω.F := fun u => PrimeCoordinates.coneSum Finset.univ fun α =>
    PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) =>
        a (α, j) • R.Λ.line (taggedWittRow (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hEvalZero : ∀ r : A → ResidueClosureWittVectors p, taggedWittRow r 0 = 0 := fun r => embed_row_eq_zero_of_forall_ne r fun k => positive_index_ne_zero2 k
  have term : ∀ u : Matrix σ A (ResidueClosureWittVectors p), IsFrame2 u → ∀ α (j : Fin (m + 1)),
      H • mapFilt R.hφ (R.Λ.line (taggedWittRow (u α)) ((j : ℕ) + 1)) =
        h • mapFilt R.hφ (R.X.a g • R.Λ.line (taggedWittRow (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.shiftBound4 g _ _ (hEvalZero _) (taggedRow_primitive_of_isFrame2 hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hEvalZero _) (taggedRow_primitive_of_isFrame2 hu α)
        (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, positiveIndex A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hl2 k]
    · push Not at hk
      exact absurd (embed_row_eq_zero_of_forall_ne _ hk) hn
  have expand : ∀ u : Matrix σ A (ResidueClosureWittVectors p), IsFrame2 u →
      orbitFrameCombination R Z u a = mapFilt (R.hφ.comp (W.hActDim h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • mapFilt R.hφ (R.X.a g • B u)
    simp only [B, aut_smul_finset_box_sum, aut_smul_filtration_smul]
    show mapFilt (W.hActDim H) _ = mapFilt (W.hActDim h) (mapFilt R.hφ _)
    simp only [PrimeCoordinates.map_filtration_box_sum, FiniteRankModel.mapFiltration_smul]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (Db : ℕ) (s : (PrimeFieldClosure p)ˣ) (Y : R.Ω.F),
      unitAction2 ((transportedCoordGrading R h g (positiveIndex A l)).tor p Db s) • mapFilt (R.hφ.comp (W.hActDim h))
          (R.X.a g • Y) =
        mapFilt (R.hφ.comp (W.hActDim h)) (R.X.a g •
            (unitAction2 ((R.X.coordGrading (positiveIndex A l)).tor p Db s) • Y)) := by
    intro Db s Y
    have hTagNodeEq : transportedCoordGrading R h g (positiveIndex A l) =
        GradingRep.map (R.hφ.comp (W.hActDim h)) (R.X.actGrading g (R.X.coordGrading (positiveIndex A l))) := rfl
    rw [hTagNodeEq, ← GradingRep.map_tor _ (R.hφ.comp (W.hActDim h)), ← mapFilt_unitAction, smul_smul, ← R.X.action_mul_torus,
        mul_smul]
  have line : ∀ i : σ × Fin (m + 1), HasGeometricApproximation p
      (fun Db => unitAction2 ((R.X.coordGrading (positiveIndex A l)).tor p Db (inverseFrobeniusUnit Db t)) •
        R.Λ.line (taggedWittRow (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (taggedWittRow (scaleWittColumn l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [taggedRow_scaleWittColumn]
    exact R.Λ.unitScale2 _ t _ _ (positive_index_ne_zero2 l) (hEvalZero _) (taggedRow_primitive_of_isFrame2 hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set coeffSum : ℝ := ∑ i, (a i : ℝ) with hBetaPos2
  have hCNonneg : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ coeffSum := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card *
      ((Finset.univ : Finset (Fin (m + 1))).card * (coeffSum * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with Db hD
  have hpPowPos : (0 : ℝ) < (p : ℝ) ^ Db := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ Db := div_nonneg hCNonneg hpPowPos.le
  rw [expand w hw, expand _ (is_frame_scale_witt_column l t hw), pull]
  refine (approx_mapFilt_iff _).2 (ControlledApprox.smul _ ?_)
  simp only [B, aut_smul_finset_box_sum, aut_smul_filtration_smul]
  have inner : ∀ α, ControlledApprox
      (PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (unitAction2 ((R.X.coordGrading (positiveIndex A l)).tor p Db (inverseFrobeniusUnit Db t)) • R.Λ.line (taggedWittRow (w α))
            ((j : ℕ) + 1)))
      (PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (taggedWittRow (scaleWittColumn l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (coeffSum * (C / (p : ℝ) ^ Db))) := by
    intro α
    refine controlled_approx_box_sum _ fun j => ?_
    refine (controlled_approx_smul ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpPowPos.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (controlled_approx_box_sum _ inner).mono (le_of_eq ?_)
  ring

end ArithmeticCore.NumberFields.AuxiliaryEstimates
