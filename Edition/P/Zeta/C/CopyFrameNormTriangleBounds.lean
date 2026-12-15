/- Reading edition
Derives subadditivity of the zero-based norm under binary and finite box sums in complete
CAT(0) cone metric spaces, then bounds the norm of a copy-augmented gathered element.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameProfileBounds
public import P.Zeta.R.ReducedModulusAdmissibility
public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem norm_from_zero_eq_dist {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x : X) :
    norm2 x = dist x 0 := by
  have h := dist_self_box (0 : X) x
  rw [zero_box] at h
  rw [← h, dist_comm]

private theorem norm_from_zero_box_add_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : X) 0
  rw [box_zero] at h
  simpa only [norm_from_zero_eq_dist] using h

private theorem finset_box_sum_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι) :
    coneSum s (fun _ => (0 : X)) = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero]

private theorem norm_from_zero_finset_box_sum_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u : ι → X) : norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  have h := dist_finset_box_sum_le_sum_dist s u (fun _ => (0 : X))
  rw [finset_box_sum_zero] at h
  simpa only [norm_from_zero_eq_dist] using h

theorem norm_gather_with_copies_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : SampleDomain → ResidueVector E.w.D F.q, Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω)) →
      norm2 (gatherWithCopies F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := CopyFramePrelims.exists_bound_admissible_extension (L := L)
  obtain ⟨c₂, hc₂⟩ := ZetaTheory.ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : ZetaTheory.IsAdmissibleExtension E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXZeroNondeg : Uniform2 X₀ := Locality.nondegenerate_fst_of_pair (E := X₀) (E' := fun ω k => F.coords3 k ω) hU
  have hXs : Uniform2 (fun ω k => F.coords3 k ω) := Locality.nondegenerate_snd_of_pair (E := X₀) (E' := fun ω k => F.coords3 k ω) hU
  have hFamilyNondeg : ∀ k, Uniform2 (F.coords3 k) := ((nondegenerate_family_iff (E := F.coords3)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q), ZetaTheory.IsAdmissibleExtension E.w E.sc F.m q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using hOneLeZPow) (by simpa using zero_le_one.trans hOneLeZPow)
      (fun _ => ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, CopyFramePrelims.bounded_profile_on_y F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.IsFlatAt (E.ℛ.evalOrZero F.y q X) := by
      simpa [coneSum] using h
    exact h'.1.2
  have hy₀ : norm2 (E.ℛ.evalOrZero F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm hXZeroNondeg
  have hCutNormLe : norm2 F.cutAtSix ≤ F.M * E.sc.T := by
    show norm2 (coneSum Finset.univ fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)) ≤ F.M * E.sc.T
    refine (norm_from_zero_finset_box_sum_le _ _).trans ?_
    calc ∑ k : Fin F.M, norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.coords3 k) hq₁ (hFamilyNondeg k)
      _ = F.M * E.sc.T := by simp
  have hTNonneg : 0 ≤ E.sc.T :=
    (show 0 ≤ norm2 (E.ℛ.evalOrZero F.y F.q X₀) by rw [norm_from_zero_eq_dist]; exact dist_nonneg).trans hy₀
  calc norm2 (gatherWithCopies F X₀) ≤ norm2 (E.ℛ.evalOrZero F.y F.q X₀) + norm2 F.cutAtSix := norm_from_zero_box_add_le _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ hCutNormLe
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) hTNonneg

end ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims

end
