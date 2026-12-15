/- Reading edition
Establishes local preconnected neighborhoods on the open cover domain and uses
configuration cover facts to construct the required cover for roots of coordinate
differences.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly
import P.GeometricBounds.H.HolomorphicContinuousRootBranches
import P.GeometricBounds.F.FiniteCoverComponentRestriction
import P.GeometricBounds.C.ConfigurationDifferenceRootCover

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)
open ComplexBranchEstimates.ExistsRootCover.ContinuousRootBranches ComplexBranchEstimates.ExistsRootCover.CoverComponents ComplexBranchEstimates.ExistsRootCover.DifferenceRootCover

private theorem BranchedDomain.exists_preconnected_nhds_subset (hS : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n)
    (hU : U.IsFiniteCover) (hOpen38 : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, hSComponent, hSTail, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : Hyperbolic2.ComplexVec n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hSComponent (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => hBallSub hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.stableLead (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have hSigmaCont : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := hSigmaCont.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have hSigmaBall : U.IsLocalSection (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ hSigmaBall.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := hSTail _ _ hSigmaBall (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (hOpen38.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (hOpen38.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' hNear10 h2'
    exact ⟨U.p x', h2', hNear10⟩

theorem difference_root_cover_step : DifferenceRootCoverStep := by
  intro hL hC n d m X _ U y hU hOpen38 hy hm
  obtain ⟨hUOpen, hconn⟩ := hU
  set E := differenceRootCover (d + 2) m hm with hEEq
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y hUOpen hy
  obtain ⟨hProjCont, hEProp⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, hEProp.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have hProjMem : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := exists_component_cover_degree (E.proj y) U.Ω E.deg hOpen38 hconn
    (fun x hx N hN => BranchedDomain.exists_preconnected_nhds_subset hL.hAddition3 U hUOpen hOpen38 hx hN) hEProp.1 hEProp.2 z₀
    hProjMem
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with hCEq
  set π : C → X := E.proj y ∘ Subtype.val with hPermDef
  have hPiCont : Continuous π := hProjCont.comp continuous_subtype_val
  have hCovering : U.IsCoveringOfDegree π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.IsRegularAlong fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, hCovering, hPiCont, ⟨(hL.cover n X C U π e hUOpen hCovering).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr hProjMem)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have hPowEq : ∀ w : C, (w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : DifferenceRootSpace (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have hDiffNe : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => hPowEq w⟩
    · intro O σ hσ
      have hs : U.IsLocalSection O (π ∘ σ) := ⟨hσ.1, hPiCont.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact differentiableOn_of_pow_eq hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => hPowEq (σ ξ)) (fun ξ _ => hDiffNe _)
    · obtain ⟨hRegFun, hRegBound, heq, -⟩ := hL.hData27 n X U hUOpen
      have hneg : U.IsRegularFunction fun _ => -1 := by simpa using hRegFun (MvPolynomial.C (-1))
      have hg : U.IsRegularFunction fun x => y x i - y x j :=
        heq _ _ (hRegBound _ _ (hy.2.2 i) (hRegBound _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (hRegFun U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + normSq2 (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + normSq2 (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ normSq2 (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hOneLePow : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have hTNonneg : 0 ≤ t := norm_nonneg _
      have hTPowBound : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have hTLe : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have htPowPos : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have hKNonneg : 0 ≤ K' := by
            by_contra hNeg7
            replace hNeg7 := not_le.mp hNeg7
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos hNeg7 (by positivity)
            nlinarith [mul_nonneg htPowPos.le hTNonneg]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt htPowPos
            nlinarith [mul_le_mul_of_nonneg_left hQb hKNonneg]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) hOneLePow))
      have hr : ‖(w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, hPowEq w] at this
          linarith
      have hTDiffBound : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have hTPowLe : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ hTNonneg hTLe a
      calc t ^ a * ‖(w.1.1.2 : DifferenceRootSpace (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add hTPowLe hTDiffBound
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end ArithmeticCore.MilnorWood2.Normalization2
