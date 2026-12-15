/- Reading edition
Shows holomorphicity, weighted section membership, and vanishing order pull back along
compatible continuous maps and characterizes vanishing ideals to prove the base locus
finiteness step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core

section AuxLemmas19

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : BranchedDomain X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma holomorphic_comp_pullback (hs : Continuous s) (hCompat27 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').IsRegularAlong f) : (U.pull π).IsRegularAlong (f ∘ s) := by
  intro O σ hσ
  have hPullSection : (U.pull π').IsLocalSection O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [hCompat27]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [hCompat27]
      exact h₂
  exact hf O (s ∘ σ) hPullSection

private lemma mem_sections_comp_pullback (hs : Continuous s) (hCompat27 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').boundedStepPoints ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).boundedStepPoints ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨hfCont, hfBound, C, hC⟩ := hf
  refine ⟨holomorphic_comp_pullback hs hCompat27 hfCont, fun w hw => hfBound _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [hCompat27]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + Hyperbolic2.normSq2 (U.p (π w))) = Real.log (1 + Hyperbolic2.normSq2 (U.p (π' (s w))))
      rw [hCompat27]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [hCompat27]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma vanishesAt_comp_pullback (hs : Continuous s) (hCompat27 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').VanishesAt2 f (s y) μ) : (U.pull π).VanishesAt2 (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [hCompat27]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [hCompat27]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end AuxLemmas19

private lemma mem_vanishingIdeal_iff3 {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem base_locus_finite_step : BaseLocusFiniteStep := by
  intro hl hProj hFew hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).base_proof c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.recursiveStep j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have hPullCover : ∀ j, (U.pull (A.proj j)).IsFiniteCover := fun j =>
    (hl.cover n X (A.recursiveStep j) U (A.proj j) _ hU ((hProj X A j).2.1 n U)).1
  have hPullBound : ∀ j f, f ∈ (U.pull (A.proj j)).boundedStepPoints ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).IsRegularFunction f := by
    intro j f hf
    have hCoverSpec := (hl.hData27 n _ _ (hPullCover j)).2.2.2.2.2.2.1
    have hPullProp : (U.pull (A.proj j)).IsAdmissibleFunction ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span hCoverSpec)
    exact ((hl.chartAux n _ _ (hPullCover j)).2 _ hPullProp).2.2.1 f (Or.inr hf)
  have hDeltaNe : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (hPullCover j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (hProj X A j).2.2.2.2.2 i hij
    have hCompat27 : ∀ w, A.proj i (A.exists_power_series_correction hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.exists_power_series_correction hij w, ⟨?_, fun f hf hfVanish => hw.2 (f ∘ A.exists_power_series_correction hij)
      (mem_sections_comp_pullback hcov.continuous hCompat27 hf)
      (vanishesAt_comp_pullback (y := Quotient.mk'' z) hcov.continuous hCompat27 hfVanish)⟩, ?_⟩
    · show A.proj i (A.exists_power_series_correction hij w) ∈ U.Ω
      rw [hCompat27]
      exact hw.1
    · show U.p (A.proj i (A.exists_power_series_correction hij w)) = U.p (A.proj j w)
      rw [hCompat27]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      hFew n c μ (A.recursiveStep j) (U.pull (A.proj j)) (hPullCover j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.recursiveStep j) (U.pull (A.proj j)) g (hPullCover j) fun i => hPullBound j _ (hg i).1
    have hSEq : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [hSEq]
    refine ⟨hΔ, fun Q hQMem => hQ Q (mem_vanishingIdeal_iff3.2 fun pointX hxMem => ?_)⟩
    rw [hSEq] at hxMem
    exact hxMem.2 Q hQMem
  obtain ⟨j₀, hStable⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := hStable
  have hinf : (S j₀).Infinite := by
    intro hFinite
    refine hfin ⟨j₀, (hFinite.biUnion fun ξ _ => (hPullCover j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have hSetEq : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨hDeltaNe j₀ ξ hξ, fun Q hQ => mem_vanishingIdeal_iff3.1 hQ ξ hξ⟩
  obtain ⟨j, hjMem, hjSpec⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno hSetEq).and (eventually_ge_atTop j₀)).exists
  obtain ⟨hrBound, r, g, hg, hbase⟩ :=
    hFew n c μ (A.recursiveStep j) (U.pull (A.proj j)) (hPullCover j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := hjMem r g (fun i => hPullBound j _ (hg i).1) fun ξ => by
    have hZeroSetEq : {w ∈ (U.pull (A.proj j)).stableLead ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).base_proof c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).stableLead ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [hZeroSetEq]
    exact hrBound ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j hjSpec]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end ArithmeticCore.MilnorWood2.Core
