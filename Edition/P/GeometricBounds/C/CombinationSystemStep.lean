/- Reading edition
Proves a polynomial shift evaluation identity and constructs a combination system from
finite base-locus data to establish the combination system step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.H.HighDegreeMonomialIdeals
import P.GeometricBounds.L.LocalTaylorApproximation
import P.GeometricBounds.G.GrowthBoundedSectionAlgebra
import P.GeometricBounds.C.ComponentRestrictionOfSystems

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Core

open FiniteBaseLocusGivesSystem.MonomialIdeals FiniteBaseLocusGivesSystem.TaylorApproximation FiniteBaseLocusGivesSystem.SectionAlgebra
  FiniteBaseLocusGivesSystem.ComponentRestriction

private lemma eval_sub_aeval_shift {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ basePoint28 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - basePoint28) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (basePoint28 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma combinationSystem_of_finite (hL : BoxEstimates) (hT : HolomorphicJetApproximation) (hF : VanishingLocusFiberBound) (hP : LocalNullstellensatzPower) (hI : BoundedDegreeReduction)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) (hsep : U.SeparatesFibers c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.base_proof c x μ).Finite) : U.CombinationSystem c x μ := by
  have hS := hL.hAddition3 (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.IsRegularAlong f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have hSmulMem : U.IsAdmissibleFunction ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.hData27 (n + 1) X U hU).2.2.2.2.2.2.1)
  have hgMem : ∀ i, U.IsRegularFunction (g i) := fun i =>
    ((hL.chartAux (n + 1) X U hU).2 _ hSmulMem).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU hgMem (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => zero_mem_sections _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have hMuLe : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨hFirst, hSecond, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have hIdealIff2 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => hFirst (g i) (hg i).1.1
  have hGSpec : ∀ i, IsTaylorApprox U x (l * μ) (g i) (G i) := hG
  have hGMemPow : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (hIdealIff2 (G i)).1
    (vanishes_at_congr (fun z _ => sub_sub_cancel _ _) (vanishes_at_sub (hg i).2 (vanishes_at_mono hp hMuLe (hG i))))
  have hSpanPow : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 hGMemPow)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with hIndexJ
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have hConstNe : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := eval_sub_aeval_shift u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, hvSpec⟩ := exists_inverse_mod_pow u' hConstNe (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => hFirst (a i) (ha i)
    have hsum : IsTaylorApprox U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      taylor_approx_sum Finset.univ fun i _ => taylor_approx_mul hp (hcont _ (hg i).1.1) (hA i) (hGSpec i)
    obtain ⟨P, hPDef⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (hSecond P).1 (by
      refine vanishes_at_congr (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, hPDef, map_sub, map_mul, hu', eval_sub_aeval_shift]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [hPDef]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ hvSpec)
  obtain ⟨ι, hIota, hIotaSpec⟩ := exists_low_degree_monomials n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J hSpanPow hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have hSpanMem : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.boundedStepPoints (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), IsTaylorApprox U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, bounded_step_points_smul_alpha_mono ?_ (poly_mul_prod_mem_sections (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact taylor_approx_mul hp (continuous_within_prod_pow (fun i => hcont _ (hg i).1.1) β)
          (taylor_approx_congr (fun z hz => (Set.indicator_of_mem hz _).symm) (taylor_approx_self s))
          (taylor_approx_prod_pow hp (fun i => hcont _ (hg i).1.1) hGSpec β)
    | zero => exact ⟨_, zero_mem_sections _, taylor_approx_zero⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, add_mem_sections hF₁ hF₂, taylor_approx_add hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, hFSpec⟩ := h
      exact ⟨_, const_mul_mem_sections a hF, taylor_approx_const_mul a hFSpec⟩
  choose F hF2 hBound99 using fun j => hSpanMem (q' j) (hq' j)
  refine ⟨F, hF2, fun a ha => ?_⟩
  have hCombSpec : IsTaylorApprox U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    taylor_approx_sum Finset.univ fun j _ => taylor_approx_const_mul (a j) (hBound99 j)
  have hCombProp : U.VanishesAt2 (fun z => ∑ j, a j * F j z) x (l * μ) :=
    vanishes_at_congr (fun z _ => by simp [Finset.sum_apply]) ha
  have hSumMemJ : ∑ j, a j • q' j ∈ J :=
    (hSecond _).1 (vanishes_at_congr (fun z _ => sub_sub_cancel _ _) (vanishes_at_sub hCombProp hCombSpec))
  refine low_degree_coeffs_eq_zero ι hIota hIotaSpec a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem hSumMemJ (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem combination_system_step : CombinationSystemStep := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have hIndexJ := combinationSystem_of_finite hL hT hF hP hI U hU hsep hx hfin
  exact ⟨hIndexJ, combination_system_restrict_component hL.hAddition3 hU hx hIndexJ⟩

end ArithmeticCore.MilnorWood2.Core
