/- Reading edition
Shows that a scale function with positive first moment is dominated by the logarithmic
size of some nonzero constant, via root extraction in an algebraically closed field.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace exists_section_of_positive_moment

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem scale_parameter_eq_of_mutually_comparable {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem exists_nonzero_of_mul_add_dim_nonneg {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : NormalizedPlace L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : NormalizedPlace L t, 0 ≤ m * ψ b + size2 (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : NormalizedPlace L t, 0 ≤ ψ b + size2 (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, neg_log_pow] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + size2 (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end exists_section_of_positive_moment

theorem exists_section_of_positive_moment : DominatingElementReduction := by
  intro k L Ω _ _ _ t h ψ hψ hPsiAux
  classical
  have hM := k.hMoment3 h
  obtain ⟨⟨N, hN⟩, hPsiSpec⟩ := hψ
  obtain ⟨hApproxCtl, π, hPiSurj, hPiSpec, hUniformizerOrder, hSlotBound2, -⟩ := hM.slot_optional_label_card_le N
  obtain ⟨s, hs⟩ := hM.finite N _ hPsiSpec
  set S := s.image π with hS
  let piSection : Place5 L N.1 → NormalizedPlace L t := fun P => (hPiSurj P).choose
  have hPiSection : ∀ P, π (piSection P) = P := fun P => (hPiSurj P).choose_spec
  let c : Place5 L N.1 → ℝ := fun P => ψ (piSection P) / (piSection P).positiveOrderInf N
  have hPsiFactor : ∀ b, ψ b = c (π b) * b.positiveOrderInf N := by
    intro b
    have hs' : NormalizedPlace.MutuallyComparable N (piSection (π b)) b := (hPiSpec _ _).1 (hPiSection _)
    have hu : (piSection (π b)).positiveOrderInf N = b.positiveOrderInf N := exists_section_of_positive_moment.scale_parameter_eq_of_mutually_comparable hs'
    have hpos := (hM.exists_local_uniformizer_pow_factorization N b).1
    have hPsiSection : ψ (piSection (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, hPsiSection]
    field_simp
  have hSupportS : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (piSection P) with h0 | ⟨b', hb', hbEq8⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← hPiSection P]
      exact (hPiSpec _ _).2 fun a ha => (hbEq8 a ha).symm
  let cf : Place5 L N.1 →₀ ℝ := Finsupp.onFinset S c hSupportS
  have hPsiAvg : mean2 ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.positiveOrderInf N := funext fun b => by
      rw [hPsiFactor b]
      rfl
    rw [e, (hSlotBound2 cf).2, Finsupp.onFinset_sum hSupportS (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← hPsiAvg] at h1
    exact absurd hPsiAux (not_lt.2 h1)
  have : IsCurveFunctionField L N.1 := hApproxCtl
  obtain ⟨X⟩ := k.nonempty_frame3 (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((genus2 L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have hSumLt : (genus2 L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (genus2 L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hSumLt
    linarith
  let D : Divisor2 L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have hDegGt : (genus2 L N.1 : ℤ) < D.indexWeight := by
    have e : D.indexWeight = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold Divisor2.indexWeight
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((genus2 L N.1 : ℤ) : ℝ) < (D.indexWeight : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have hDimBound := k.saturated_of_lift_base.degreeMul L N.1 X D
  have hpos : 0 < finrank L (riemannRochSpace2 L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (riemannRochSpace2 L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (riemannRochSpace2 L D) := by linarith
    exact_mod_cast h1
  have hSpaceNeBot : riemannRochSpace2 L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, hfNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSpaceNeBot
  have hfMem := (k.saturated_of_lift_base.spaceMono L N.1 D f).1 hf
  have hfNeZero3 : (f : Ω) ≠ 0 := by exact_mod_cast hfNeZero
  refine exists_section_of_positive_moment.exists_nonzero_of_mul_add_dim_nonneg hm0 h.closed ψ (f : Ω) hfNeZero3 fun b => ?_
  rw [hUniformizerOrder b f, hPsiFactor b]
  have hu := (hM.exists_local_uniformizer_pow_factorization N b).1
  rcases hfMem (π b) with h0 | hle
  · exact absurd h0 hfNeZero
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.positiveOrderInf N) + ((π b).order3 f : ℝ) * b.positiveOrderInf N =
        ((m : ℝ) * c (π b) + (π b).order3 f) * b.positiveOrderInf N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).order3 f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (hSupportS _ h')
      have h4 : (0 : ℝ) ≤ ((π b).order3 f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
