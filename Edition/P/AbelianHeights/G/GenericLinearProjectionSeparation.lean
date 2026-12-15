/- Reading edition
Shows a finite set of complex points is separated by some linear form and that
almost-everywhere filters on coefficient spaces are nontrivial, then assembles these into
a generic projection statement.
-/

module
public import P.AbelianHeights.G.GenericLinearProjectionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem eval_aeval7 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem finite_fiber {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : IsFiniteIndependentProjection P coord) (s : Fin d → ℂ) :
    (projectionFiber P coord s).Finite := by
  classical
  choose E hEStep hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, nestedEval] at h0
  exact (Polynomial.mem_roots ((hEStep i).map _).ne_zero).2 h0

private theorem exists_injective_linear_form {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have hAeSumNeZero : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v hvNeZero
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hvNeZero
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have hAePairsNeZero : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [hAeSumNeZero (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := hAePairsNeZero.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun hNeXY => hb (x, y) ⟨hx, hy⟩ hNeXY ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem ae_volume_neBot (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem generic_projection_assembly : LinearProjectionCriteriaReduction := by
  intro hExists hA hB hC hD hE hF hG ι _ P hP h p hp hEvalNeZero E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hPhiCond hPhiSpec
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [hPhiCond]; exact hcov
  have hhNotMemP : h ∉ P := fun hm => hEvalNeZero ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, witness, hWitness2⟩ := hExists ι P hP h hhNotMemP
  have hrank := hC ι P h d witness hP hWitness2 E Φ V w₀ hV hw₀ hΦ hinj hPhiSpec hcov'
  have hdisc : aeval witness.coord witness.additional_joint_input_proof ∉ P := hWitness2.2.2.2.1 _ hWitness2.2.2.1
  have hg : h * aeval witness.coord witness.additional_joint_input_proof ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim hhNotMemP hdisc
  have := ae_volume_neBot ι d
  obtain ⟨a, haProp, haAux, haCond, ha4⟩ := ((hD ι P h d witness hP hWitness2).and
    ((hE ι P h d witness hP hWitness2 _ p hg).and ((hF ι P h d witness hP hWitness2 p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj hPhiSpec hcov' hrank)))).exists
  rw [hPhiCond] at ha4
  have hEvalSetSpec : ∀ x ∈ projectionFiber P (linearProjectionCoordinates a) (fun j => eval p (linearProjectionCoordinates a j)),
      IsLocallyInjectiveProjection P (linearProjectionCoordinates a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, hEvalNeZero⟩
    · have hgx : eval x (h * aeval witness.coord witness.additional_joint_input_proof) ≠ 0 := fun h0 => hxp (haAux x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨haCond x hx hxp ?_, hx1⟩
      rwa [eval_aeval7] at hx2
  obtain ⟨b, hb⟩ := exists_injective_linear_form (finite_fiber haProp
    (fun j => eval p (linearProjectionCoordinates a j)))
  obtain ⟨𝒢, -, -, h𝒢, hGSpec8⟩ := hA ι P hP h d (linearProjectionCoordinates a) _ p haProp hp
    (fun x hx => (hEvalSetSpec x hx).2) hb (hB ι P d (linearProjectionCoordinates a) p haProp hp fun x hx => (hEvalSetSpec x hx).1)
  exact ⟨d, 𝒢, h𝒢, hGSpec8⟩

end ArithmeticCore.AbelianHeights2
