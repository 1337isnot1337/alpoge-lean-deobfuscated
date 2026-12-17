/- Reading edition
Shows that two nonzero vectors satisfying all joint polynomial relations of two theta maps
arise projectively from a common argument under the stated lattice hypotheses.
Names to read with care: `localShiftPoint` is the full-lattice hypothesis, not a point.
`hPowLe10` is the projective torus parametrization hypothesis and `hOneLeN9` says the
second theta map never vanishes. Neither is an inequality. `pair2` is the recognition
statement for the pair of theta maps.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.P.PairedCoordinatesAndPolynomialPullback
import P.AdditionalResults.A.AlgebraicDefinabilityOfProjectiveImages
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives
set_option autoImplicit false

open MvPolynomial
namespace CanonicalHeights2.P.ThetaPairRecognition
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {thetaPrime : (Fin g → ℂ) → I' → ℂ}
theorem hAnalytic2 (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := Transcendence.K.analyticOnNhd_of_line_deriv isOpen_univ h.continuous.continuousOn fun u _ t => differentiable_at_zero_along_line h u t
theorem pair2 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (localShiftPoint : ThetaArithmetic.T.IsFullLattice2 Λ) (le : Λ ≤ Λ') (hPowLe10 : ThetaArithmetic.T.IsProjectiveTorusParametrization (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : ThetaArithmetic.T.AuxIndex2 Λ H ϑ) (t' : ThetaArithmetic.T.AuxIndex2 Λ H' thetaPrime) (n0 : ∀ z, ϑ z ≠ 0) (hOneLeN9 : ∀ z, thetaPrime z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (hpPrimeNeZero : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • thetaPrime z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • thetaPrime z := by
  obtain ⟨K, hKMem, hK⟩ := hCompact2 localShiftPoint.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (hPowLe10.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : Transcendence.K.MultiCone (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => hAnalytic2 hPowLe10.diff, fun u _ _ => hPowLe10.ne u, ⟨K, hKMem, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, hPeriodMem, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l hPeriodMem⟩
    · obtain ⟨c, r⟩ := r ()
      exact hPowLe10.hFderivInj u v c r
  obtain ⟨S, hS⟩ := Transcendence.K.MultiCone.exists_defining_polynomials_of_auxiliary (ι := fun _ : Bool => I ⊕ I') (f := fun b z => selectCoordinateBlock (ϑ z) (thetaPrime z) b) co (fun b => hAnalytic2 (differentiable_select_coordinate_block t.diff t'.diff b))
    (fun u _ => select_coordinate_block_ne_zero (n0 u) (hOneLeN9 u)) ⟨K, hKMem, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, hPeriodMem, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.remaining_condition l hPeriodMem
      obtain ⟨χ', -, a'⟩ := t'.remaining_condition l hPeriodMem
      exact ⟨w, m, block_proportional_iff.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l hPeriodMem⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (selectCoordinateBlock p p') (select_coordinate_block_ne_zero p0 hpPrimeNeZero)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (selectCoordinateBlock (ϑ z) (thetaPrime z)) (select_coordinate_block_ne_zero (n0 z) (hOneLeN9 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, block_proportional_iff.1 hz⟩
end CanonicalHeights2.P.ThetaPairRecognition

open CanonicalHeights2.P.ThetaPairRecognition in
theorem CanonicalHeights2.P.theta_pair_coordinates_result : CanonicalHeights2.PairedCoordinatesCutOutByTorsion := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all hAllSpec η hEta η' hEtaSecond
  obtain ⟨thetaPrime, t', hOneLeN9, v'⟩ := hAllSpec.ex
  obtain ⟨n, Λ', f, le, hPowLe10⟩ := B.consequence_of_common_and_shared
  have w : ∀ a (d d' : CanonicalHeights2.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • thetaPrime z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.jet_block_map_eq_top a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (hOneLeN9 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := pair2 B.localShiftPoint le hPowLe10 t t' n0 hOneLeN9 (nz e hEta) (nz e hEtaSecond) fun m hm => by
      obtain ⟨S, s1, s2⟩ := Transcendence.K.exists_descent_polynomials e m
      refine s1 _ fun P hP => hEvalEq7 e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (CanonicalHeights2.P.ThetaPairRecognition.inv2 (nz e hEta) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, exists_nonzero_smul_of_proportional_chain e hEta p q, exists_nonzero_smul_of_proportional_chain e hEtaSecond p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (CanonicalHeights2.P.ThetaPairRecognition.dense_lattice_divisible_hull B.localShiftPoint.2) (continuous_level_four_map e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, hxMem, m⟩
    obtain ⟨b, hTorB⟩ := B.tor x r hxMem m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem hTorB r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b hTorB
    obtain ⟨c', p'⟩ := v' x b hTorB
    show eval₂ e (Sum.elim (s • ϑ x) (s' • thetaPrime x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact eval_two_smul_eq_zero_of_base_field e (fun c c' => hP b r c c' hxMem nb) _ _
