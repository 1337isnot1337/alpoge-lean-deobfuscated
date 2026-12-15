/- Reading edition
Shows that homogeneous polynomial relations transfer between the model coordinates and the
generating functions of an imported period representation. Separates points off the model
cone with a homogeneous polynomial of bounded degree.
-/

import P.Periods.G.GaloisTransportOfLatticeThetaValues
import P.Periods.N.NoetherNormalizationInLinearSpan
import P.Periods.N.NonzeroMinorOfInjectiveMatrix
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.AdditionalResults.P.ProjectiveTorusTorsionDensity

namespace PeriodLatticeRealization

open Transcendence.K MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem IsProjectiveLatticeEmbedding.exists_homogeneous_separating_coordinates [Fintype ι] (h : IsProjectiveLatticeEmbedding f Λ) (hp : PolyIntegerPoints.HasSimultaneousNonvanishing f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine PolyIntegerPoints.exists_coordinates_algebraically_independent2 (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => exists_submatrix_det_ne_zero_of_injective2 fun v hvMem => ?_
  · obtain _ | i := j
    · have e := hasDerivAt_eval_comp (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [eval_smul_of_isHomogeneous hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := hasDerivAt_line h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := hasDerivAt_eval_comp (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← hvMem, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.hNondegenerate16 z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem ThetaCoverData.ProjectiveEmbedding.vanishes_on_model_iff_on_functions [Fintype ι] (h : X.ProjectiveEmbedding ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_smul_of_isHomogeneous hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem ThetaCoverData.IsAdapted5.isSection_eval_linear [Fintype ι] (s : X.IsAdapted5 ψ) {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    IsWeightedAutomorphic (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine IsWeightedAutomorphic.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i, (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => IsWeightedAutomorphic.add) IsWeightedAutomorphic.topPath fun i _ =>
    (IsWeightedAutomorphic.const _).mul (s.isTheta i).isSection_eval_linear

theorem ThetaCoverData.ProjectiveEmbedding.exists_homogeneous_chart_numerator [Fintype ι] (h : X.ProjectiveEmbedding ψ f Λ) (s : X.IsAdapted5 ψ) {y : ι → ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (relationDegree2 g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : ThetaArithmetic.T.IsProjectiveTorusParametrization (RingHom.id ℂ) Λ f := ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.hNondegenerate16, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧ (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.closure_subset2 y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.exists_homogeneous_separating_coordinates fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have hProdHomog : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (IsWeightedAutomorphic.prod_ne_zero2 X.siegelProof Finset.univ
      (fun t _ => s.isSection_eval_linear LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.vanishes_on_model_iff_on_functions LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ := not_forall.1 fun H₀ => hx (by simpa using (h.vanishes_on_model_iff_on_functions LinearMap.id hProdHomog).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ := exists_homogeneous_degree_witness (p := f) (r := relationDegree2 g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.exists_torsion_mul_eval_ne_zero H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ := PolyIntegerPoints.exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ := PolyIntegerPoints.exists_relation_of_dependent_evals (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := IsWeightedAutomorphic.card_le_of_linearIndependent2 X.siegelProof hN N₀ (by positivity) (fun u => s.isSection_eval_linear L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.vanishes_on_model_iff_on_functions L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.vanishes_on_model_iff_on_functions LinearMap.id hQ).1 Q₀, Q₁⟩

end PeriodLatticeRealization
