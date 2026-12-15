/- Reading edition
Shows theta frame determinants and monomials in theta data admit Fourier expansions at
level 2M², yielding a linear Fourier coefficient map with positivity and algebraicity
properties.
-/

module
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework
public import P.AbelianHeights.T.ThetaFourierExpansionsAlgebraic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

namespace SiegelFourier

variable {g : ℕ}

theorem frame_hasFourierExpansion {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e (fun τ => thetaFrameDeterminant M τ f) := by
  have hentry : ∀ s t : Option (SymmetricIndex g), ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (SymmetricIndex g) =>
        t.elim (thetaConstant M τ (f s)) fun p => normalizedThetaDerivative M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using thetaConstant_hasFourierExpansion2 hM (f s)
    | some p => simpa using thetaDerivative_hasFourierExpansion hM (f s) p
  have h := exists_fourier_expansion_sum2 (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (SymmetricIndex g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (SymmetricIndex g) =>
        t.elim (thetaConstant M τ (f s)) fun p => normalizedThetaDerivative M τ (f s) p) (σ i) i)
    (fun σ _ => exists_fourier_expansion_const_mul (isAlgebraic_intCast _)
      (exists_fourier_expansion_prod Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [thetaFrameDeterminant, Matrix.det_apply'] using h

theorem monomial_hasFourierExpansion {M : ℕ} (hM : 0 < M) (m : ThetaCharacteristic g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e
      (fun τ => aeval (thetaFrameCoordinates M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : ThetaCharacteristic g M ⊕ Frame g M,
      ∃ e, HasAlgebraicFourierExpansion (2 * M ^ 2) e (fun τ => thetaFrameCoordinates M τ s) := by
    intro s
    cases s with
    | inl c => exact thetaConstant_hasFourierExpansion2 hM c
    | inr f => exact frame_hasFourierExpansion hM f
  have h := exists_fourier_expansion_prod (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), thetaFrameCoordinates M τ s)
    (fun s _ => exists_fourier_expansion_prod _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end SiegelFourier

open SiegelFourier

theorem fourier_coefficient_map_exists : AlgebraicFourierExpansionExists := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => monomial_hasFourierExpansion (g := g) hM m
  let Φ := (basisMonomials (ThetaCharacteristic g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have hPhiMonomial : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (ThetaCharacteristic g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → IsSemidefiniteIndex T) ∧ ∀ τ, sourceSiegel τ →
        Summable (fun T => ‖Φ G T * siegelFourierTerm (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * siegelFourierTerm (2 * M ^ 2) T τ)
          (aeval (thetaFrameCoordinates M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [hPhiMonomial, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (thetaFrameCoordinates M τ) (monomial u a) =
            a * aeval (thetaFrameCoordinates M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hPhiMonomial, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, hPSecond⟩ := hp.2 τ hτ
        obtain ⟨hQFirst, hQSecond⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add hQFirst)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using hPSecond.add hQSecond
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [hPhiMonomial, one_smul]
    exact (hψ m).2.1 T
  · refine fourier_coeff_eq_zero_of_has_sum_zero (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end ArithmeticCore.AbelianHeights2
