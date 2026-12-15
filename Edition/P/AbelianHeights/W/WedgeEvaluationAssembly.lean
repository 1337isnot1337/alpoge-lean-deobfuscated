/- Reading edition
Combines Jacobian correction, minor scaling and further inputs to prove wedge independence
and evaluation for transported data along a morphism of data.
-/

module

public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.isDetControlled

open Matrix

theorem wedge_evaluation_assembly : wedgeEvaluationAssembly := by
  intro hIndexJ hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 otherDatum φ μ μ' u v f W F δ hDeltaMem2 ϖ δ' uniformizer β γ hr hc hδ hF hDeltaPos hTwoFifthsBetaLeVarpi
  set w := φ.mapCoefficients5 (𝒟.base W) ^ p with hw
  let Φ : otherDatum.forms2 →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.evalForm2 (RingHom.id R') ω = Φ ω := fun _ => rfl
  have hVal2 : ∀ ω, μ.evalForm2 φ.mapCoefficients5 ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [DifferentialReductionData.FormData.evalForm2, hc.2, Φ]
  have hdiff : ∀ j, μ.evalForm2 φ.mapCoefficients5 (𝒟.derivVector (μ.func j)) =
      (v * u) • μ'.evalForm2 (RingHom.id R') (otherDatum.derivVector (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.onFun_mem_regularFunctions (μ.func j).2⟩ : otherDatum.poleBoundedSubmodule2 n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [hVal2, φ.push_derivVector, hz, map_smul, map_smul, hΦ, smul_smul]
  have hDecomp : ∀ b, w * δ' b = φ.mapCoefficients5 (F.correctedDelta p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.mapCoefficients5 (F.partialFrobenius p 𝒟.base i b) := fun b => by
    simpa using (hIndexJ p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.mapCoefficients5 1 δ' hDeltaPos b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 otherDatum φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.correctedDelta p 𝒟.base δ) (F.partialFrobenius p 𝒟.base))
    (fun i => i.elim hDeltaMem2 ϖ) 1 δ' uniformizer (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) hTwoFifthsBetaLeVarpi (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, hDecomp b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (hDeltaMem2 a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.evalForm2 (RingHom.id R') (uniformizer c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.evalForm2 (RingHom.id R') (otherDatum.derivVector z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (uniformizer c) = U a + Φ (otherDatum.derivVector z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.mapCoefficients5 (fun i => δ' (f i)) (μ.polynomial β γ hDeltaMem2 ϖ) =
      v ^ g * (v * u) ^ r * μ'.formDeterminant (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.evalForm2 φ.mapCoefficients5 (hDeltaMem2 a) + ∑ s, δ' (f s) • μ.evalForm2 φ.mapCoefficients5 (ϖ s a))
        (fun b => μ.evalForm2 φ.mapCoefficients5 (𝒟.derivVector (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.evalForm2 (RingHom.id R') (otherDatum.derivVector (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, hVal2, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [DifferentialReductionData.FormData.eval_polynomial, DifferentialReductionData.FormData.formDeterminant, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [DifferentialReductionData.FormData.formDeterminant]
  have hDetAux4 : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' otherDatum μ' (RingHom.id R') β γ U _ hr hmem, hL, hDetAux4, hw,
    ← pow_mul]
  ring

end ArithmeticCore.AbelianHeights2.isDetControlled
