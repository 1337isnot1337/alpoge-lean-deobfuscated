/- Reading edition
Proves field identities expressing quotients by a generator as combinations of a
derivation pencil vector, plus a weighted sum splitting, used to assemble a local
membership step.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace PencilSpanProperty

theorem local_ring_swap_eq {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [GaussianRayAgreement.CoordPolynomial, GaussianRayAgreement.Over, S.mapEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem rho_single_smul {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    contractPair κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [contractPair, Pi.single_apply, Algebra.smul_def]

theorem weighted_sum_split_identity {F : Type} [Field F] {ρ : ℕ} (coeff14 x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (coeff14 * (x / g * l j)) = coeff14 * x * (q / g) + coeff14 * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (coeff14 * (x / g * l j)) = coeff14 * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem pencil_quotient_cases {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = logDerivativePair a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [logDerivativePair, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem quotient_eq_pencil_combination {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • logDerivativePair a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [logDerivativePair, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end PencilSpanProperty

open PencilSpanProperty in
theorem pencil_quotient_step_proof : PencilSpanStep := by
  intro k hBase L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := hBase.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with hTauDef2
  obtain ⟨liftMap, hdt, hdc, hlift⟩ := hE.lift
  have hTauRatio : liftMap τ = 1 := by simp [hTauDef2, hdt, hdc]
  have hTauNe : τ ≠ 0 := fun h => by simp [h] at hTauRatio
  have hTauNeZero : algebraMap Ω F τ ≠ 0 := by simpa using hTauNe
  have hATau : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, hTauRatio, map_one]
  have hDTau : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have hGNe : G β ≠ 0 := hG.coneGenerators.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have hValEq : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at hValEq; exact hGNe hValEq
  have hu : G β / i'.s ∈ V := (valuation_le_iff_div_mem5 V hs0).1 hValEq.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • logDerivativePair E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • logDerivativePair E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • logDerivativePair E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • logDerivativePair E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, hjPhiEq⟩ := hd.base
    have := hdl _ ⟨j, hj, hjPhiEq⟩ z hz
    convert this using 1
    simp only [logDerivativePair, hATau, hDTau, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.other4 β) → ∀ a ∈ M.CoordPolynomial β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [local_ring_swap_eq] at ha)
  have hMemT : ∀ β', (β' = β ∨ β' = S.other4 β) → contractPair E.κ (G β • branchGenerator E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : selectedParameter M P β' ∈ V := by
      unfold selectedParameter; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with hpDef
    set q := E.a p / E.X.D p with hqDef2
    set gen := M.gen E.X β' with hXEq5
    set A : F := ∑ j, E.κ j • lam β' j with hADef
    have hw0 := hO _ (hc.lift β')
    set scaledQuot := τ • (A - q) / gen with hBaseEq5
    have hsplit : contractPair E.κ (G β • branchGenerator E.X M P lam β') =
        (G β * selectedParameter M P β') • (q / gen, 1 / gen) + (G β * (selectedParameter M P β' * scaledQuot / algebraMap Ω F τ), 0) := by
      simp only [contractPair, branchGenerator, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [hBaseEq5, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, hADef]
        exact weighted_sum_split_identity _ _ _ _ _ _ _ hTauNeZero
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.nodeSupport2
    · have hgen : gen = p / E.X.D p := by simp [hXEq5, GaussianRayAgreement.gen, hn, hpDef]
      rcases pencil_quotient_cases E.a E.X.D p q hqDef2 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, hjPhiEq⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, hjPhiEq⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, hjSpec, hDeriv, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ hjSpec)
      have hPhiNe : j.φ ≠ 0 := fun h => hDeriv (by simp [h])
      rw [quotient_eq_pencil_combination E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) hTauNeZero hPhiNe hDeriv
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ hjSpec) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {branchGenerator E.X M P lam β, branchGenerator E.X M P lam (S.other4 β)}), contractPair E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [rho_single_smul]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact hMemT β (.inl rfl)
      · exact hMemT _ (.inr rfl)
  have hmem : i.g ∈ unitSubmodule (auxiliaryImage d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {branchGenerator E.X M P lam β, branchGenerator E.X M P lam (S.other4 β)})), contractPair E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : contractPair E.κ (0 : SubFamily F ρ) = 0 := by ext <;> simp [contractPair]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← rhoLinear_apply, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : contractPair E.κ (a • x) = a • contractPair E.κ x := by
      change rhoLinear2 E.κ ((a : F) • x) = (a : F) • rhoLinear2 E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
