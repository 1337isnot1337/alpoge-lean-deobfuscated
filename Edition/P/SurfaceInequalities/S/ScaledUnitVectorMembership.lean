/- Reading edition
Shows that scaled lifted unit coordinate vectors lie in the valuation-ring family spanned
by the scale constraints, and assembles the lift and scale constraint steps.
-/

import P.SurfaceInequalities.T.TwistedCoordinateSeparation
import P.SurfaceInequalities.F.FiniteSupDivisorClosure
import P.SurfaceInequalities.L.LocalDropGenericPointRescaling
import P.SurfaceInequalities.F.FamilyEnlargementMonotonicity
import P.SurfaceInequalities.V.VanishingWeightsSpanMembership
import P.SurfaceInequalities.A.AdmissibleSystemsFromBranchFrames

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open LocalDropAssembly.SignedParameterGeneratorBounds ExpressionBoundExistence

theorem smul_up_single_mem_toFamily {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace} {ω : Ω} {io : S.ComponentPlace → Fin ρ} {la : Fin ρ → Ω}
    (h : NodeScalingConditions b M P ω io la) {V : ValuationSubring F} (hV : IsUnitBounded b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ scaledSpan V a (scaledCoordinateLifts F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := smul_mem_of_mem_integer (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (smul_mem_scaled_span (V := V) a (show _ ∈ scaledCoordinateLifts F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← CofiniteExtensionDataOfOnePoint.up_smul, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem lift_step_holds2 : LocalGeneratorsStep := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.slotData2 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, hJSpec⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (SubFamily F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with hBAux
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (BranchValuationAndApproximation.twisted_coords_ne_zero (P := P) hP.model.pre β))
  have hB' : ∀ β V, DominatesBranchChart M P β V → unitSubmodule B V = scaledSpan V (G β * selectedParameter M P β ^ k β) (scaledCoordinateLifts F la) := fun β V hV => by
    rw [unitSubmodule, hBAux, Finset.coe_image₂, span_image2_eq_toFamily (u0 β) (hJSpec β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, scaledCoordinateLifts]
  have hBZero : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [hBAux, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (SubFamily F ρ), auxiliaryImage (T.image fun g => (unitCoefficientDatum g 0 0 0 : GeneratorDatum Ω F ρ)) = T := fun T => by
    rw [auxiliaryImage, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => unitCoefficientDatum 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (unitCoefficientDatum g 0 0 0 : GeneratorDatum Ω F ρ) with hDegreeLe
  have g1 : Γ ∪ B ⊆ auxiliaryImage d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ auxiliaryImage d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [auxiliaryImage, hDegreeLe, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have hDigitMem : ∀ β ∈ P, up F (selectedCoordinateVector P io la β) ∈ scaledCoordinateLifts F la := fun β h => ⟨io β, by simp [selectedCoordinateVector, h]⟩
  have hDigitInv : ∀ β, selectedCoordinateVector P io la (S.other4 β) = selectedCoordinateVector P io la β := fun β => by simp only [selectedCoordinateVector, mem_both_swap_iff, hA.other4]
  refine ⟨d, ((P.image fun β => s β • up F (selectedCoordinateVector P io la β)) ∪ B).image fun g => unitCoefficientDatum g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [hDegreeLe, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (hNegS d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.normalizedCoords.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [hNegS, hDegreeLe, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [hNegS, Set.image_image, unitCoefficientDatum]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (hNegS d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, unitCoefficientDatum, hNegS] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [supScalarValuation, hDegreeLe, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [unitCoefficientDatum])
  · rw [← (hΓ β V hV).1, show supSecondValuation d V = (auxiliaryImage d).sup fun g => V.valuation g.2 by rw [auxiliaryImage, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : SubFamily F ρ => V.valuation g.2) h
    · simp [hBZero g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine scaled_span_le ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact smul_mem_scaled_span _ (Set.mem_insert _ _)
      · exact scaled_span_mono (Set.subset_insert _ _) (smul_up_single_mem_toFamily hl
          (fun _ ha => hV.1 _ (M.algebraMap_mem_ring_of_le_one o.k.saturated_of_lift_base hP.model.toIsReductionModel β ha)) _ j)
    · rw [hBZero g h, zero_smul, sub_zero]
      exact scaled_span_mono (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (selectedCoordinateVector P io la β₀) - (if β = β₀ ∨ S.other4 β = β₀ then G β₀ else 0) •
        up F (selectedCoordinateVector P io la β₀) ∈ scaledSpan V (G β * selectedParameter M P β ^ k β) (scaledCoordinateLifts F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (selectedCoordinateVector P io la β₀)) ▸ smul_mem_toFamily_of_div (u0 β) (hs β₀ β V hV) (hDigitMem β₀ h)
    rw [gi, unitSubmodule, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (SubFamily F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (scaled_span_le ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact smul_mem_scaled_span _ rfl
        · exact smul_mem_toFamily_of_div (hR.1.ne β) (hV.1 _ (hR.1.other4 β)) (by rw [hDigitInv]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.other4 β = β₀ → G β₀ • up F (selectedCoordinateVector P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (selectedCoordinateVector P io la β)) ⊔ scaledSpan V (G β * selectedParameter M P β ^ k β) (scaledCoordinateLifts F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.other4 β ∈ P
      · have := hR.1.other4 (S.other4 β)
        rw [S.mapEq, M.local_ring_swap_eq] at this
        exact smul_mem_of_div_mem (hR.1.ne _) (hV.1 _ this) (hDigitInv β ▸ m _ h' (.inr rfl))
      · simp [selectedCoordinateVector, h, h', CofiniteExtensionDataOfOnePoint.up_zero]

theorem scale_constraint_step_holds : PackageWeightsStep := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, hd0Spec, hφ⟩ := hd.includeDirections
  obtain ⟨l1, hl1Spec⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := BranchValuationAndApproximation.twisted_coords_ne_zero (P := P) pre
  have hGenNe : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.projectiveIndex.invertible2 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have hTauNeZero : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.other4 β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.other4 β).1, ← hA.width β h, map_mul, valuation_par_eq_one pre, mul_one]
    have hwNeZero : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [selectedParameter, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using hwNeZero, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hwNeZero), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have hSingleLe : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have hSubset : ∀ e ∈ hNegS d, e ∈ coefficientLattice b.1 d := fun e he i hi => by
    rw [hd.normalizedCoords.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : scaledCoordinateLifts F la ⊆ up F '' coefficientLattice b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, hSubset _ (hd.normalizedCoords.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v hWitness => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.normalizedCoords.2.ge (Set.mem_insert _ _))
    have := hWitness i hi
    rw [hd.normalizedCoords.1 i hi, one_smul, hd.normalizedCoords.2] at this
    clear hWitness
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, hSingleLe j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, DominatesBranchChart M P β V := by
    obtain ⟨β, h⟩ := o.projectiveIndex.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (selectedParameter M P (S.other4 β) / selectedParameter M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.other4 β, by rwa [M.local_ring_swap_eq], by rwa [S.mapEq, ← inv_div]⟩
  have sl : pencilGeneratorSet E d₀ ⊆ pencilGeneratorSet E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := AdmissibleExtensionBuild.weighted_param_mem hP hβ.1 β (.inl rfl)
  have hDivMem : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • rhoLinear2 E.κ (up F e) ∈ scaledSpan V a' (pencilGeneratorSet E d) := fun a a' e h0 h => by
    convert smul_mem_toFamily_of_div h0 h (sl (hl1Spec β V hβ.1).1) using 1
    rw [← map_smul, rhoLinear_apply, GeneratorTransferWithFiberShift.rho_smul_up]
    simp [mul_assoc, hTauNeZero]
  obtain ⟨z, m, hzMem, m1, hTopGram, hRatioBound, hRhoInv⟩ : ∃ z m : F, z ^ N * (selectedParameter M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / selectedParameter M P β ^ k β ∈ V ∧
      (selectedParameter M P β ^ 2)⁻¹ • up F (selectedCoordinateVector P io (1 : Fin ρ → Ω) β) = z • up F (selectedCoordinateVector P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ selectedCoordinateVector P io la β * τ) ∈ V ∧ contractPair E.κ (up F (selectedCoordinateVector P io la β)) ∈ scaledSpan V m (pencilGeneratorSet E d) := by
    by_cases h : β ∈ P ∨ S.other4 β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [selectedCoordinateVector, h, CofiniteExtensionDataOfOnePoint.up_zero], by simp,
        by simp [selectedCoordinateVector, h, CofiniteExtensionDataOfOnePoint.up_zero, ← rhoLinear_apply]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, hOmegaSpec, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = selectedParameter M P β * selectedParameter M P (S.other4 β) := by
      simp only [selectedParameter, mem_both_swap_iff, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.other4, hk.other4] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.other4, S.mapEq, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have hVQuot := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have hVMem := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ hOmegaSpec)
    have := x0 β
    have := x0 (S.other4 β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 hVQuot hVMem
    refine ⟨(selectedParameter M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem hVQuot (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (AdmissibleExtensionBuild.weighted_param_mem hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, selectedCoordinateVector, h, h']
        field_simp
      · simp [up]
    · convert mul_mem hVMem hβ.2 using 1
      simp only [selectedCoordinateVector, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (contractPair _ _)]
      refine hDivMem 1 _ _ (by simpa using hOmegaSpec) ?_
      convert hVMem using 1
      simp only [selectedCoordinateVector, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.coneGenerators.ne β) (pow_ne_zero (k β) (x0 β))
  have hDigitMem : selectedCoordinateVector P io la β ∈ hNegS d := hd.normalizedCoords.2.ge <| by
    unfold selectedCoordinateVector
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, selectedParameter M P β ^ k β, z, m, selectedCoordinateVector P io la β, (lam β, 1), hG.coneGenerators.ne β, pow_ne_zero _ (x0 β),
    by rw [hd0Spec, h₀.size β V hβ.1], ?_, hSubset _ hDigitMem, ⟨1, _, hDigitMem, (one_smul _ _).symm⟩, pow_mem xV _, hzMem, m1, rfl,
    fun g hg => scaled_span_mono (Set.insert_subset_insert e1) (hTopGram ▸ hd.sec β V hβ g hg), fun g hg => ?_, hRhoInv,
    fun v hWitness => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((scaled_span_mono e1).trans le_sup_right)))
      (Submodule.subset_span hWitness),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (smul_mem_scaled_span _ rfl)))⟩
  · rw [hd.top β V hβ, baseValuationPower, ← o.canonical2 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using hGenNe β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← rhoLinear_apply, map_add, map_smul]
    refine add_mem (map_mem_of_scaled_images _ ?_ (hTopGram ▸ hd.sec β V hβ g hg))
      (smul_mem_of_toFamily_mem _ (fun s hs => smul_mem_toFamily_of_div u0 ?_ (sl hs)) (hl1Spec β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact hDivMem _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact hDivMem _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (hSingleLe j))
    · obtain ⟨i, hi, rfl⟩ := GrowthFunctionBoundedEnlargement.exists_of_mem_tensors hg
      rw [← div_div_eq_mul_div, ← valuation_le_iff_div_mem5 V (div_ne_zero u0 (hGenNe β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) hi

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
