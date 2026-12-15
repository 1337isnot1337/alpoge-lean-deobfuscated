/- Reading edition
Transfers valuation-ring spans and general position along a field extension F → K,
defining coordinatewise base-change maps and checking their semilinearity for families,
pairs, and generator pencils.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.LogarithmicDataOfExtension

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem map_mem_span_image_of_mem_comap_span {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem span_map_eq_of_span_eq {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_mem_span_image_of_mem_comap_span V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_mem_span_image_of_mem_comap_span V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def baseChangeSubFamily (ρ : ℕ) : SubFamily F ρ →+ SubFamily K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem baseChangeSubFamily_smul {ρ : ℕ} (c : F) (g : SubFamily F ρ) : baseChangeSubFamily F K ρ (c • g) = algebraMap F K c • baseChangeSubFamily F K ρ g :=
  Prod.ext (funext fun j => by simp [baseChangeSubFamily, Algebra.smul_def]) (by simp [baseChangeSubFamily, Algebra.smul_def])

variable (F K) in
def baseChangePair : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem baseChangePair_smul (c : F) (g : F × F) : baseChangePair F K (c • g) = algebraMap F K c • baseChangePair F K g :=
  Prod.ext (by simp [baseChangePair, Algebra.smul_def]) (by simp [baseChangePair, Algebra.smul_def])

end Map

section Helpers17

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem valuation_scale_eq_sup {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (SubFamily F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : LocalSpanPresentation P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (SubFamily F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (mem_span_iff_val_le_sup V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (SubFamily F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have hMemSpan : π (w, σ) ∈ (Submodule.span V (G : Set (SubFamily F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at hMemSpan
  have h7 : π '' (G : Set (SubFamily F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at hMemSpan
  have hSupEq := (mem_span_iff_val_le_sup V (G.image Prod.snd) σ).1 hMemSpan
  rw [Finset.sup_image] at hSupEq
  exact le_antisymm hSupEq (Finset.sup_le h1)

end Helpers17

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.LogarithmicDataOfExtension

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.LogarithmicDataOfExtension

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem general_position_of_sup_valuation (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    RepresentsDivisorValuation (localSelection (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have hCompNe : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ hCompNe]
  obtain ⟨a, -, h1, h2⟩ := exists_sup_witness_comap V (algebraMap F K) s g
  rw [(comap_valuation_eq_iff3 V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem generic_fiber_generator_iff_valuation_eq (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    RepresentsDivisorValuation (eval2 K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [eval2, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem baseChange_smul_up {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    baseChangeSubFamily F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [baseChangeSubFamily_smul]
  congr 1
  exact Prod.ext (funext fun j => by simp [baseChangeSubFamily, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [baseChangeSubFamily, up])

theorem contract_pair_map {ρ : ℕ} (κ : Fin ρ → Ω) (g : SubFamily F ρ) : contractPair κ (baseChangeSubFamily F K ρ g) = baseChangePair F K (contractPair κ g) :=
  Prod.ext (by simp [contractPair, baseChangeSubFamily, baseChangePair, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem baseChange_generatorPencil_smul {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : baseChangePair F K (s • logDerivativePair a a' φ) = algebraMap F K s • logDerivativePair A A' (algebraMap F K φ) :=
  Prod.ext (by simp [baseChangePair, logDerivativePair, (h φ).1, Algebra.smul_def]) (by simp [baseChangePair, logDerivativePair, (h φ).2, Algebra.smul_def])

end Gen

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.LogarithmicDataOfExtension

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness LogarithmicDataOfExtension
open scoped NNReal Classical Matrix

theorem logarithmic_data_of_extension_inputs : LogarithmicDataOfExtensionInputs := by
  intro k hIgnore hG hIntermediate hBControl L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF hPairSum hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.nonempty_scaled_point hB
  have hAdmissible : PreservesConstantsAndValuation E n d := (hF b₀).adm
  obtain ⟨⟨hFirstPart, -⟩, hH⟩ := hIntermediate L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hAdmissible
  have hcomap : ∀ (b : NormalizedPlace L t) (V : ValuationSubring K), IsUnitBounded b.1 V → IsUnitBounded b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : NormalizedPlace L t) (V : ValuationSubring K), IsUnitBounded b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      RepresentsDivisorValuation (hCompatR2 K d) V (algebraMap F K u) ∧
      RepresentsDivisorValuation (c1_2 t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      RepresentsDivisorValuation (-generatorDefectDivisor t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      LocalSpanPresentation {v | ν b v ≤ 1} (hNegS d) (((auxiliaryImage d).image (baseChangeSubFamily F K ρ) : Finset (SubFamily K ρ)) : Set (SubFamily K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = supSecondValuation d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = supScalarValuation d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * baseValuationPower t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, hSigmaGen2, hxV, hLast17, heq⟩ := (hF b).span5 _ (hcomap b V hV)
    obtain ⟨-, hgen, hThreshold9, -⟩ := hG K V
    have hlast := valuation_scale_eq_sup hLast17
    rw [auxiliaryImage, Finset.sup_image] at hlast
    have hUnit27 : RepresentsDivisorValuation (hCompatR2 K d) V (algebraMap F K u) := general_position_of_sup_valuation hG V d (fun i => i.s) hs0 hSigmaGen2
    have hGenPos : RepresentsDivisorValuation (localSelection (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      general_position_of_sup_valuation hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, haSpec, -⟩ := exists_sup_witness_comap V (algebraMap F K) E.l fun q => q
    have haGenPos : RepresentsDivisorValuation (localSelection (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      general_position_of_sup_valuation hG V E.l (fun q => q) hFirstPart haSpec.symm
    have hTMemIff : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have hTauNe : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (hTMemIff.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt hTMemIff.2 h))))).symm
    have hTauGen : RepresentsDivisorValuation (eval2 K t) V (algebraMap F K τ) := (generic_fiber_generator_iff_valuation_eq hG V t _).2 hτ
    have hSlotDeg : baseValuationPower t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← hSlotDeg, ← haSpec]
      exact heq
    have hValEq := (comap_valuation_eq_iff3 V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at hValEq
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 hTauNe
    have g1 : RepresentsDivisorValuation (localSelection (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • eval2 K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ haGenPos).2.2.2 _ _ ((hThreshold9 _ _ E.k).1 hTauGen)).2
    have g2 : RepresentsDivisorValuation (localSelection (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • eval2 K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), hValEq, mul_pow, mul_pow]
      ac_rfl
    have hCubeGen : RepresentsDivisorValuation (((3 : ℕ) : ℚ) • c1_2 t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [c1_2, smul_smul]
      norm_num
      exact g2
    have hValThree2 := (hThreshold9 _ _ 3).2 (by norm_num) hCubeGen
    have hGenAux := ((hgen _ _ hUnit27).2.2.2 _ _ hValThree2).1
    have hMatrixGen : RepresentsDivisorValuation (generatorDefectDivisor t K E d) V _ := ((hgen _ _ hGenAux).2.2.2 _ _ hGenPos).2
    have hGenProp := (hgen _ _ hMatrixGen).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at hGenProp
    refine ⟨u, x, σ, hu, hx0, hσ, hUnit27, hValThree2, hGenProp, hxV, ?_, hlast.trans rfl, hSigmaGen2, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := hLast17
    have hBallEq : coefficientLattice b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, hBallEq ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := span_map_eq_of_span_eq V (baseChangeSubFamily F K ρ) baseChangeSubFamily_smul hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, hBallEq]
    simp only [baseChange_smul_up, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (auxiliaryImage d).image (baseChangeSubFamily F K ρ), ⟨hPairSum, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (hIgnore.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, hValNeg3, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hGen24 := (hgen _ _ hValNeg3).2.1
    rw [neg_neg] at hGen24
    have hWitness := ((hgen _ _ hGen24).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, hWitness, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, hUnit27, hValThree2, hValNeg3, hxV, hLast17, -⟩ := key b V hV
    refine ⟨_, _, _, hUnit27, hValThree2, hValNeg3, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact hLast17
  · refine cofinite_mono (hBControl L Ω F t hB hg ρ r E η ξ hE n d hAdmissible) fun b hb V hV => ?_
    obtain ⟨valPart, hValPart, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, hValNeg3, -, -, hsg, hSigmaGen2, heq⟩ := key b V hV
    have hSlotNe : baseValuationPower t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hProdNe : supSecondValuation d (V.comap (algebraMap F K)) ^ 3 * baseValuationPower t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hValPart) hSlotNe
    rw [hsg, map_mul, mul_pow, hSigmaGen2, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ hProdNe (heq.symm.trans (one_mul _).symm)
    have hValOne := (comap_valuation_eq_iff3 V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at hValOne
    obtain ⟨-, hgen, hThreshold9, -⟩ := hG K V
    have hGen24 := (hgen _ _ hValNeg3).2.1
    rw [neg_neg] at hGen24
    have hCubeOne : RepresentsDivisorValuation (((3 : ℕ) : ℚ) • generatorDefectDivisor t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((hThreshold9 _ _ 3).1 hGen24)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, hValOne, map_one, inv_one]
    exact (hThreshold9 _ _ 3).2 (by norm_num) hCubeOne
  · refine ⟨(d.image GeneratorDatum.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (hIgnore.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, hUnit27, -, -, -, -, -, hSigmaGen2, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have hWitness := ((hgen _ _ hUnit27).2.2.1 u').1 hu'
    obtain ⟨preElem, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have hLogBound := (hF b).log _ (hcomap b V hb) i hi
    have hm := map_mem_span_image_of_mem_comap_span V (baseChangePair F K) baseChangePair_smul hLogBound
    rw [contract_pair_map]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [baseChange_generatorPencil_smul hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [hWitness]
      refine (comap_valuation_le_iff11 V (algebraMap F K) _ _).1 ?_
      rw [hSigmaGen2]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (valuation_le_iff_div_mem5 V hu0).1 hle
    have he : algebraMap F K i'.s • logDerivativePair A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • logDerivativePair A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact smul_mem_of_mem_integer hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
