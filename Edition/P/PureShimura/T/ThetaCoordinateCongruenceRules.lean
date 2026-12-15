/- Reading edition
Records how level three congruence elements preserve the domain, theta nonvanishing, and
projective theta ratios, and how theta coordinates transform under congruence and
monodromy actions, plus monotonicity of the setup bound.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.Siegel.V.ValuationTransferForGeneratedField

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
variable {D : Datum2} {C : D.ThetaFamilyData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : BoundedIndexData C m} {x : Vec2 D.n ℝ} {c₀ : Fin (C.r 3)} {g : ActionDatum}
  {Λ : BoxOutputIndex C ζ m₀ l Y'} {R : pairConsistencyIndicator D g}

theorem standardProductBasis (C : D.ThetaFamilyData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem congruence_act_mem_domain (γ : D.level2 3) (h : x ∈ D.X) : act2 γ.1 x ∈ D.X := PrimeFiltrationFamily.arithmetic_action_mem_domain (((L.canonical_heights_holds3 D 3).1 _).1 γ.2).1 h
theorem congruence_act_preserves_theta_ratio (γ : D.level2 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (act2 γ.1 x) c₀ ≠ 0 ∧ embed2 (C.θ 3) c₀ (act2 γ.1 x) = embed2 (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((standardProductBasis C).sep x h _ (congruence_act_mem_domain γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [embed2, e]; exact mul_div_mul_left _ _ s0⟩
theorem exists_congruence_of_eq_projection {y : Vec2 D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : embed2 (C.θ 3) c₀ x = embed2 (C.θ 3) c₀ y) : ∃ γ : D.level2 3, y = act2 γ.1 x :=
  let ⟨γ, a, b⟩ := ((standardProductBasis C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [embed2, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem theta_coordinates_congruence_transform (γ : D.level2 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (act2 γ.1 x) = Λ.slotDegree (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (congruence_act_preserves_theta_ratio γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.sigma_equivariant γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem sum_product_of_injective_placement {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, IsTranslationBound Λ U (O.comap ι) g ↔ IsTranslationBound Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, SubmoduleModel Λ v v' ξ U (O.comap ι) t ↔ SubmoduleModel Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have hValIff : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have hPredIff : ∀ (U : Bool → Λ.A → E) g, IsTranslationBound Λ U (O.comap ι) g ↔ IsTranslationBound Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (hValIff _).trans (by rw [map_sub]; rfl)
  refine ⟨hValIff, fun U => ⟨hPredIff U, fun v v' ξ t => ?_⟩⟩
  have hAevalComm : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.slotDegree g (ι ∘ U false) = ι ∘ Λ.slotDegree g (U false) from rfl]
    simp only [hAevalComm, hValIff, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (hPredIff U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (baseMultiplicity g n m)} {Γ : Subgroup (SubFamily g)} (h : RestrictsWithDiagonal I ζ T ξ Y J R S Γ) {p : baseMultiplicity g n m}
include h
theorem restricts_with_diagonal_mono {Z : ℕ} (l : Y ≤ Z) : RestrictsWithDiagonal I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    cast_val_of_dvd := ⟨h.cast_val_of_dvd.1, h.cast_val_of_dvd.2.1, fun w => (h.cast_val_of_dvd.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.cast_val_of_dvd.2.2.2⟩ }
theorem point_mem_domain_of_mem (a : p ∈ S) : p.2.1 ∈ g.X := (h.cast_val_of_dvd.1.mem p a).2 1 Γ.one_mem
theorem theta_coordinates_monodromy_transform (a : p ∈ S) (γ : SubFamily g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (act5 γ p.2.1)) = Λ.slotDegree (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (point_mem_domain_of_mem h a)).2]
  exact theta_coordinates_congruence_transform _ ((h.periodPoints2 p a).1.2 j).1 ((h.periodPoints2 p a).1.2 j).2.1

end PureShimura2.H.E
