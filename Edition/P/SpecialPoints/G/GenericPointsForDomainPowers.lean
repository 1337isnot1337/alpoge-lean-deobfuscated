/- Reading edition
Constructs coordinate projections for domain powers and uses product identities to
transfer theta models and obtain generic tuples with a dimension lower bound.
-/

import Mathlib
import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.SpecialSubvarieties.P.ProductClosureGenerationFramework
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.Siegel.H.HomogenizationIdealCorrespondence
import P.Siegel.D.DimensionAsTranscendenceDegree
import P.Siegel.N.NoetherianClosedSetDimension
import P.Siegel.D.DefiningIdealFieldDescent
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.CountableSubfieldGenericPoints
import P.Siegel.G.GenericPointClosures

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U.CoordPolynomial
open PureShimura2 MvPolynomial Function

section
variable {D E : PureShimura2.Datum2} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def realFactor (i : Fin j) (z : Vec2 E.n ℝ) : Vec2 D.n ℝ := fun a => z (e (i, a))

theorem assemble_real_factors (z : Vec2 E.n ℝ) : PureShimuraBounds2.U.shiftedVertexProduct e (fun i => realFactor e i z) = z := by
  funext k
  simp [PureShimuraBounds2.U.shiftedVertexProduct, realFactor]

theorem real_factor_assemble (p : Fin j → Vec2 D.n ℝ) (i : Fin j) : realFactor e i (PureShimuraBounds2.U.shiftedVertexProduct e p) = p i := by
  funext a
  simp [PureShimuraBounds2.U.shiftedVertexProduct, realFactor]

theorem mem_galoisLift (scale2 : PureShimuraBounds2.U.PowerOfTwoConstraints e) (z : Vec2 E.n ℝ) : z ∈ E.X ↔ ∀ i, realFactor e i z ∈ D.X := by
  conv_lhs => rw [← assemble_real_factors e z]
  exact scale2.2.1 _

theorem prod_mul_prod_swap_coordinate {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem exists_product_theta_model (scale2 : PureShimuraBounds2.U.PowerOfTwoConstraints e) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : Siegel2.F.ImportedModel D.X θ 𝒯) : ∃ blockFamily2 : Finset (Finset (Fin j → κ)), Siegel2.F.ImportedModel E.X (PureShimuraBounds2.U.signMatrix e θ) blockFamily2 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (mem_galoisLift e scale2 z).1 hz
    have hc : ∀ i, ∃ t, θ (realFactor e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (realFactor e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (mem_galoisLift e scale2 z).1 hz
    choose T hT hT' using fun i => m.ratIndicator _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (realFactor e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', hTMemImage, hTProp⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hTMemImage
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, hCoordProp⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have hTNonempty : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 hTProp c hc
        refine ⟨fun l => (hTNonempty l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (hTNonempty l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (hTNonempty l).choose_spec
    have hExchange : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (prod_mul_prod_swap_coordinate (fun l => θ (realFactor e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := hExchange (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have hHomogeneousVanishing : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (mem_galoisLift e scale2 τ).1 hτ
        rw [eval_rename]
        have h3 : (PureShimuraBounds2.U.signMatrix e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (realFactor e l τ) (c0 l)) * θ (realFactor e i τ) t := by
          funext t
          show (∏ l, θ (realFactor e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, GrowthBounds.U.PrimeToPTorsionGeneration.eval_const_mul_of_isHomogeneous hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have hUpdateNeZero : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ hImage19 using fun i => m.image _ (hUpdateNeZero i) (hCoordProp i) (hHomogeneousVanishing i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from hImage19 i
    refine ⟨PureShimuraBounds2.U.shiftedVertexProduct e τ, (scale2.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • PureShimuraBounds2.U.signMatrix e θ (PureShimuraBounds2.U.shiftedVertexProduct e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (realFactor e i (PureShimuraBounds2.U.shiftedVertexProduct e τ)) (c i)
    simp only [real_factor_assemble]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem exists_generic_tuple_dimension_bound : PureShimuraBounds2.U.PrimeToPTorsionGeneration := by
  intro D E j e C scale2 W K hK hCond hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨blockFamily2, hM'⟩ := exists_product_theta_model e scale2 (C.θ 3) (C.𝒯 3) hM
  have hStep := Siegel2.F.prime_ideal_trdeg_properties Siegel2.F.generic_extension_of_finite_type
  have hStepTwo := Siegel2.F.dimension_equals_transcendence_degree hStep Siegel2.F.irreducible_prime_ideal_correspondence
  have p2 := Siegel2.F.generic_point_existence hStep Siegel2.F.irreducible_prime_ideal_correspondence hStepTwo Siegel2.F.defining_ideal_field_descent (Siegel2.F.generic_point_of_domain_automorphisms Siegel2.F.complex_extensions_and_independence)
  have n1 := (Siegel2.F.noetherian_dimension_theory _ _ _ (hStepTwo _ _ _ _ _ hM).1).2.2.2.2
  have hModelProp := (Siegel2.F.noetherian_dimension_theory _ _ _ (hStepTwo _ _ _ _ _ hM').1).2.2.2
  have H : GrowthBounds.U.PrimeToPTorsionGeneration.PointCountHypotheses D.X (C.θ 3) E.X (PureShimuraBounds2.U.signMatrix e (C.θ 3)) (Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm (C.θ 3)))
      (Siegel2.F.dim D.X (Siegel2.F.coordForm (C.θ 3))) (Siegel2.F.Subvariety2 E.X (Siegel2.F.coordForm (PureShimuraBounds2.U.signMatrix e (C.θ 3))))
      (Siegel2.F.dim E.X (Siegel2.F.coordForm (PureShimuraBounds2.U.signMatrix e (C.θ 3)))) (PureShimuraBounds2.U.shiftedVertexProduct e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (Siegel2.F.irreducible_prime_ideal_correspondence _ _ _ _ _ hM').1,
      fun W W' a => (hModelProp.2 W a).2 W', fun τ h => ⟨(scale2.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (realFactor e i (PureShimuraBounds2.U.shiftedVertexProduct e τ)) (c i)) = _
      simp only [real_factor_assemble, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.exists_generic_point2 hW K
  exact ⟨p, h1, h2, h4.trans (hModelProp.1 _ _ h3)⟩

end PureShimuraBounds2.U.CoordPolynomial
