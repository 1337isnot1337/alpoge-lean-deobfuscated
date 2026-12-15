/- Reading edition
Uses transformation laws for translated forms and a finite spanning family to construct an
equivariant family indexed by subgroup cosets from separating forms.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaEval.EquivariantFiberConstruction
open PureShimura2
open HasLocalProductExpansion (AutomorphyHypothesis)
open EntrywiseAnalyticAt (domainActionMatrix certificateBoxes ProjectiveThetaImageInvariance automorphicFormsClosure)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms arithmeticAction_mul_apply action_mul6 finite_coord_valuations_below_one base_point_mem_domain)

section
variable {D : Datum2} {w : ℕ} {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {γ δ : IntGL D.n} (cn : ProjectiveThetaImageInvariance)
include cn
theorem slash_apply_arithmetic_action (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) : certificateBoxes D δ w f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w * certificateBoxes D (δ * γ) w f y := by
  rw [certificateBoxes, certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.idx5 (domainActionMatrix D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn h hy).1)]
theorem slash_mul_of_mem_subgroup {Γ : Subgroup (IntGL D.n)} (l : AutomorphyHypothesis D Γ w f) (m : δ ∈ Γ) (d : IsAut2 D.L D.y₀ δ) (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) :
    certificateBoxes D (δ * γ) w f y = certificateBoxes D γ w f y := by
  rw [certificateBoxes, certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn h hy).2.1, mul_pow, l δ m _ (arithmeticAction_mem_of_terms h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn d (arithmeticAction_mem_of_terms h hy)).1)]
end

theorem exists_bounded_spanning_family_on {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem hSizeNonneg (cn : ProjectiveThetaImageInvariance) (haStep : automorphicFormsClosure) (lv : F.CanonicalHeights2) : EquivariantFamilyOfSeparatingForms := fun D M w d Γ le _ hGamma dim sep => by
  have hCongruenceAction : ∀ g : D.level2 M, IsAut2 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, hMLe, f, a, b⟩ := exists_bounded_spanning_family_on D.X (fun φ => φ ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.level2 M)
  let φ : D.level2 M ⧸ H ≃ Fin (Γ.relIndex (D.level2 M)) := Nat.equivFinOfCardPos hGamma
  let U : D.level2 M → Vec2 D.n ℝ → Fin m → ℂ := fun g y i => certificateBoxes D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.level2 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.level2 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, hPsiSep, hPsiSepAux⟩ := sep _ (arithmeticAction_mem_of_terms (hCongruenceAction g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.level2 M, certificateBoxes D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, certificateBoxes, q _ (arithmeticAction_mem_of_terms (hCongruenceAction x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := hPsiSepAux _ (g⁻¹ * g').2 n
      rw [← arithmeticAction_mul_apply, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', certificateBoxes, z, zero_div] at r
      exact div_ne_zero hPsiSep (pow_ne_zero _ (finite_coord_valuations_below_one cn (hCongruenceAction g'⁻¹) hy).1) r.symm
    · have := slash_mul_of_mem_subgroup cn (a i).2 (δ := (g⁻¹ * g').1) e (hCongruenceAction _) (hCongruenceAction g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : Vec2 D.n ℝ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.level2 M) q, SingleStepContraction D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_apply_arithmetic_action cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (hCongruenceAction γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have hTranslateRelation : ∀ γ : D.level2 M, SingleStepContraction D w u γ.1 (φ (1 : D.level2 M)) (φ (γ⁻¹ : D.level2 M)) := fun γ => by
    have := mv γ (φ (1 : D.level2 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, hMLe, u, φ (1 : D.level2 M), ⟨fun q i => ((haStep D).2.2 _ w _ (hCongruenceAction _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.level2 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := hTranslateRelation ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.level2 M)⁻¹ : D.level2 M) : D.level2 M ⧸ H) = (1 : D.level2 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (finite_coord_valuations_below_one cn (hCongruenceAction ⟨γ, hγ⟩) base_point_mem_domain).1) ((hTranslateRelation ⟨γ, hγ⟩ _ base_point_mem_domain).symm.trans (p _ base_point_mem_domain))
    have := QuotientGroup.eq.1 (φ.injective (inj _ base_point_mem_domain e))
    rwa [inv_inv, mul_one] at this
  · have := hTranslateRelation (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end PureShimuraBounds2.ThetaEval.EquivariantFiberConstruction
