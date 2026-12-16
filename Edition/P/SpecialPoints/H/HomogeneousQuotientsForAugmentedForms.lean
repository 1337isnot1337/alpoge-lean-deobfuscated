/- Reading edition
Constructs a two-coordinate equivariant family and uses homogeneous components of
polynomial derivatives to express forms locally as quotients in augmented coordinates.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaEval.AugmentedFormQuotients
open PureShimura2 PureShimura2.Datum2 MvPolynomial
open EntrywiseAnalyticAt (certificateBoxes domainActionMatrix)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one arithmeticAction_mem_of_terms arithmeticAction_mul_apply action_mul6 base_point_mem_domain relMatrix adjustedPlaceLogSum)
open HasLocalProductExpansion (AutomorphyHypothesis)
variable {D : Datum2} {M N w : ℕ} {Γ : Subgroup (IntGL D.n)} {α β γ δ : IntGL D.n} {μ : Type} {u : Vec2 D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem coordinateSubmodule {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem ev_substitution {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem single_step_contraction_mul (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (a : IsAut2 D.L D.y₀ β) (h : SingleStepContraction D w u α o q) (h' : SingleStepContraction D w u β q q') : SingleStepContraction D w u (α * β) o q' := fun y m => by
  rw [arithmeticAction_mul_apply, h _ (arithmeticAction_mem_of_terms a m), h' y m, action_mul6, (finite_coord_valuations_below_one cn a m).2.1, smul_smul, mul_pow]

theorem transformed_index_unique (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (a : IsAut2 D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : SingleStepContraction D w u β o q) (h' : SingleStepContraction D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (finite_coord_valuations_below_one cn a base_point_mem_domain).1) ((h _ base_point_mem_domain).symm.trans (h' _ base_point_mem_domain)))

theorem slash_action_of_coset_relation (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) {φ : Vec2 D.n ℝ → ℂ} (l : AutomorphyHypothesis D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : IsAut2 D.L D.y₀ α)
    (b : IsAut2 D.L D.y₀ β) (c : IsAut2 D.L D.y₀ γ) {y : Vec2 D.n ℝ} (m : y ∈ D.X) :
    certificateBoxes D α w φ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w * certificateBoxes D β w φ y := by
  have j := (finite_coord_valuations_below_one cn b m).2.1 (domainActionMatrix D δ)
  have a0 := (finite_coord_valuations_below_one cn a (arithmeticAction_mem_of_terms c m)).1
  have hCoordVal := (finite_coord_valuations_below_one cn b m).1
  rw [← action_mul6, e, action_mul6, (finite_coord_valuations_below_one cn c m).2.1] at j
  rw [certificateBoxes, certificateBoxes, ← arithmeticAction_mul_apply, ← e, arithmeticAction_mul_apply, l δ d _ (arithmeticAction_mem_of_terms b m), eq_div_of_mul_eq hCoordVal j.symm, div_pow, mul_pow]
  field_simp

theorem mul_inv_mem_of_same_index (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (intCast_mulVec_eq : ApproximableFamily D M w u Γ o) (a : α ∈ D.level2 M) (b : β ∈ D.level2 M) (h : SingleStepContraction D w u α o q)
    (h' : SingleStepContraction D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := intCast_mulVec_eq.2.1 _ base_point_mem_domain
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := intCast_mulVec_eq.1.2 _ d
  obtain ⟨f, hf⟩ := intCast_mulVec_eq.1.2 _ b
  have v := single_step_contraction_mul cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((transformed_index_unique cn (((lv D M).1 _).1 a).1 i v h).trans (transformed_index_unique cn B i h' (hf o)))] at this
  exact (intCast_mulVec_eq.2.2.2.1 _ d).2 this

theorem exists_two_coordinate_family [Fintype μ] (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (entrywiseInput : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) {k j i : ℕ} (intCast_mulVec_eq : ApproximableFamily D M (k * j) u Γ o) {χ φ : Vec2 D.n ℝ → ℂ}
    (c : D.IsAutomorphicForm M (k * 1) χ) (m : φ ∈ D.polynomialGrowthFunctions) (l : AutomorphyHypothesis D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      TaggedSlotIndex D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have hRootMem : ∀ {γ}, γ ∈ D.level2 M → IsAut2 D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using intCast_mulVec_eq.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * certificateBoxes D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(relMatrix D).mul_mem ((relMatrix D).pow_mem c.1 _) (adjustedPlaceLogSum _ fun a => (relMatrix D).smul_mem (intCast_mulVec_eq.1.1 q a) (t a)),
      (relMatrix D).mul_mem ((relMatrix D).pow_mem c.1 _) (((entrywiseInput D).2.2 _ _ _ (hRootMem (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := intCast_mulVec_eq.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, slash_action_of_coset_relation cn l (mul_inv_mem_of_same_index cn lv intCast_mulVec_eq (mul_mem (r1 q) g) (r1 _) (single_step_contraction_mul cn (hRootMem g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (hRootMem (r1 q)) (hRootMem (r1 _)) (hRootMem g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * certificateBoxes D _ _ _ _ = _
    rw [certificateBoxes, l _ ((intCast_mulVec_eq.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (hRootMem (r1 o)) hy).1)]

theorem sub2 {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • augmentedCoords 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • augmentedCoords 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [ev_substitution Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, augmentedCoords, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem pderiv_top_coeff_eq_neg_prod (shiftDerivation : existsWeightZeroQuotient) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : HasWeightedFiberFactorization Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {liftPoly4 : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (liftPoly4 Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (liftPoly4 (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (liftPoly4 (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (shiftDerivation _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨coordinateSubmodule fun s s0 => by rw [hs, (d s s0).1, b], coordinateSubmodule fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem reg2 (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (entrywiseInput : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) (sym : AuxiliaryPolynomialExistence4) (shiftDerivation : existsWeightZeroQuotient) : GramDeterminantAndGenerationBounds := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ intCast_mulVec_eq i φ φm hPhiProp x hx
  obtain ⟨T, T1, hTModel⟩ := bs.model.ratIndicator x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at hTModel
  obtain ⟨Φ, -, hSym⟩ := sym D M k _ _ θ j N u wt intCast_mulVec_eq.1
  obtain ⟨t, ht⟩ := ((shiftDerivation _ _ N Φ (θ x) (u x) (by simpa using hSym x hx 1 one_ne_zero)).2.1 (intCast_mulVec_eq.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := exists_two_coordinate_family cn entrywiseInput lv intCast_mulVec_eq ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm hPhiProp t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, hJEq⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← hJEq] at f
  choose liftPoly4 hs using sub2 (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy hNe => hn ▸ pderiv_top_coeff_eq_neg_prod shiftDerivation (f y hy) (pow_ne_zero j hNe) fun Q s => hJEq ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, augmentedCoords 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (liftPoly4 (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (liftPoly4 (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [hJEq]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx hTModel).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hTModel) hTModel)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hTModel)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hTModel) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases hNe : θ y p = 0
    · simp [hNe]
    rw [(key y hy hNe).1, (key y hy hNe).2, (hU y hy).1, hJEq]
    ring

end PureShimuraBounds2.ThetaEval.AugmentedFormQuotients
