/- Reading edition
Proves the action fixes zero and that derivation coefficients vanish under rigidity, then
assembles directional and iterate bounds into the statement placing the tensor inside log
and coefficient frames.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.E.EnergyValuationBoundsAssembly
import P.Varieties.V.ValuationMatrixInverses
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 Matrix
open SmoothHypersurfaces2.EnergyValuationBounds (exists_gl_of_entries_and_inv_mem)

namespace ProjectiveVarieties2
namespace TensorFrameProof
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem isSmoothCanonical_of_zero_params {J : Type} {G : J → Poly2 N E} (h : IsSmoothCanonical n d a b G) : IsSmoothCanonical n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem action_zero3 (g : Matrix (Fin N) (Fin N) E) : linearSubst4 g (0 : MultiForm s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem all {G : MultiForm s N E} (hG : IsMultihomogeneous d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : multiDegreeSupport s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ multiDegreeSupport s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem eq_zero_of_sum_smul_derivation_coeff (specializeParams4 : ActionLaws) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : IsDualTranscendenceFrame2 τ δ) {F : MultiForm s N E}
    (inj : ∀ (D : Derivation k E E) Y, derivCoeffs2 D F = matrixAction2 Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (hWitness : ∀ α, ∑ a, v a * δ a ((linearSubst4 g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (specializeParams4 s N E (linearSubst4 g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : derivCoeffs2 D (linearSubst4 g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (hWitness α))
  have e := c2 g⁻¹
  rw [z, action_zero3, zero_add, (specializeParams4 s N E F).2.1, Units.mul_inv, (specializeParams4 s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end TensorFrameProof
open TensorFrameProof
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem tensor_in_log_frames_of_inputs : DirectionsIncluded → LogDerivativeUnitCover → existsBoundedIteratedMapModel → logChartDirectionalBound → iterateBoundOfDirectionalBound → DerivativeCoefficientBound → algClosedIntegralTensorExistence → tensorInLogAndCoefficientFrames := by
  intro o hIgnoreExtra hFormulaSetEq cl hDim2 hGenericFiber hPostcompose s N n d a₀ b₀ p E _ _ τ δ F a0 prodB bs interp inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgNumbers E).injective
  obtain ⟨_⟩ : Nonempty (Algebra AlgNumbers ℂ) := nonempty_algebra_algebraicClosure_complex
  have := Fintype.ofFinite J
  have specializeParams4 := o.linearSubst4
  obtain ⟨e⟩ := o.elimination2 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', hCastIntegral, hGraded, rings⟩ := hFormulaSetEq s N n d a₀ b₀ p E τ δ F a0 prodB bs interp inj
  obtain ⟨closureData, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ AlgNumbers E G' hCastIntegral hGraded
  have gj := fun j => (((o.combineInputs s N n d a₀ b₀ E F).1 interp).1 (h j)).1
  choose T f hT' using fun j => o.hLocalModel N n d 0 0 E _ _ (isSmoothCanonical_of_zero_params (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, hExtra⟩ := hIgnoreExtra AlgNumbers E p τ closureData bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation AlgNumbers E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.latticeInput AlgNumbers E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → multiDegreeSupport s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((linearSubst4 (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, hConj, ring, hT, hδ, hDecomp, hGEq, hIsScalarSub, rowSchedule⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → multiDegreeSupport s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ closureData ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst hConj
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, hAdSumTriple⟩, hZilberPink⟩, hBothFinite⟩, hIntegralData⟩, t8⟩, t10⟩ := hT
  have hF' : IsMultihomogeneous d F₁ := fun α hα => interp.isMultihomogeneous_action (by
    rwa [← hDecomp, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' hEq8 using fun j => exists_gl_of_entries_and_inv_mem A (h j) (fun a b => hBothFinite (j, a, b)) fun a b => hIntegralData (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (linearSubst4 (h' j).val F₁) = linearSubst4 (h j).val F := fun j => by
    rw [((specializeParams4 s N A F₁).2.2.2.2.2.1 E _).1, hEq8, hDecomp]
  have hDimBound := hDim2 AlgNumbers E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (multiDegreeIndex s N d) (Fin q')
  obtain ⟨M, M0, hMatrixProp, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → multiDegreeSupport s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, hAdSumTriple (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, hZilberPink ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), IteratedDerivativeBound ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (coeffEval (linearSubst4 (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (linearSubst4 (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((linearSubst4 (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) hGEq
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, hDimBound (Fin w) u u' θ ϑ ν (components3 d F₁) G₁ P _ a B' hIsScalarSub hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) hGEq fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, hMatrixProp])
      exact ⟨w, a, 1, hDimBound (Fin w) u u' θ ϑ ν (components3 d F₁) G₁ P _ a B' hIsScalarSub hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := hGenericFiber AlgNumbers E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) hIsScalarSub hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((EnergyValuationBounds.map_representative o.components3 _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((linearSubst4 (h' j).val F₁).coeff β : A) : E) = (linearSubst4 (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have hWitness : ((coeffEval (linearSubst4 (h' j).val F₁) (e.φ t) : A) : E) = coeffEval (linearSubst4 (h j).val F) (e.φ t) :=
        em j ▸ (((specializeParams4 s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, hWitness, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, hPiSpec, hs⟩ := hPostcompose AlgNumbers E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (multiDegreeIndex s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (components3 d F₁) G₁ P M a b B hp hIsScalarSub rowSchedule fb ⟨none, M0, hQ none⟩
  have hOneCast : ∀ i, ((one2 τ₁ i : A) : E) = one2 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, hPiSpec, fun O hO => ⟨?_, fun j hjMem => ?_⟩⟩
  · obtain ⟨μ, u1, hGood25, hMulCond⟩ := hExtra O hO
    obtain ⟨R, hR, iR⟩ := exists_integral_left_inv_of_det_unit O (of fun b i => D μ b (z μ i) / z μ i) hGood25 hMulCond
    obtain ⟨hMem136, hSpec74⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => sum_prod_mul_mem_of_integral_left O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ hMem136 hSpec74 i I
      simp only [hMatrixProp, hOneCast] at this
      exact this
  · obtain ⟨u1, t, hGood25⟩ := (e.good E O _ (gj j).isMultihomogeneous_action).1 hjMem
    obtain ⟨α, v1, v2⟩ := hundred_le_lam O (fun a (β : multiDegreeSupport s N d) => δ a ((linearSubst4 (h j).val F).coeff β.1)) fun v hWitness =>
      eq_zero_of_sum_smul_derivation_coeff specializeParams4 bs inj (h j) v (all (gj j).isMultihomogeneous_action (fun x => ∑ a, v a * δ a x = 0) (by simp) hWitness)
    rw [hL] at v1 v2
    obtain ⟨hMem136, hSpec74⟩ := hQ (some (.inr (j, t, α))) O ⟨hGood25, fun β => ⟨u1 β,
      all (gj j).isMultihomogeneous_action (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ hMem136 hSpec74 i I
    simp only [M2, hOneCast] at this
    exact this

end ProjectiveVarieties2
