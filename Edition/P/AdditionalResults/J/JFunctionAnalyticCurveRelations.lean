/- Reading edition
Studies polynomial relations between j(z) and j(w) along nonconstant analytic curves in
the upper half plane, using countability, Möbius pullbacks of polynomials and Hecke-type
coset injectivity to force a modular relation.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.A.AnalyticUniformizationTheorem
import P.AdditionalResults.S.SectorCoverAssembly
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.J.JFunctionFoundationsAssembly
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.L.LatticeJInvariantProperties
import P.AdditionalResults.H.HeckeFixedPointFiniteness
import P.AdditionalResults.M.ModularRelationFieldInputs
import P.AdditionalResults.A.AnalyticContinuationClassFacts
import P.AdditionalResults.C.CurveSectionsAndParametrization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.JCurveRelations

open MvPolynomial

noncomputable section

theorem jFunction_eq4 {z : ℂ} (h : 0 < z.im) : ModularFiniteness.jComplex z = ModularUnlikelyIntersections.jComplex z := by
  rw [ModularFiniteness.jComplex, dif_pos h, ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper (show z ∈ ModularUnlikelyIntersections.upperHalf from h)]

theorem countable_preimage_of_nonconstant (hBase43 : ModularFiniteness.Z.countableZeros) {z : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hnc : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : ModularFiniteness.Z.OpenUnitInterval | z s ∈ C}.Countable := by
  have e : {s : ModularFiniteness.Z.OpenUnitInterval | z s ∈ C} =
      ⋃ c ∈ C, {s : ModularFiniteness.Z.OpenUnitInterval | (z - algebraMap ℂ (ModularFiniteness.Z.OpenUnitInterval → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => hBase43 _ ?_ ?_
  · exact ModularFiniteness.Z.EntrywiseAnalyticAt.sub_mem hzAnalytic2 (ModularFiniteness.Z.EntrywiseAnalyticAt.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem j_fiber_countable (a : ℂ) : {u : ℂ | u ∈ ModularUnlikelyIntersections.upperHalf ∧ ModularUnlikelyIntersections.jComplex u = a}.Countable := by
  have := ModularUnlikelyIntersections.C.Rho.countable_SL2Z
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ ModularUnlikelyIntersections.upperHalf ∧ ModularUnlikelyIntersections.jComplex u = a} with h | ⟨u0, hu0, hValueEq10⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, huCond⟩
    obtain ⟨γ, hγ⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper hu0, ← ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper hu, hValueEq10, huCond])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem countable_preimage_j_comp (hBase43 : ModularFiniteness.Z.countableZeros) {z : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : ModularFiniteness.Z.OpenUnitInterval | ModularUnlikelyIntersections.jComplex (z s) ∈ B}.Countable := by
  refine (countable_preimage_of_nonconstant hBase43 hzAnalytic2 hnc (hB.biUnion fun a _ => j_fiber_countable a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem param_space_not_countable : ¬ (Set.univ : Set ModularFiniteness.Z.OpenUnitInterval).Countable := by
  intro h
  have h1 : Countable ModularFiniteness.Z.OpenUnitInterval := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk ModularFiniteness.Z.OpenUnitInterval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem exists_uncountable_of_cover {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem differentiableAt_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem upperHalfPlane_infinite : ModularUnlikelyIntersections.upperHalf.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end ModularFiniteness.Z.JCurveRelations

namespace ModularFiniteness.Z.JCurveRelations

open MvPolynomial

noncomputable section

theorem aeval_eq_eval_fin {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem krullDim_quotient_principal_le_one2 (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6 := WithBot.coe_le_coe.mp h5
      simp at h6
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast h6
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem exists_curve_of_prime (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : ModularUnlikelyIntersections.AlgebraicCurveData 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := ModularUnlikelyIntersections.E.noetherian_points ℂ 2 (Ideal.span {f}) hp (krullDim_quotient_principal_le_one2 f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [ModularUnlikelyIntersections.AlgebraicCurveData.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [aeval_eq_eval_fin] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [aeval_eq_eval_fin, map_mul, hx, mul_zero]

theorem exists_prime_factor_uncountable (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : ModularFiniteness.Z.OpenUnitInterval → Fin 2 → ℂ)
    (hVanish39 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, hFsPrime, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set ModularFiniteness.Z.OpenUnitInterval) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact hVanish39 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := exists_uncountable_of_cover param_space_not_countable (Finset.countable_toSet _) _ hsub
  exact ⟨f, hFsPrime f (by simpa using hf), hfc⟩

def mobiusNumPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def mobiusDenPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def mobiusPullbackPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (mobiusNumPoly γ k ^ m k * mobiusDenPoly γ k ^ (H.degreeOf k - m k))

theorem eval_mobiusPullbackPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hWitness : ∀ k, v k ∈ ModularUnlikelyIntersections.upperHalf) :
    MvPolynomial.eval v (mobiusPullbackPoly γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (ModularUnlikelyIntersections.act2 γ v) H := by
  rw [MvPolynomial.eval_eq' (ModularUnlikelyIntersections.act2 γ v) H, Finset.mul_sum]
  simp only [mobiusPullbackPoly, mobiusNumPoly, mobiusDenPoly, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := ModularUnlikelyIntersections.I.AnalyticContinuationFacts.denom_ne_zero4 (γ k) (hWitness k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [ModularUnlikelyIntersections.act2, ModularUnlikelyIntersections.mobius_action]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem mobius_apply_inv_apply (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ ModularUnlikelyIntersections.upperHalf) :
    ModularUnlikelyIntersections.mobius_action γ (ModularUnlikelyIntersections.mobius_action γ⁻¹ t) = t := by
  have h1 := ModularUnlikelyIntersections.I.changeCoordinates_eq_smul γ⁻¹ ⟨t, ht⟩
  have h2 := ModularUnlikelyIntersections.I.changeCoordinates_eq_smul γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem mobiusPullbackPoly_ne_zero (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : mobiusPullbackPoly γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => ModularUnlikelyIntersections.upperHalf) (fun _ => upperHalfPlane_infinite) fun t ht => ?_
  have ht' : ∀ k, t k ∈ ModularUnlikelyIntersections.upperHalf := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => ModularUnlikelyIntersections.mobius_action (γ k)⁻¹ (t k)
  have hWitness : ∀ k, v k ∈ ModularUnlikelyIntersections.upperHalf := fun k => ModularUnlikelyIntersections.I.AnalyticContinuationFacts.changeCoordinates_mem_upper _ (ht' k)
  have hact : ModularUnlikelyIntersections.act2 γ v = t := funext fun k => mobius_apply_inv_apply (γ k) (ht' k)
  have e := eval_mobiusPullbackPoly γ H v hWitness
  rw [hQ, map_zero, hact] at e
  have hProdNeZero : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ModularUnlikelyIntersections.I.AnalyticContinuationFacts.denom_ne_zero4 (γ k) (hWitness k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left hProdNeZero)

end

end ModularFiniteness.Z.JCurveRelations

namespace ModularFiniteness.Z.JCurveRelations

open MvPolynomial

noncomputable section

abbrev ConjugationEstimates : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem isOpen_upperHalfPlane2 : IsOpen ModularUnlikelyIntersections.upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem exists_SL2Z_of_j_eq {a b : ℂ} (ha : a ∈ ModularUnlikelyIntersections.upperHalf) (hb : b ∈ ModularUnlikelyIntersections.upperHalf) (h : ModularUnlikelyIntersections.jComplex a = ModularUnlikelyIntersections.jComplex b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = ModularUnlikelyIntersections.mobius_action g b := by
  obtain ⟨γ, hγ⟩ := ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper hb, ← ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper ha, h])
  refine ⟨γ, ?_⟩
  rw [ModularUnlikelyIntersections.I.changeCoordinates_eq_smul γ ⟨b, hb⟩, ← hγ]

theorem posDetMobiusImage_of_SL2Z (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ ModularUnlikelyIntersections.upperHalf) :
    ModularUnlikelyIntersections.IsPosDetMobiusImage (γ : ConjugationEstimates) a (ModularUnlikelyIntersections.mobius_action γ a) := by
  have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_SL_smul γ ⟨a, ha⟩
  rwa [← ModularUnlikelyIntersections.I.changeCoordinates_eq_smul] at this

theorem coord_line_not_in_span_of_uncountable (hBase43 : ModularFiniteness.Z.countableZeros) {z w : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hwAnalytic2 : w ∈ ModularFiniteness.Z.EntrywiseAnalyticAt) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (hNonconstantZ : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') (hNonconstantW : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] f = 0 →
      ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (countable_preimage_j_comp hBase43 hzAnalytic2 hz hNonconstantZ (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (countable_preimage_j_comp hBase43 hwAnalytic2 hw hNonconstantW (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem exists_sector_piece_and_SL2_lift (hBase43 : ModularFiniteness.Z.countableZeros) {z w : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (hNonconstantZ : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : ModularUnlikelyIntersections.AlgebraicCurveData 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] f = 0}.Countable) :
    ∃ β : ModularUnlikelyIntersections.UpperHalfPlaneParametrization 2, ModularUnlikelyIntersections.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ ModularUnlikelyIntersections.R, ![z s, w s] = ModularUnlikelyIntersections.act2 γ (β.β u)}.Countable := by
  obtain ⟨𝓑, hBasis, hBasisAux, baseSet, hV0, hcov⟩ := ModularUnlikelyIntersections.P.finite_sector_cover_holds 2 C hS
  have := ModularUnlikelyIntersections.C.Rho.countable_SL2Z
  set A := {s | MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] f = 0} with hADef
  set preimageSet := {s : ModularFiniteness.Z.OpenUnitInterval | ModularUnlikelyIntersections.jComplex (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' baseSet} with hSetDef
  have hPreimageCountable : preimageSet.Countable := countable_preimage_j_comp hBase43 hzAnalytic2 hz hNonconstantZ ((hV0.image _).countable)
  have hA' : ¬ (A \ preimageSet).Countable := by
    intro h
    refine hA ((h.union hPreimageCountable).mono fun s hs => ?_)
    by_cases hb : s ∈ preimageSet
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    hBasis.countable.prod Set.countable_univ
  have hsub : A \ preimageSet ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ ModularUnlikelyIntersections.R, ![z s, w s] = ModularUnlikelyIntersections.act2 p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have hPairMem : ∀ k : Fin 2, ![z s, w s] k ∈ ModularUnlikelyIntersections.upperHalf := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = ModularUnlikelyIntersections.mobius_action g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply exists_SL2Z_of_j_eq (hPairMem k) (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β (ModularUnlikelyIntersections.fundStrip_subset_upper hu) k)
        fin_cases k
        · simpa [ModularUnlikelyIntersections.jMap] using e.symm
        · simpa [ModularUnlikelyIntersections.jMap] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := exists_uncountable_of_cover hA' hI _ hsub
  exact ⟨β, hBasisAux β hβ, γ, hc⟩

theorem uncountable_params_of_uncountable_times (hBase43 : ModularFiniteness.Z.countableZeros) {z w : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hNonconstantZ : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') (β : ModularUnlikelyIntersections.UpperHalfPlaneParametrization 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ ModularUnlikelyIntersections.R, ![z s, w s] = ModularUnlikelyIntersections.act2 γ (β.β u)}.Countable) :
    ¬ {u | u ∈ ModularUnlikelyIntersections.R ∧ ∃ s : ModularFiniteness.Z.OpenUnitInterval, ![z s, w s] = ModularUnlikelyIntersections.act2 γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => countable_preimage_of_nonconstant hBase43 hzAnalytic2 hNonconstantZ
    (Set.countable_singleton (ModularUnlikelyIntersections.mobius_action (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [ModularUnlikelyIntersections.act2] using this

theorem not_indep_of_uncountable_relation (β : ModularUnlikelyIntersections.UpperHalfPlaneParametrization 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (hUSub7 : U ⊆ ModularUnlikelyIntersections.R) (hEvalZero51 : ∀ u ∈ U, MvPolynomial.eval (ModularUnlikelyIntersections.act2 γ (β.β u)) H = 0) :
    ¬ ModularUnlikelyIntersections.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, MvPolynomial.eval (β.β u) (mobiusPullbackPoly γ H) = 0 := by
    refine ModularUnlikelyIntersections.I.AnalyticContinuationFacts.eq_zero_of_uncountable_zeros ?_ (hUSub7.trans ModularUnlikelyIntersections.fundStrip_subset_upper) hU ?_
    · intro u hu
      exact (differentiableAt_mvPolynomial_eval _ fun k => ModularUnlikelyIntersections.I.AnalyticContinuationFacts.branch_differentiableAt β hu k).differentiableWithinAt
    · intro u hu
      rw [eval_mobiusPullbackPoly γ H _ (fun k => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β (ModularUnlikelyIntersections.fundStrip_subset_upper (hUSub7 hu)) k),
        hEvalZero51 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (mobiusPullbackPoly γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact mobiusPullbackPoly_ne_zero γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def adjugateMatrix (g : ConjugationEstimates) : ConjugationEstimates := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem posDetMobiusImage_adjugate_symm {g : ConjugationEstimates} {a b : ℂ} (h : ModularUnlikelyIntersections.IsPosDetMobiusImage g a b) : ModularUnlikelyIntersections.IsPosDetMobiusImage (adjugateMatrix g) b a := by
  have hd : (adjugateMatrix g).det = g.det := by
    simp [adjugateMatrix, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [adjugateMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem exists_mobius_relation_of_not_indep (C : ModularUnlikelyIntersections.AlgebraicCurveData 2) (hS : ∀ k, k ∈ C.S) (β : ModularUnlikelyIntersections.UpperHalfPlaneParametrization 2) (hβ : ModularUnlikelyIntersections.Over β C)
    (hni : ¬ ModularUnlikelyIntersections.Indep β Finset.univ) :
    ∃ g : ConjugationEstimates, ∀ u ∈ ModularUnlikelyIntersections.upperHalf, ModularUnlikelyIntersections.IsPosDetMobiusImage g (β.β u 0) (β.β u 1) := by
  rcases ModularUnlikelyIntersections.I.analytic_uniformization3 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨adjugateMatrix g, fun u hu => posDetMobiusImage_adjugate_symm (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem mobius_relation_conj_SL2 (β : ModularUnlikelyIntersections.UpperHalfPlaneParametrization 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : ConjugationEstimates)
    (hg : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, ModularUnlikelyIntersections.IsPosDetMobiusImage g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ ModularUnlikelyIntersections.R)
    (he : ![a, b] = ModularUnlikelyIntersections.act2 γ (β.β u)) :
    ModularUnlikelyIntersections.IsPosDetMobiusImage ((γ 1 : ConjugationEstimates) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ConjugationEstimates))) a b := by
  have hu' := ModularUnlikelyIntersections.fundStrip_subset_upper hu
  have h0 := ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β hu' 0
  have hActionEq := ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β hu' 1
  have ha : a = ModularUnlikelyIntersections.mobius_action (γ 0) (β.β u 0) := by simpa [ModularUnlikelyIntersections.act2] using congrFun he 0
  have hb : b = ModularUnlikelyIntersections.mobius_action (γ 1) (β.β u 1) := by simpa [ModularUnlikelyIntersections.act2] using congrFun he 1
  have c1 : ModularUnlikelyIntersections.IsPosDetMobiusImage (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ConjugationEstimates) a (β.β u 0) := by
    have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_inv_smul (γ 0) ⟨β.β u 0, h0⟩
    rw [← ModularUnlikelyIntersections.I.changeCoordinates_eq_smul] at this
    rw [ha]; exact this
  have finiteness_branch_of_auxiliary_results : ModularUnlikelyIntersections.IsPosDetMobiusImage (γ 1 : ConjugationEstimates) (β.β u 1) b := by rw [hb]; exact posDetMobiusImage_of_SL2Z (γ 1) hActionEq
  exact ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul (ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul c1 (hg u hu')) finiteness_branch_of_auxiliary_results

theorem mobius_relation_of_uncountable (hBase43 : ModularFiniteness.Z.countableZeros) {z w : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hwAnalytic2 : w ∈ ModularFiniteness.Z.EntrywiseAnalyticAt) (g : ConjugationEstimates) (A : Set ModularFiniteness.Z.OpenUnitInterval) (hA : ¬ A.Countable)
    (hALe : ∀ s ∈ A, ModularUnlikelyIntersections.IsPosDetMobiusImage g (z s) (w s)) : ∀ s, ModularUnlikelyIntersections.IsPosDetMobiusImage g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : ModularFiniteness.Z.OpenUnitInterval → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ ModularFiniteness.Z.EntrywiseAnalyticAt := by
    have e : F = (algebraMap ℂ (ModularFiniteness.Z.OpenUnitInterval → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (ModularFiniteness.Z.OpenUnitInterval → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact ModularFiniteness.Z.EntrywiseAnalyticAt.sub_mem
      (ModularFiniteness.Z.EntrywiseAnalyticAt.add_mem (ModularFiniteness.Z.EntrywiseAnalyticAt.mul_mem (ModularFiniteness.Z.EntrywiseAnalyticAt.algebraMap_mem _) hzAnalytic2) (ModularFiniteness.Z.EntrywiseAnalyticAt.algebraMap_mem _))
      (ModularFiniteness.Z.EntrywiseAnalyticAt.mul_mem hwAnalytic2
        (ModularFiniteness.Z.EntrywiseAnalyticAt.add_mem (ModularFiniteness.Z.EntrywiseAnalyticAt.mul_mem (ModularFiniteness.Z.EntrywiseAnalyticAt.algebraMap_mem _) hzAnalytic2) (ModularFiniteness.Z.EntrywiseAnalyticAt.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra hNonzero
    exact hA ((hBase43 F hF hNonzero).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(hALe s hs).2, sub_self])
  intro s
  exact ⟨(hALe s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def mobiusApply (g : ConjugationEstimates) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem mobiusApply_eq_of_rel {g : ConjugationEstimates} {u x : ℂ} (hu : 0 < u.im) (h : ModularUnlikelyIntersections.IsPosDetMobiusImage g u x) : mobiusApply g u = x := by
  have hd := ModularUnlikelyIntersections.J.IsogenyArithmetic.denom_ne_zero4 hu h
  rw [mobiusApply, h.2, mul_div_assoc, div_self hd, mul_one]

theorem mobiusApply_im_pos {g : ConjugationEstimates} (hDetNe21 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (mobiusApply g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := ModularUnlikelyIntersections.J.IsogenyArithmetic.denom_ne_zero_of_det_ne_zero hu hDetNe21.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast hDetNe21
  have e : (mobiusApply g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [mobiusApply, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem mobiusApply_differentiableAt {g : ConjugationEstimates} (hDetNe21 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (mobiusApply g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := ModularUnlikelyIntersections.J.IsogenyArithmetic.denom_ne_zero_of_det_ne_zero hu hDetNe21.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end ModularFiniteness.Z.JCurveRelations

namespace ModularFiniteness.Z.JCurveRelations

open MvPolynomial

noncomputable section

theorem relation_holds_on_upper_half_plane (hBase43 : ModularFiniteness.Z.countableZeros) {z w : ModularFiniteness.Z.OpenUnitInterval → ℂ} (hzAnalytic2 : z ∈ ModularFiniteness.Z.EntrywiseAnalyticAt)
    (hz : ∀ s, 0 < (z s).im) (hNonconstantZ : ∃ s s' : ModularFiniteness.Z.OpenUnitInterval, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (hStepAux5 : ConjugationEstimates) (hDetNe21 : 0 < hStepAux5.det) (indexSet3 : Set ModularFiniteness.Z.OpenUnitInterval) (hANe4 : ¬ indexSet3.Countable)
    (hrel : ∀ s ∈ indexSet3, ModularUnlikelyIntersections.IsPosDetMobiusImage hStepAux5 (z s) (w s))
    (hVanish39 : ∀ s, MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] G = 0) :
    ∀ u ∈ ModularUnlikelyIntersections.upperHalf, MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex u, ModularUnlikelyIntersections.jComplex (mobiusApply hStepAux5 u)] G = 0 := by
  have hDomainAux := ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.1.1
  have hDiffAt : ∀ v ∈ ModularUnlikelyIntersections.upperHalf, DifferentiableAt ℂ ModularUnlikelyIntersections.jComplex v := fun v hWitness =>
    hDomainAux.differentiableAt (isOpen_upperHalfPlane2.mem_nhds hWitness)
  refine ModularUnlikelyIntersections.I.AnalyticContinuationFacts.eq_zero_of_uncountable_zeros (T := z '' indexSet3) ?_ ?_ ?_ ?_
  · intro u hu
    refine (differentiableAt_mvPolynomial_eval G (f := fun u => ![ModularUnlikelyIntersections.jComplex u, ModularUnlikelyIntersections.jComplex (mobiusApply hStepAux5 u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using hDiffAt u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (hDiffAt _ (mobiusApply_im_pos hDetNe21 hu)).comp u (mobiusApply_differentiableAt hDetNe21 hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply hANe4
    refine (hT.biUnion fun t _ => countable_preimage_of_nonconstant hBase43 hzAnalytic2 hNonconstantZ (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [mobiusApply_eq_of_rel (hz s) (hrel s hs)]
    exact hVanish39 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : ConjugationEstimates) (hp1 : ModularUnlikelyIntersections.J.IsPrimitiveMatrix g1)
    (hp2 : ModularUnlikelyIntersections.J.IsPrimitiveMatrix g2) (hasDerivAt_weighted_term : g1.det = N) (hDistLe5 : g2.det = N)
    (h : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, P (ModularUnlikelyIntersections.jComplex u) (ModularUnlikelyIntersections.jComplex (mobiusApply g1 u))) :
    ∀ τ ∈ ModularUnlikelyIntersections.upperHalf, P (ModularUnlikelyIntersections.jComplex τ) (ModularUnlikelyIntersections.jComplex (mobiusApply g2 τ)) := by
  intro τ hτ
  have hNPos19 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := ModularUnlikelyIntersections.J.smith_form_primitive_spec g1 hp1 (by rw [hasDerivAt_weighted_term]; exact hNPos19)
  obtain ⟨δ, δ', hg2⟩ := ModularUnlikelyIntersections.J.smith_form_primitive_spec g2 hp2 (by rw [hDistLe5]; exact hNPos19)
  rw [hasDerivAt_weighted_term] at hg1
  rw [hDistLe5] at hg2
  have hJ1 := ModularUnlikelyIntersections.J.complex_structure_of_siegel_point
  set v := ModularUnlikelyIntersections.mobius_action δ τ with hvDef
  have hWitness : v ∈ ModularUnlikelyIntersections.upperHalf := ModularUnlikelyIntersections.I.AnalyticContinuationFacts.changeCoordinates_mem_upper δ hτ
  set u := ModularUnlikelyIntersections.mobius_action γ⁻¹ v with hUDef5
  have hu : u ∈ ModularUnlikelyIntersections.upperHalf := ModularUnlikelyIntersections.I.AnalyticContinuationFacts.changeCoordinates_mem_upper _ hWitness
  have hNvMem : (N : ℂ) * v ∈ ModularUnlikelyIntersections.upperHalf := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) hWitness
  have e1 : mobiusApply g1 u = ModularUnlikelyIntersections.mobius_action γ' ((N : ℂ) * v) := by
    apply mobiusApply_eq_of_rel hu
    have c1 : ModularUnlikelyIntersections.IsPosDetMobiusImage (γ : ConjugationEstimates) u v := by
      have := posDetMobiusImage_of_SL2Z γ hu
      rwa [hUDef5, mobius_apply_inv_apply γ hWitness] at this
    have c2 := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_diag_mul N hN v
    have finiteness_branch_of_auxiliary_results := posDetMobiusImage_of_SL2Z γ' hNvMem
    have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul (ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul c1 c2) finiteness_branch_of_auxiliary_results
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : mobiusApply g2 τ = ModularUnlikelyIntersections.mobius_action δ' ((N : ℂ) * v) := by
    apply mobiusApply_eq_of_rel hτ
    have c1 : ModularUnlikelyIntersections.IsPosDetMobiusImage (δ : ConjugationEstimates) τ v := posDetMobiusImage_of_SL2Z δ hτ
    have c2 := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_diag_mul N hN v
    have finiteness_branch_of_auxiliary_results := posDetMobiusImage_of_SL2Z δ' hNvMem
    have := ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul (ModularUnlikelyIntersections.J.IsogenyArithmetic.mobiusRelated_mul c1 c2) finiteness_branch_of_auxiliary_results
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : ModularUnlikelyIntersections.jComplex u = ModularUnlikelyIntersections.jComplex τ := by
    rw [hUDef5, ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 γ⁻¹ hWitness, hvDef, ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 δ hτ]
  rw [e1, ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 γ' hNvMem, ju] at h0
  rw [e2, ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 δ' hNvMem]
  exact h0

theorem eq_zero_of_mul_add_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have hImEq := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hImEq
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp hImEq with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem hecke_translate_index_eq (p q r s : ℤ) (hDetNe21 : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have hNPos19 : (0 : ℤ) < N := by exact_mod_cast hN
  have hsEqP : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst hsEqP
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have hbLtN : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hqPos2 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst hqPos2
  rcases hs with h | h <;> subst h <;> omega

theorem hecke_translate_injective_of_not_CM {τ : ℂ} (hτ : 0 < τ.im) (hNotSpecial2 : ¬ ModularUnlikelyIntersections.IsCM2 (ModularUnlikelyIntersections.jComplex τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : ModularUnlikelyIntersections.jComplex ((τ + b) / N) = ModularUnlikelyIntersections.jComplex ((τ + b') / N)) : b = b' := by
  have hNNeZero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ ModularUnlikelyIntersections.upperHalf := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ hNPos
  obtain ⟨δ, hδ⟩ := exists_SL2Z_of_j_eq (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with htDef2
  set t' := (τ + b') / N with htDef3
  set p : ℤ := (δ : ConjugationEstimates) 0 0
  set q : ℤ := (δ : ConjugationEstimates) 0 1
  set r : ℤ := (δ : ConjugationEstimates) 1 0
  set s : ℤ := (δ : ConjugationEstimates) 1 1
  have hDetNe21 : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := ModularUnlikelyIntersections.I.AnalyticContinuationFacts.denom_ne_zero4 δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [htDef2]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [htDef3]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have hCoeffEq : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := eq_zero_of_mul_add_eq_zero hτ _ _ hCoeffEq
    exact hecke_translate_index_eq p q r s hDetNe21 N b b' hN hb hb' hr h1 h0
  · exfalso
    apply hNotSpecial2
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact ModularUnlikelyIntersections.J.IsogenyArithmetic.jComplex_eq_j_of_upper hτ

def specializeFirstVar (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem eval_specializeFirstVar (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (specializeFirstVar G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [specializeFirstVar]
  | add p q hp hq => simp only [specializeFirstVar, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [specializeFirstVar, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem natDegree_specializeFirstVar_le (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (specializeFirstVar G x).natDegree ≤ G.degreeOf 1 := by
  rw [specializeFirstVar, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem finite_vanishing_slices (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | specializeFirstVar G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | specializeFirstVar G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v hWitness
    have h0 := hWitness 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← eval_specializeFirstVar, h0]
    simp

end

end ModularFiniteness.Z.JCurveRelations

namespace ModularFiniteness.Z

open MvPolynomial ModularFiniteness.Z.JCurveRelations

theorem modular_relation_of_countable_zeros (hBase43 : countableZeros) : HeightSizeComparisons := by
  intro z w hzAnalytic2 hwAnalytic2 hz hw hNonconstantZ hNonconstantW H G hH hG hGAux hVanish39
  have hEvalGZero2 : ∀ s, MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s), ModularUnlikelyIntersections.jComplex (w s)] G = 0 := fun s => by
    rw [← jFunction_eq4 (hz s), ← jFunction_eq4 (hw s)]; exact hVanish39 s
  obtain ⟨f, hfp, hfA⟩ := exists_prime_factor_uncountable G hG _ hEvalGZero2
  obtain ⟨C, hV, hS⟩ := exists_curve_of_prime f hfp
  have hMemS : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (coord_line_not_in_span_of_uncountable hBase43 hzAnalytic2 hwAnalytic2 hz hw hNonconstantZ hNonconstantW f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := exists_sector_piece_and_SL2_lift hBase43 hzAnalytic2 hz hw hNonconstantZ f C ⟨0, hMemS 0⟩ hV hfA
  have hU := uncountable_params_of_uncountable_times hBase43 hzAnalytic2 hNonconstantZ β γ hA'
  have hEvalZero51 : ∀ u ∈ {u | u ∈ ModularUnlikelyIntersections.R ∧ ∃ s : OpenUnitInterval, ![z s, w s] = ModularUnlikelyIntersections.act2 γ (β.β u)},
      MvPolynomial.eval (ModularUnlikelyIntersections.act2 γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact hGAux s
  have hni := not_indep_of_uncountable_relation β γ H hH _ hU (fun u hu => hu.1) hEvalZero51
  obtain ⟨g, hg⟩ := exists_mobius_relation_of_not_indep C hMemS β hβ hni
  have hOrbitSet : ∀ s ∈ {s | ∃ u ∈ ModularUnlikelyIntersections.R, ![z s, w s] = ModularUnlikelyIntersections.act2 γ (β.β u)},
      ModularUnlikelyIntersections.IsPosDetMobiusImage ((γ 1 : ConjugationEstimates) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ConjugationEstimates)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact mobius_relation_conj_SL2 β γ g hg hu he
  have hRelation := mobius_relation_of_uncountable hBase43 hzAnalytic2 hwAnalytic2 _ _ hA' hOrbitSet
  set g' : ConjugationEstimates := (γ 1 : ConjugationEstimates) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ConjugationEstimates))
  set N : ℕ := (g'.det / (ModularUnlikelyIntersections.J.continuous_level_four_map g' : ℤ) ^ 2).toNat
  have hModularRel : ∀ s, ModularUnlikelyIntersections.IsModularRelated N (ModularUnlikelyIntersections.jComplex (z s)) (ModularUnlikelyIntersections.jComplex (w s)) := fun s =>
    ModularUnlikelyIntersections.J.isogeny_mobius_correspondence_spec.1 g' (z s) (w s) (hz s) (hRelation s)
  have hex : ∀ s, ∃ hStepAux5 : ConjugationEstimates, ModularUnlikelyIntersections.J.IsPrimitiveMatrix hStepAux5 ∧ hStepAux5.det = N ∧ ModularUnlikelyIntersections.IsPosDetMobiusImage hStepAux5 (z s) (w s) := fun s =>
    ModularUnlikelyIntersections.J.isogeny_mobius_correspondence_spec.2 N (z s) (w s) (hz s) (hw s) (hModularRel s)
  have hcM : Countable ConjugationEstimates := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨hStepAux5, -, hg0⟩ := exists_uncountable_of_cover param_space_not_countable Set.countable_univ
    (fun hStepAux5 : ConjugationEstimates => {s | ModularUnlikelyIntersections.J.IsPrimitiveMatrix hStepAux5 ∧ hStepAux5.det = N ∧ ModularUnlikelyIntersections.IsPosDetMobiusImage hStepAux5 (z s) (w s)})
    (fun s _ => by
      obtain ⟨hStepAux5, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨hStepAux5, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | ModularUnlikelyIntersections.J.IsPrimitiveMatrix hStepAux5 ∧ hStepAux5.det = N ∧ ModularUnlikelyIntersections.IsPosDetMobiusImage hStepAux5 (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := ModularUnlikelyIntersections.J.IsogenyArithmetic.pos_level_of_isogeny_related (hModularRel s1)
  have hDetPos : 0 < hStepAux5.det := by rw [hs1.2.1]; exact_mod_cast hN
  have hCountableAux := relation_holds_on_upper_half_plane hBase43 hzAnalytic2 hz hNonconstantZ G hStepAux5 hDetPos _ hg0 (fun s hs => hs.2.2) hEvalGZero2
  have hBadCountable : {s : OpenUnitInterval | ModularUnlikelyIntersections.jComplex (z s) ∈ {x | specializeFirstVar G x = 0} ∪ {x | ModularUnlikelyIntersections.IsCM2 x}}.Countable :=
    countable_preimage_j_comp hBase43 hzAnalytic2 hz hNonconstantZ
      ((finite_vanishing_slices G hG).countable.union ModularUnlikelyIntersections.C.HeckeFixedPoints.cm_points_countable)
  obtain ⟨s0, hs0⟩ : ∃ s0 : OpenUnitInterval, s0 ∉ {s : OpenUnitInterval | ModularUnlikelyIntersections.jComplex (z s) ∈ {x | specializeFirstVar G x = 0} ∪ {x | ModularUnlikelyIntersections.IsCM2 x}} := by
    by_contra hNonzero
    push Not at hNonzero
    exact param_space_not_countable (hBadCountable.mono fun s _ => hNonzero s)
  have hqPos2 : specializeFirstVar G (ModularUnlikelyIntersections.jComplex (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have hNotSpecial2 : ¬ ModularUnlikelyIntersections.IsCM2 (ModularUnlikelyIntersections.jComplex (z s0)) := fun h => hs0 (Or.inr h)
  have hEvalZero : ∀ b < N, MvPolynomial.eval ![ModularUnlikelyIntersections.jComplex (z s0), ModularUnlikelyIntersections.jComplex ((z s0 + b) / N)] G = 0 := by
    intro b _
    let upperMatrix : ConjugationEstimates := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : ModularUnlikelyIntersections.J.IsPrimitiveMatrix upperMatrix := fun d hd => isUnit_of_dvd_one (by simpa [upperMatrix] using hd 0 0)
    have hDetEqN : upperMatrix.det = N := by simp [upperMatrix, Matrix.det_fin_two]
    have hActionEq2 : mobiusApply upperMatrix (z s0) = (z s0 + b) / N := by simp [mobiusApply, upperMatrix]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN hStepAux5 upperMatrix hs1.1 hMp hs1.2.1 hDetEqN
      hCountableAux (z s0) (hz s0)
    rwa [hActionEq2] at this
  have hinj : Set.InjOn (fun b : ℕ => ModularUnlikelyIntersections.jComplex ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => hecke_translate_injective_of_not_CM (hz s0) hNotSpecial2 hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => ModularUnlikelyIntersections.jComplex ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => ModularUnlikelyIntersections.jComplex ((z s0 + b) / N)).val ⊆
      (specializeFirstVar G (ModularUnlikelyIntersections.jComplex (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots hqPos2).mpr (by
      rw [Polynomial.IsRoot, eval_specializeFirstVar]; exact hEvalZero b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := natDegree_specializeFirstVar_le G _
  · rw [jFunction_eq4 (hz s), jFunction_eq4 (hw s)]
    exact hModularRel s

end ModularFiniteness.Z
