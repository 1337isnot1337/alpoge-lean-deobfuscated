/- Reading edition
Shows that reconstruction from coefficients commutes with ring maps and uses elimination
to characterize good reduction by coefficient integrality and finitely many polynomial
unit tests.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.V.ValuationCoefficientsAndHeightConversion
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces2

namespace ProjectiveVarieties2
namespace CoefficientSpecialization
open SmoothHypersurfaces2.ValuationCoefficientBounds

theorem nf {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s N d → A) : map f (ofCoeffs2 x) = ofCoeffs2 fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] multiDegreeSupport ofCoeffs2 linearSubst4

theorem size_mono41 {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : Size2 A t) : Size2 B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem not_prop_of_specialization (specializeParams4 : ActionLaws) {s N n d a b : ℕ} {θ : MultiplicationOperatorModel N (multiDegreeIndex s N d)} (𝒞 : NiceFormFamily s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : multiDegreeSupport s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (hNotSpecial4 : ¬ 𝒞.P K (ofCoeffs2 x)) :
    ∃ u : MvPolynomial (multiDegreeSupport s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : multiDegreeSupport s N d → F),
      (∀ P : MvPolynomial (multiDegreeSupport s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (ofCoeffs2 y) := by
  let f : MvPolynomial (multiDegreeSupport s N d) ℚ →+* K := (aeval x : MvPolynomial (multiDegreeSupport s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.exists_generic_point4 (MvPolynomial (multiDegreeSupport s N d) ℚ ⧸ RingHom.ker f) K (ofCoeffs2 fun α => Ideal.Quotient.mk _ (X α))
    ((specializeParams4 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ hChar y h ne p => hNotSpecial4 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (multiDegreeSupport s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne hChar (by
    rw [nf]
    exact (congrArg (fun t => 𝒞.P F (ofCoeffs2 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [nf] at r
  exact (congrArg (fun t => 𝒞.P K (ofCoeffs2 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (specializeParams4 : ActionLaws) (hElim5 : EliminationExists) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (multiDegreeSupport s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : multiDegreeSupport s N d → F),
      (GoodReduction3 c d O (ofCoeffs2 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := hElim5 s N c d
  refine ⟨e.t, fun l => coeffEval (ofCoeffs2 (X : multiDegreeSupport s N d → MvPolynomial (multiDegreeSupport s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, hm1Spec⟩ := (specializeParams4 s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (ofCoeffs2 y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← hm1Spec α]
      exact h _
    · by_cases m : β ∈ multiDegreeSupport s N d
      · have e := hm1Spec ⟨β, m⟩
        rw [show (ofCoeffs2 y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, coeffEval (ofCoeffs2 y) (e.φ l) = aeval y (coeffEval (ofCoeffs2 (X : multiDegreeSupport s N d → MvPolynomial (multiDegreeSupport s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (multiDegreeSupport s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (multiDegreeSupport s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((specializeParams4 s N _ (ofCoeffs2 (X : multiDegreeSupport s N d → MvPolynomial (multiDegreeSupport s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [nf, e'] at h
    rw [h, hf]
  rw [e.good F O (ofCoeffs2 y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end CoefficientSpecialization
open CoefficientSpecialization SmoothHypersurfaces2.ValuationCoefficientBounds

theorem geometric_point_of_frames : FormLaws → EliminationExists → UniformFrameExistence → SmoothHypersurfaces2.LogFrameSpecializationHeightBound → SmoothHypersurfaces2.SizeHeightComparison → TransformedCoefficientSizeTransfer → GenericToUniformConstant → UniformBoundStatement4 := by
  intro setupData hElim5 fb auxInput sh sp st s N n d a b c₀ θ 𝒞 isFormulaMemSet r
  have specializeParams4 := setupData.linearSubst4
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, hElim⟩ := elim specializeParams4 hElim5 s N (N - (n + 1)) d
  have hTopVal : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_eq_one_iff_unit.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (multiDegreeSupport s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (ofCoeffs2 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → GoodReduction3 (N - (n + 1)) d O (ofCoeffs2 y)) → BoundedSizeAfterExtension c M (ofCoeffs2 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => size_mono41 (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases hBasis21 : 𝒞.P K (ofCoeffs2 x)
    swap
    · obtain ⟨u, u0, h⟩ := not_prop_of_specialization specializeParams4 𝒞 x top hBasis21
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((hElim F ⊤ y).1 (go ⊤ (hTopVal (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (valuation_eq_one_iff_unit.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_eq_one_iff_unit]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, mem_hom_iff_intertwines o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, hGen, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 isFormulaMemSet ℚ K (ofCoeffs2 x) _ hBasis21 ((Set.toFinite _).image _) fun T u O o v => ⟨ofCoeffs2 x, 1,
      (hElim K O x).2 ((tt O o).1 ⟨T, u, v⟩), (specializeParams4 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := auxInput K _ q p m x ψ τ f top z ind hGen fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, hcPos, h3⟩ := discriminant_estimates_le_bound a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, hHeight⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => size_mono41 (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (hElim F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans hcPos, fun α => size_mono41 hHeight (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : multiDegreeSupport s N d → K, ofCoeffs2 y = F := ⟨_, ((specializeParams4 s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties2
