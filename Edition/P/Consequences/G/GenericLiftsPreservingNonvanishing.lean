/- Reading edition
Constructs a bounded lift of a chart point satisfying polynomial equations, preserving
polynomial specialisation and nonvanishing of bounded integer polynomials involving the
distinguished parameter.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem exists_algebra_map_eq_of_int_poly_root {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have hcAlg : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (hcAlg.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNe, hHBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNe ?_, hHBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem exists_bounded_chart_lift {G G' : ℕ → ℕ} (hG : Good G) (hGenericLift : BoundedGenericLift G G') (S : ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hSized3 : ∀ i, Sized2 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.InChart2 o x) (hExistsNe4 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.InChart2 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, AlgOfSize2 m (fun t : T => ξ t) (ξ l)) ∧
      SpecializesPolynomialRelations S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hRhoSized : ∀ i, Sized2 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have hRankLe : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, hMuDeg, hMuRel⟩ := hD.2.1
  have hSelfLeG : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let projPoint : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, hOmegaAlg, W, T, hgm, hWSpec, hspec, hbasis, hsize, hWExtra⟩ :=
    hGenericLift g₀ (Option (Fin (S.r + 1))) S.E projPoint (by simp; omega)
  letI algKOmega2 : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le hSelfLeG 49 (G m))
  have hVanish : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval projPoint h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun hNonzero => hWExtra h hh hNonzero hx
  have hGLeIter : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le hSelfLeG 50 m)
  have hWNone : W none = algebraMap S.k Ω θ := by
    have hMuRoot : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := hVanish (rename (fun _ => none) μ) ((hMuDeg.rename _).mono hGLeIter) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [hMuRel, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := exists_algebra_map_eq_of_int_poly_root (E := S.E) hμ0 hMuRoot
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have hWEq : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact hWNone.symm
    · rfl
  have hZeroTransfer : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, Sized2 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval projPoint q = 0 := by
      rw [GeneratedCotangent2.aeval_eq_aeval_specialise θ q projPoint rfl, hqp]
      exact hp
    have h := hVanish q (hq.mono hGLeIter) hx0
    rwa [GeneratedCotangent2.aeval_eq_aeval_specialise θ q W hWNone, hqp] at h
  have hXiOne : ξ o = 1 := by
    have h := hVanish (X (some o) - 1) (((bounded_X _).sub2 (bounded_one 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [hWNone, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hTrBasis : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have hXiSpec : S.ω.InChart2 o ξ := ⟨hx.1, hXiOne, fun i => hZeroTransfer _ (hRhoSized i) (hx.2.2 i)⟩
  have hSigmaZero : ∀ i, aeval ξ (σ i) = 0 := fun i => hZeroTransfer _ (hSized3 i) (hExistsNe4 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have hAlgOfSize : ∀ l, AlgOfSize2 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact alg_of_size_comp_equiv e (hsize (some l))
  have hSpecial : SpecializesPolynomialRelations S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hBoundedEval4 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval projPoint h ≠ 0 := by
    intro h hb hNonzero
    rw [hWEq] at hNonzero
    exact hWExtra h hb hNonzero
  exact ⟨m, Ω, instF, instC, algKOmega2, hOmegaAlg, instT, ξ, T₀, hgm, hWSpec, hXiSpec, hSigmaZero, hTrBasis, hAlgOfSize, hSpecial, hBoundedEval4⟩

end ArithmeticResults.LogCotangent2.CosetListReduction
