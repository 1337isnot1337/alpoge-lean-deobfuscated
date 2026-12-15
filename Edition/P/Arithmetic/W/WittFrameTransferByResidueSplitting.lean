/- Reading edition
Combines weighted evaluation bounds with distinct residue splitting to obtain the Witt
frame transfer, using compatibility of evaluation with variable renaming.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Core

theorem eval_comp_rename_primary {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (evalParameters c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = evalParameters c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem coeff_zero_ne_zero_of_is_unit4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem isUnit_coeff_zero_of_isUnit {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem eval_X_inr {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    evalParameters c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem witt_frame_transfer_of_splitting : wittFrameTransferFromSplitting := by
  intro exists_offset2 hDistinctResidueSplitting δ n
  obtain ⟨combinedOffset, hMemA⟩ := exists_offset2 δ n
  refine ⟨combinedOffset, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 kappa k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW hZBound hSmooth hLocalCondition3 hR1 hSqBound hEvalEq6 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (to_combined_input (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ to_combined_input
  have hcomp : (evalParameters c x).comp up = evalParameters c x' := eval_comp_rename_primary c x to_combined_input
  have hPolyBound4 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (evalParameters c x) t = evalConstraintExpr c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have hCAux5 : (universalFrameScheme 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hSubstMap : ∀ i, (universalFrameScheme 𝒜 δ f).hMemSet i = (𝒜.hMemSet (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hRateEq : ∀ i, (universalFrameScheme 𝒜 δ f).exceptionRateNNReal i = (𝒜.exceptionRateNNReal (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCenterMap2 : ∀ i, (universalFrameScheme 𝒜 δ f).traceOrthogonalCenter i = (𝒜.traceOrthogonalCenter (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCLe12 : ∀ j, (universalFrameScheme 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have hBeMap : (universalFrameScheme 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hCoeff2 : evalParameters c x (universalFrameScheme 𝒜 δ f).D = evalParameters c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hBetaEval : evalParameters c x (universalFrameScheme 𝒜 δ f).β = x (auxiliaryVariable f (.inr (.inr 1))) := eval_X_inr c x _
  have hunit : IsUnit (evalParameters c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hEst, hSmoothAux2, hSmoothData, hSmoothConclusion⟩ := (hSmooth (WittVector p Ω) (evalParameters c x)).1 hunit
  have hDNondeg : IsUnit (evalParameters c x' 𝒜.D) := hCoeff2 ▸ hEst
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := hDistinctResidueSplitting p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hWMonic3 : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).Monic := by
    rw [hCAux5]
    exact (𝒜.monic.1.map up).map _
  have hMappedMonic : ∀ i, (((universalFrameScheme 𝒜 δ f).hMemSet i).map (evalParameters c x)).Monic := by
    intro i
    rw [hSubstMap]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hThetaAux21⟩ := roots _ hWMonic3 hSmoothData
  choose ρ hρ hRhoIntegrable using fun i => roots _ (hMappedMonic i) (hSmoothConclusion i)
  have hDegreeBound6 : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree = 𝒜.W.natDegree := by
    rw [hCAux5, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hNatDegree6 : ∀ i, (((universalFrameScheme 𝒜 δ f).hMemSet i).map (evalParameters c x)).natDegree = (𝒜.hMemSet (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hSubstMap, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree) := ⟨⟨0, by rw [hDegreeBound6]; exact hW⟩⟩
  have hTheta9 : ∀ a, evalConstraintExpr c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, hCAux5, hPolyBound4] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((universalFrameScheme 𝒜 δ f).exceptionRateNNReal i).eval₂ (evalParameters c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((universalFrameScheme 𝒜 δ f).hMemSet i).map (evalParameters c x)).eval (((universalFrameScheme 𝒜 δ f).exceptionRateNNReal i).eval₂ (evalParameters c x) (Θ a)) = 0 := by
      rw [eval_map, hSubstMap, hRateEq, hPolyBound4, hPolyBound4]
      exact (hLocalCondition3 (WittVector p Ω) x' (Θ a) hDNondeg (hTheta9 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (universalFrameScheme 𝒜 δ f).SplittingData (evalParameters c x) (Fin ((universalFrameScheme 𝒜 δ f).W.map (evalParameters c x)).natDegree)
      (fun i => Fin (((universalFrameScheme 𝒜 δ f).hMemSet i).map (evalParameters c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hThetaAux21, hRhoIntegrable⟩, exists_iterated_contraction := ⟨hΘ, hρ⟩, exceptionRateNNReal := hs }
  obtain ⟨T, r', hAdmissible3, hValid, hr', hrange⟩ := ((hSmooth (WittVector p Ω) (evalParameters c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hTsAux, hTPowLeBeta, hSpecialization, hTPowA⟩ := hAdmissible3
  have hrSq : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have hForms : T.forms2 ⊆ Set.range r := by
    rw [← hrSq, hrange]
  have hValNeZero2 : T.vp.coeff 0 ≠ 0 := by
    rw [hTsAux]
    exact coeff_zero_ne_zero_of_is_unit4 hSmoothAux2
  have hcard : ∀ i, Fintype.card (Fin (((universalFrameScheme 𝒜 δ f).hMemSet i).map (evalParameters c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hNatDegree6]
    exact hZBound i
  have hMainBound : ∀ a, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hEvalEq6 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnit_coeff_zero_of_isUnit hDNondeg) (fun j _ => by rw [hTheta9 a]) ?_ ?_ ?_
    · intro j
      have h := (hTPowA a).2.2 j
      rw [hCoeff2, hCLe12, hPolyBound4] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : evalParameters c x' 𝒜.D * T.z i (T.s i a) =
          evalConstraintExpr c x' (evalConstraintExpr c x' (Θ a) (𝒜.exceptionRateNNReal (f.getD 𝒜.inf) i)) (𝒜.traceOrthogonalCenter (f.getD 𝒜.inf) i) := by
        have h := (hSpecialization i (T.s i a)).2.2
        rw [hCoeff2] at h
        rw [h, hTs]
        show ((universalFrameScheme 𝒜 δ f).traceOrthogonalCenter i).eval₂ (evalParameters c x) (ρ i (s i a)) = _
        rw [← hs i a, hCenterMap2, hRateEq, hPolyBound4, hPolyBound4]
      exact fun j _ => by rw [e]
    · have h := (hTPowA a).2.1
      rw [hCoeff2, hBeMap, hPolyBound4] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hMemA p (PrimeCoordinates.PrimeFieldClosure p) Ω kappa k η ζ _ (Fin M) _ T r
    (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀) R hn hcard hValid hValNeZero2 hForms hR1 hSqBound hMainBound
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hTPowLeBeta, hBetaEval]
  rfl

end ArithmeticCore.UniformSelection.Loc
