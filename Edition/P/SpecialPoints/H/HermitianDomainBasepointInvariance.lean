/- Reading edition
Uses a trace formula to prove constancy of complex dimension on a Hermitian domain and
transports forms, optimality and coordinate bounds between basepoints.
-/

import Mathlib
import P.SpecialPoints.A.AutomorphicReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U.CoordPolynomial
open PureShimura2 Matrix

section
variable {n : ℕ}

theorem rank_eq_neg_trace_sq_of_cube (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have hEMulA : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have hAMulNegA : A * -A = E := by rw [hE, mul_neg, ← sq]
  have hEIdempotent : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [hEMulA]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [hAMulNegA]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hEIdempotent]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have hTraceMulVecLin : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, hTraceMulVecLin, hE, Matrix.trace_neg]

variable (L : LieLattice2 n)

theorem continuous_neg_trace_ad_sq : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem hermitian_domain_eq_of_mem {J J' : Fin n → ℝ} (h : J' ∈ hermitianDomain2 L J) : hermitianDomain2 L J' = hermitianDomain2 L J :=
  (connectedComponentIn_eq h).symm

theorem complex_dimension_eq_of_mem {J J' : Fin n → ℝ} (h : J' ∈ hermitianDomain2 L J) : complexDimension2 L J' = complexDimension2 L J := by
  have hs : IsPreconnected (hermitianDomain2 L J) := isPreconnected_connectedComponentIn
  have hIndexJ : J ∈ hermitianDomain2 L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ hermitianDomain2 L J, ∀ b ∈ hermitianDomain2 L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (continuous_neg_trace_ad_sq L).continuousOn (s := hermitianDomain2 L J)
    have hNegTraceAdSqEqRank : ∀ p ∈ hermitianDomain2 L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (rank_eq_neg_trace_sq_of_cube _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [hNegTraceAdSqEqRank b hb, hNegTraceAdSqEqRank a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, hValueEq⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at hValueEq
    rw [hNegTraceAdSqEqRank p hp] at hValueEq
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold complexDimension2
  rw [le_antisymm (key J' h J hIndexJ) (key J hIndexJ J' h)]

end

section
variable {n : ℕ} (L : LieLattice2 n)

def IsDomainFrame (Db : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ Db ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def IsFormOnDomain (Db : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, IsDomainFrame L Db d J B} ∧
  (∀ J B, IsDomainFrame L Db d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, IsDomainFrame L Db d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, IsDomainFrame L Db d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix2 L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem is_form_iff_on_domain {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : Frame2 L J₀ → ℂ} :
    IsForm2 L J₀ Γ k f ↔ IsFormOnDomain L (hermitianDomain2 L J₀) (complexDimension2 L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def ClosedOnDomain (Db : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, IsFormOnDomain L Db d Γ k f) ∧
    W = {J ∈ Db | ∀ f ∈ T, ∀ B, IsDomainFrame L Db d J B → f B = 0}

theorem closed_iff_closed_on_domain {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    Closed2 L J₀ Γ W ↔ ClosedOnDomain L (hermitianDomain2 L J₀) (complexDimension2 L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (is_form_iff_on_domain L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (is_form_iff_on_domain L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : hermitianDomain2 L J' = hermitianDomain2 L J) (h2 : complexDimension2 L J' = complexDimension2 L J)
include h1 h2

theorem closed_eq_of_domain_eq : Closed2 L J' = Closed2 L J := by
  funext Γ W
  apply propext
  rw [closed_iff_closed_on_domain, closed_iff_closed_on_domain, h1, h2]

theorem subvariety_eq_of_domain_eq : Subvariety2 L J' = Subvariety2 L J := by
  funext Γ W
  unfold Subvariety2
  rw [closed_eq_of_domain_eq h1 h2]

theorem chains_eq_of_domain_eq : chains2 L J' = chains2 L J := by
  funext Γ W
  unfold chains2
  rw [subvariety_eq_of_domain_eq h1 h2]

theorem dimension_eq_of_domain_eq : PureShimura2.dim L J' = PureShimura2.dim L J := by
  funext Γ W
  unfold PureShimura2.dim
  rw [chains_eq_of_domain_eq h1 h2]

omit h2 in
theorem lie_domain_eq_of_domain_eq : domain2 L J' = domain2 L J := by
  funext U
  unfold domain2
  rw [h1]

omit h2 in
theorem special_set_eq_of_domain_eq : IsSpecialSet L J' = IsSpecialSet L J := by
  funext Γ S
  unfold IsSpecialSet
  rw [lie_domain_eq_of_domain_eq h1]

theorem defect_eq_of_domain_eq : sectionMassDefect L J' = sectionMassDefect L J := by
  funext Γ W
  unfold sectionMassDefect
  rw [special_set_eq_of_domain_eq h1, dimension_eq_of_domain_eq h1 h2]

theorem optimal_eq_of_domain_eq : Optimal2 L J' = Optimal2 L J := by
  funext Γ V W
  unfold Optimal2
  rw [subvariety_eq_of_domain_eq h1 h2, defect_eq_of_domain_eq h1 h2]

omit h2 in
theorem is_aut_eq_of_domain_eq : IsAut2 L J' = IsAut2 L J := by
  funext γ
  unfold IsAut2
  rw [h1]

end

section
variable {n : ℕ} (L : LieLattice2 n)
open MvPolynomial

def scaledThetaImage (Db : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsDomainFrame L Db d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def ThetaModelOnDomain (Db : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsFormOnDomain L Db d (lv M) k (θ i)) ∧
    ∀ j f, IsFormOnDomain L Db d (lv M) (k * j) f → ∀ x ∈ scaledThetaImage L Db d θ Db, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsDomainFrame L Db d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ scaledThetaImage L Db d θ Db ∧
  (∀ J ∈ Db, ∀ J' ∈ Db, scaledThetaImage L Db d θ {J} = scaledThetaImage L Db d θ {J'} → ∃ γ ∈ lv M, J' = act2 γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PureShimuraBounds2.SizeAtMost2 R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PureShimuraBounds2.SizeAtMost2 R P) ∧ scaledThetaImage L Db d θ Db =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem model_iff_model_on_domain {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → Frame2 L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    PureShimuraBounds2.ImportedModel L J₀ θ M R ζ ↔ ThetaModelOnDomain L (hermitianDomain2 L J₀) (complexDimension2 L J₀) (PureShimuraBounds2.level2 L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (is_form_iff_on_domain L).1 (c i), fun j f hf => e j f ((is_form_iff_on_domain L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (is_form_iff_on_domain L).2 (e i), fun j f hf => g j f ((is_form_iff_on_domain L).1 hf)⟩, p, q, s, t⟩⟩

def CutOutByThetaPolynomials (Db : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ Db | ∀ P ∈ 𝒢, ∀ x ∈ scaledThetaImage L Db d θ {J}, eval x P = 0}

def OptimalComponentBounds (Db : Set (Fin n → ℝ)) (d : ℕ) (OptimalWithin2 maximalPred : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (SpecialSet2 : Set (Fin n → ℝ) → Prop) (admissiblePred : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | OptimalWithin2 V W}.Finite ∧ ({W | OptimalWithin2 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, OptimalWithin2 V W → (∃ Z, CutOutByThetaPolynomials L Db d θ K ω Z ∧ maximalPred W Z) ∧
      ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S ∧ admissiblePred ω' S

def UniformBoundsOnDomain (Db : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (approxClosure : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (OptimalWithin2 maximalPred : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (SpecialSet2 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (admissiblePred : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, approxClosure Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), PureShimuraBounds2.FinitelyGeneratedOfDegree2 D K ∧ ζ ∈ K ∧ CutOutByThetaPolynomials L Db d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → PureShimuraBounds2.FinitelyGeneratedOfDegree2 D K → ζ ∈ K → CutOutByThetaPolynomials L Db d θ K δ V →
      OptimalComponentBounds L Db d (OptimalWithin2 Γ) (maximalPred Γ) (SpecialSet2 Γ) (admissiblePred Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem uniform_bounds_iff_on_domain {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → Frame2 L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    PureShimuraBounds2.UniformCoordinateBounds L J₀ θ M ζ C κ ↔ UniformBoundsOnDomain L (hermitianDomain2 L J₀) (complexDimension2 L J₀) (PureShimuraBounds2.level2 L J₀) (Closed2 L J₀) (Optimal2 L J₀)
      (PureShimuraBounds2.Comp2 L J₀) (IsSpecialSet L J₀) (PureShimuraBounds2.ComplexityAtMost2 L J₀) θ M ζ C κ := Iff.rfl

theorem transport_model_and_uniform_bounds {Db targetSet4 : Set (Fin n → ℝ)} {d d' : ℕ} {lv levels4 : ℕ → Subgroup (GL (Fin n) ℤ)}
    {approxClosure closurePred : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {OptimalWithin2 OptimalWithinTarget maximalPred IsMaximalWithin : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {SpecialSet2 isSpecial : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {admissiblePred IsAdmissible6 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : targetSet4 = Db) (e2 : d' = d) (e3 : levels4 = lv) (eventually_chart_bound : closurePred = approxClosure) (hProdLe20 : OptimalWithinTarget = OptimalWithin2) (hMaximalEq : IsMaximalWithin = maximalPred)
    (hSpecialEq : isSpecial = SpecialSet2) (hAdmissibleEq : IsAdmissible6 = admissiblePred) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : ThetaModelOnDomain L targetSet4 d' levels4 θ' M R ζ)
    (hb : UniformBoundsOnDomain L targetSet4 d' levels4 closurePred OptimalWithinTarget IsMaximalWithin isSpecial IsAdmissible6 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, ThetaModelOnDomain L Db d lv θ M R ζ ∧ UniformBoundsOnDomain L Db d lv approxClosure OptimalWithin2 maximalPred SpecialSet2 admissiblePred θ M ζ C κ := by
  subst e1 e2 e3 eventually_chart_bound hProdLe20 hMaximalEq hSpecialEq hAdmissibleEq
  exact ⟨θ', hm, hb⟩

def CutOutInWeightOnDomain (Db : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsFormOnDomain L Db d Γ k f) ∧
    V = {J ∈ Db | ∀ f ∈ T, ∀ B, IsDomainFrame L Db d J B → f B = 0}

theorem cut_out_in_weight_iff_on_domain {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    PureShimuraBounds2.CutOutInWeight2 L J₀ Γ δ V ↔ CutOutInWeightOnDomain L (hermitianDomain2 L J₀) (complexDimension2 L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (is_form_iff_on_domain L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (is_form_iff_on_domain L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : hermitianDomain2 L J' = hermitianDomain2 L J) (h2 : complexDimension2 L J' = complexDimension2 L J)
include h1 h2

theorem cut_out_in_weight_eq_of_domain_eq : PureShimuraBounds2.CutOutInWeight2 L J' = PureShimuraBounds2.CutOutInWeight2 L J := by
  funext Γ δ V
  apply propext
  rw [cut_out_in_weight_iff_on_domain, cut_out_in_weight_iff_on_domain, h1, h2]

theorem component_eq_of_domain_eq : PureShimuraBounds2.Comp2 L J' = PureShimuraBounds2.Comp2 L J := by
  funext Γ W Z
  unfold PureShimuraBounds2.Comp2
  rw [subvariety_eq_of_domain_eq h1 h2]

omit h2 in
theorem complexity_eq_of_domain_eq : PureShimuraBounds2.ComplexityAtMost2 L J' = PureShimuraBounds2.ComplexityAtMost2 L J := by
  funext Γ ω S
  unfold PureShimuraBounds2.ComplexityAtMost2
  rw [lie_domain_eq_of_domain_eq h1]

omit h2 in
theorem congruence_subgroup_eq_of_domain_eq : PureShimuraBounds2.level2 L J' = PureShimuraBounds2.level2 L J := by
  funext M
  unfold PureShimuraBounds2.level2
  rw [is_aut_eq_of_domain_eq h1]

end

theorem basepoint_invariance : transferAcrossDomain := by
  intro n L J hIndexJ J' hJ'
  have h1 := hermitian_domain_eq_of_mem L hJ'
  have h2 := complex_dimension_eq_of_mem L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold PureShimuraBounds2.Index2 at h ⊢
    rw [is_aut_eq_of_domain_eq h1]
    exact h
  · unfold PureShimuraBounds2.HasComponentBounds at h ⊢
    rw [closed_eq_of_domain_eq h1 h2, cut_out_in_weight_eq_of_domain_eq h1 h2, optimal_eq_of_domain_eq h1 h2, component_eq_of_domain_eq h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := transport_model_and_uniform_bounds L h1 h2 (congruence_subgroup_eq_of_domain_eq h1) (closed_eq_of_domain_eq h1 h2) (optimal_eq_of_domain_eq h1 h2)
      (component_eq_of_domain_eq h1 h2) (special_set_eq_of_domain_eq h1) (complexity_eq_of_domain_eq h1) θ' ((model_iff_model_on_domain L).1 hm) hb
    exact ⟨θ, (model_iff_model_on_domain L).2 a, b⟩

end PureShimuraBounds2.U.CoordPolynomial
