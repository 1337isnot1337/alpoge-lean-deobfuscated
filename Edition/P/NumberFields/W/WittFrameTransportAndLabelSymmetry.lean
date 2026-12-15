/- Reading edition
Defines frame combination laws and transport reductions, then proves label symmetry for
the identity, products, congruent matrices and integral transvections.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def FrameWeightAdditivity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a b,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def FrameWeightHomogeneity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p))
    (t : ℝ≥0) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (t • a) = t • ξ Z w a

def FrameGramFormula (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a b, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    pairing2 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y

def FrameRowRestriction (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) (i : τ ↪ σ) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def GaussianLimits (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → MatchedGenerated (ξ Z w a)

def FrameUnitRowInvariance (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (u : σ → ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def IsInvariantUnderAdmissibleRowAddition (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a (α γ : σ) (i : ℕ) (χ : ResidueClosureWittVectors p), α ≠ γ → Uniform2 (fun ω α => Z α ω) →
        IsFrame2 w →
    (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : ResidueClosureWittVectors p) ^ i * χ) • w γ)) a = ξ Z w a

def SingleRowDistanceBound (ξ : WittFrameCombination W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → SampleDomain → ZMod (p ^ n))
      (v : Matrix Unit A (ResidueClosureWittVectors p)) (j : Fin n),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → IsFrame2 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)

def teichmullerPairRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : PrimeCoordinates.PrimeFieldClosure p) :
    Matrix Unit (A ⊕ B) (ResidueClosureWittVectors p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t else 0

def HasLabelSymmetry (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (ResidueClosureWittVectors p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → SampleDomain → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (ResidueClosureWittVectors p)) (a : ∀ i, τ i × Fin n → ℝ≥0), Uniform2 (fun ω α => Z α ω) →
        (∀ i, IsFrame2 (L i)) →
    ∃ E : B → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ),
        (∀ y, mapFilt hΦ (mapFilt hΨ y) = y) ∧ ∀ i,
            ControlledApprox (mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def LabelSymmetryMonoidLaws : Prop := ForAllAdmissibleFrameData fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  HasLabelSymmetry ξ (1 : Matrix B B (ResidueClosureWittVectors _)) ∧ ∀ g h : Matrix B B (ResidueClosureWittVectors _), HasLabelSymmetry ξ g → HasLabelSymmetry ξ h →
      HasLabelSymmetry ξ (g * h)

def LabelSymmetryCongruence : Prop := ForAllAdmissibleFrameData fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (ResidueClosureWittVectors p)), (∀ a b, (p : ResidueClosureWittVectors p) ^ n ∣ g a b - h a b) → HasLabelSymmetry ξ g → HasLabelSymmetry ξ h

def IntegralTransvectionSymmetry : Prop := ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → HasLabelSymmetry ξ (Matrix.transvection a b (c : ResidueClosureWittVectors p))

def TeichmullerDiagonalSymmetry : Prop := ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ), HasLabelSymmetry ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))))

def FrameTransportOfDetOneSymmetry : Prop := WittFrameCompletion → ForAllAdmissibleFrameData fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (ResidueClosureWittVectors p)), g.det = 1 → HasLabelSymmetry ξ g) →
      frameTransport ξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def FrameLinearityOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ

def FrameGramOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ κ => frameTransport ξ → FrameGramFormula ξ κ

def RowRestrictionOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → FrameRowRestriction ξ

def GaussianLimitsOfFrameTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → GaussianLimits ξ

def LeftInvarianceOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (ResidueClosureWittVectors p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)),
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z (M * w) a = ξ Z w a

def TeichmullerDiagonalOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a
      (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ),
    Uniform2 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)) a = ζ E a

def PrincipalUnitDiagonalOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → ResidueClosureWittVectors p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : ResidueClosureWittVectors p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def UnitRowInvarianceOfDiagonalLaws : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport → TeichmullerDiagonalOfTransport → PrincipalUnitDiagonalOfTransport →
  ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ → FrameUnitRowInvariance ξ

def ShearBaseOfUnitInvariance : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
    FrameUnitRowInvariance ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ResidueClosureWittVectors p), α ≠ γ →
    Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α (Pi.single α (1 : ResidueClosureWittVectors p) + ((p : ResidueClosureWittVectors p) ^ i * χ) •
        (Pi.single γ (1 : ResidueClosureWittVectors p) : σ → ResidueClosureWittVectors p))) a = ζ E a

def AdmissibleRowAdditionInvariance : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport → ShearBaseOfUnitInvariance → ForAllAdmissibleFrameData fun _ ξ _ =>
    frameTransport ξ → FrameUnitRowInvariance ξ →
  IsInvariantUnderAdmissibleRowAddition ξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem frame_transport_of_symmetry_inputs (mul : LabelSymmetryMonoidLaws) (congr : LabelSymmetryCongruence) (totalVariationDistance : IntegralTransvectionSymmetry)
    (sc : TeichmullerDiagonalSymmetry)
    (fin : FrameTransportOfDetOneSymmetry) : FrameTransportOfGenerationAndCompletion := by
  intro ctx frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (ctx p n B (fun g => HasLabelSymmetry ξ g) (fun a b c hab => totalVariationDistance p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem frame_laws_of_transport_inputs (hFrameLinear : FrameLinearityOfTransport) (gram : FrameGramOfTransport) (sub : RowRestrictionOfTransport) (normal : GaussianLimitsOfFrameTransport)
    (hLeftInv12 : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (one : PrincipalUnitDiagonalOfTransport) (unit : UnitRowInvarianceOfDiagonalLaws) (auxData7 : ShearBaseOfUnitInvariance)
    (shearMatrix : AdmissibleRowAdditionInvariance) :
    FrameCombinationLawsOfTransport := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : FrameUnitRowInvariance ξ := unit lim hLeftInv12 teichmuller2 one p W n ζ ξ κ hn hp ex rule tr
  have as : FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ := hFrameLinear lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.hEquivariant, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shearMatrix lim hLeftInv12 auxData7 p W n ζ ξ κ hn hp ex rule tr u⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LabelSymmetryMonoidLaws

variable {p : ℕ} [Fact p.Prime] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

theorem isFrame_mul_of_isUnit_det {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (ResidueClosureWittVectors p)}
    {g : Matrix B B (ResidueClosureWittVectors p)}
    (hL : IsFrame2 L) (hg : IsUnit g.det) : IsFrame2 (L * g) := by
  set r : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame2
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem mapFilt_id (x : W.M.F) : mapFilt (FiniteRankModel.PreservesDim.id2 W.M) x = x := Filtration2.ext (funext fun _ => rfl)

theorem map_filt_comp {φ ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) (hψ : FiniteRankModel.PreservesDim ψ)
    (x : W.M.F) :
    mapFilt (hφ.comp hψ) x = mapFilt hψ (mapFilt hφ x) := Filtration2.ext (funext fun _ => rfl)

theorem controlled_refl2 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : ControlledApprox x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem controlled_trans {x y z : W.M.F} {c c' : ℝ} (h : ControlledApprox x y c) (h' : ControlledApprox y z c') :
    ControlledApprox x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem has_label_symmetry_one (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B] :
    HasLabelSymmetry ξ (1 : Matrix B B (ResidueClosureWittVectors p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hDataZ _ => ⟨Z, hDataZ, fun ε hε => ?_⟩⟩
  refine ⟨SubmoduleModel.Hom.id2 _, SubmoduleModel.Hom.id2 _, FiniteRankModel.PreservesDim.id2 W.M, FiniteRankModel.PreservesDim.id2 W.M,
      fun y => by rw [mapFilt_id, mapFilt_id],
    fun i => ?_⟩
  rw [mapFilt_id, Matrix.mul_one]
  exact controlled_refl2 _ hε.le

theorem has_label_symmetry_mul (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (ResidueClosureWittVectors p)}
    (hg : HasLabelSymmetry ξ g) (hh : HasLabelSymmetry ξ h) : HasLabelSymmetry ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hDataZ hL => ?_⟩
  obtain ⟨midZ, hMidZ, hExistsPhi⟩ := hh.2 Z (fun i => L i * g) a hDataZ (fun i => isFrame_mul_of_isUnit_det (hL i) hg.1)
  obtain ⟨outZ, hOutZ, hExistsPsi⟩ := hg.2 midZ L a hMidZ hL
  refine ⟨outZ, hOutZ, fun ε hε => ?_⟩
  obtain ⟨phi, hPhiOneZero, hPhiHomog, hPhiBound, hPhiAux, hHeightBound⟩ := hExistsPhi (ε / 2) (half_pos hε)
  obtain ⟨psi, hPsiOneZero, hPsiHomog, hPsiRelation, hPsiAux, hPsiHeightBound⟩ := hExistsPsi (ε / 2) (half_pos hε)
  refine ⟨phi.comp psi, hPsiOneZero.comp hPhiOneZero, hPsiHomog.comp hPhiHomog, hPhiBound.comp hPsiRelation, fun y => ?_, fun i => ?_⟩
  · rw [map_filt_comp hPhiBound hPsiRelation, map_filt_comp hPsiHomog hPhiHomog, hPsiAux, hPhiAux]
  · have step := controlled_trans ((CoordinateModels.approx_mapFilt_iff hPhiHomog).2 (hPsiHeightBound i)) (hHeightBound i)
    rw [add_halves, ← map_filt_comp hPsiHomog hPhiHomog, Matrix.mul_assoc] at step
    exact step

end LabelSymmetryMonoidLaws

theorem label_symmetry_monoid_laws : LabelSymmetryMonoidLaws := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨LabelSymmetryMonoidLaws.has_label_symmetry_one ξ, fun _ _ hg hh => LabelSymmetryMonoidLaws.has_label_symmetry_mul ξ hg hh⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LabelSymmetryCongruence

variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_eq_of_pow_dvd_sub {n : ℕ} (hn : 0 < n) {x y : ResidueClosureWittVectors p}
    (hxy : (p : ResidueClosureWittVectors p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : ResidueClosureWittVectors p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem map_constantCoeff_eq_of_congr {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (ResidueClosureWittVectors p)}
    (hgh : ∀ a b, (p : ResidueClosureWittVectors p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constantCoeff_eq_of_pow_dvd_sub hn (hgh a b)

theorem constant_coeff_det {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (ResidueClosureWittVectors p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem isFrame_mul_of_isUnit_det {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (ResidueClosureWittVectors p)}
    {g : Matrix B B (ResidueClosureWittVectors p)}
    (hL : IsFrame2 L) (hg : IsUnit g.det) : IsFrame2 (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← constant_coeff_det]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame2
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem pow_dvd_mul_sub_mul {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (ResidueClosureWittVectors p))
    {g h : Matrix B B (ResidueClosureWittVectors p)}
    (hgh : ∀ a b, (p : ResidueClosureWittVectors p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : ResidueClosureWittVectors p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end LabelSymmetryCongruence

open LabelSymmetryCongruence in
theorem label_symmetry_congruence : LabelSymmetryCongruence := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hGCoeff, hGApprox⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hDataZ hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, constant_coeff_det, ← map_constantCoeff_eq_of_congr hn hgh,
        ← constant_coeff_det]
    exact (hGCoeff.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, hEApprox⟩ := hGApprox Z L a hDataZ hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hApproxError⟩ := hEApprox ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hDataZ (isFrame_mul_of_isUnit_det (hL i) hGCoeff)
        (pow_dvd_mul_sub_mul (L i) hgh)
    have hi : ControlledApprox (mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hApproxError i
    rw [hc] at hi
    exact hi

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ArithmeticCore.NumberFields

private theorem map_intCast_transvection {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def transvectionMulVecEquiv {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem integral_transvection_symmetry : IntegralTransvectionSymmetry := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hDataZ hL
  have hE : Uniform2 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => transvectionMulVecEquiv hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← map_intCast_transvection]
      rfl
    rw [key]
    exact Locality.nondegenerate_comp_equiv hDataZ _
  have hMapEqSelf : ∀ y, CoordinateModels.mapFilt (FiniteRankModel.PreservesDim.id2 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SubmoduleModel.Hom.id2 _, SubmoduleModel.Hom.id2 _, FiniteRankModel.PreservesDim.id2 _, FiniteRankModel.PreservesDim.id2 _,
    fun y => by rw [hMapEqSelf, hMapEqSelf], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hDataZ hE (hL i)
  rw [map_intCast_transvection] at hp
  rw [hMapEqSelf]
  convert CoordinateModels.ControlledApprox.refl2 (ξ Z (L i * Matrix.transvection a b (c : ResidueClosureWittVectors p)) (x i)) hε.le using 2

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end
