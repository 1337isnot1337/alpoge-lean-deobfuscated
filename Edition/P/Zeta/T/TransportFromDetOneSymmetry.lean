/- Reading edition
Proves frame transport from label symmetry of all determinant-one matrices, embedding
frames through a padded selection matrix and using that frames are closed under products.
-/

module

public import P.Zeta.L.LabelSymmetryStatementDefinitions
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)
open AuxiliaryTheory.PrimeCoordinates (Uniform2 uniform_fibers_surjective_add_hom)

namespace FrameTransportOfDetOneLabelSymmetry

def embeddingMatrix2 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem embedding_matrix_sum_mul {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((embeddingMatrix2 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [embeddingMatrix2]

theorem mul_embedding_matrix_apply_inl {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (embeddingMatrix2 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [embeddingMatrix2]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [embeddingMatrix2, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_mul_embedding_matrix {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittRing2 p)} (hM : HasIndependentResidueRows M) : HasIndependentResidueRows (M * (embeddingMatrix2 i).map (Int.cast : ℤ → WittRing2 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (embeddingMatrix2 i).map (Int.cast : ℤ → WittRing2 p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_embedding_matrix_apply_inl]
  rw [h]
  exact hM

theorem is_frame_mul {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittRing2 p)} {w : Matrix σ A (WittRing2 p)}
    (hL : HasIndependentResidueRows L) (hw : HasIndependentResidueRows w) : HasIndependentResidueRows (L * w) := by
  let f : WittRing2 p →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end FrameTransportOfDetOneLabelSymmetry

open FrameTransportOfDetOneLabelSymmetry in
theorem frame_transport_of_det_one_label_symmetry : FrameTransportOfDetOneLabelSymmetry := by
  intro hMatrixWitness p _ _ W n ζ ξ κ _ _ _ rule hMove A σ I τ _ _ _ _ _ _ Z w L a hZSpec hw hL
  classical
  obtain ⟨i, g, hEmbeddingSpec, hg⟩ := hMatrixWitness p A σ w hw
  obtain ⟨V, hComapTop, -, -⟩ := rule.remove_basic_tensor (B := Unit) Z Z hZSpec hZSpec
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittRing2 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittRing2 p) := (embeddingMatrix2 i).map (Int.cast : ℤ → WittRing2 p)
  let Q : Matrix A (A ⊕ Unit) (WittRing2 p) := (embeddingMatrix2 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittRing2 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hEmbeddingSpec]
  have hMatrixProductEq : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_embedding_matrix_apply_inl]
      simp [g', e, P, Matrix.mul_apply, embeddingMatrix2, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, embeddingMatrix2, (hg α).1]
  obtain ⟨-, hMoveWitness⟩ := hMove g' hdet'
  obtain ⟨E, hE, hESpec⟩ := hMoveWitness (Sum.elim Z V) (fun j => L j * P) a hComapTop fun j => is_frame_mul_embedding_matrix i (hL j)
  have hsub : Uniform2 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := hESpec ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hSumEqSelectedRows : (fun α ω => ∑ β, ((embeddingMatrix2 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact embedding_matrix_sum_mul i (fun β => E β ω) α
  have hSumEqSelectedEntries : (fun ω α => ∑ β, ((embeddingMatrix2 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact embedding_matrix_sum_mul i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((embeddingMatrix2 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact embedding_matrix_sum_mul (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hSumRefl : (fun ω l => ∑ β, ((embeddingMatrix2 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact embedding_matrix_sum_mul (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (embeddingMatrix2 i) (L j) (a j) hE (by rw [hSumEqSelectedEntries]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (embeddingMatrix2 (Function.Embedding.refl A)) (L j * w) (a j) hComapTop
    (by rw [hSumRefl]; exact hZSpec) (is_frame_mul (hL j) hw)
  rw [hSumEqSelectedRows] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← hMatrixProductEq, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
