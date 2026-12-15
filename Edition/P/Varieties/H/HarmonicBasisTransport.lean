/- Reading edition
Proves completion, closure-limit and coordinate lemmas for harmonic bases, then combines
Kähler identities, solvability and matrix representation to show package isomorphisms
transport harmonic matrices.
-/

import P.Varieties.H.HodgePackageHarmonicTheory

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

open HodgePackage

namespace FrameHeight

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem completion_comp_apply (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem completion_mul_apply (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  completion_comp_apply f g u

theorem completion_leftInverse (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem completion_conjOp_apply (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (conjugateOp e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold conjugateOp
  rw [completion_comp_apply, completion_comp_apply]

theorem inner_completion_adjoint (x x' : S →L[ℂ] S) (h : IsAdjointPair2 (toEnd3 x) (toEnd3 x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : HodgePackage S} {P₀ : HodgePackage S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem completion_sigma_inner_iso (hI : P.IsPackageIso P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [HodgePackage.Q] using hI.Q a b

theorem isPackageIso_symm (hI : P.IsPackageIso P₀ e e') : P₀.IsPackageIso P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem closureLimit_map {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : InClosedGraph X u a) : InClosedGraph X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem closureLimit_neg {X : Module.End ℂ S} {u a : Completion S} (hl : InClosedGraph X u a) : InClosedGraph X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem inner_closureLimit_eq_zero {X : Module.End ℂ S} {u a w : Completion S} (hl : InClosedGraph X u a) (hw : IsOrthogonalToRange X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem closureLimit_zero_of_weakHarmonic (hd : P.d = P.delPart + P.halfDifferentialMinusCommutator) {u : Completion S} (h : P.IsWeakHarmonic u) : InClosedGraph P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.delPart (by simp)).add (h2 P.halfDifferentialMinusCommutator (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem inner_dAdjoint_eq_neg_sigma (hσ : IsAdjointPair2 (toEnd3 P.σ) (toEnd3 P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [HodgePackage.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← inner_completion_adjoint _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def basisCombination3 {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem coords_sub (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem coords_completion_combo (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (basisCombination3 b β)) = opMatrix b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem inner_combo_eq_sum (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪basisCombination3 b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold basisCombination3
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem conjTranspose_mul_selfOpMatrix_mul_apply (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * selfOpMatrix b x * B) i j = ⟪basisCombination3 b fun l => A l i, x.completion (basisCombination3 b fun l => B l j)⟫_ℂ := by
  rw [inner_combo_eq_sum, coords_completion_combo, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure Good (P : HodgePackage S) (b : Fin r → Completion S) : Prop where
  hAdj2 : IsAdjointPair2 (toEnd3 P.σ) (toEnd3 P.σ)
  sq : P.σ * P.σ = 1
  fr : P.IsAdaptedBasis2 b
  solve : ∀ a ∈ P.harmonicSubspaceᗮ, IsOrthogonalToRange P.d' a → ∃ u, InClosedGraph P.d u a
  hOrthogonal12 : ∀ u, co b u = 0 → u ∈ P.harmonicSubspaceᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem isGrowthFunction_of_isFrame (hK : KaehlerIdentities) (hSo : OrthogonalSolvability) (hM : HarmonicMatrixRep) (hP : P.IsAdmissible11) (hb : P.IsAdaptedBasis2 b) : Good P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, hProp, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (hProp u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem Good.orthoDAdjoint_iff_orthoD_sigma (G : Good P b) (u : Completion S) : IsOrthogonalToRange P.d' u ↔ IsOrthogonalToRange P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [inner_dAdjoint_eq_neg_sigma G.hAdj2, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [inner_dAdjoint_eq_neg_sigma G.hAdj2, h (P.σ s), neg_zero]

theorem Good.basis_mem (G : Good P b) (i : Fin r) : b i ∈ P.harmonicSubspace := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem Good.combo_mem_harmonic (G : Good P b) (β : Fin r → ℂ) : basisCombination3 b β ∈ P.harmonicSubspace :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.basis_mem i)

theorem Good.coords_combo (G : Good P b) (β : Fin r → ℂ) : co b (basisCombination3 b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem Good.split (G : Good P b) {z : Completion S} (hz : IsOrthogonalToRange P.d' z) : ∃ u, InClosedGraph P.d u (z - basisCombination3 b (co b z)) := by
  refine G.solve _ (G.hOrthogonal12 _ ?_) fun s => ?_
  · rw [coords_sub, G.coords_combo, sub_self]
  · rw [inner_sub_right, hz s, (G.combo_mem_harmonic _).2 s, sub_zero]

theorem Good.coords_eq_zero_of_graphLimit (G : Good P b) {u a : Completion S} (hl : InClosedGraph P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (inner_closureLimit_eq_zero hl (G.basis_mem i).1)

theorem coords_completion_eq_opMatrix_mulVec (G : Good P b) (G₀ : Good P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : IsOrthogonalToRange P.d' z) : co b₀ (f.completion z) = opMatrix b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.coords_eq_zero_of_graphLimit (closureLimit_map f g h hu)
  rwa [map_sub, coords_sub, coords_completion_combo, sub_eq_zero] at this

theorem opMatrix_mul_opMatrix (G : Good P b) (G₀ : Good P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, IsOrthogonalToRange P.d' (x.completion (b₁ j))) :
    opMatrix b₀ b f * opMatrix b b₁ x = opMatrix b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (coords_completion_eq_opMatrix_mulVec G G₀ f g h (hx j)) i
  rw [← completion_comp_apply] at h1
  exact h1.symm

theorem iso_preserves_orthoDAdjoint (G : Good P b) (G₀ : Good P₀ b₀) (hI : P.IsPackageIso P₀ e e') {z : Completion S} (hz : IsOrthogonalToRange P.d' z) :
    IsOrthogonalToRange P₀.d' (e.completion z) := by
  rw [G₀.orthoDAdjoint_iff_orthoD_sigma]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, completion_sigma_inner_iso hI]
  exact (G.orthoDAdjoint_iff_orthoD_sigma z).1 hz _

theorem selfOpMatrix_congr_of_packageIso (G : Good P b) (G₀ : Good P₀ b₀) (hI : P.IsPackageIso P₀ e e') :
    (opMatrix b b₀ e')ᴴ * selfOpMatrix b P.σ * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, IsOrthogonalToRange P.d' (e'.completion (b₀ j)) := fun j => iso_preserves_orthoDAdjoint G₀ G (isPackageIso_symm hI) (G₀.basis_mem j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨h1_2, h2⟩ := G.split (hz j)
  have a1 := inner_closureLimit_eq_zero h1 ((G.orthoDAdjoint_iff_orthoD_sigma _).1 (G.combo_mem_harmonic (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (inner_closureLimit_eq_zero h2 ((G.orthoDAdjoint_iff_orthoD_sigma _).1 (hz i)))
  have hInner := completion_sigma_inner_iso (isPackageIso_symm hI) (b₀ i) (b₀ j)
  rw [inner_completion_adjoint _ _ G.hAdj2, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [conjTranspose_mul_selfOpMatrix_mul_apply]
  show ⟪basisCombination3 b (co b (e'.completion (b₀ i))), P.σ.completion (basisCombination3 b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination hInner - a1 - a2

theorem lam (hS : Sl2LowWeightVanishing) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : IsSl2Triple2 L Λ h) (s₀ : IsSl2Triple2 L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have hConjComm : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := hConjComm L Λ
  have h2 := hConjComm h Λ
  have e1 : L * Λ - Λ * L = h := s.hBracket2
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have hLLambdaComm : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.hBracket2
  have hHLambdaComm : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, hLLambdaComm, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← hHLambdaComm]
    abel

end FrameHeight

open FrameHeight in
theorem coordinateTransport_of_hypotheses : Sl2LowWeightVanishing → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep → FrameChangeLaws := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := isGrowthFunction_of_isFrame hK hSo hM hP hb
  have G₀ := isGrowthFunction_of_isFrame hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, hDet, hBasis, -⟩ := hK S P hP.1
  obtain ⟨-, m1, hMOne, -, -, -, hMConclusion, -⟩ := hM S P hP r b hb
  obtain ⟨-, mBase, -, -, -, -, hBaseCondition4, -, -, hBaseConclusion, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, IsOrthogonalToRange P.d' (e'.completion (b₀ j)) := fun j => iso_preserves_orthoDAdjoint G₀ G (isPackageIso_symm hI) (G₀.basis_mem j).2
  have hz₀ : ∀ j, IsOrthogonalToRange P₀.d' (e.completion (b j)) := fun j => iso_preserves_orthoDAdjoint G G₀ hI (G.basis_mem j).2
  have hOpMulInv : opMatrix b₀ b e * opMatrix b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [opMatrix_mul_opMatrix G G₀ e e hI.d b₀ e' hz, h1]
    exact mBase
  have hOpInvMul : opMatrix b b₀ e' * opMatrix b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [opMatrix_mul_opMatrix G₀ G e' e' (isPackageIso_symm hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (basisCombination3 b fun l => opMatrix b b₀ e' l j) := fun _ => rfl
  have hCommute : ∀ y ∈ P.lefschetzSubalgebra, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      opMatrix b₀ b e * selfOpMatrix b y * opMatrix b b₀ e' = selfOpMatrix b₀ (conjugateOp e e' y) := by
    intro y hy y' h
    have h1 : opMatrix b₀ b e * selfOpMatrix b y = opMatrix b₀ b (e ∘L y) :=
      opMatrix_mul_opMatrix G G₀ e e hI.d b y fun j => (keep y hy _ (G.basis_mem j)).2
    rw [h1]
    exact opMatrix_mul_opMatrix G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, hOpMulInv, hOpInvMul, selfOpMatrix_congr_of_packageIso G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (opMatrix b₀ b e) (opMatrix b b₀ e')
    rw [hOpMulInv, hOpInvMul, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : IsOrthogonalToRange P.d' (s : Completion S) := (G.orthoDAdjoint_iff_orthoD_sigma _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.dSkewAdj t s
      rw [hs] at this
      simpa [HodgePackage.Q] using this
    have := coords_completion_eq_opMatrix_mulVec G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : selfOpMatrix b₀ P₀.σ * (opMatrix b₀ b e * selfOpMatrix b y * opMatrix b b₀ e') =
        (opMatrix b b₀ e')ᴴ * selfOpMatrix b (P.σ * y) * opMatrix b b₀ e' := by
      rw [← selfOpMatrix_congr_of_packageIso G G₀ hI, ((hMOne _ hDet).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (opMatrix b b₀ e') (opMatrix b₀ b e), hOpInvMul, Matrix.one_mul]
    rw [h1, conjTranspose_mul_selfOpMatrix_mul_apply, completion_mul_apply, completion_mul_apply, completion_conjOp_apply, hr i, hr j, completion_leftInverse e' e hI.left, completion_sigma_inner_iso hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := closureLimit_map e e hI.d (closureLimit_neg hu)
    rw [neg_sub, map_sub, completion_leftInverse e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [completion_conjOp_apply, hr j, completion_leftInverse e' e hI.left]
    have := closureLimit_map e e hI.d (closureLimit_zero_of_weakHarmonic hd ((st _).1.1 (keep y hy _ (G.combo_mem_harmonic fun l => opMatrix b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : opMatrix b₀ b e * selfOpMatrix b P.L * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.L := by
      rw [hCommute P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.hCommLd.eq s]
      have := (hBaseConclusion P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : opMatrix b₀ b e * selfOpMatrix b P.h * opMatrix b b₀ e' = selfOpMatrix b₀ P₀.h := by
      have h0 : toEnd3 P.h * P.d - P.d * toEnd3 P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : conjugateOp e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [hCommute P.h hBasis (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ hOpInvMul _ _ _ _ _ _ hMConclusion hBaseCondition4 hL hh⟩

end ProjectiveVarieties2.OperatorModel
