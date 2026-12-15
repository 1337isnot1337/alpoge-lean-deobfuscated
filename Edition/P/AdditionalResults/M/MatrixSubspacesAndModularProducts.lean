/- Reading edition
Defines matrix subspace actions, Fourier coefficient conditions, normalized modular
products, cusp orders and the auxiliary data required for a two-variable power series
construction.
-/

module

public import P.AdditionalResults.C.CompatibleMatricesAndGaussianBounds

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def LevelSubspace (p : ℕ) : Type := Sub p

abbrev CoeffFamily (p : ℕ) := LevelSubspace p → ℤ → ModMatrix p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (ModMatrix p) (LevelSubspace p) (LevelSubspace p) := ⟨fun g ψ => conjugateSubspace g 1 ψ⟩
instance : HMul (LevelSubspace p) (ModMatrix p) (LevelSubspace p) := ⟨fun ψ h => conjugateSubspace 1 h ψ⟩
instance : Finite (LevelSubspace p) := inferInstanceAs (Finite (Sub p))

def adjugateLinearMap : ModMatrix p →ₗ[ZMod p] ModMatrix p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace LevelSubspace
def IsAdmissible13 (ψ : LevelSubspace p) (t : ℕ × ℕ) : Prop := IsAdmissibleSubspace t.1 ψ
def adjugateMap (ψ : LevelSubspace p) : LevelSubspace p := Submodule.map adjugateLinearMap ψ
def IsOrthoOrMem (ψ : Sub p) (X : ModMatrix p) : Prop := OrthogonalToSubspace ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : LevelSubspace p} {t : ℕ × ℕ} {g : ModMatrix p}

theorem modular_action_comp2 (g h g' h' : ModMatrix p) (U : Sub p) : conjugateSubspace g h (conjugateSubspace g' h' U) = conjugateSubspace (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem action_one_one (U : Sub p) : conjugateSubspace 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem mul_mul_eq_action (g h : ModMatrix p) (ψ : LevelSubspace p) : g * ψ * h = conjugateSubspace g h ψ := (modular_action_comp2 _ _ _ _ _).trans (by simp)
@[simp] protected theorem one_mul2 (ψ : LevelSubspace p) : (1 : ModMatrix p) * ψ = ψ := action_one_one ψ
@[simp] protected theorem mul_one2 (ψ : LevelSubspace p) : ψ * (1 : ModMatrix p) = ψ := action_one_one ψ
theorem left_mul_assoc (g h : ModMatrix p) (ψ : LevelSubspace p) : g * (h * ψ) = (g * h) * ψ := (modular_action_comp2 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem left_right_mul_comm (g h : ModMatrix p) (ψ : LevelSubspace p) : g * (ψ * h) = g * ψ * h := (modular_action_comp2 _ _ _ _ _).trans (by simp [mul_mul_eq_action])
theorem right_mul_assoc (g h : ModMatrix p) (ψ : LevelSubspace p) : ψ * g * h = ψ * (g * h) := (modular_action_comp2 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem adjugate_adjugate2 (X : ModMatrix p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem adjugate_mem_map_iff (U : Sub p) (X : ModMatrix p) : X.adjugate ∈ Submodule.map adjugateLinearMap U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← adjugate_adjugate2 X, ← b, adjugate_adjugate2], fun a => ⟨X, a, rfl⟩⟩
theorem orthogonal_adjugate_iff (U : Sub p) (X : ModMatrix p) : OrthogonalToSubspace (Submodule.map adjugateLinearMap U) X.adjugate ↔ OrthogonalToSubspace U X := by
  have k : ∀ Y, traceAdjugatePairing X.adjugate (adjugateLinearMap Y) = traceAdjugatePairing X Y := fun Y => by
    simp [trace_pairing_eq_entries, adjugateLinearMap, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem finrank_map_adjugate (U : Sub p) : Module.finrank (ZMod p) (Submodule.map adjugateLinearMap U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective adjugateLinearMap (Function.LeftInverse.injective (f := adjugateLinearMap) (g := adjugateLinearMap) adjugate_adjugate2) U).finrank_eq.symm
theorem adjugate_involutive (ψ : LevelSubspace p) : ψ.adjugateMap.adjugateMap = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext adjugate_adjugate2)).trans
    (Submodule.map_id _))
theorem adjugate_mul_right (ψ : LevelSubspace p) (h : ModMatrix p) : (ψ * h).adjugateMap = h.adjugate * ψ.adjugateMap :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [adjugateLinearMap, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem IsAdmissible13.left (h : ψ.IsAdmissible13 t) (hg : g.det ≠ 0) : (g * ψ).IsAdmissible13 t := H.schemeClass_modularAction hg (by simp) h
theorem IsAdmissible13.right (h : ψ.IsAdmissible13 t) (hg : g.det ≠ 0) : (ψ * g).IsAdmissible13 t := H.schemeClass_modularAction (by simp) hg h
theorem IsAdmissible13.adjugate_map (h : ψ.IsAdmissible13 t) : ψ.adjugateMap.IsAdmissible13 t := ⟨(finrank_map_adjugate _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((orthogonal_adjugate_iff ψ X.adjugate).1 (by rwa [adjugate_adjugate2])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (adjugate_mem_map_iff ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem IsAdmissible13.conj (h : ψ.IsAdmissible13 t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : LevelSubspace p).IsAdmissible13 t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end LevelSubspace

def IsAdmissibleData (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : CoeffFamily p) (F : LevelSubspace p → ModMatrix p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t →
    (∀ X, HasShiftedQExpansion p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (traceAdjugatePairing X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.adjugateMap m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : ModMatrix p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : ModMatrix p)) m
        ((u : ModMatrix p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem fourier_family_of_subspace_conditions {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, IsAdmissibleSubspace i U → WeightedFourierData i y N m₀ c F U) : IsAdmissibleData (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [LevelSubspace.mul_mul_eq_action]; exact a.move _ _ (by simp) m X, a.adj _ (LevelSubspace.adjugate_mem_map_iff U),
      fun u m X => by rw [LevelSubspace.mul_mul_eq_action]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem weight_nonneg3 (i y : ℕ) (U : Sub p) (X : ModMatrix p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def triangularCoeff (c : CoeffFamily p) (ψ : LevelSubspace p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (upperTriangular a b d)

noncomputable def finiteProduct (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ triangularCoeff c ψ a b d

noncomputable def logTail (c : CoeffFamily p) (ψ : LevelSubspace p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (triangularCoeff c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def singleLogTail (k : Fin 2) (c : CoeffFamily p) (ψ : LevelSubspace p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then upperTriangular (x.1 + 1 : ℕ) x.2 0
      else upperTriangular 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def exponentSum2 (k : Fin 2) (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * triangularCoeff c ψ a b d

noncomputable def normalizedProduct (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀) *
    finiteProduct c ψ m₀ τ₁ τ₂ * Complex.exp (logTail c ψ τ₁ τ₂)

noncomputable def partialProduct (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀) * finiteProduct c ψ m₀ τ₁ τ₂ *
    Complex.exp (logTail c ψ τ₁ τ₂ + singleLogTail 0 c ψ τ₁)

def cuspMatrix : Option (ZMod p) → ModMatrix p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def lineDiscRatio (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  discriminantTwist 0 (cuspMatrix l) τ / ModularForm.discriminant τ

def cuspRankOne (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : ModMatrix p :=
  if k = 0 then vecMulVec u (cuspMatrix l 1) else (vecMulVec u (cuspMatrix l 1)).adjugate

def cuspOrder (k : Fin 2) (c : CoeffFamily p) (ψ : LevelSubspace p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (cuspRankOne k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : LevelSubspace p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, LevelSubspace.IsOrthoOrMem ψ (cuspRankOne k l u) then 10 ^ 6 * N₀ else 0

noncomputable def discriminantRatioProduct (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, lineDiscRatio l τ ^ n l
def discriminantProductOrder (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((levelFactor (cuspMatrix l) : ℤ) - p)

noncomputable def scaledDiscriminantProduct (k : Fin 2) (c : CoeffFamily p) (ψ : LevelSubspace p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * discriminantRatioProduct (cuspOrder k c ψ + ext k ψ N₀) τ

def jExponent (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def modularRatio (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * cuspOrder 0 c ψ none) * normalizedProduct c ψ m₀ τ₁ τ₂ ^ 24 * (scaledDiscriminantProduct 0 c ψ N₀ τ₁ * scaledDiscriminantProduct 1 c ψ N₀ τ₂) /
    (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀

def firstCuspOrder (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ nCoeff : ℕ) : ℤ :=
  discriminantProductOrder (cuspOrder 0 c ψ) - 24 * exponentSum2 0 c ψ m₀

noncomputable def secondCuspOrder (k : Fin 2) (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ N₀ : ℕ) : ℤ :=
  24 * exponentSum2 k c ψ m₀ - discriminantProductOrder (cuspOrder k c ψ + ext k ψ N₀) - p * jExponent c ψ m₀

noncomputable def truncatedSeries (c : CoeffFamily p) (ψ : LevelSubspace p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (cyclotomicIntegers p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (zetaP p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * triangularCoeff c ψ a b d).toNat

noncomputable def fourierTransformRow (F : LevelSubspace p → ModMatrix p → ℍ → ℂ) (ψ : LevelSubspace p) (Y : ModMatrix p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def latticeCoeff (c : CoeffFamily p) (ψ : LevelSubspace p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure AuxiliaryData (c : CoeffFamily p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → cyclotomicIntegers p) (n : ℕ) (m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p)
    (R : LevelSubspace p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
    R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂
  kappaWeight_le : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∃ G : MvPowerSeries (Fin 2) (cyclotomicIntegers p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * truncatedSeries c ψ m₀)

def AuxiliaryExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : CoeffFamily p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  IsAdmissibleData t N₀ m₀ c F → (∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, AuxiliaryData c m₀ N₀ t A r b β n m R
def CuspOrderSymmetries : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : CoeffFamily p) F, 37 ≤ p → t ≠ 0 →
  IsAdmissibleData t N₀ m₀ c F → ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → secondCuspOrder 1 c ψ m₀ N₀ = secondCuspOrder 0 c ψ.adjugateMap m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), secondCuspOrder 0 c (g.1 * ψ) m₀ N₀ = secondCuspOrder 0 c ψ m₀ N₀

end LargeGaloisImages.E
