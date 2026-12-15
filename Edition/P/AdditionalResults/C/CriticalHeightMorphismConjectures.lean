/- Reading edition
Defines endomorphisms of projective space via coefficient forms, their critical loci,
critical heights, isospectral curves and minimal conjugate heights, then states comparison
and finiteness conjectures relating these heights.
-/

import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
noncomputable section
namespace DynamicalHeights
open MvPolynomial Coordinates4 Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev MonomialExponents (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev CoeffIndex3 (N d : ℕ) : Type := Fin (N + 1) × MonomialExponents N d
def forms2 (f : CoeffIndex3 N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : MonomialExponents N d, monomial α.1 (f (i, α))
def map_mem2 (f : CoeffIndex3 N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (forms2 f i)
def nondegenerateMaps (N d : ℕ) (k : Type) [Field k] : Set (CoeffIndex3 N d → k) := {f | ∀ x, map_mem2 f x = 0 → x = 0}
def IsLinearlyConjugate (f g : CoeffIndex3 N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, map_mem2 g (γ x) = γ (map_mem2 f x)
def base_scale_input (f : CoeffIndex3 N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (forms2 f i)).det
def critOrbitNotDense (f : CoeffIndex3 N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (base_scale_input f) = 0 → ∀ n, eval ((map_mem2 f)^[n] x) P = 0
def isPushforward (f : CoeffIndex3 N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, map_mem2 f y = x → eval y (base_scale_input f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | map_mem2 f y = x}, eval y P
def push (f : CoeffIndex3 N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (isPushforward f P)
def spec (f : CoeffIndex3 N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (map_mem2 f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((map_mem2 f)^[i] x) (base_scale_input f)}
def isIsospectralCurve (Y : Set (CoeffIndex3 N d → k)) : Prop :=
  Irred2 (nondegenerateMaps N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ IsLinearlyConjugate f g
def isospectralLocus (N d : ℕ) (k : Type) [Field k] : Set (CoeffIndex3 N d → k) := ⋃₀ {Y | isIsospectralCurve Y}
def power2 (N d : ℕ) (k : Type) [Field k] : CoeffIndex3 N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def isLattesLike (f : CoeffIndex3 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ base_scale_input f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (forms2 f) q
end maps

section BoundSection
variable {N d : ℕ}
def critHeightApprox (f : CoeffIndex3 N d → Qbar) (n : ℕ) : ℝ :=
  absoluteLogHeight2 (fun α : ((push f)^[n] (base_scale_input f)).support => ((push f)^[n] (base_scale_input f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def hRoot6 (f : CoeffIndex3 N d → Qbar) : ℝ := limUnder atTop (critHeightApprox f)
def hCongr3 (f : CoeffIndex3 N d → Qbar) : ℝ := sInf (absoluteLogHeight2 '' {g | IsLinearlyConjugate f g})
def HasBoundedModuliDegree (f : CoeffIndex3 N d → Qbar) (D : ℕ) : Prop := ∃ T : Fin D → CoeffIndex3 N d → Qbar, ∀ σ : Qbar ≃+* Qbar, ∃ j, IsLinearlyConjugate (σ ∘ f) (T j)
end BoundSection

def CriticalHeightProperties : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ nondegenerateMaps N d Qbar, (∀ P, ∃! Q, isPushforward f P Q) ∧
  Tendsto (critHeightApprox f) atTop (𝓝 (hRoot6 f)) ∧ (∀ g, IsLinearlyConjugate f g → hRoot6 g = hRoot6 f) ∧ (critOrbitNotDense f → hRoot6 f = 0)
def IndependentParamsExist : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (CoeffIndex3 N d) Qbar),
  (∀ f ∈ nondegenerateMaps N d Qbar, eval f (P 0) ≠ 0 ∧ (∀ g, IsLinearlyConjugate f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (CoeffIndex3 N d → Qbar), ∀ g ∈ nondegenerateMaps N d Qbar,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, IsLinearlyConjugate g t) →
  ∃ C : ℝ, ∀ f ∈ nondegenerateMaps N d Qbar,
    hCongr3 f ≤ C * absoluteLogHeight2 (fun j => eval f (P j)) + C ∧ absoluteLogHeight2 (fun j => eval f (P j)) ≤ C * hCongr3 f + C
def ClosedIsospectralLocusAndPowerMap : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  Closed2 (nondegenerateMaps N d k) (isospectralLocus N d k) ∧ power2 N d k ∈ nondegenerateMaps N d k \ isospectralLocus N d k
def critHeightComparable : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ nondegenerateMaps N d Qbar,
  hRoot6 f ≤ C * hCongr3 f + C ∧ (f ∉ isospectralLocus N d Qbar → hCongr3 f ≤ C * hRoot6 f + C)
def MinHeightUnboundedOnIsospectral : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (CoeffIndex3 N d → Qbar), isIsospectralCurve Y → ∀ C : ℝ, {f ∈ Y | C * hRoot6 f + C < hCongr3 f}.Infinite
def FiniteConjugacyClassesOfBoundedHeight : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (CoeffIndex3 N d → Qbar),
  ∀ f ∈ nondegenerateMaps N d Qbar \ isospectralLocus N d Qbar, HasBoundedModuliDegree f D → (hRoot6 f ≤ b ∨ critOrbitNotDense f) → ∃ t ∈ T, IsLinearlyConjugate f t

def Quantitative2 : Prop := CriticalHeightProperties ∧ IndependentParamsExist ∧ ClosedIsospectralLocusAndPowerMap ∧ critHeightComparable ∧ MinHeightUnboundedOnIsospectral ∧ FiniteConjugacyClassesOfBoundedHeight

def crit_height_eq_sum_crit_points : Prop := ∀ d, 2 ≤ d → ∀ f ∈ nondegenerateMaps 1 d Qbar, ∀ (c : Fin (2 * d - 2) → Fin 2 → Qbar),
  base_scale_input f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, absoluteLogHeight2 ((map_mem2 f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (hRoot6 f))
def UniformBoundConjecture : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ isospectralLocus 1 d k, isLattesLike f

end DynamicalHeights
