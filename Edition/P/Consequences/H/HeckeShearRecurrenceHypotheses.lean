/- Reading edition
Defines a Hecke-type operator sum of weight two slashes and states q-expansion, shear
commutation and residue class character hypotheses whose conjunction yields the shear
projection recurrence.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

noncomputable def upperTriangularGL (a b d : ℝ) : GL (Fin 2) ℝ :=
  if h : a * d = 0 then 1 else mkOfDetNeZero !![a, b; 0, d] (by simpa [Matrix.det_fin_two] using h)

noncomputable def heckeSlashSum (M h l : ℕ) (g : SL(2, ℤ)) (G : ℍ → ℂ) : ℍ → ℂ :=
  (∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] upperTriangularGL 1 ((h * j : ℕ) : ℝ) l) +
    if l ∣ M then 0 else G ∣[(2 : ℤ)] ((g : GL (Fin 2) ℝ) * upperTriangularGL l 0 1)

def HeckeQExpansionFormula : Prop :=
  (∀ (M h l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ), l.Prime → ¬ l ∣ h →
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    ∀ τ : ℍ, HasSum (fun n : ℕ => (c (l * n) + if l ∣ n ∧ ¬ l ∣ M then l * c (n / l) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (heckeSlashSum M h l 1 G τ)) ∧
  ∀ (G : ℍ → ℂ) (c d : ℕ → ℂ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    (∀ τ : ℍ, HasSum (fun n : ℕ => d n * Function.Periodic.qParam 1 τ ^ n) (G τ)) → c = d

def HeckeShearCommutation : Prop :=
  ∀ (M h l l' : ℕ), 1 ≤ M → h ^ 3 ∣ M → l.Prime → ¬ l ∣ h → l * l' ≡ 1 [MOD h] →
    ∃ g ∈ Gamma0 M, ∀ F : ℍ → ℂ, (∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) → ∀ j k : ℕ,
      heckeSlashSum M h l g (F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j *
          (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ k)) =
        heckeSlashSum M h l g F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
          (lowerUnipotent3 (M / h) : GL (Fin 2) ℝ) ^ (k * l'))

def ResidueClassCharacterExpansion : Prop :=
  ∀ (M h : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (x : ZMod h), 1 ≤ M →
    hasIntegralQCoefficients f a → residueClassSeries a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h,
      ZMod.stdAddChar (-(j * x)) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h))

def HeckeInputsImplyRecurrence : Prop :=
  HeckeQExpansionFormula → HeckeShearCommutation → ResidueClassCharacterExpansion → ShearSupportAndProjectionModularity → ShearProjectionHeckeRecurrence

end ArithmeticResults
