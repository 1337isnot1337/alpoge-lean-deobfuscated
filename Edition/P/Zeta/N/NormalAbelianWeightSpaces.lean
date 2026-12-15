/- Reading edition
Decomposes a finite-group complex representation into independent joint eigenspaces over a
commuting normal subgroup and constructs the induced conjugation action on nonzero weight
characters.
-/

module

public import P.Zeta.I.InducedCharacterPredicates
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ZetaTheory.NormalAbelianWeights

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem isSemisimple_rep (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def jointEigenspace (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem mem_weightSpace_iff4 {χ : A → ℂ} {v : W} : v ∈ jointEigenspace τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [jointEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem joint_eigenspace_eq_iInf_max_gen_eigenspace (χ : A → ℂ) :
    jointEigenspace τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((isSemisimple_rep τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem commute_rep_of_comm (hComm7 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, hComm7 _ a.2 _ b.2]

theorem iSupIndep_weightSpace (hComm7 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (jointEigenspace τ A) := by
  rw [show jointEigenspace τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (joint_eigenspace_eq_iInf_max_gen_eigenspace τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_rep_of_comm τ hComm7 b a) φ

theorem iSup_weightSpace_eq_top (hComm7 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, jointEigenspace τ A χ = ⊤ := by
  simp_rw [joint_eigenspace_eq_iInf_max_gen_eigenspace]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => commute_rep_of_comm τ hComm7 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def conjChar (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem conjChar_one (χ : A → ℂ) : conjChar hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem conjChar_mul (g h : H) (χ : A → ℂ) :
    conjChar hA (g * h) χ = conjChar hA g (conjChar hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem rep_mem_weightSpace_conjChar (g : H) (χ : A → ℂ) :
    ∀ v ∈ jointEigenspace τ A χ, τ g v ∈ jointEigenspace τ A (conjChar hA g χ) := by
  intro v hWitness
  rw [mem_weightSpace_iff4] at hWitness ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    hWitness ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem weightSpace_conjChar_ne_bot (g : H) {χ : A → ℂ} (hχ : jointEigenspace τ A χ ≠ ⊥) :
    jointEigenspace τ A (conjChar hA g χ) ≠ ⊥ := by
  obtain ⟨v, hWitness, hVNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, rep_mem_weightSpace_conjChar τ hA g χ v hWitness, fun h => hVNeZero ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def weightSpaceAction : MulAction H {χ : A → ℂ // jointEigenspace τ A χ ≠ ⊥} where
  smul g χ := ⟨conjChar hA g χ.1, weightSpace_conjChar_ne_bot τ hA g χ.2⟩
  one_smul χ := Subtype.ext (conjChar_one hA χ.1)
  mul_smul g h χ := Subtype.ext (conjChar_mul hA g h χ.1)

end ZetaTheory.NormalAbelianWeights
