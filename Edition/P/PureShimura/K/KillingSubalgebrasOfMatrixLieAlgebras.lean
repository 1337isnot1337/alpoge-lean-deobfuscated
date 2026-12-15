/- Reading edition
Studies Lie subalgebras of matrix algebras acting on Fⁿ, proving Killing and Cartan
properties via socles, bicommutants, conjugation invariance, generalized weight spaces,
weight projections and root lattice closure arguments.
-/

import Mathlib
import P.PureShimura.L.LieTheoreticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.pointAtSix
open Matrix LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section BaseChange2
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

abbrev toEndLieHom (𝔨 : LieSubalgebra F (Matrix ι ι F)) : 𝔨 →ₗ⁅F⁆ Module.End F (ι → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom.toLieHom.comp 𝔨.incl

@[reducible] def subalgebraLieRingModule (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRingModule 𝔨 (ι → F) :=
  LieRingModule.compLieHom _ (toEndLieHom 𝔨)
attribute [local instance] subalgebraLieRingModule
theorem subalgebra_lieModule (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieModule F 𝔨 (ι → F) := LieModule.compLieHom _ (toEndLieHom 𝔨)
attribute [local instance] subalgebra_lieModule

theorem lie_eq_mulVec {𝔨 : LieSubalgebra F (Matrix ι ι F)} (x : 𝔨) (v : ι → F) : ⁅x, v⁆ = (x : Matrix ι ι F) *ᵥ v := rfl

variable (𝔨 : LieSubalgebra F (Matrix ι ι F))

def translateSubmodule (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (W : LieSubmodule F 𝔨 (ι → F)) :
    LieSubmodule F 𝔨 (ι → F) :=
  { W.toSubmodule.map g.1.mulVecLin with
    lie_mem := fun {x v} hWitness => by
      obtain ⟨w, hw, rfl⟩ := hWitness
      refine ⟨((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w, W.lie_mem (x := ⟨_, h x.1 x.2⟩) hw, ?_⟩
      show g.1 *ᵥ (((g⁻¹ : GL ι F).1 * x.1 * g.1) *ᵥ w) = x.1 *ᵥ (g.1 *ᵥ w)
      rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] }

theorem mulVecLin_injective (g : GL ι F) : Function.Injective g.1.mulVecLin := fun a b e => by
  have := congrArg ((g⁻¹ : GL ι F).1 *ᵥ ·) e
  simpa [mulVec_mulVec] using this

theorem translate_le_translate_iff (g : GL ι F) (h) {W W' : LieSubmodule F 𝔨 (ι → F)} :
    translateSubmodule 𝔨 g h W ≤ translateSubmodule 𝔨 g h W' ↔ W ≤ W' := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieSubmodule.toSubmodule_le_toSubmodule]
  exact Submodule.map_le_map_iff_of_injective (mulVecLin_injective g) _ _

theorem translate_translate_of_mul_eq_one (g₁ g₂ : GL ι F) (e : g₂.1 * g₁.1 = 1) (h₁ h₂) (W : LieSubmodule F 𝔨 (ι → F)) :
    translateSubmodule 𝔨 g₂ h₂ (translateSubmodule 𝔨 g₁ h₁ W) = W := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : g₂.1 *ᵥ (g₁.1 *ᵥ w) = w := by rw [mulVec_mulVec, e, one_mulVec]
    show g₂.1 *ᵥ (g₁.1 *ᵥ w) ∈ W
    rw [hw']
    exact hw
  · intro hWitness
    refine ⟨g₁.1 *ᵥ v, ⟨v, hWitness, rfl⟩, ?_⟩
    show g₂.1 *ᵥ (g₁.1 *ᵥ v) = v
    rw [mulVec_mulVec, e, one_mulVec]

def translateOrderIso (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨) (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) :
    LieSubmodule F 𝔨 (ι → F) ≃o LieSubmodule F 𝔨 (ι → F) where
  toFun := translateSubmodule 𝔨 g h
  invFun := translateSubmodule 𝔨 g⁻¹ (by simpa using h')
  left_inv W := translate_translate_of_mul_eq_one 𝔨 g g⁻¹ (Units.inv_mul g) _ _ W
  right_inv W := translate_translate_of_mul_eq_one 𝔨 g⁻¹ g (Units.mul_inv g) _ _ W
  map_rel_iff' := translate_le_translate_iff 𝔨 g h

def socle : LieSubmodule F 𝔨 (ι → F) := sSup {W | IsAtom W}

theorem translate_socle_le (g : GL ι F) (h : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨)
    (h' : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨) : translateSubmodule 𝔨 g h (socle 𝔨) ≤ socle 𝔨 := by
  show translateOrderIso 𝔨 g h h' (socle 𝔨) ≤ _
  rw [socle, OrderIso.map_sSup]
  exact iSup₂_le fun W hW => le_sSup (((translateOrderIso 𝔨 g h h').isAtom_iff W).2 hW)

theorem socle_eq_top {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hk : 𝔨 ≤ 𝔲) [ComplementedLattice (LieSubmodule F 𝔲 (ι → F))]
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hst : ∀ S : Submodule F (ι → F), (∀ g ∈ Γ, S.map g.1.mulVecLin = S) → ∀ x ∈ 𝔲, S.map x.mulVecLin ≤ S) :
    socle 𝔨 = ⊤ := by
  have hS : ∀ g ∈ Γ, (socle 𝔨).toSubmodule.map g.1.mulVecLin = (socle 𝔨).toSubmodule := by
    intro g hg
    have h1 : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * g.1 ∈ 𝔨 := by simpa using hΓ g⁻¹ (Γ.inv_mem hg)
    have h2 : ∀ x ∈ 𝔨, g.1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := hΓ g hg
    have h2' : ∀ x ∈ 𝔨, ((g⁻¹)⁻¹ : GL ι F).1 * x * (g⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h2
    have hInvConjMem : ∀ x ∈ 𝔨, (g⁻¹ : GL ι F).1 * x * ((g⁻¹)⁻¹ : GL ι F).1 ∈ 𝔨 := by simpa using h1
    have hConjLe : translateSubmodule 𝔨 g h1 (socle 𝔨) ≤ socle 𝔨 := translate_socle_le 𝔨 g h1 h2
    have hInvConjLe : translateSubmodule 𝔨 g⁻¹ h2' (socle 𝔨) ≤ socle 𝔨 := translate_socle_le 𝔨 g⁻¹ h2' hInvConjMem
    have hLeConj : socle 𝔨 ≤ translateSubmodule 𝔨 g h1 (socle 𝔨) := by
      calc socle 𝔨 = translateSubmodule 𝔨 g h1 (translateSubmodule 𝔨 g⁻¹ h2' (socle 𝔨)) :=
            (translate_translate_of_mul_eq_one 𝔨 g⁻¹ g (Units.mul_inv g) _ _ _).symm
        _ ≤ _ := (translate_le_translate_iff 𝔨 g h1).2 hInvConjLe
    exact congrArg LieSubmodule.toSubmodule (le_antisymm hConjLe hLeConj)
  let S : LieSubmodule F 𝔲 (ι → F) :=
    { (socle 𝔨).toSubmodule with
      lie_mem := fun {x v} hWitness => hst _ hS x.1 x.2 ⟨v, hWitness, rfl⟩ }
  obtain ⟨C, hC⟩ := exists_isCompl S
  let C' : LieSubmodule F 𝔨 (ι → F) :=
    { C.toSubmodule with
      lie_mem := fun {x v} hWitness => C.lie_mem (x := ⟨x.1, hk x.2⟩) hWitness }
  rw [eq_top_iff]
  intro v _
  obtain ⟨s, hs, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 (hC.sup_eq_top.ge (LieSubmodule.mem_top v))
  have hc0 : c = 0 := by
    rcases IsAtomic.eq_bot_or_exists_atom_le C' with h | ⟨a, ha, hle⟩
    · have hc' : c ∈ C' := hc
      rw [h] at hc'
      exact (LieSubmodule.mem_bot c).1 hc'
    · exfalso
      apply ha.1
      rw [eq_bot_iff]
      intro w hw
      have hWMemS : w ∈ S := (le_sSup ha : a ≤ socle 𝔨) hw
      have hWMemC : w ∈ C := hle hw
      have hWMemInf : w ∈ S ⊓ C := (LieSubmodule.mem_inf _ _ _).2 ⟨hWMemS, hWMemC⟩
      rw [hC.inf_eq_bot] at hWMemInf
      exact (LieSubmodule.mem_bot w).2 ((LieSubmodule.mem_bot w).1 hWMemInf)
  subst hc0
  have hs' : s ∈ socle 𝔨 := hs
  simpa using hs'

section
variable {L M : Type} [LieRing L] [LieAlgebra F L] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [LieRingModule L M] [LieModule F L M] [IsAlgClosed F] [CharZero F]

theorem isNilpotent_toEnd_of_lie_lie_zero {n : L} (h : n ∈ lowerCentralSeries F L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) :
    IsNilpotent (toEnd F L M n) := by
  have z : ∀ χ, (toEnd F L M n).maxGenEigenspace χ ≤ (toEnd F L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · exact le_rfl
    let G : LieSubmodule F L M := ⟨(toEnd F L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : F)) (y := y)
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q : LinearMap.trace F G (toEnd F L G n - χ • 1) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent
      (Module.End.isNilpotent_iff_of_finite.2 fun m => ((Module.End.mem_maxGenEigenspace _ _ _).1 m.2).imp fun k a =>
        Subtype.ext (Eq.trans (by
          clear a
          induction k with
          | zero => rfl
          | succ k i => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← i]; rfl) a))).eq_zero
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs F L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank F G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine Module.End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (Module.End.mem_maxGenEigenspace _ _ _).1
    (iSup_le z ((Module.End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))
end

theorem nilpotent_ideal_lie_top_eq_bot [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))] (I : LieIdeal F 𝔨)
    (hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b)) : ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ = ⊥ := by
  set K := ⁅I, (⊤ : LieSubmodule F 𝔨 (ι → F))⁆ with hK
  obtain ⟨C, hC⟩ := exists_isCompl K
  have e : K = ⁅I, K ⊔ C⁆ := by rw [hC.sup_eq_top]
  rw [LieSubmodule.lie_sup] at e
  have hLieEqBot : ⁅I, C⁆ = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact le_inf ((LieSubmodule.lie_le_iff _ _ _).2 fun x hx m _ => LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top m))
      ((LieSubmodule.lie_le_iff _ _ _).2 fun x _ m hm => C.lie_mem hm)
  rw [hLieEqBot, sup_bot_eq] at e
  have hLeLcs : ∀ j, K ≤ I.lcs (ι → F) j := by
    intro j
    induction j with
    | zero => exact le_top.trans (by rw [LieIdeal.lcs_zero])
    | succ j ih =>
      rw [LieIdeal.lcs_succ, e]
      exact (LieSubmodule.lie_le_iff _ _ _).2 fun x hx m hm => LieSubmodule.lie_mem_lie hx (ih hm)
  have hnil : LieModule.IsNilpotent I (ι → F) :=
    (LieModule.isNilpotent_iff_forall' (R := F)).2 fun b => hI b.1 b.2
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent F I (ι → F)
  rw [eq_bot_iff]
  intro v hWitness
  have hv' := hLeLcs k hWitness
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, hk] at hv'
  have h0 : v = 0 := by simpa using hv'
  simp [h0]

theorem abelian_ideal_lie_eq_zero [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (A : LieIdeal F 𝔨) (hA : IsLieAbelian A) (a : 𝔨) (ha : a ∈ A) (x : 𝔨) : ⁅x, a⁆ = 0 := by
  let I : LieIdeal F 𝔨 := ⁅(⊤ : LieIdeal F 𝔨), A⁆
  have hI : ∀ b ∈ I, IsNilpotent (toEnd F 𝔨 (ι → F) b) := by
    intro b hb
    have hBMemA : b ∈ A := ((LieSubmodule.lie_le_iff _ _ _).2 fun y _ m hm => A.lie_mem hm) hb
    refine isNilpotent_toEnd_of_lie_lie_zero ?_ fun y => ?_
    · rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
      exact ((LieSubmodule.lie_le_iff _ _ _).2 fun y hy m _ => LieSubmodule.lie_mem_lie hy (LieSubmodule.mem_top m)) hb
    · have h1 : ⁅b, y⁆ ∈ A := lie_mem_left F 𝔨 A b y hBMemA
      exact congrArg Subtype.val (trivial_lie_zero A A ⟨b, hBMemA⟩ ⟨_, h1⟩)
  have h := nilpotent_ideal_lie_top_eq_bot 𝔨 I hI
  have hx : ⁅x, a⁆ ∈ I := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ha
  have hz : ∀ v : ι → F, ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) *ᵥ v = 0 := fun v => by
    have := LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top v)
    rw [h] at this
    exact (LieSubmodule.mem_bot _).1 this
  apply Subtype.ext
  have : Matrix.toLin' ((⁅x, a⁆ : 𝔨) : Matrix ι ι F) = Matrix.toLin' 0 :=
    LinearMap.ext fun v => by simpa using hz v
  simpa using Matrix.toLin'.injective this

theorem isKilling_of_trivial_center [IsAlgClosed F] [CharZero F] [ComplementedLattice (LieSubmodule F 𝔨 (ι → F))]
    (hz : ∀ a : 𝔨, (∀ x : 𝔨, ⁅x, a⁆ = 0) → a = 0) : IsKilling F 𝔨 := by
  have : HasTrivialRadical F 𝔨 := (hasTrivialRadical_iff_no_abelian_ideals F 𝔨).2 fun A hA =>
    eq_bot_iff.2 fun a ha => (LieSubmodule.mem_bot a).2 (hz a fun x => abelian_ideal_lie_eq_zero 𝔨 A hA a ha x)
  infer_instance

theorem complementedLattice_of_finite_orbits (hw : WeylCompleteReducibility) [CharZero F] {𝔲 : LieSubalgebra F (Matrix ι ι F)} (hu : IsKilling F 𝔲) (hk : 𝔨 ≤ 𝔲)
    (Γ : Subgroup (GL ι F)) (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hOrbitFinite4 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : ComplementedLattice (LieSubmodule F 𝔨 (ι → F)) := by
  haveI := hw F 𝔲 hu (ι → F)
  refine complementedLattice_of_sSup_atoms_eq_top (socle_eq_top 𝔨 hk Γ hΓ fun S hS x hx => ?_)
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro v _
    rw [Subsingleton.elim v 0]
    exact S.zero_mem
  refine hOrbitFinite4 S ?_ x hx
  calc ((fun γ : GL ι F => S.map γ.1.mulVecLin) '' Γ).encard ≤ ({S} : Set (Submodule F (ι → F))).encard :=
        Set.encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hS g hg)
    _ = 1 := Set.encard_singleton S
    _ ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos

end BaseChange2

theorem isKilling_normalizer_of_cartan (hw : WeylCompleteReducibility) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0)
    (hCentralizerTrivial : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫)
    (hOrbitFinite4 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔫 := by
  haveI := complementedLattice_of_finite_orbits 𝔫 hw hu h3 Γ hΓ hOrbitFinite4
  refine isKilling_of_trivial_center 𝔫 fun a ha => ?_
  have hat : a.1 ∈ 𝔱 := (h5 a.1 a.2).2 fun t ht => by
    simpa using congrArg Subtype.val (ha ⟨t, h2 (h1 ht)⟩)
  exact Subtype.ext (hCentralizerTrivial a.1 hat fun x hx => by
    have h' : ⁅x, a.1⁆ = 0 := by simpa using congrArg Subtype.val (ha ⟨x, hx⟩)
    rw [← lie_skew, h', neg_zero])

section FieldTransport
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
attribute [local instance] subalgebraLieRingModule subalgebra_lieModule

def bicommutantCenter (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {z | (∀ x ∈ 𝔨, z * x = x * z) ∧ ∀ c : Matrix ι ι F, (∀ x ∈ 𝔨, c * x = x * c) → z * c = c * z}
  add_mem' := fun {a b} ha hb => ⟨fun x hx => by rw [add_mul, mul_add, ha.1 x hx, hb.1 x hx],
    fun c hc => by rw [add_mul, mul_add, ha.2 c hc, hb.2 c hc]⟩
  zero_mem' := ⟨fun x _ => by simp, fun c _ => by simp⟩
  smul_mem' := fun t {a} ha => ⟨fun x hx => by rw [smul_mul_assoc, mul_smul_comm, ha.1 x hx],
    fun c hc => by rw [smul_mul_assoc, mul_smul_comm, ha.2 c hc]⟩
  lie_mem' := fun {a b} ha hb => by
    have e : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, ha.2 b hb.1, sub_self]
    rw [e]
    exact ⟨fun x _ => by simp, fun c _ => by simp⟩

theorem bicommutantCenter_commute {𝔨 : LieSubalgebra F (Matrix ι ι F)} {a b : Matrix ι ι F} (ha : a ∈ bicommutantCenter 𝔨)
    (hb : b ∈ bicommutantCenter 𝔨) : a * b = b * a := ha.2 b hb.1

instance instIsLieAbelianBicommutantCenter (𝔨 : LieSubalgebra F (Matrix ι ι F)) : IsLieAbelian (bicommutantCenter 𝔨) :=
  ⟨fun a b => Subtype.ext (by
    show ⁅a.1, b.1⁆ = 0
    rw [Ring.lie_def, bicommutantCenter_commute a.2 b.2, sub_self])⟩

theorem bicommutantCenter_isNilpotent (𝔨 : LieSubalgebra F (Matrix ι ι F)) : LieRing.IsNilpotent (bicommutantCenter 𝔨) := inferInstance
attribute [local instance] bicommutantCenter_isNilpotent

theorem conj_commute_of_commute {g g' a b : Matrix ι ι F} (h1 : g * g' = 1) (h : a * b = b * a) :
    (g' * a * g) * (g' * b * g) = (g' * b * g) * (g' * a * g) := by
  have e : ∀ p q : Matrix ι ι F, (g' * p * g) * (g' * q * g) = g' * (p * q) * g := fun p q => by
    rw [show g' * p * g * (g' * q * g) = g' * p * (g * g') * q * g by simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  rw [e, e, h]

theorem conj_conj_cancel2 {g g' : Matrix ι ι F} (h2 : g' * g = 1) (p : Matrix ι ι F) : g' * (g * p * g') * g = p := by
  rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]

theorem conj_mem_bicommutantCenter {𝔨 : LieSubalgebra F (Matrix ι ι F)} {g g' : Matrix ι ι F} (h1 : g * g' = 1) (h2 : g' * g = 1)
    (hg : ∀ x ∈ 𝔨, g * x * g' ∈ 𝔨) (hg' : ∀ x ∈ 𝔨, g' * x * g ∈ 𝔨) {z : Matrix ι ι F} (hz : z ∈ bicommutantCenter 𝔨) :
    g' * z * g ∈ bicommutantCenter 𝔨 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have := conj_commute_of_commute h1 (hz.1 _ (hg x hx))
    rwa [conj_conj_cancel2 h2] at this
  · have hc' : ∀ x ∈ 𝔨, (g * c * g') * x = x * (g * c * g') := fun x hx => by
      have := conj_commute_of_commute h2 (hc _ (hg' x hx))
      rwa [conj_conj_cancel2 h1] at this
    have := conj_commute_of_commute h1 (hz.2 _ hc')
    rwa [conj_conj_cancel2 h2] at this

section
variable (𝔷 : LieSubalgebra F (Matrix ι ι F)) [LieRing.IsNilpotent 𝔷]

theorem mem_genWeightSpace_iff_pow (χ : 𝔷 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) χ ↔
    ∀ z : 𝔷, ∃ k : ℕ, ((z.1 - χ z • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun z => exists_congr fun k => ?_
  show ((toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝔷 (ι → F) z - χ z • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (z.1 - χ z • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

omit [LieRing.IsNilpotent 𝔷] in
theorem sub_smul_pow_mulVec_conj {g g' z : Matrix ι ι F} (h1 : g * g' = 1) (c : F) (k : ℕ) (v : ι → F) :
    ((z - c • (1 : Matrix ι ι F)) ^ k) *ᵥ (g *ᵥ v) = g *ᵥ (((g' * z * g - c • (1 : Matrix ι ι F)) ^ k) *ᵥ v) := by
  have hs : SemiconjBy g (g' * z * g - c • (1 : Matrix ι ι F)) (z - c • (1 : Matrix ι ι F)) := by
    unfold SemiconjBy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc, ← mul_assoc, h1, one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, (hs.pow_right k).eq]

theorem mulVec_mem_genWeightSpace_conj {g g' : Matrix ι ι F} (h1 : g * g' = 1) (hDataZ : ∀ z ∈ 𝔷, g' * z * g ∈ 𝔷) (χ : 𝔷 → F)
    {v : ι → F} (hWitness : v ∈ genWeightSpace (ι → F) χ) :
    g *ᵥ v ∈ genWeightSpace (ι → F) (fun z : 𝔷 => χ ⟨g' * z.1 * g, hDataZ z.1 z.2⟩) :=
  (mem_genWeightSpace_iff_pow 𝔷 _ _).2 fun z => by
    obtain ⟨k, hk⟩ := (mem_genWeightSpace_iff_pow 𝔷 χ v).1 hWitness ⟨g' * z.1 * g, hDataZ z.1 z.2⟩
    exact ⟨k, (sub_smul_pow_mulVec_conj h1 _ k v).trans ((congrArg (g *ᵥ ·) hk).trans (mulVec_zero g))⟩
end

def centralWeightSpace (𝔨 : LieSubalgebra F (Matrix ι ι F)) (χ : bicommutantCenter 𝔨 → F) : Submodule F (ι → F) :=
  (genWeightSpace (ι → F) χ).toSubmodule

theorem centralWeightSpace_invariant [CharZero F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hOrbitFinite4 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) (χ : bicommutantCenter 𝔨 → F) :
    ∀ x ∈ 𝔲, (centralWeightSpace 𝔨 χ).map x.mulVecLin ≤ centralWeightSpace 𝔨 χ := by
  classical
  by_cases h0 : centralWeightSpace 𝔨 χ = ⊥
  · intro x _
    simp [h0]
  have hind : iSupIndep (centralWeightSpace 𝔨) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F (bicommutantCenter 𝔨) (ι → F))
  letI := hind.fintypeNeBotOfFiniteDimensional
  have hcard := hind.subtype_ne_bot_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  intro x hx
  refine hOrbitFinite4 (centralWeightSpace 𝔨 χ) ?_ x hx
  calc ((fun γ : GL ι F => (centralWeightSpace 𝔨 χ).map γ.1.mulVecLin) '' Γ).encard
      ≤ (Set.range fun i : {χ // centralWeightSpace 𝔨 χ ≠ ⊥} => centralWeightSpace 𝔨 i.1).encard := Set.encard_le_encard ?_
    _ ≤ (Set.univ : Set {χ // centralWeightSpace 𝔨 χ ≠ ⊥}).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = Fintype.card {χ // centralWeightSpace 𝔨 χ ≠ ⊥} := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ Fintype.card ι := by exact_mod_cast hcard
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' : ∀ x ∈ 𝔨, (γ⁻¹ : GL ι F).1 * x * γ.1 ∈ 𝔨 := by simpa using hΓ γ⁻¹ (Γ.inv_mem hγ)
  have hDataZ : ∀ z ∈ bicommutantCenter 𝔨, (γ⁻¹ : GL ι F).1 * z * γ.1 ∈ bicommutantCenter 𝔨 := fun z hz =>
    conj_mem_bicommutantCenter (Units.mul_inv γ) (Units.inv_mul γ) (hΓ γ hγ) hγ' hz
  have hZ' : ∀ z ∈ bicommutantCenter 𝔨, γ.1 * z * (γ⁻¹ : GL ι F).1 ∈ bicommutantCenter 𝔨 := fun z hz =>
    conj_mem_bicommutantCenter (Units.inv_mul γ) (Units.mul_inv γ) hγ' (hΓ γ hγ) hz
  set χ' : bicommutantCenter 𝔨 → F := fun z => χ ⟨(γ⁻¹ : GL ι F).1 * z.1 * γ.1, hDataZ z.1 z.2⟩ with hχ'
  have hχ : (fun z : bicommutantCenter 𝔨 => χ' ⟨γ.1 * z.1 * (γ⁻¹ : GL ι F).1, hZ' z.1 z.2⟩) = χ := by
    funext z
    exact congrArg χ (Subtype.ext (conj_conj_cancel2 (Units.inv_mul γ) z.1))
  have he : (centralWeightSpace 𝔨 χ).map γ.1.mulVecLin = centralWeightSpace 𝔨 χ' := by
    apply le_antisymm
    · rintro _ ⟨v, hWitness, rfl⟩
      exact mulVec_mem_genWeightSpace_conj (bicommutantCenter 𝔨) (Units.mul_inv γ) hDataZ χ hWitness
    · intro u hu
      refine ⟨(γ⁻¹ : GL ι F).1 *ᵥ u, ?_, ?_⟩
      · have := mulVec_mem_genWeightSpace_conj (bicommutantCenter 𝔨) (Units.inv_mul γ) hZ' χ' hu
        rw [hχ] at this
        exact this
      · show γ.1 *ᵥ ((γ⁻¹ : GL ι F).1 *ᵥ u) = u
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hWeightNeBot : centralWeightSpace 𝔨 χ' ≠ ⊥ := by
    rw [← he]
    intro hb
    apply h0
    rw [eq_bot_iff]
    intro v hWitness
    have hm : γ.1.mulVecLin v ∈ (centralWeightSpace 𝔨 χ).map γ.1.mulVecLin := ⟨v, hWitness, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact mulVecLin_injective γ (hm.trans (map_zero _).symm)
  exact ⟨⟨χ', hWeightNeBot⟩, he.symm⟩

theorem semisimple_central_commute [CharZero F] [IsAlgClosed F] {𝔨 𝔲 : LieSubalgebra F (Matrix ι ι F)} (Γ : Subgroup (GL ι F))
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔨, γ.1 * x * (γ⁻¹ : GL ι F).1 ∈ 𝔨)
    (hOrbitFinite4 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) {z : Matrix ι ι F} (hz : z ∈ bicommutantCenter 𝔨)
    (hs : Module.End.IsSemisimple (Matrix.toLin' z)) : ∀ x ∈ 𝔲, z * x = x * z := by
  intro x hx
  have hWeightEigenvector : ∀ (χ : bicommutantCenter 𝔨 → F) (v : ι → F), v ∈ genWeightSpace (ι → F) χ → z *ᵥ v = χ ⟨z, hz⟩ • v := by
    intro χ v hWitness
    have h1 : v ∈ (toEnd F (bicommutantCenter 𝔨) (ι → F) ⟨z, hz⟩).maxGenEigenspace (χ ⟨z, hz⟩) :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ((mem_genWeightSpace _ _ _).1 hWitness ⟨z, hz⟩)
    have hs' : (toEnd F (bicommutantCenter 𝔨) (ι → F) ⟨z, hz⟩).IsSemisimple := hs
    rw [hs'.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h1
    exact h1
  have htop := iSup_genWeightSpace_eq_top F (bicommutantCenter 𝔨) (ι → F)
  have hLeLcs : ∀ v : ι → F, z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v) := by
    intro v
    have hWitness : v ∈ (⨆ χ : bicommutantCenter 𝔨 → F, genWeightSpace (ι → F) χ) := by
      rw [htop]
      exact LieSubmodule.mem_top v
    refine LieSubmodule.iSup_induction (fun χ => genWeightSpace (ι → F) χ)
      (motive := fun v => z *ᵥ (x *ᵥ v) = x *ᵥ (z *ᵥ v)) hWitness ?_ ?_ ?_
    · intro χ w hw
      have hxw : x *ᵥ w ∈ genWeightSpace (ι → F) χ := centralWeightSpace_invariant Γ hΓ hOrbitFinite4 χ x hx ⟨w, hw, rfl⟩
      rw [hWeightEigenvector χ _ hxw, hWeightEigenvector χ w hw, mulVec_smul]
    · simp
    · intro a b ha hb
      simp only [mulVec_add, ha, hb]
  have e : Matrix.toLin' (z * x) = Matrix.toLin' (x * z) :=
    LinearMap.ext fun v => by simpa [mulVec_mulVec] using hLeLcs v
  exact Matrix.toLin'.injective e

theorem isSemisimple_of_integer_roots [CharZero F] {c : ℕ} {x : Matrix ι ι F} (h : residualTerm2 c x) : Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hp : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) = 0 := by
    have h' : Polynomial.aeval x (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 := h
    rw [← Polynomial.aeval_map_algebraMap F] at h'
    simpa [Polynomial.map_prod] using h'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F))) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    intro a _ b _ e
    exact_mod_cast e
  · have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom x
      (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C (i : F)))
    rw [hp, map_zero] at this
    exact this

theorem isSemisimple_of_span_integer_roots [CharZero F] {𝔱 : LieSubalgebra F (Matrix ι ι F)} (hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s)
    (hMinRank : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, residualTerm2 c x}) {x : Matrix ι ι F} (hx : x ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLin' x) := by
  have hle : Submodule.span F {x ∈ 𝔱 | ∃ c, residualTerm2 c x} ≤ 𝔱.toSubmodule := Submodule.span_le.2 fun y hy => hy.1
  have hx' := hMinRank hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_, c, hc⟩ := hy
    exact isSemisimple_of_integer_roots hc
  | zero =>
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  | add a b ha hb iha ihb =>
    rw [map_add]
    refine Module.End.IsSemisimple.add_of_commute ?_ iha ihb
    exact (map_mul (Matrix.toLinAlgEquiv' (R := F) (n := ι)) a b).symm.trans
      ((congrArg _ (hab a (hle ha) b (hle hb))).trans (map_mul _ b a))
  | smul t a ha iha =>
    rw [map_smul]
    exact Module.End.IsSemisimple_smul t iha

end FieldTransport

theorem isKilling_intermediate_of_cartan (hw : WeylCompleteReducibility) (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
    (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)) (hu : LieAlgebra.IsKilling F 𝔲)
    (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (h3 : 𝔫 ≤ 𝔲) (h4 : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, residualTerm2 c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) (hCentralizerTrivial : ∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0)
    (hΓ : ∀ γ ∈ Γ, ∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥)
    (hOrbitFinite4 : ∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
      ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) : LieAlgebra.IsKilling F 𝔥 := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h2 (h1 hs))).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI := complementedLattice_of_finite_orbits 𝔥 hw hu (h2.trans h3) Γ hΓ hOrbitFinite4
  refine isKilling_of_trivial_center 𝔥 fun a ha => ?_
  have hCommutesWithH : ∀ x ∈ 𝔥, a.1 * x = x * a.1 := fun x hx => by
    have e : x * a.1 - a.1 * x = 0 := by simpa [Ring.lie_def] using congrArg Subtype.val (ha ⟨x, hx⟩)
    exact (sub_eq_zero.1 e).symm
  have hat : a.1 ∈ 𝔱 := (h5 a.1 (h2 a.2)).2 fun t ht => by
    rw [Ring.lie_def, hCommutesWithH t (h1 ht), sub_self]
  have hDataZ : a.1 ∈ bicommutantCenter 𝔥 := ⟨hCommutesWithH, fun c hc => (hc a.1 a.2).symm⟩
  have hu' := semisimple_central_commute Γ hΓ hOrbitFinite4 hDataZ (isSemisimple_of_span_integer_roots hab h4 hat)
  exact Subtype.ext (hCentralizerTrivial a.1 hat fun x hx => by rw [Ring.lie_def, hu' x (h3 hx), sub_self])

section LieProducts
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem lie_eq_zero_of_double_lie_semisimple [CharZero F] [IsAlgClosed F] {t : Matrix ι ι F} (ht : Module.End.IsSemisimple (Matrix.toLin' t))
    {x : Matrix ι ι F} (h : ⁅t, ⁅t, x⁆⁆ = 0) : ⁅t, x⁆ = 0 := by
  set y := ⁅t, x⁆ with hy
  have hTMulYEq : t * y = y * t := by
    have := h
    rw [Ring.lie_def, sub_eq_zero] at this
    exact this
  have hWitness : ∀ μ : F, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' t) μ, y *ᵥ v = 0 := by
    intro μ v hWitness
    have hv' : t *ᵥ v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 hWitness
    have e1 : y *ᵥ v = t *ᵥ (x *ᵥ v) - μ • (x *ᵥ v) := by
      rw [hy, Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv', mulVec_smul]
    have e2 : t *ᵥ (y *ᵥ v) = μ • (y *ᵥ v) := by
      rw [mulVec_mulVec, hTMulYEq, ← mulVec_mulVec, hv', mulVec_smul]
    have hm : x *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' t) μ := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [pow_two, Module.End.mul_apply]
      have a1 : (Matrix.toLin' t - μ • (1 : Module.End F (ι → F))) (x *ᵥ v) = y *ᵥ v := by
        rw [e1]
        simp
      rw [a1]
      simp [e2]
    rw [ht.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hm
    rw [e1]
    have : t *ᵥ (x *ᵥ v) = μ • (x *ᵥ v) := by simpa using hm
    rw [this, sub_self]
  have htop := ht.iSup_eigenspace_eq_top
  have hLeLcs : ∀ v, y *ᵥ v = 0 := by
    intro v
    have hVMemSupEigenspace : v ∈ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' t) μ := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => y *ᵥ v = 0) _ hVMemSupEigenspace (fun μ w hw => hWitness μ w hw) (by simp) ?_
    intro a b ha hb
    rw [mulVec_add, ha, hb, add_zero]
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using hLeLcs v)

abbrev restrictToSubalgebra (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F 𝔫 := 𝔱.comap 𝔫.incl

theorem isCartanSubalgebra_restrict [CharZero F] [IsAlgClosed F] {𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)} (h : 𝔱 ≤ 𝔫)
    (hMinRank : 𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, residualTerm2 c x})
    (h5 : ∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : (restrictToSubalgebra 𝔱 𝔫).IsCartanSubalgebra := by
  have hab : ∀ s ∈ 𝔱, ∀ t ∈ 𝔱, s * t = t * s := fun s hs t ht => by
    have e : t * s - s * t = 0 := by simpa [Ring.lie_def] using (h5 s (h hs)).1 hs t ht
    exact (sub_eq_zero.1 e).symm
  haveI : IsLieAbelian (restrictToSubalgebra 𝔱 𝔫) := ⟨fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    show a.1.1 * b.1.1 - b.1.1 * a.1.1 = 0
    rw [hab a.1.1 a.2 b.1.1 b.2, sub_self]⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hx
  show x.1 ∈ 𝔱
  refine (h5 x.1 x.2).2 fun t ht => ?_
  have hm : ⁅t, x.1⁆ ∈ 𝔱 := hx ⟨t, h ht⟩ ht
  have h2 : ⁅t, ⁅t, x.1⁆⁆ = 0 := by
    rw [Ring.lie_def, hab t ht _ hm, sub_self]
  exact lie_eq_zero_of_double_lie_semisimple (isSemisimple_of_span_integer_roots hab hMinRank ht) h2
end LieProducts

section LieMembership
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] subalgebraLieRingModule subalgebra_lieModule

theorem commute_projection_of_invariant {p q : Submodule F (ι → F)} (hpq : IsCompl p q) (f : Module.End F (ι → F))
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) : f * p.projection q hpq = p.projection q hpq * f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show v ∈ p ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
  simp only [Module.End.mul_apply, map_add, Submodule.projection_apply_of_mem_left hpq ha,
    Submodule.projection_apply_of_mem_right hpq hb, Submodule.projection_apply_of_mem_left hpq (hp a ha),
    Submodule.projection_apply_of_mem_right hpq (hq b hb), map_zero, add_zero]

variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(restrictToSubalgebra 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => restrictToSubalgebra 𝔱 𝔫

theorem mem_genWeightSpace_cartan_iff (μ : 𝐇 → F) (v : ι → F) : v ∈ genWeightSpace (ι → F) μ ↔
    ∀ h : 𝐇, ∃ k : ℕ, ((h.1.1 - μ h • (1 : Matrix ι ι F)) ^ k) *ᵥ v = 0 := by
  rw [mem_genWeightSpace]
  refine forall_congr' fun h => exists_congr fun k => ?_
  show ((toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F))) ^ k) v = 0 ↔ _
  have e : toEnd F 𝐇 (ι → F) h - μ h • (1 : Module.End F (ι → F)) =
      Matrix.toLinAlgEquiv' (R := F) (n := ι) (h.1.1 - μ h • 1) := by
    rw [map_sub, map_smul, map_one]
    rfl
  rw [e, ← map_pow]
  rfl

def weightSpaceSum (S : Set (𝐇 → F)) : Submodule F (ι → F) := ⨆ μ ∈ S, (genWeightSpace (ι → F) μ).toSubmodule

theorem weightSpaceSum_isCompl (S : Set (𝐇 → F)) : IsCompl (weightSpaceSum 𝔱 𝔫 S) (weightSpaceSum 𝔱 𝔫 Sᶜ) := by
  have hind : iSupIndep fun μ : 𝐇 → F => (genWeightSpace (ι → F) μ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace F 𝐇 (ι → F))
  refine ⟨hind.disjoint_biSup_biSup disjoint_compl_right, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  have htop : (⨆ μ : 𝐇 → F, (genWeightSpace (ι → F) μ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top F 𝐇 (ι → F), LieSubmodule.top_toSubmodule]
  rw [← htop]
  refine iSup_le fun μ => ?_
  by_cases h : μ ∈ S
  · exact le_sup_of_le_left (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) h)
  · exact le_sup_of_le_right (le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) (show μ ∈ Sᶜ from h))

theorem weightSpaceSum_invariant (S : Set (𝐇 → F)) (f : Module.End F (ι → F)) (σ : (𝐇 → F) → (𝐇 → F))
    (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, f v ∈ genWeightSpace (ι → F) (σ μ)) :
    (∀ v ∈ weightSpaceSum 𝔱 𝔫 S, f v ∈ weightSpaceSum 𝔱 𝔫 S) ∧ ∀ v ∈ weightSpaceSum 𝔱 𝔫 Sᶜ, f v ∈ weightSpaceSum 𝔱 𝔫 Sᶜ := by
  have key : ∀ T : Set (𝐇 → F), (∀ μ, σ μ ∈ T ↔ μ ∈ T) → weightSpaceSum 𝔱 𝔫 T ≤ (weightSpaceSum 𝔱 𝔫 T).comap f :=
    fun T hT => iSup₂_le fun μ hμ v hWitness =>
      le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) ((hT μ).2 hμ) (hf μ v hWitness)
  exact ⟨fun v hWitness => key S hσ hWitness, fun v hWitness => key Sᶜ (fun μ => not_congr (hσ μ)) hWitness⟩

def weightProjection (S : Set (𝐇 → F)) : Matrix ι ι F :=
  LinearMap.toMatrix' ((weightSpaceSum 𝔱 𝔫 S).projection (weightSpaceSum 𝔱 𝔫 Sᶜ) (weightSpaceSum_isCompl 𝔱 𝔫 S))

theorem toLin_weightProjection (S : Set (𝐇 → F)) : Matrix.toLin' (weightProjection 𝔱 𝔫 S) =
    (weightSpaceSum 𝔱 𝔫 S).projection (weightSpaceSum 𝔱 𝔫 Sᶜ) (weightSpaceSum_isCompl 𝔱 𝔫 S) :=
  Matrix.toLin'_toMatrix' _

theorem weightProjection_commute (S : Set (𝐇 → F)) (x : Matrix ι ι F) (σ : (𝐇 → F) → (𝐇 → F)) (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ S)
    (hf : ∀ μ, ∀ v ∈ genWeightSpace (ι → F) μ, x *ᵥ v ∈ genWeightSpace (ι → F) (σ μ)) :
    weightProjection 𝔱 𝔫 S * x = x * weightProjection 𝔱 𝔫 S := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, toLin_weightProjection]
  obtain ⟨h1, h2⟩ := weightSpaceSum_invariant 𝔱 𝔫 S (Matrix.toLin' x) σ hσ (fun μ v hWitness => by simpa using hf μ v hWitness)
  exact (commute_projection_of_invariant _ _ h1 h2).symm

theorem weightProjection_isSemisimple (S : Set (𝐇 → F)) : Module.End.IsSemisimple (Matrix.toLin' (weightProjection 𝔱 𝔫 S)) := by
  classical
  rw [toLin_weightProjection]
  set p := (weightSpaceSum 𝔱 𝔫 S).projection (weightSpaceSum 𝔱 𝔫 Sᶜ) (weightSpaceSum_isCompl 𝔱 𝔫 S) with hp
  have hPIdempotent : p * p = p := LinearMap.ext fun v =>
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ v)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ i ∈ ({0, 1} : Finset F), (Polynomial.X - Polynomial.C i)) ?_ ?_
  · apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_prod_X_sub_C_iff']
    exact Set.injOn_id _
  · rw [Finset.prod_pair zero_ne_one]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero, map_one]
    rw [mul_sub, mul_one, hPIdempotent, sub_self]
end LieMembership

section PairedSubalgebras
variable {F ι : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
attribute [local instance] subalgebraLieRingModule subalgebra_lieModule
variable (𝔱 𝔫 : LieSubalgebra F (Matrix ι ι F)) [(restrictToSubalgebra 𝔱 𝔫).IsCartanSubalgebra]
local notation "𝐇" => restrictToSubalgebra 𝔱 𝔫

def subalgebraLieSubmodule (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) : LieSubmodule F 𝐇 𝔫 where
  carrier := {y | y.1 ∈ 𝔥}
  add_mem' := fun ha hb => 𝔥.add_mem ha hb
  zero_mem' := 𝔥.zero_mem
  smul_mem' := fun c _ ha => 𝔥.smul_mem c ha
  lie_mem := fun {h _} hy => 𝔥.lie_mem (h1 h.2) hy

def rootLattice2 (𝔥 : LieSubalgebra F (Matrix ι ι F)) : AddSubgroup (𝐇 → F) :=
  AddSubgroup.closure {χ | ∃ e ∈ rootSpace 𝐇 χ, e ≠ 0 ∧ e.1 ∈ 𝔥}

def rootLatticeCoset (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ : 𝐇 → F) : Set (𝐇 → F) := {μ | μ - μ₀ ∈ rootLattice2 𝔱 𝔫 𝔥}

theorem add_mem_rootLatticeCoset_iff (𝔥 : LieSubalgebra F (Matrix ι ι F)) (μ₀ χ : 𝐇 → F) (hχ : χ ∈ rootLattice2 𝔱 𝔫 𝔥) (μ : 𝐇 → F) :
    χ + μ ∈ rootLatticeCoset 𝔱 𝔫 𝔥 μ₀ ↔ μ ∈ rootLatticeCoset 𝔱 𝔫 𝔥 μ₀ := by
  show χ + μ - μ₀ ∈ rootLattice2 𝔱 𝔫 𝔥 ↔ μ - μ₀ ∈ rootLattice2 𝔱 𝔫 𝔥
  rw [add_sub_assoc]
  exact (rootLattice2 𝔱 𝔫 𝔥).add_mem_cancel_left hχ

theorem weightProjection_mem_bicommutantCenter (𝔥 : LieSubalgebra F (Matrix ι ι F)) (h1 : 𝔱 ≤ 𝔥) (h2 : 𝔥 ≤ 𝔫) (μ₀ : 𝐇 → F) :
    weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ₀) ∈ bicommutantCenter 𝔥 := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · have hX : (⟨x, h2 hx⟩ : 𝔫) ∈ subalgebraLieSubmodule 𝔱 𝔫 𝔥 h1 := hx
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := subalgebraLieSubmodule 𝔱 𝔫 𝔥 h1)] at hX
    exact LieSubmodule.iSup_induction _
      (motive := fun y : 𝔫 => weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ₀) * y.1 = y.1 * weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ₀)) hX
      (fun χ y hy => by
        obtain ⟨hYMemLeft, hyMemLie⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
        by_cases hy0 : y = 0
        · subst hy0
          simp
        refine weightProjection_commute 𝔱 𝔫 _ y.1 (fun μ => (χ : 𝐇 → F) + μ)
          (add_mem_rootLatticeCoset_iff 𝔱 𝔫 𝔥 μ₀ χ (AddSubgroup.subset_closure ⟨y, hyMemLie, hy0, hYMemLeft⟩)) ?_
        intro μ v hWitness
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace hyMemLie hWitness)
      (by simp)
      (fun a b ha hb => by
        show weightProjection 𝔱 𝔫 _ * (a.1 + b.1) = (a.1 + b.1) * weightProjection 𝔱 𝔫 _
        rw [mul_add, add_mul, ha, hb])
  · refine weightProjection_commute 𝔱 𝔫 _ c (fun μ => μ) (fun μ => Iff.rfl) ?_
    intro μ v hWitness
    show c *ᵥ v ∈ genWeightSpace (ι → F) μ
    rw [mem_genWeightSpace_cartan_iff] at hWitness ⊢
    intro h
    obtain ⟨k, hk⟩ := hWitness h
    refine ⟨k, ?_⟩
    have hcomm : Commute c (h.1.1 - μ h • (1 : Matrix ι ι F)) := by
      unfold Commute SemiconjBy
      rw [mul_sub, sub_mul, hc h.1.1 (h1 h.2), mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mulVec_mulVec, ← (hcomm.pow_right k).eq, ← mulVec_mulVec, hk, mulVec_zero]

theorem weight_mem_rootLattice (𝔥 : LieSubalgebra F (Matrix ι ι F))
    (hP : ∀ μ₀ : 𝐇 → F, ∀ x ∈ 𝔫, weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ₀) * x = x * weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ₀))
    (α : Weight F 𝐇 𝔫) : (α : 𝐇 → F) ∈ rootLattice2 𝔱 𝔫 𝔥 := by
  obtain ⟨e, he, he0⟩ := α.exists_ne_zero
  have hex : ∃ μ : 𝐇 → F, ∃ w ∈ genWeightSpace (ι → F) μ, e.1 *ᵥ w ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply he0
    have hLeLcs : ∀ v : ι → F, e.1 *ᵥ v = 0 := by
      intro v
      have hWitness : v ∈ ⨆ μ : 𝐇 → F, genWeightSpace (ι → F) μ := by
        rw [iSup_genWeightSpace_eq_top F 𝐇 (ι → F)]
        exact LieSubmodule.mem_top v
      exact LieSubmodule.iSup_induction _ (motive := fun v => e.1 *ᵥ v = 0) hWitness (fun μ w hw => hno μ w hw)
        (mulVec_zero _) (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero])
    apply Subtype.ext
    exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using hLeLcs v)
  obtain ⟨μ, w, hw, hwNe⟩ := hex
  by_contra hα
  have hμ : μ ∈ rootLatticeCoset 𝔱 𝔫 𝔥 μ := by
    show μ - μ ∈ rootLattice2 𝔱 𝔫 𝔥
    rw [sub_self]
    exact zero_mem _
  have hwMem : w ∈ weightSpaceSum 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ) :=
    le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule) hμ hw
  have hEwMemCompl : e.1 *ᵥ w ∈ weightSpaceSum 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ)ᶜ := by
    refine le_biSup (fun μ => (genWeightSpace (ι → F) μ).toSubmodule)
      (show (α : 𝐇 → F) + μ ∈ (rootLatticeCoset 𝔱 𝔫 𝔥 μ)ᶜ from ?_) (lie_mem_genWeightSpace_of_mem_genWeightSpace he hw)
    intro hm
    apply hα
    have : (α : 𝐇 → F) + μ - μ ∈ rootLattice2 𝔱 𝔫 𝔥 := hm
    simpa using this
  have hc := congrArg (fun M => M *ᵥ w) (hP μ e.1 e.2)
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hc
  have p1 : weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ) *ᵥ w = w := by
    have := congrArg (fun f => f w) (toLin_weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_left _ hwMem
  have p2 : weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ) *ᵥ (e.1 *ᵥ w) = 0 := by
    have := congrArg (fun f => f (e.1 *ᵥ w)) (toLin_weightProjection 𝔱 𝔫 (rootLatticeCoset 𝔱 𝔫 𝔥 μ))
    simp only [Matrix.toLin'_apply] at this
    rw [this]
    exact Submodule.projection_apply_of_mem_right _ hEwMemCompl
  rw [p1, p2] at hc
  exact hwNe hc.symm
end PairedSubalgebras

section AmbientLie
theorem root_mem_of_closed_sum {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] (S : Set ι)
    (hneg : ∀ i ∈ S, ∀ k, P.root k = -P.root i → k ∈ S)
    (hRootClosed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root k = P.root i + P.root j → k ∈ S) :
    ∀ (l : List ι), (∀ j ∈ l, j ∈ S) → ∀ i, P.root i = (l.map P.root).sum → i ∈ S := by
  classical
  let B := P.posRootForm ℤ
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl i hi
  have hsum : B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩ =
      (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum := by
    apply (algebraMap ℤ K).injective_int
    rw [B.algebraMap_posForm, map_list_sum, List.map_map]
    simp only [Function.comp_def, B.algebraMap_posForm]
    show B.form (P.root i) (P.root i) = _
    rw [hi, map_list_sum, List.map_map]
    rfl
  have hpos := B.zero_lt_posForm_apply_root i
  rw [hsum] at hpos
  have aux : ∀ l' : List ℤ, (∀ x ∈ l', x ≤ 0) → l'.sum ≤ 0 := fun l' h => by
    induction l' with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons]
      exact add_nonpos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  obtain ⟨j, hjl, hj⟩ : ∃ j ∈ l, 0 < P.pairingIn ℤ i j := by
    by_contra hno
    push_neg at hno
    have : (l.map fun j => B.posForm ⟨P.root i, Submodule.subset_span (Set.mem_range_self i)⟩
        ⟨P.root j, Submodule.subset_span (Set.mem_range_self j)⟩).sum ≤ 0 :=
      aux _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact (B.posForm_apply_root_root_le_zero_iff i j).2 (hno j hj)
    exact absurd hpos (not_lt.2 this)
  by_cases hij : i = j
  · exact hij ▸ hl j hjl
  obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hj hij
  have hPermErase := List.perm_cons_erase hjl
  have hk' : P.root k = ((l.erase j).map P.root).sum := by
    rw [hk, hi, (hPermErase.map P.root).sum_eq, List.map_cons, List.sum_cons, add_sub_cancel_left]
  have hlen : (l.erase j).length < n := by
    rw [← hn, List.length_erase_of_mem hjl]
    exact Nat.pred_lt (List.length_pos_of_mem hjl).ne'
  have hRecursive := ih _ hlen (l.erase j) rfl (fun x hx => hl x (List.mem_of_mem_erase hx)) k hk'
  exact hRootClosed k hRecursive j (hl j hjl) i (by rw [hk]; abel)
end AmbientLie

end PureShimura2.BinaryPolynomial2.pointAtSix
