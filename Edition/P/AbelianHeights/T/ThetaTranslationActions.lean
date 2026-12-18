/- Reading edition
Lift entries modulo M² to their canonical integer representatives. Use
faithfulness of the translation action to characterize Galois invariance of
evaluations on a fixed field by membership of a difference in a lattice.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace GaloisLatticeCorrespondence
open Module

variable {g M : ℕ}

theorem period_map_add2 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    remaining_condition τ (q + q') = remaining_condition τ q + remaining_condition τ q' := by
  simp only [remaining_condition, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def integerLabelLift (a : LevelSquaredLabel g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zmod_cast_cutoff_eq [NeZero (M ^ 2)] (a : LevelSquaredLabel g M) : (fun j => ((integerLabelLift a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [integerLabelLift]

section Group
variable {E H : Type} [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] (Θ : ThetaGroup E H)

theorem translate_zero_apply (y : E) : Θ.t 0 y = y := by
  have h := Θ.t_add2 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem translate_injective {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.t_add2 b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem theta_translation_spec : thetaTranslationStep := by
  classical
  intro hFAux _ hVLoc _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz hUnfold
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have hMNe : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, hEvZ, -, -⟩ := hVLoc g M hM τ hEven hτ E x hx z ev hz
  have hw : IsScaledThetaEvaluation τ x w ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp ev) := (hEvZ σ w).1 hUnfold
  obtain ⟨hWFixed, -, hWBound, -⟩ := hVLoc g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[AlgebraicNumbers3] E) := by
      obtain ⟨hFixed, hFixedSpec⟩ := hFAux E (LevelSquaredLabel g M) Θ
      obtain ⟨Fg, hFg⟩ := hFixed G
      have hThetaId : Θ.isFixedFieldOf ⊥ (AlgHom.id AlgebraicNumbers3 E) := fun y => by simp [translate_zero_apply]
      obtain ⟨_, hrank, -⟩ := hFixedSpec Fg E ⊥ G (AlgHom.id AlgebraicNumbers3 E) Fg.val bot_le hThetaId hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let thetaAlgHom : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra hNonzero
      push_neg at hNonzero
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (thetaAlgHom a)
      have key : ∀ a : G, ρ ≠ ι.comp (thetaAlgHom a) := fun a h => hNonzero a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (translate_injective Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have hWitness := hT.value (integerLabelLift a) z ev hz
    rw [zmod_cast_cutoff_eq, ← ha] at hWitness
    obtain ⟨m, hm⟩ := (hWBound _).1 hWitness
    refine (hR (w - z)).2 ⟨fun j => integerLabelLift a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = remaining_condition τ (fun j => (integerLabelLift a j : ℚ) / M) + remaining_condition τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← period_map_add2]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [integerLabelLift, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, hnSpec⟩ := (hR (w - z)).1 hΛ
    have hWitness := hT.value n z ev hz
    have hzw : z + remaining_condition τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at hWitness
    have h := DFunLike.congr_fun (hWFixed _ hWitness) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ hnSpec] at h
    exact h.symm

end GaloisLatticeCorrespondence
end ArithmeticCore.AbelianHeights2.Dual
