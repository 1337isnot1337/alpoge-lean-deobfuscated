/- Reading edition
Collects transport of nondegeneracy along equivalences, monotonicity of probabilities,
entropy bounds for local variables, a binary entropy comparison, and existence of nearby
uniform residues modulo a small modulus.
-/

module

public import P.AuxiliaryBounds.M.ModularTripleFiltrationEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open PrimeCoordinates

section Uniform2
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem nondegenerate_comp_equiv {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) : Uniform2 fun ω => e (E ω) :=
  Locality.nondegenerate_comp_equiv h e

theorem nondegenerate_unit {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun ω (_ : Unit) => E ω :=
  nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem nondegenerate_fin_two_iff {E : Fin 2 → SampleDomain → Γ} : (Uniform2 fun ω α => E α ω) ↔ Uniform2 (pair2 (E 0) (E 1)) := by
  refine ⟨fun h => nondegenerate_comp_equiv h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert nondegenerate_comp_equiv h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem nondegenerate_add [AddCommGroup Γ] {A B : SampleDomain → Γ} (h : Uniform2 (pair2 A B)) :
    Uniform2 (pair2 (fun ω => A ω + B ω) B) :=
  nondegenerate_comp_equiv h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem prob_mem_le_card_div {E : SampleDomain → Γ} (h : Uniform2 E) (A : Finset Γ) :
    prob (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (Locality.prob_uniform_pred h fun x : Γ => x ∈ A).trans_le ?_
  unfold FiniteEntropy.prob
  gcongr
  exact fun x hx => by simpa using hx

theorem entropy_le_log_card2 [AddCommGroup Γ] {Z : SampleDomain → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [Locality.entropy_eq_local_entropy hI]
  exact FiniteEntropy.entropy_le_log_card _

end Uniform2

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := Locality.prob_nonneg A

theorem prob_mono {A A' : SampleDomain → Prop} (h : ∀ ω, A ω → A' ω) : prob A ≤ prob A' :=
  measureReal_mono fun ω => h ω

theorem entropy_sub_mod_le_log_two {S : SampleDomain → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : SampleDomain → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.of_determined fun _ _ e => by simp only [e]
  have hC : Loc C := h.of_determined fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (pair2 (fun ω => S ω % q) C) := entropy_le_of_measurable (hR.pair2 hC) fun ω ω' e => by
    simp only [pair2, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := joint_entropy_le_add hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using entropy_le_log_card2 hC
  linarith

theorem binEntropy_add_mul_mono {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem digitCoord_lt {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : digitCoord q l ω < q :=
  (ω (digitIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zmodEquivFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def digitCoordFin {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : Fin q := ⟨digitCoord q l ω, digitCoord_lt hq l ω⟩
theorem nondegenerate_digitCoordFin_pair {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : Uniform2 (pair2 (digitCoordFin hq l₁) (digitCoordFin hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := nondegenerate_fin_two_iff.1 (nondegenerate_coord_family hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert nondegenerate_comp_equiv hc ((zmodEquivFin q).prodCongr (zmodEquivFin q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (digitCoord_lt hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (digitCoord_lt hq l₂ ω)).symm)

def finProdSwapEquiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_glb_finite_approx {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : SampleDomain → Γ}
    {X : SampleDomain → Fin q} {Z : SampleDomain → Δ} (hu : Uniform2 (pair2 X Z)) (hi : Indep E (pair2 X Z)) :
    ∃ Y : SampleDomain → Fin M, Uniform2 (pair2 Y Z) ∧ Indep E (pair2 Y Z) ∧
      prob (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := Locality.nondegenerate_fst_of_pair hu
  have tail : prob (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (prob_mem_le_card_div hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : SampleDomain → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      prob (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (prob_mono fun ω hNotY => not_lt.1 fun lt => hNotY (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, nondegenerate_comp_equiv (Locality.nondegenerate_snd_of_pair hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (Locality.factors_through_self E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [pair2, Prod.mk.injEq] at e
    simp [pair2, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := Locality.exists_common_dependence hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : SampleDomain → Fin M := fun ω => zmodEquivFin M (coord2 M k ω)
  have hU : Uniform2 U := nondegenerate_comp_equiv (nondegenerate_comp_equiv
    (nondegenerate_coord_family hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmodEquivFin M)
  have hDependsOn : DependsOn U ({digitIndex M k} : Finset CoordSlot) := fun ω ω' e => by
    simp only [U, coord2, e (digitIndex M k) (by simp)]
  have hDisjoint : Disjoint I {digitIndex M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := pair2 (pair2 X Z) U
  have hW : Uniform2 W := nondegenerate_pair_iff.2 ⟨hu, hU, indep_of_disjoint_supports hXZ hDependsOn hDisjoint⟩
  have hIndep : Indep E W :=
    ((indep_of_disjoint_supports hDependsOn (Locality.pair_dependsOn hE hXZ) hDisjoint.symm).box_assoc2 hi).2.mono
      (Locality.factors_through_self E) fun ω ω' e => by
        simp only [W, pair2, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((finProdSwapEquiv h (w.1.1, w.2)).1, w.1.2), (finProdSwapEquiv h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((finProdSwapEquiv h).symm (w.1.1, w.2)).1, w.1.2), ((finProdSwapEquiv h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (finProdSwapEquiv h (X ω, U ω)).1, Locality.nondegenerate_fst_of_pair (nondegenerate_comp_equiv hW K),
    hIndep.mono (Locality.factors_through_self E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [finProdSwapEquiv, lt]⟩
  simp only [W, pair2, Prod.mk.injEq] at e
  simp only [pair2, e]

theorem exists_truncated_coupling {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : SampleDomain → Γ} (hi : Indep E (pair2 (digitCoord q l₁) (digitCoord q l₂))) :
    ∃ Y : SampleDomain → ℕ, (∀ ω, Y ω < q) ∧ Uniform2 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pair2 (fun ω => Y ω / N) (digitCoord q l₂)) ∧
      Indep E (pair2 Y (digitCoord q l₂)) ∧
      prob (fun ω => digitCoord q l₁ ω ≠ Y ω) ≤ N / q := by
  have hNPos := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN hNPos) hNPos
  have hi' : Indep E (pair2 (digitCoordFin hq l₁) (digitCoordFin hq l₂)) :=
    hi.mono (Locality.factors_through_self E) fun ω ω' e => by
      simp_all [pair2, digitCoordFin, digitCoord]
  obtain ⟨Y, hu, hYSpec, hpr⟩ := exists_glb_finite_approx hM (Nat.div_mul_le_self q N) (nondegenerate_digitCoordFin_pair hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : Uniform2 (pair2 (fun ω => (F ω).2) (pair2 (fun ω => (F ω).1) (digitCoordFin hq l₂))) :=
    nondegenerate_comp_equiv hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := nondegenerate_pair_iff.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmodEquivFin N).symm (F ω).2 := fun ω => by
    simp [zmodEquivFin, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using nondegenerate_comp_equiv hm (zmodEquivFin N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [pair2, digitCoordFin, digitCoord, F, finProdFinEquiv, Fin.ext_iff]
  · refine hYSpec.mono (Locality.factors_through_self E) fun ω ω' e => ?_
    simp_all [pair2, digitCoordFin, digitCoord]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q hNPos
    rw [mul_comm] at h₁
    gcongr
    omega

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
