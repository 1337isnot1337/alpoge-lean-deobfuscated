/- Reading edition
Defines resolutions of ideals and twist bounds for graded complexes, proves the threshold
t+1−r is primitive recursive and sufficient for Čech exactness and flatness, and checks
the one-variable Koszul example.
-/

module
public import P.AbelianHeights.M.MainFlatnessAssembly
public import P.AbelianHeights.O.OneVariableKoszulExample
public import P.AbelianHeights.P.ProjectiveChartsAndCechStatements
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AlgebraicTools

namespace AlgebraicTools.GradedFreeComplex

variable {ι B : Type} [CommRing B] (C : GradedFreeComplex ι B)

structure ResolvesIdeal (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  twist_zero : ∀ k, C.twist 0 k = 0
  degreeZeroCondition : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def twistsBoundedBy (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end AlgebraicTools.GradedFreeComplex

namespace WittVectors2

def succSub (t r : ℕ) : ℕ := t + 1 - r

def regularityThresholdWorks (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.ResolvesIdeal 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀) → C.twistsBoundedBy (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      CechCocycleIsCoboundary (mulVarTensor 𝔞 (ν →₀ B')) (gradedImageTensor 𝔞 (ν →₀ B')) q m

theorem primrec_fullImageThreshold : Primrec₂ succSub :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem computable_fullImageThreshold : Computable₂ succSub := primrec_fullImageThreshold.to_comp

theorem regularityThresholdWorks.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : regularityThresholdWorks n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : regularityThresholdWorks n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex hTwistLt hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex hTwistLt hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : GradedFreeComplex ι B}

theorem exists_twist_bound2 (C : GradedFreeComplex ι B) (r : ℕ) : ∃ t, C.twistsBoundedBy r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem isExactAbove_of_exact {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.isExactAbove j d₀ :=
  fun _ _ v _ hv => h v hv

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem hasCechLift_of_twist_bound (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀)
    (hTwistLt : C.twistsBoundedBy (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.hasCechLift 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact cech_vanishing_below_card ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (hTwistLt _ (Nat.sub_le _ _) l).trans_lt hm
  · exact descent_trivial_above_card C n m hn

theorem flat_block_of_twist_bound (hC : C.ResolvesIdeal 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀)
    (hTwistLt : C.twistsBoundedBy (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.blockOfSubmodules m) :=
  graded_cokernel_flat flat_zero_of_bounded_exact ι B C m
    (fun n _ => hasCechLift_of_twist_bound hex hTwistLt hm n)
    fun J hJProp => flat_supportedGradedCokernel ι B C 𝔞 hC.twist_zero hC.degreeZeroCondition hloc J hJProp m

theorem cech_exact_after_base_change (hC : C.ResolvesIdeal 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀)
    (hTwistLt : C.twistsBoundedBy (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : succSub t (Fintype.card ι) ≤ m) : SlotRelation.cechExactAt (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.baseChange2 φ).isExactAbove j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    exactness_baseChange_of_flat ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => flat_block_of_twist_bound hC hex hTwistLt hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact cech_lift_from_resolution ι R (C.baseChange2 φ) (𝔞.map (map φ)) hC.rank_zero
    hC.twist_zero (presentation_baseChange ι B R φ C 𝔞 hC.degreeZeroCondition) q m
    (hasCechLift_of_twist_bound hex' hTwistLt (by unfold succSub at hm; omega) q)

end

theorem fullImageThreshold_works : regularityThresholdWorks succSub := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex hTwistLt hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine liftProperty_no_vars ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, succSub] at hm
    omega
  exact liftProperty_of_scalar_lift ι B B' ν 𝔞 q m
    (cech_exact_after_base_change hC hex hTwistLt hloc (algebraMap B B') q hm)

theorem succ_threshold_works : regularityThresholdWorks fun t _ => t + 1 :=
  fullImageThreshold_works.mono fun _ _ => Nat.sub_le _ _

theorem koszul_one_variable_resolves (B : Type) [CommRing B] :
    (koszulOneVariable B).ResolvesIdeal (Ideal.span {X 0}) ∧
      (koszulOneVariable B).twistsBoundedBy 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end WittVectors2

end ArithmeticCore.AbelianHeights2
