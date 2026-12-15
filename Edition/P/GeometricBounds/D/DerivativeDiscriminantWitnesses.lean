/- Reading edition
Establishes the required monic pole orders and coprimality to prove existence, uniqueness,
and compatibility with ring maps for derivative discriminant witnesses of standard
filtrations.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.P.PerturbedPoleGenerators

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.DerivativeDiscriminantWitnesses
open ArithmeticCore.MilnorWood2.Genus2

variable {R : Type} [CommRing R] {g : ℕ}

private theorem lower_index_coeff_zero {C : SaturatedFiltration R g} (hC : C.IsStandard) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [StandardFiltrationRing.basis_coeff_neg_nongap hC (StandardFiltrationRing.not_mem_gaps_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem monic_pole_add_of_coeff_zero {k : ℕ} {x y : R⸨X⸩} (hx : IsMonicPole k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    IsMonicPole k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem is_monic_pole_map2 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : IsMonicPole k x) :
    IsMonicPole k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem two_genus_coprime_succ (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem four_genus_add_two_coprime_succ (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprime_thirteen_mul_add_one (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem first_derivative_pole_order_eq (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem first_derivative_pole_order_pos (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem second_derivative_pole_order_lt (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem four_genus_add_two_is_unit (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem is_monic_pole_subst_computed_inputs {C : SaturatedFiltration R g} (hC : C.IsStandard) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : IsMonicPole a (C.subst_computed_inputs b) := by
  unfold SaturatedFiltration.subst_computed_inputs
  refine monic_pole_add_of_coeff_zero (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, lower_index_coeff_zero hC ha h.2 n hn, smul_zero]

theorem first_scaled_derivative_monic_pole (hWittAux2 : MonicPairRelationBounds) {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : IsSemigroupRelation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    IsMonicPole (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, imported_bound_spec⟩ := hWittAux2 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (two_genus_coprime_succ g) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC le_rfl) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega))
  have := (imported_bound_spec F₁ hF₁).2.1 t ht
  rwa [first_derivative_pole_order_eq hg] at this

theorem second_derivative_sum_monic_pole (hWittAux2 : MonicPairRelationBounds) {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : IsSemigroupRelation (4 * g + 2) (4 * g + 3) (C.subst_computed_inputs fun h => (b h : R)) (C.subst_computed_inputs fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : IsMonicPole (4 * g ^ 2 - 1) y) :
    IsMonicPole (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.subst_computed_inputs fun h => (b h : R), C.subst_computed_inputs fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, imported_bound_spec⟩ := hWittAux2 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (four_genus_add_two_coprime_succ g)
    (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b h : R)) (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b' h : R))
  have h4 := four_genus_add_two_is_unit hu
  have hm := (imported_bound_spec F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.subst_computed_inputs fun h => (b h : R), C.subst_computed_inputs fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := second_derivative_pole_order_lt hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have hFiltration := StandardFiltrationRing.is_monic_pole_mul5 hy (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at hFiltration
  rw [add_comm A]
  exact monic_pole_add_of_coeff_zero hFiltration hA

theorem exists_derivative_discriminant (hWittAux2 : MonicPairRelationBounds) {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.IsDerivativeDiscriminantWitness t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := hWittAux2 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (two_genus_coprime_succ g) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC le_rfl) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega))
  have hy := first_scaled_derivative_monic_pole hWittAux2 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := hWittAux2 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (four_genus_add_two_coprime_succ g)
    (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b h : R)) (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b' h : R))
  have hw := second_derivative_sum_monic_pole hWittAux2 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, hF3Spec, -⟩, -⟩ := hWittAux2 R _ _ _ _ (first_derivative_pole_order_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, hF3Spec, rfl⟩

theorem derivative_discriminant_unique (hWittAux2 : MonicPairRelationBounds) {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.IsDerivativeDiscriminantWitness t b b' d) (hd' : C.IsDerivativeDiscriminantWitness t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨hEvenStage, -⟩ := hWittAux2 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (two_genus_coprime_succ g) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC le_rfl) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega))
  obtain rfl := hEvenStage.unique h₁' h₁
  obtain ⟨hDoubleStage, -⟩ := hWittAux2 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (four_genus_add_two_coprime_succ g)
    (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b h : R)) (is_monic_pole_subst_computed_inputs hC (by omega) fun h => (b' h : R))
  obtain rfl := hDoubleStage.unique h₂' h₂
  have hy := first_scaled_derivative_monic_pole hWittAux2 hC hg ht F₁' h₁
  obtain ⟨hNextStage2, -⟩ := hWittAux2 R _ _ _ _ (first_derivative_pole_order_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy
    (second_derivative_sum_monic_pole hWittAux2 hC hg hu b b' F₂' h₂ hy)
  rw [hNextStage2.unique h₃ h₃']

theorem derivative_discriminant_map (hWittAux2 : MonicPairRelationBounds) {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.IsDerivativeDiscriminantWitness t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).IsDerivativeDiscriminantWitness (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (j := 2 * g) le_rfl
  have hm₂ := StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (j := 2 * g + 1) (by omega)
  have hb := is_monic_pole_subst_computed_inputs hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := is_monic_pole_subst_computed_inputs hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, hStageTail⟩ := hWittAux2 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (two_genus_coprime_succ g) hm₁ hm₂
  obtain ⟨-, hDoubleStageRight⟩ := hWittAux2 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (four_genus_add_two_coprime_succ g) hb hb'
  have hy := first_scaled_derivative_monic_pole hWittAux2 hC hg ht F₁ h₁
  have hw := second_derivative_sum_monic_pole hWittAux2 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, hNextStageRight⟩ := hWittAux2 R _ _ _ _ (first_derivative_pole_order_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy hw
  have hSubstMap : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).subst_computed_inputs (fun h => (c h : R')) = (C.subst_computed_inputs fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.laurent_base_change_apply]
    simp only [SaturatedFiltration.subst_computed_inputs, map_add, map_sum, BaseChange.laurent_base_change_apply, BaseChange.map_smul7, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have hDerivF1 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.map_smul7, PerturbedPoleGenerators.map_aeval_bivariate, pderiv_map]
    rfl
  have hDerivF2Sum : aeval ![(C.map ρ).subst_computed_inputs fun h => (b h : R'), (C.map ρ).subst_computed_inputs fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.subst_computed_inputs fun h => (b h : R), C.subst_computed_inputs fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [hDerivF1, hSubstMap, hSubstMap, hf]
    simp only [← BaseChange.laurent_base_change_apply, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.mapRingHom3 ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => PerturbedPoleGenerators.map_aeval_bivariate ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (hStageTail F₁ h₁).1 R' ρ _ _ (is_monic_pole_map2 ρ hm₁) (is_monic_pole_map2 ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [hSubstMap, hSubstMap]
    exact (hDoubleStageRight F₂ h₂).1 R' ρ _ _ (is_monic_pole_map2 ρ hb) (is_monic_pole_map2 ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [hDerivF2Sum, hDerivF1]
    exact (hNextStageRight F₃ h₃).1 R' ρ _ _ (is_monic_pole_map2 ρ hy) (is_monic_pole_map2 ρ hw) fun _ _ => ⟨rfl, rfl⟩

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.DerivativeDiscriminantWitnesses
