/- Reading edition
Defines measurable nonnegative profiles bounded on [1,p), introduces geometric rounding,
and relates squared distances and norms of realized filtrations to integrals of squared
profile differences.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality
import P.PrimeCoordinates.P.PairingSumCertificateLemmas
import P.Auxiliary.G.GeometricScaleRounding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

def BoundedProfile {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace BoundedProfile
variable {p : ℕ}
theorem const_measurable_bounded (c : ℝ≥0) : Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
def const (c : ℝ≥0) : BoundedProfile (p := p) := ⟨fun _ => c, const_measurable_bounded c⟩
theorem add_measurable_bounded (γ γ' : BoundedProfile (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C + C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
def add (γ γ' : BoundedProfile (p := p)) : BoundedProfile (p := p) := ⟨_, add_measurable_bounded γ γ'⟩
theorem smul_measurable_bounded (c : ℝ≥0) (γ : BoundedProfile (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
def smul (c : ℝ≥0) (γ : BoundedProfile (p := p)) : BoundedProfile (p := p) := ⟨_, smul_measurable_bounded c γ⟩
theorem tsub_measurable_bounded (γ γ' : BoundedProfile (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
def fourth_supplement_of_torsion_coords (γ γ' : BoundedProfile (p := p)) : BoundedProfile (p := p) := ⟨_, tsub_measurable_bounded γ γ'⟩
def geometricCeil (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem geometric_ceil_measurable_bounded [Fact p.Prime] (γ : BoundedProfile (p := p)) : Measurable (fun μ => (geometricCeil p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (geometricCeil p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p * C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, geometricCeil]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := GeometricRounding.mem_hom_iff_intertwines hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
def roundedProfile [Fact p.Prime] (γ : BoundedProfile (p := p)) : BoundedProfile (p := p) := ⟨_, geometric_ceil_measurable_bounded γ⟩
def roundingExcess [Fact p.Prime] (γ : BoundedProfile (p := p)) : BoundedProfile (p := p) := γ.roundedProfile.fourth_supplement_of_torsion_coords (γ.smul ((p + 1) / 2))
def roundingDeficit [Fact p.Prime] (γ : BoundedProfile (p := p)) : BoundedProfile (p := p) := (γ.smul ((p + 1) / 2)).fourth_supplement_of_torsion_coords γ.roundedProfile
def roundingErrorIntegral (γ : BoundedProfile (p := p)) (m : Measure ℝ) : ℝ := ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) ^ 2 ∂m
end BoundedProfile
def IsRegularRoundingLevel (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | BoundedProfile.geometricCeil p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
structure ProfileRealization (X : EquivariantFiltrationPair a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  weight3 : BoundedProfile (p := p) → EquivariantFiltrationPair a
  add : ∀ γ γ' sumProfile : BoundedProfile, (∀ μ, sumProfile.1 μ = γ.1 μ + γ'.1 μ) → (weight3 γ).IsCompatibleDecomposition (weight3 γ') (weight3 sumProfile)
  smul : ∀ (c : ℝ≥0) (γ γ' : BoundedProfile), (∀ μ, γ'.1 μ = c * γ.1 μ) → (weight3 γ').Eqv (c • weight3 γ)
  inner_eq_integral_mul : ∀ γ γ', (weight3 γ).pairing4 (weight3 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (weight3 (.const 1)).Eqv X
  indicator_profile : ∀ (I : Set ℝ) (γ : BoundedProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (weight3 γ).IsExtremal
namespace ProfileRealization
open EquivariantFiltrationPair FiltrationIntegration
variable {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
theorem realizations_compatible (γ γ') : Compatible3 (B.weight3 γ) (B.weight3 γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
theorem realize_const_eqv_smul (l : ℝ≥0) : (B.weight3 (.const l)).Eqv (l • X) :=
  eqv_trans (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqv_smul B.one l)
theorem ae_mem_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.supp
theorem integral_congr_on_interval {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem_interval.mono h)
theorem profile_mem_lp_two (γ : BoundedProfile (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem_interval.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
theorem integrable_mul_comp (γ γ' : BoundedProfile (p := p)) : Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.profile_mem_lp_two γ).integrable_mul (B.profile_mem_lp_two γ')
theorem integral_scaled_sub_sq_eq (s t : ℝ) (γ γ' : BoundedProfile (p := p)) : ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * pairing4 (B.weight3 γ) (B.weight3 γ) + t ^ 2 * pairing4 (B.weight3 γ') (B.weight3 γ') -
      2 * s * t * pairing4 (B.weight3 γ) (B.weight3 γ') := by
  have h₁ := (B.integrable_mul_comp γ γ).const_mul (s ^ 2)
  have h₂ := (B.integrable_mul_comp γ' γ').const_mul (t ^ 2)
  have h₃ := (B.integrable_mul_comp γ γ').const_mul (2 * s * t)
  simp only [B.inner_eq_integral_mul, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.integral_congr_on_interval fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
theorem integral_sub_sq_eq (γ γ' : BoundedProfile (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    pairing4 (B.weight3 γ) (B.weight3 γ) + pairing4 (B.weight3 γ') (B.weight3 γ') - 2 * pairing4 (B.weight3 γ) (B.weight3 γ') := by
  simpa using B.integral_scaled_sub_sq_eq 1 1 γ γ'
theorem dist_sq_eq_integral_shiftOverlap (γ γ') : dist ((B.weight3 γ).f 0) ((B.weight3 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.weight3 γ).h 0) ((B.weight3 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_h_eq_dist_f_of_compatible (B.realizations_compatible γ γ'), dist_sq_eq_pairing_expansion, integral_sub_sq_eq, and_self]
theorem realize_eqv_of_ae_eq {γ γ' : BoundedProfile} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.weight3 γ) (B.weight3 γ') := by
  refine eqv_of_pairing_expansion_nonpos (B.realizations_compatible γ γ') (le_of_eq ?_)
  rw [← integral_sub_sq_eq]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem realize_add_on_interval {γ γ' sumProfile : BoundedProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, sumProfile.1 μ = γ.1 μ + γ'.1 μ) :
    IsCompatibleDecomposition (B.weight3 γ) (B.weight3 γ') (B.weight3 sumProfile) :=
  sum_certificate_congr_eqv (B.add γ γ' (γ.add γ') fun _ => rfl) (eqv_refl _) (eqv_refl _)
    (B.realize_eqv_of_ae_eq (B.ae_mem_interval.mono fun μ hμ => (h μ hμ).symm))
theorem realize_smul_on_interval {c : ℝ≥0} {γ γ' : BoundedProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.weight3 γ') (c • B.weight3 γ) :=
  eqv_trans (B.realize_eqv_of_ae_eq (γ' := γ.smul c) (B.ae_mem_interval.mono h)) (B.smul c γ _ fun _ => rfl)
theorem realize_le_of_le_on_interval {γ γ' : BoundedProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) : Le (B.weight3 γ) (B.weight3 γ') :=
  ⟨B.weight3 (γ'.fourth_supplement_of_torsion_coords γ), B.realize_add_on_interval fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def level2 (γ γ' : BoundedProfile (p := p)) (i : ℕ) : M.F := (B.weight3 γ).f i ⊞₂ (B.weight3 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem inner_f_h_eq_neg_pairing {A C : EquivariantFiltrationPair a} (h : Compatible3 A C) (i : ℕ) : pairing2 (A.f i) (C.h i) = -pairing4 A C := by
  rw [h.gram_F_H_of_ne_zero (admissible_coordForm i) (e_ne_zero2 i), ite_eq_right (by simp)]
theorem profile_difference_opposite_swap (γ γ' i) : Filtration2.IsOpposite (B.level2 γ γ' i) (B.level2 γ' γ i) := by
  have hc := B.realizations_compatible γ γ'
  have hFiltrationAt : ∀ A : EquivariantFiltrationPair a, Filtration2.IsOpposite (A.f i) (A.h i) := fun A => A.filtration_compatible (admissible_coordForm i) (by simp)
  rw [Filtration2.IsOpposite, level2, level2, box_comm ((B.weight3 γ').f i)]
  refine (box_opposite_pairs_compatible (hFiltrationAt _).symm (hFiltrationAt _) ?_ ?_).1
  · rw [Orthogonal2, inner_f_h_eq_neg_pairing hc, hc.gram_F_F_same (e_ne_zero2 i), neg_add_cancel]
  · rw [Orthogonal2, hc.gram_H_H_same (admissible_coordForm i), inner_comm, inner_f_h_eq_neg_pairing hc.symm, pairing_comm2, add_neg_cancel]
theorem profile_difference_norm_sq_eq (γ γ' i) : norm2 (B.level2 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [level2, normOf_box_sq, norm_F_eq _ (e_ne_zero2 i), norm_H_eq _ (admissible_coordForm i), inner_f_h_eq_neg_pairing (B.realizations_compatible γ γ'), integral_sub_sq_eq,
    pairing_self, pairing_self]
  ring
variable [IsAlgClosed K] (hM : M.mass2 = 1)
private def map4 {b : GroupAction2 (finitaryGL p) N} (Φ : EquivariantFiltrationPair a → EquivariantFiltrationPair b) (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, IsCompatibleDecomposition A C D → IsCompatibleDecomposition (Φ A) (Φ C) (Φ D)) (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (hPairing4 : ∀ {A C}, Compatible3 A C → pairing4 (Φ A) (Φ C) = pairing4 A C) (hPreservesExtremal : ∀ {A}, A.IsExtremal → (Φ A).IsExtremal) :
    ProfileRealization (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  weight3 γ := Φ (B.weight3 γ)
  add γ γ' sumProfile h := sum (B.add γ γ' sumProfile h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  inner_eq_integral_mul γ γ' := (hPairing4 (B.realizations_compatible γ γ')).trans (B.inner_eq_integral_mul γ γ')
  one := eqv B.one
  indicator_profile I γ h := hPreservesExtremal (B.indicator_profile I γ h)
include hM in
theorem exists_hom_of_kernel_preserving (i : EquivariantEmbedding a b) :
    ∃ B' : ProfileRealization (X.transfer3 i), B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).transfer3 i :=
  ⟨B.map4 (·.transfer3 i) (fun h => ⟨congrArg i.toFiltration3 h.1, congrArg i.toFiltration3 h.2⟩)
    (fun h => ⟨(transfer_compatible_iff i).2 h.1, (congrArg i.toFiltration3 h.2.1).trans (isoTransfer_add _ _ _ _),
      (congrArg i.toFiltration3 h.2.2).trans (isoTransfer_add _ _ _ _)⟩)
    (transfer_smul3 i) (fun _ => gram_mapFiltration _ (i.size2 Unit) _ _) (extremal_transfer_iff hM i).2, rfl, fun _ => rfl⟩
include hM in
theorem exists_dual_derivations : ∃ B' : ProfileRealization X.dualValuation, B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).dualValuation :=
  ⟨B.map4 EquivariantFiltrationPair.dualValuation (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.dualValuation, by simpa using h.2.2, by simpa using h.2.1⟩) dual_smul
    (fun h => by rw [pairing4, dual_f, dual_f, h.gram_H_H_same (admissible_coordForm 0)]) (IsExtremal.dualValuation hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_subquotient_orderHom (ι) : ∃ B' : ProfileRealization (X.upper_companion ι), B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).upper_companion ι :=
  ⟨B.map4 (·.upper_companion ι) (fun h => ⟨by simpa using h.F (e_ne_zero2 _), by simpa using h.H (admissible_coordForm _)⟩)
    (fun h => ⟨h.1.upper_companion ι, by simpa using h.F (e_ne_zero2 _), by simpa using h.H (admissible_coordForm _)⟩)
    (fun c A => reindex_smul c A ι) (fun h => by rw [pairing4, reindex_f, reindex_f, h.gram_F_F_same (e_ne_zero2 _)])
    (fun h => h.upper_companion hM ι), rfl, fun _ => rfl⟩
def map (i : EquivariantEmbedding a b) : ProfileRealization (X.transfer3 i) := (B.exists_hom_of_kernel_preserving hM i).choose
def dualValuation : ProfileRealization X.dualValuation := (B.exists_dual_derivations hM).choose
def upper_companion (ι : ℕ ↪ ℕ) : ProfileRealization (X.upper_companion ι) := (B.exists_subquotient_orderHom hM ι).choose
@[simp] theorem map_measure (i : EquivariantEmbedding a b) : (B.map hM i).m = B.m := (B.exists_hom_of_kernel_preserving hM i).choose_spec.1
@[simp] theorem map_realize (i : EquivariantEmbedding a b) (γ) : (B.map hM i).weight3 γ = (B.weight3 γ).transfer3 i :=
  (B.exists_hom_of_kernel_preserving hM i).choose_spec.2 γ
@[simp] theorem dual_measure : (B.dualValuation hM).m = B.m := (B.exists_dual_derivations hM).choose_spec.1
@[simp] theorem dual_realize (γ) : (B.dualValuation hM).weight3 γ = (B.weight3 γ).dualValuation := (B.exists_dual_derivations hM).choose_spec.2 γ
@[simp] theorem reindex_measure (ι) : (B.upper_companion hM ι).m = B.m := (B.exists_subquotient_orderHom hM ι).choose_spec.1
@[simp] theorem reindex_realize (ι γ) : (B.upper_companion hM ι).weight3 γ = (B.weight3 γ).upper_companion ι := (B.exists_subquotient_orderHom hM ι).choose_spec.2 γ
end ProfileRealization

end AuxiliaryTheory.PrimeCoordinates
