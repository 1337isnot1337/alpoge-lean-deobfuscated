/- Reading edition
Integrate the relative dimensions of intersections with filtration steps to
define degree. For a mean-zero filtration, if degree is nonpositive on generated
submodules and zero on the generators, it vanishes on every generated submodule.
-/

module

public import P.Auxiliary.F.FiltrationInnerProductLayerCake
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds
public import P.Auxiliary.S.SubsystemGeneratedByClosure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone FiniteRankModel SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : FiniteRankModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dim_pow (X : M.Sub Unit) : relativeDimension (M := M) (X.pow ι) = Fintype.card ι * relativeDimension X := by
  rw [relativeDimension, ← pow_bot (ι := ι), M.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, relativeDimension]

theorem dim_inf_pow_le_ker_add_map (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    relativeDimension (M := M) (A ⊓ X.pow ι) ≤ relativeDimension (M := M) (A ⊓ comap2 t ⊥ ⊓ X.pow ι) + relativeDimension (M := M) (A.map t ⊓ X.pow κ) := by
  have h : relativeDimension (M := M) ((A ⊓ X.pow ι).map t) ≤ relativeDimension (M := M) (A.map t ⊓ X.pow κ) :=
    dim_mono ((map_inf_le2 t _ _).trans (inf_le_inf_left _ (map_pow_le t X)))
  rw [dim_eq_map_add_ker t, inf_right_comm]
  linarith

theorem dim_add_dim_eq (t : Matrix κ ι R) (B : M.Sub κ) :
    relativeDimension (M := M) (⊤ : M.Sub ι) + relativeDimension (M := M) (B ⊓ map t ⊤) = relativeDimension (M := M) (B.comap2 t) + relativeDimension (M := M) (map t ⊤) := by
  rw [dim_eq_map_add_ker t (B.comap2 t), dim_eq_map_add_ker t ⊤, map_comap_eq2, ← comap_inf2, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem dim_inf_pow_comap_inequality (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    relativeDimension (M := M) (⊤ ⊓ X.pow ι) + relativeDimension (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      relativeDimension (M := M) (B.comap2 t ⊓ X.pow ι) + relativeDimension (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (map_mono2 t le_top) (map_pow_le t X)
  have h₁ := ValuedLattice.val_inf_sub_le_of_le (L := M.Sub κ) B le
  have h₂ := dim_eq_map_add_ker (M := M) t (X.pow ι)
  have h₃ := dim_eq_map_add_ker (M := M) t (X.pow ι ⊓ B.comap2 t)
  rw [map_inf_comap, inf_assoc, ← comap_inf2, inf_bot_eq, inf_comm _ B] at h₃
  simp only [val_eq_dim] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.comap2 t)]
  linarith

def degreeIntegrand2 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  relativeDimension (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then relativeDimension S else 0
def degree5 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, degreeIntegrand2 x S a

theorem degree_eq_gram_indicator (x : M.F) (S : M.Sub Unit) : degree5 x S = pairing2 (Filtration2.indicator2 S) x := by
  simp only [degree5, degreeIntegrand2, pow_unit, Filtration2.inner_indicator_eq_integral, val_eq_dim]

theorem degree_integrand_eq_zero_of_is_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : degreeIntegrand2 x S = 0 := by
  funext a
  simp [degreeIntegrand2, eq_of_isEmpty S ⊥, dim_bot]

section Power
variable (M ι) [Nonempty ι]
theorem inv_card_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev RescaledSubmodule : Type := (M.rescale2 _ (inv_card_ne_zero ι)).Sub ι
variable {M ι}
def rescaleSubmodule (S : M.Sub ι) : RescaledSubmodule M ι := S
theorem val_rescale_submodule (S : M.Sub ι) : val (rescaleSubmodule S) = relativeDimension S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, relativeDimension, div_eq_inv_mul]
  simp
variable (ι)
def rescaledPower : M.Sub Unit →o RescaledSubmodule M ι := ⟨fun U => U.pow ι, fun _ _ h => pow_mono h⟩
theorem val_rescaled_power (U : M.Sub Unit) : val (rescaledPower ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [val_eq_dim U, ← mul_div_cancel_left₀ (relativeDimension U) this, ← dim_pow, ← val_rescale_submodule]
  rfl
theorem rescaled_power_top : rescaledPower ι (⊤ : M.Sub Unit) = ⊤ := pow_top
def powFiltration (x : M.F) : Filtration2 (RescaledSubmodule M ι) := Filtration2.map2 (rescaledPower ι) (val_rescaled_power ι) (rescaled_power_top ι) x
theorem dist_pow_filtration (x y : M.F) : dist (powFiltration ι x) (powFiltration ι y) = dist x y :=
  Filtration2.dist_map_of_preserves_inf _ _ _ (fun U V => pow_inf U V) x y
theorem norm_pow_filtration (x : M.F) : norm2 (powFiltration ι x) = norm2 x := (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2
theorem pow_filtration_box (x y : M.F) : powFiltration ι (x ⊞₂ y) = powFiltration ι x ⊞₂ powFiltration ι y :=
  Filtration2.map_box_of_inner_eq _ _ _ x y (by
    rw [pairing2, pairing2, ← norm_pow_filtration ι x, ← norm_pow_filtration ι y, ← dist_pow_filtration ι x y]; rfl)
variable {ι}
theorem degree_integrand_eq_card_mul (x : M.F) (S : M.Sub ι) (a : ℝ) : degreeIntegrand2 x S a = Fintype.card ι *
    (val (rescaleSubmodule S ⊓ (powFiltration ι x).step a) - if a ≤ 0 then val (rescaleSubmodule S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (rescaleSubmodule S ⊓ (powFiltration ι x).step a) = relativeDimension (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    val_rescale_submodule (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, val_rescale_submodule, degreeIntegrand2, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem degree_eq_card_mul_gram (x : M.F) (S : M.Sub ι) : degree5 x S = Fintype.card ι * pairing2 (Filtration2.indicator2 (rescaleSubmodule S)) (powFiltration ι x) := by
  simp only [degree5, degree_integrand_eq_card_mul, integral_const_mul, Filtration2.inner_indicator_eq_integral]
end Power

theorem integrable_degree_integrand (x : M.F) (S : M.Sub ι) : Integrable (degreeIntegrand2 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [degree_integrand_eq_zero_of_is_empty]; exact integrable_zero _ _ _
  · exact funext (degree_integrand_eq_card_mul x S) ▸ (Filtration2.integrable_centered_val_inf_step _ _).const_mul _

theorem add_degree_le_degree_box (x y : M.F) (S : M.Sub ι) : degree5 x S + degree5 y S ≤ degree5 (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [degree5, degree_integrand_eq_zero_of_is_empty]
  · rw [degree_eq_card_mul_gram, degree_eq_card_mul_gram, degree_eq_card_mul_gram, pow_filtration_box, ← mul_add]
    exact mul_le_mul_of_nonneg_left (inner_add_le_inner_box _ _ _) (Nat.cast_nonneg _)

theorem exists_degree_le_mul_norm (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, degree5 x S ≤ C * norm2 x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [degree5, degree_integrand_eq_zero_of_is_empty]⟩
  · refine ⟨Fintype.card ι * norm2 (Filtration2.indicator2 (rescaleSubmodule S)), mul_nonneg (Nat.cast_nonneg _) (normOf_nonneg _),
      fun x => ?_⟩
    rw [degree_eq_card_mul_gram, mul_assoc, ← norm_pow_filtration ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)) (Nat.cast_nonneg _)

theorem degree_translate_indicator (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    degree5 ((Filtration2.indicator2 U).translate2 c) S = relativeDimension (M := M) (S ⊓ U.pow ι) + c * relativeDimension S := by
  cases isEmpty_or_nonempty ι
  · simp [degree5, degree_integrand_eq_zero_of_is_empty, eq_of_isEmpty S ⊥, dim_bot]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : powFiltration ι ((Filtration2.indicator2 U).translate2 c) = (Filtration2.indicator2 (rescaledPower ι U)).translate2 c := by
      rw [← Filtration2.map_indicator _ (val_rescaled_power ι)  (rescaled_power_top ι)]; rfl
    have e' : val (rescaleSubmodule S ⊓ rescaledPower ι U) = relativeDimension (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      val_rescale_submodule (M := M) (S ⊓ U.pow ι)
    rw [degree_eq_card_mul_gram, e, Filtration2.inner_translate_right, Filtration2.inner_indicator_indicator, Filtration2.firstMoment_indicator, e', val_rescale_submodule]
    field_simp

theorem degree_top2 (x : M.F) : degree5 x (⊤ : M.Sub ι) = Fintype.card ι * x.firstMoment := by
  have e : ∀ a, degreeIntegrand2 x (⊤ : M.Sub ι) a = Fintype.card ι * degreeIntegrand2 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [degreeIntegrand2, top_inf_eq, dim_pow, dim_top, Fintype.card_unit]
    split_ifs <;> ring
  rw [degree5, funext e, integral_const_mul, ← degree5, degree_eq_gram_indicator, Filtration2.indicator_top, Filtration2.inner_const_left, one_mul]

theorem degree_bot2 (x : M.F) : degree5 x (⊥ : M.Sub ι) = 0 := by simp [degree5, degreeIntegrand2, dim_bot]

theorem degree_add_le_of_dim_inequality {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, relativeDimension (M := M) (A ⊓ X.pow _) + relativeDimension (M := M) (B ⊓ X.pow _) ≤
      relativeDimension (M := M) (C ⊓ X.pow _) + relativeDimension (M := M) (D ⊓ X.pow _)) (e : relativeDimension A + relativeDimension B = relativeDimension C + relativeDimension D) :
    degree5 x A + degree5 x B ≤ degree5 x C + degree5 x D := by
  rw [degree5, degree5, degree5, degree5, ← integral_add (integrable_degree_integrand _ _) (integrable_degree_integrand _ _),
    ← integral_add (integrable_degree_integrand _ _) (integrable_degree_integrand _ _)]
  refine integral_mono ((integrable_degree_integrand _ _).add (integrable_degree_integrand _ _))
    ((integrable_degree_integrand _ _).add (integrable_degree_integrand _ _)) fun a => ?_
  have := h (x.step a)
  simp only [degreeIntegrand2]
  split_ifs <;> linarith

theorem degree_supermodular (x : M.F) (A B : M.Sub ι) : degree5 x A + degree5 x B ≤ degree5 x (A ⊔ B) + degree5 x (A ⊓ B) :=
  degree_add_le_of_dim_inequality (fun X => by
    simpa only [inf_comm (X.pow ι), val_eq_dim] using ValuedLattice.val_inf_add_le_val_inf_sup (L := M.Sub ι) (X.pow ι) A B)
    (dim_sup_add_dim_inf A B).symm

theorem degree_le_ker_add_map (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    degree5 x A ≤ degree5 x (A ⊓ comap2 t ⊥ : M.Sub ι) + degree5 x (A.map t : M.Sub κ) := by
  have := degree_add_le_of_dim_inequality (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ comap2 t ⊥) (D := A.map t)
    (fun X => by simpa [dim_bot] using dim_inf_pow_le_ker_add_map X t A) (by rw [dim_bot, dim_eq_map_add_ker t A]; ring)
  rwa [degree_bot2, add_zero] at this

theorem degree_comap_inequality (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : degree5 x (⊤ : M.Sub ι) + degree5 x (B ⊓ map t ⊤ : M.Sub κ) ≤
    degree5 x (B.comap2 t : M.Sub ι) + degree5 x (map t ⊤ : M.Sub κ) :=
  degree_add_le_of_dim_inequality (fun X => dim_inf_pow_comap_inequality X t B) (dim_add_dim_eq t B)

theorem degree_zero_of_generated {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Generated 𝒰 ι S → degree5 x S ≤ 0) (gen : ∀ U ∈ 𝒰, degree5 x U = 0)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : degree5 x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], degree5 x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [degree_top2, hm, mul_zero]
  have hDegreeZeroPair : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), Generated 𝒰 ι A → Generated 𝒰 ι B → degree5 x A = 0 → degree5 x B = 0 →
      degree5 x (A ⊔ B) = 0 ∧ degree5 x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := degree_supermodular x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have hDegreeZeroMap : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), Generated 𝒰 ι A → degree5 x A = 0 →
      degree5 x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := degree_le_ker_add_map x t A
    have h₂ := le _ _ (a.inf ((Generated.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact degree_bot2 x
  | inf a b ha hb => exact (hDegreeZeroPair _ _ _ a b ha hb).2
  | sup a b ha hb => exact (hDegreeZeroPair _ _ _ a b ha hb).1
  | map t a ha => exact hDegreeZeroMap _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := hDegreeZeroMap _ _ t ⊤ (.top ι) (top ι)
    have h₁ := degree_comap_inequality x t B
    have h₂ := (hDegreeZeroPair _ _ _ b ((Generated.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem gram_zero_of_steps_in_approx_closure {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (h : ∀ S, Generated 𝒰 Unit S → degree5 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.approxClosure 𝒰 Unit) : pairing2 x y = 0 := by
  have step : ∀ a, pairing2 (Filtration2.indicator2 (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < norm2 x + 1 := by linarith [normOf_nonneg x]
    obtain ⟨S, hS, hApproxBound⟩ := hy a ((ε / (norm2 x + 1)) ^ 2) (by positivity)
    have h₁ := abs_inner_sub_le_norm_mul_dist x (Filtration2.indicator2 (y.step a)) (Filtration2.indicator2 S)
    rw [inner_comm x (Filtration2.indicator2 S), ← degree_eq_gram_indicator, h S hS, sub_zero, inner_comm] at h₁
    rw [← Filtration2.dist_indicator_sq] at hApproxBound
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) hApproxBound)
    nlinarith [dist_nonneg (x := Filtration2.indicator2 (y.step a)) (y := Filtration2.indicator2 S)]
  simp [inner_comm x, Filtration2.inner_eq_integral_centered_step y, step, hm]

end AuxiliaryTheory.PrimeCoordinates
