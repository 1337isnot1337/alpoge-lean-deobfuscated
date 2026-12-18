/- Reading edition
Identifies the box sum of filtrations with a metric midpoint construction, giving its step
formula, distribution and superadditivity of integrated degree, then studies truncation
and composition with monotone functions of linear growth.
-/

module

public import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.G.GramFormOnFiltrationSpace
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart2
import P.Auxiliary.C.ClosedFiltrationConstraintsAndOrder

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone

theorem box_eq_sum (x y : Filtration2 L) : x ⊞₂ y = sum2 x y := by
  have hx : dist (scale_transfer_props (1 / 2) (sum2 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact FiltrationCalculus.dist_left_half_sum x y
  have hy : dist (scale_transfer_props (1 / 2) (sum2 x y)) y = 1 / 2 * dist x y := by
    rw [sum_comm2, dist_comm, dist_comm x y]; exact FiltrationCalculus.dist_left_half_sum y x
  have h := CompleteCATZeroSpace.dist_mid_sq_le x y (scale_transfer_props (1 / 2) (sum2 x y))
  rw [hx, hy] at h
  have hm : CompleteCATZeroSpace.mid x y = scale_transfer_props (1 / 2) (sum2 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := scale_transfer_props (1 / 2) (sum2 x y)) (y := CompleteCATZeroSpace.mid x y)])).symm
  change (2 : ℝ≥0) • CompleteCATZeroSpace.mid x y = sum2 x y
  rw [hm, smul_eq_actOn, ← scale_mul]
  norm_num [scale_one]

theorem box_step_eq_iSup_int (x y : Filtration2 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [box_eq_sum, step_sum]

theorem inner_eq_integral_mul (x y : Filtration2 L) : pairing2 x y = ∫ p, p.1 * p.2 ∂jointMeasure x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = gram2 x y
  rw [FiltrationCalculus.dist_const_zero_sq, FiltrationCalculus.dist_const_zero_sq, FiltrationCalculus.dist_sq_eq_inner]
  ring

theorem distribution_box (x y : Filtration2 L) : (x ⊞₂ y).extendedGroupLaw = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [box_eq_sum]; exact measure_sum x y

theorem integratedDegree_box_ge (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : Filtration2 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [box_eq_sum]
  exact integratedDegree_add_le_sum deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem lipschitz_truncate (A : ℝ≥0) : LipschitzWith 1 (truncate2 A : Filtration2 L → Filtration2 L) := FiltrationCalculus.lipschitz_truncate A

theorem dist_truncate_sq (A : ℝ≥0) (x : Filtration2 L) :
    dist x (x.truncate2 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.extendedGroupLaw :=
  FiltrationCalculus.dist_truncate_sq A x

theorem dist_discretize_le {δ θ : ℝ} (hδ : 0 < δ) (x : Filtration2 L) : dist x (x.discretize δ θ hδ) ≤ δ * √(mass2 L) :=
  FiltrationCalculus.dist_discretize_le hδ x

theorem integratedDegree_box_ge_sublattice (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Filtration2 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [box_eq_sum]
  exact ⟨integratedDegree_add_le_sum deg P h0 sup hx hy hx' hy', sum_step_mem_sublattice hx hx' hy'⟩

theorem box_mono {x x' y y' : Filtration2 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [box_eq_sum, box_eq_sum]
  intro c
  rw [step_sum, step_sum]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem distribution_sum_eq_convolution (x y : Filtration2 L) : jointMeasure x (x ⊞₂ y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [box_eq_sum]; exact jointMeasure_sum_right x y

theorem box_translate_left (x y : Filtration2 L) (c : ℝ) : x.translate2 c ⊞₂ y = (x ⊞₂ y).translate2 c := by
  rw [box_eq_sum, box_eq_sum]
  refine Filtration2.ext (funext fun d => ?_)
  simp only [step_translate, step_sum]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem box_const (x : Filtration2 L) (c : ℝ) : x ⊞₂ const c = x.translate2 c := by
  have hc : (const c : Filtration2 L) = (const 0 : Filtration2 L).translate2 c :=
    Filtration2.ext (funext fun a => by simp only [step_translate, step_const, sub_nonpos])
  rw [hc, box_comm, box_translate_left, ← zero_eq_mk2, zero_box]

theorem comp_id2 (h : MonotoneWithLinearGrowth id) (x : Filtration2 L) : comp id h x = x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_comp]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem smul_eq_comp (t : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => t * a) (x : Filtration2 L) : t • x = comp _ h x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [smul_eq_actOn, transformed_filtration_eq, step_comp]
  split_ifs with ht
  · subst ht
    rw [step_const]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem truncate_eq_comp (A : ℝ≥0) (h : MonotoneWithLinearGrowth fun a => max (-A) (min A a)) (x : Filtration2 L) :
    truncate2 A x = comp _ h x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_truncate, step_comp]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem dist_comp_sq (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (x : Filtration2 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.extendedGroupLaw :=
  FiltrationCalculus.dist_comp_sq φ ψ hφ hψ x

theorem lipschitz_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Filtration2 L → Filtration2 L) := FiltrationCalculus.lipschitz_comp h hK

theorem tendsto_truncate (x : Filtration2 L) : Tendsto (fun A : ℝ≥0 => truncate2 A x) atTop (𝓝 x) :=
  FiltrationCalculus.tendsto_truncate x

theorem dist_le_of_le_translate {x y : Filtration2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate2 δ)
    (h₂ : y ≤ x.translate2 δ) :
    dist x y ≤ δ * √(mass2 L) := FiltrationCalculus.dist_le_of_le_translate hδ h₁ h₂

theorem isClosed_le2 : IsClosed {p : Filtration2 L × Filtration2 L | p.1 ≤ p.2} := FiltrationCalculus.isClosed_le2

theorem isClosed_steps_mem {S : Set L} (hS : ValuedLattice.valClosure S ⊆ S) :
    IsClosed {x : Filtration2 L | ∀ a, x.step a ∈ S} :=
  FiltrationCalculus.isClosed_steps_mem hS

private theorem frobenius_data_add {φ ψ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) : MonotoneWithLinearGrowth (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.linear_growth
  obtain ⟨D, hD⟩ := hψ.linear_growth
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem growth_const_nonneg {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem admissible_comp2 {φ k : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hk : MonotoneWithLinearGrowth k) : MonotoneWithLinearGrowth (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.linear_growth
  obtain ⟨D, hD⟩ := hk.linear_growth
  have hCConseq := growth_const_nonneg hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) hCConseq, mul_nonneg hCConseq (abs_nonneg a)]

private theorem frobenius_data_mul_left2 {e : ℝ} (he : 0 ≤ e) : MonotoneWithLinearGrowth fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem exists_left_inverse_add_mul {F : ℝ → ℝ} (hF : MonotoneWithLinearGrowth F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, MonotoneWithLinearGrowth k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have hSetMemLe : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, hSetMemLe s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (hSetMemLe s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨hqLower, hqUpper⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) hqLower) h1, h2.trans (max_le hK hqUpper)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem comp_congr_fun {φ φ' : ℝ → ℝ} {h : MonotoneWithLinearGrowth φ} {h' : MonotoneWithLinearGrowth φ'} (e : φ = φ') (V : Filtration2 L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem comp_comp {f g : ℝ → ℝ} (hf : MonotoneWithLinearGrowth f) (hg : MonotoneWithLinearGrowth g) (hgf : MonotoneWithLinearGrowth (g ∘ f)) (V : Filtration2 L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [step_comp]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem integrable_and_gram_comp_eq_integral (V z : Filtration2 L) {f : ℝ → ℝ} (hf : MonotoneWithLinearGrowth f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (jointMeasure V z) ∧
      pairing2 (comp f hf V) z = ∫ p, f p.1 * p.2 ∂jointMeasure V z := by
  have hl : jointMeasure (comp f hf V) z = (jointMeasure V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← comp_id2 FiltrationCalculus.admissible_id z]
    rw [jointMeasure_comp]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (jointMeasure V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((jointMeasure V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := FiltrationCalculus.integrable_mul_comp (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [inner_eq_integral_mul, hl, integral_map hm hg]

private theorem gram_comp_add (V z : Filtration2 L) {φ ψ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ)
    (h : MonotoneWithLinearGrowth (φ + ψ)) :
    pairing2 (comp φ hφ V) z + pairing2 (comp ψ hψ V) z = pairing2 (comp (φ + ψ) h V) z := by
  obtain ⟨one_le_I_two, e1⟩ := integrable_and_gram_comp_eq_integral V z hφ
  obtain ⟨alpha_add_three_le_two_pow_I_two, e2⟩ := integrable_and_gram_comp_eq_integral V z hψ
  rw [e1, e2, (integrable_and_gram_comp_eq_integral V z h).2, ← integral_add one_le_I_two alpha_add_three_le_two_pow_I_two]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem box_comp_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (x : Filtration2 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : pairing2 a w + pairing2 b w = pairing2 w w := gram_comp_add x w hφ hψ h
  have ha : pairing2 a a + pairing2 b a = pairing2 w a := gram_comp_add x a hφ hψ h
  have hb : pairing2 a b + pairing2 b b = pairing2 w b := gram_comp_add x b hφ hψ h
  have := inner_self a; have := inner_self b; have := inner_self w; have := normOf_box_sq a b
  have := inner_comm a w; have := inner_comm b w; have := inner_comm b a
  have e : norm2 (a ⊞₂ b) ^ 2 = norm2 w ^ 2 := by linarith
  refine (eq_add_of_norm_le ?_ ?_).symm
  · nlinarith [normOf_nonneg w, normOf_nonneg (a ⊞₂ b)]
  · linarith

private theorem integral_fst_jointMeasure_eq_self (V x : Filtration2 L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂jointMeasure V x = ∫ p, G p.1 ∂jointMeasure V V := by
  have h0 : MonotoneWithLinearGrowth fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : Filtration2 L, ∫ p, G p.1 ∂jointMeasure V y = ∫ p, G p.1 ∂jointMeasure V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := Filtration2.ext (funext fun a => by
      rw [step_comp, step_comp]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : jointMeasure V (comp _ h0 y) = (jointMeasure V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← comp_id2 FiltrationCalculus.admissible_id V]
      rw [jointMeasure_comp]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem gram_comp_boxSum_right (W x : Filtration2 L) {g : ℝ → ℝ} (hg : MonotoneWithLinearGrowth g) :
    pairing2 (comp g hg W) (W ⊞₂ x) = pairing2 (comp g hg W) W + pairing2 (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨one_le_I_two, e1⟩ := integrable_and_gram_comp_eq_integral W (W ⊞₂ x) hg
  obtain ⟨alpha_add_three_le_two_pow_I_two, e2⟩ := integrable_and_gram_comp_eq_integral W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (jointMeasure W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((jointMeasure W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [distribution_sum_eq_convolution] at one_le_I_two e1
  rw [integral_map hm hf] at e1
  have hIntegrableComp := (integrable_map_measure hf hm).1 one_le_I_two
  have hIntegrableFstMul : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (jointMeasure W x) :=
    (hIntegrableComp.sub alpha_add_three_le_two_pow_I_two).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂jointMeasure W W = ∫ p, g p.1 * p.1 ∂jointMeasure W x := by
    have := integral_fst_jointMeasure_eq_self W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, jointMeasure_self, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (integrable_and_gram_comp_eq_integral W W hg).2, hW, ← integral_add hIntegrableFstMul alpha_add_three_le_two_pow_I_two]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem gram_add_self_left (y z : Filtration2 L) : pairing2 y (y ⊞₂ z) = norm2 y ^ 2 + pairing2 y z := by
  have := dist_sq_eq_norm_sq_sub_inner y (y ⊞₂ z)
  rw [dist_self_box, normOf_box_sq] at this
  linarith

private theorem comp_boxSum_assoc (W x : Filtration2 L) {g : ℝ → ℝ} (hg : MonotoneWithLinearGrowth g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have hAdmissibleAddId : MonotoneWithLinearGrowth (g + id) := frobenius_data_add hg FiltrationCalculus.admissible_id
  have hCompAddId := box_comp_comp g id hg FiltrationCalculus.admissible_id hAdmissibleAddId W
  rw [comp_id2] at hCompAddId
  have hGramAddLeft : ∀ z, pairing2 (comp g hg W ⊞₂ W) z = pairing2 (comp g hg W) z + pairing2 W z := fun z => by
    rw [hCompAddId, ← gram_comp_add W z hg FiltrationCalculus.admissible_id hAdmissibleAddId, comp_id2]
  set c := comp g hg W
  have hS : pairing2 c (W ⊞₂ x) = pairing2 c W + pairing2 c x := gram_comp_boxSum_right W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : norm2 s ^ 2 =
      norm2 c ^ 2 + norm2 W ^ 2 + norm2 x ^ 2 + 2 * pairing2 W x + 2 * pairing2 c W + 2 * pairing2 c x := by
    rw [normOf_box_sq, normOf_box_sq, hS]; ring
  have e2 : norm2 (c ⊞₂ W ⊞₂ x) ^ 2 =
      norm2 c ^ 2 + norm2 W ^ 2 + 2 * pairing2 c W + norm2 x ^ 2 + 2 * (pairing2 c x + pairing2 W x) := by
    rw [normOf_box_sq, normOf_box_sq, ← hGramAddLeft]
  refine eq_add_of_norm_le ?_ ?_
  · nlinarith [normOf_nonneg s, normOf_nonneg (c ⊞₂ W ⊞₂ x)]
  · have a1 := hGramAddLeft s
    have a2 : pairing2 c s = norm2 c ^ 2 + pairing2 c (W ⊞₂ x) := gram_add_self_left c _
    have a3 := inner_box_left_of_compatible W c (W ⊞₂ x)
    have hGramWAdd := gram_add_self_left W x
    have hBoxRel := inner_box_left_of_compatible x c (W ⊞₂ x)
    have hGramXAdd : pairing2 x (W ⊞₂ x) = norm2 x ^ 2 + pairing2 x W := by rw [box_comm]; exact gram_add_self_left x W
    have := inner_comm s (c ⊞₂ W); have := inner_comm s x; have := inner_comm W c
    have := inner_comm x c; have := inner_comm x W
    rw [e2]
    linarith

private theorem comp_boxSum_smul_assoc {φ ψ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (V x : Filtration2 L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have hePos : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := frobenius_data_mul_left2 hePos.le
  have hF : MonotoneWithLinearGrowth (ψ + fun t => (e : ℝ) * t) := frobenius_data_add hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [smul_eq_comp e hl V]; exact box_comp_comp ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := exists_left_inverse_add_mul hψ hePos
  have hPhiK := admissible_comp2 hφ hk
  have hCompShiftEq : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) hPhiK (comp _ hF V) := by
    rw [comp_comp hF hPhiK (admissible_comp2 hPhiK hF)]; exact comp_congr_fun hCompShiftEq.symm V
  rw [hbe, ha]
  exact comp_boxSum_assoc _ x hPhiK

theorem box_comp_box_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (h : MonotoneWithLinearGrowth (φ + ψ)) (V x : Filtration2 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← box_comp_comp φ ψ hφ hψ h V]
  have key := comp_boxSum_smul_assoc hφ hψ V x
  have hContinuousBoxAdd : ∀ {f g : ℝ≥0 → Filtration2 L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => continuous_box.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    MetricCone.continuous_smul2.comp₂ continuous_id continuous_const
  have hFinalCost := hContinuousBoxAdd (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((hContinuousBoxAdd continuous_const (hContinuousBoxAdd hFinalCost continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((hContinuousBoxAdd (hContinuousBoxAdd continuous_const hFinalCost) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [MetricCone.zero_smul2, box_zero] at this

end Filtration2

end AuxiliaryTheory
