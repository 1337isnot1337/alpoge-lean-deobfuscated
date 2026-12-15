/- Reading edition
Combines a pointwise-to-sum comparison for integrated local defects on reduced graded
filtrations with a finite-set averaging inequality to bound both the total defect sum and
each individual defect term.
-/

module
public import P.ZeroEstimates.T.TruncatedPairingReductionBounds
public import P.ZeroEstimates.T.TruncatedLocalPairingReductionBound
public import P.ZeroEstimates.G.GramSumReductionInequality
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.ZeroEstimates.R.ReductionOfFiltrationOperations

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)


theorem sum_localDefect_le_mul_single {k : ℕ} (D : LocalModels.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ secondTerm2 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.restrictValue T₀ ⊞₂ Z.restrictValue secondTerm2 = 0) (hF : ∀ v, Z.restrictValue F₁ ⊞₂ Z.restrictValue (F₂ v) = Z.restrictValue T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsIntegerStep y n) (hx : ∀ v, IsIntegerStep (x v) n) {δ : ℝ}
    (hYDist : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - D.supportFiltration.degree4)
    (h₂ : ∀ v, α₂ ≤ D.supportFiltration.truncatedLocalPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, pairing2 (D.z w) secondTerm2)
    (hr : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.filtrationDefect D.supportFiltration (ι (u v) : OnePoint (algClosureZMod P)) q ≤
      (hi / lo : ℝ) * Z.filtrationDefect D.supportFiltration (ι (u v') : OnePoint (algClosureZMod P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with hKappaDef
  have hLoPos : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hKappaNonneg : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hLoPos.le
  have hKappaMul : κ * lo = hi := by rw [hKappaDef]; field_simp
  have hr0 : 0 ≤ r := le_trans (MetricCone.normOf_nonneg _) hr
  set xv : OnePoint (algClosureZMod P) := (ι (u v') : OnePoint (algClosureZMod P)) with hxv
  set p : algClosureZMod P × algClosureZMod P := kernelVector (chartMatrix xv) with hPEq9
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.filtrationFiber D.supportFiltration p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hNormHLeR : norm2 H ≤ r := by
    have hFiltrationAux := Z.reducedFiltration_groupLaw_eq D.supportFiltration hp hp'
    have h1 : norm2 H ^ 2 = norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
      rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, hH, hFiltrationAux]
    have ha := MetricCone.normOf_nonneg H
    have hb' := MetricCone.normOf_nonneg (D.supportFiltration.eval2 (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (algClosureZMod P)) := by
    simp [Finset.mem_image]
  have hI := Z.filtration_truncated_pairing_le_gram D.supportFiltration hy (Finset.univ.image fun v => (ι (u v) : OnePoint (algClosureZMod P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), MetricCone.inner_comm] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = chartMatrix xv := by
    rw [show chartMatrix xv = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hGramAux := Z.truncatedLocalPairing_le_gram_add D.supportFiltration hg hgx (hx v') hq
  rw [MetricCone.inner_comm, ← hPEq9, ← hH] at hGramAux
  have hpos := Z.sum_gram_le_gram_fiber D hp secondTerm2
  rw [← hH] at hI hpos
  have hInnerBoxT := MetricCone.inner_box_left_of_compatible H (Z.restrictValue T₀) (Z.restrictValue secondTerm2)
  rw [hT, MetricCone.inner_zero_right2] at hInnerBoxT
  have hInnerBoxF := MetricCone.inner_box_left_of_compatible H (Z.restrictValue F₁) (Z.restrictValue (F₂ v'))
  rw [hF v'] at hInnerBoxF
  have hy1 : |pairing2 H (Z.restrictValue y) - pairing2 H (Z.restrictValue (hi • F₁))| ≤ norm2 H * dist (Z.restrictValue y) (Z.restrictValue (hi • F₁)) :=
    MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
  have hx1 : |pairing2 H (Z.restrictValue (x v')) - pairing2 H (Z.restrictValue (lo • F₂ v'))| ≤
      norm2 H * dist (Z.restrictValue (x v')) (Z.restrictValue (lo • F₂ v')) := MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
  have hdy : dist (Z.restrictValue y) (Z.restrictValue (hi • F₁)) ≤ δ := le_trans (Z.reduceFiltration_dist_le _ _) hYDist
  have hdx : dist (Z.restrictValue (x v')) (Z.restrictValue (lo • F₂ v')) ≤ δ := le_trans (Z.reduceFiltration_dist_le _ _) (hxd v')
  rw [Z.reduce_smul, MetricCone.inner_smul_right2] at hy1
  rw [Z.reduce_smul] at hdy
  rw [Z.reduce_smul, MetricCone.inner_smul_right2] at hx1
  rw [Z.reduce_smul] at hdx
  have hny : norm2 H * dist (Z.restrictValue y) (hi • Z.restrictValue F₁) ≤ r * δ :=
    mul_le_mul hNormHLeR hdy dist_nonneg hr0
  have hnx : norm2 H * dist (Z.restrictValue (x v')) (lo • Z.restrictValue (F₂ v')) ≤ r * δ :=
    mul_le_mul hNormHLeR hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * pairing2 H (Z.restrictValue (F₂ v')) ≥ α₂ - Z.filtrationDefect D.supportFiltration xv q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * pairing2 H (Z.restrictValue (F₂ v')) ≥ κ * (α₂ - Z.filtrationDefect D.supportFiltration xv q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc hKappaNonneg
    rw [← hKappaMul]; nlinarith [this]
  have hbt : pairing2 H (Z.restrictValue T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * pairing2 H (Z.restrictValue F₁) ≤ (hi : ℝ) * (b - pairing2 H (Z.restrictValue (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, hGramAux, hy2, hny, hc', ha]

theorem sum_le_of_forall_sum_le_mul_add {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (hThetaLeOne : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (hSumLe41 : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨minimizer, -, hMin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f minimizer with hm
  have hm0 : 0 ≤ m := hf minimizer
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => hMin w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := hSumLe41 minimizer
  have hKappaMulLe : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have hOLeM : o ≤ M := le_max_left _ _
  have hMNonneg7 : 0 ≤ M := le_max_right _ _
  have hCardMulThetaLeM : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have hCardMulLeDivTheta : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right hCardMulLeDivTheta (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have hReorderFactors : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem exists_filtration_defect_le {k : ℕ} (D : LocalModels.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hThetaLeOne : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (hRatioLe11 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ secondTerm2 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.restrictValue T₀ ⊞₂ Z.restrictValue secondTerm2 = 0) (hF : ∀ v, Z.restrictValue F₁ ⊞₂ Z.restrictValue (F₂ v) = Z.restrictValue T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsIntegerStep y n) (hx : ∀ v, IsIntegerStep (x v) n) {δ : ℝ}
    (hYDist : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - D.supportFiltration.degree4)
    (h₂ : ∀ v, α₂ ≤ D.supportFiltration.truncatedLocalPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, pairing2 (D.z w) secondTerm2)
    (hr : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ r) (v : V) :
    Z.filtrationDefect D.supportFiltration (ι (u v) : OnePoint (algClosureZMod P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_le_of_forall_sum_le_mul_add (fun w => Z.filtrationDefect D.supportFiltration (ι (u w) : OnePoint (algClosureZMod P)) q)
    (fun w => Z.integratedDefect_nonneg D.supportFiltration _ q) hθ hThetaLeOne hRatioLe11
    (Z.sum_localDefect_le_mul_single D hlo u hu F₂ hT hF hq x hy hx hYDist hxd h₁ h₂ hb hr)
  have hOrderLeSum : Z.filtrationDefect D.supportFiltration (ι (u v) : OnePoint (algClosureZMod P)) q ≤ ∑ w, Z.filtrationDefect D.supportFiltration (ι (u w) : OnePoint (algClosureZMod P)) q :=
    Finset.single_le_sum (f := fun w => Z.filtrationDefect D.supportFiltration (ι (u w) : OnePoint (algClosureZMod P)) q)
      (fun w _ => Z.integratedDefect_nonneg D.supportFiltration _ q) (Finset.mem_univ v)
  have hMNonneg7 := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem sum_localDefect_le_inv_theta {k : ℕ} (D : LocalModels.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (hThetaLeOne : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (hRatioLe11 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ secondTerm2 F₁ : M.F} (F₂ : V → M.F) (hT : Z.restrictValue T₀ ⊞₂ Z.restrictValue secondTerm2 = 0)
    (hF : ∀ v, Z.restrictValue F₁ ⊞₂ Z.restrictValue (F₂ v) = Z.restrictValue T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : IsIntegerStep y n) (hx : ∀ v, IsIntegerStep (x v) n) {δ : ℝ} (hYDist : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - D.supportFiltration.degree4)
    (h₂ : ∀ v, α₂ ≤ D.supportFiltration.truncatedLocalPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, pairing2 (D.z w) secondTerm2)
    (hr : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ r) :
    ∑ v, Z.filtrationDefect D.supportFiltration (ι (u v) : OnePoint (algClosureZMod P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sum_le_of_forall_sum_le_mul_add (fun w => Z.filtrationDefect D.supportFiltration (ι (u w) : OnePoint (algClosureZMod P)) q)
    (fun w => Z.integratedDefect_nonneg D.supportFiltration _ q) hθ hThetaLeOne hRatioLe11
    (Z.sum_localDefect_le_mul_single D hlo u hu F₂ hT hF hq x hy hx hYDist hxd h₁ h₂ hb hr)

end ReductionData6

end ZeroEstimates.Field
