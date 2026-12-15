/- Reading edition
Proves that the negative reciprocal of the Weierstrass y-coordinate is meromorphic and
lattice-periodic, with only countably many coincidences under any nonlattice translation.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

namespace ReciprocalYTranslationProperties

open Filter Topology

noncomputable def twiceUniformizedY (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma twice_y_meromorphic : Meromorphic (twiceUniformizedY W L) := by
  unfold twiceUniformizedY
  fun_prop

lemma twice_y_analyticAt_of_not_mem {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (twiceUniformizedY W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold twiceUniformizedY
  fun_prop

lemma twice_y_orderAt_zero : meromorphicOrderAt (twiceUniformizedY W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have hRest : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have hTwoAux2 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (hTwoAux2.trans hB))
  have hsplit : twiceUniformizedY W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [twiceUniformizedY, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ hRest), hP']
  rfl

lemma neg_inv_y_eq_smul_inv_of_not_mem {z : ℂ} (hz : z ∉ L.lattice) :
    uniformizedNegInverseY W L z = ((-2 : ℂ) • (twiceUniformizedY W L)⁻¹) z := by
  simp [uniformizedNegInverseY, hz, twiceUniformizedY, div_eq_mul_inv]

lemma neg_inv_y_eventuallyEq_smul_inv (x : ℂ) : uniformizedNegInverseY W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (twiceUniformizedY W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact neg_inv_y_eq_smul_inv_of_not_mem W L fun h ↦ hz ⟨h, hzx⟩

lemma neg_inv_y_meromorphic : Meromorphic (uniformizedNegInverseY W L) := fun x ↦
  ((twice_y_meromorphic W L x).inv.const_smul (-2 : ℂ)).congr (neg_inv_y_eventuallyEq_smul_inv W L x).symm

lemma neg_inv_y_orderAt (x : ℂ) :
    meromorphicOrderAt (uniformizedNegInverseY W L) x = -meromorphicOrderAt (twiceUniformizedY W L) x := by
  rw [meromorphicOrderAt_congr (neg_inv_y_eventuallyEq_smul_inv W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma neg_inv_y_add_period {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    uniformizedNegInverseY W L (z + l) = uniformizedNegInverseY W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [uniformizedNegInverseY, hz, h₃.2 hz]
  · simp [uniformizedNegInverseY, hz, mt h₃.1 hz, h₁, h₂]

lemma twice_y_orderAt_ne_top (x : ℂ) : meromorphicOrderAt (twiceUniformizedY W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((twice_y_meromorphic W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [twice_y_orderAt_zero]; exact WithTop.coe_ne_top)

lemma countable_neg_inv_y_coincidences {l : ℂ} (hl : l ∉ L.lattice) :
    {z | uniformizedNegInverseY W L (z + l) = uniformizedNegInverseY W L z}.Countable := by
  have hf := neg_inv_y_meromorphic W L
  have hMeromorphic : Meromorphic (uniformizedNegInverseY W L ∘ (· + l) - uniformizedNegInverseY W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (uniformizedNegInverseY W L ∘ (· + l) - uniformizedNegInverseY W L) 0 ≠ ⊤ := by
    intro htop
    have heq : uniformizedNegInverseY W L ∘ (· + l) =ᶠ[𝓝[≠] 0] uniformizedNegInverseY W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      neg_inv_y_orderAt, neg_inv_y_orderAt, twice_y_orderAt_zero] at h₁
    have hnn := (twice_y_analyticAt_of_not_mem W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (twice_y_orderAt_ne_top W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have imported_bound_spec : ∀ u ∈ Set.univ, meromorphicOrderAt (uniformizedNegInverseY W L ∘ (· + l) - uniformizedNegInverseY W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (hMeromorphic.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have hKey17 := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (hMeromorphic.meromorphicOn (s := Set.univ)) imported_bound_spec
  have hCount := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (uniformizedNegInverseY W L ∘ (· + l) - uniformizedNegInverseY W L) z = 0}) (U := Set.univ)
      hKey17)
  simpa [sub_eq_zero] using hCount

end ReciprocalYTranslationProperties

theorem neg_inv_y_translation_properties : ReciprocalYTranslationProperties := fun W L ↦
  ⟨ReciprocalYTranslationProperties.neg_inv_y_meromorphic W L, fun _ hl z ↦ ReciprocalYTranslationProperties.neg_inv_y_add_period W L hl z,
    fun _ hl ↦ ReciprocalYTranslationProperties.countable_neg_inv_y_coincidences W L hl⟩

end ArithmeticResults
