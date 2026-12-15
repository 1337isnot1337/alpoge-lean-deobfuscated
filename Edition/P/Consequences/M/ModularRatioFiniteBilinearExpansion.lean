/- Reading edition
For p ≥ 1000, uses uniqueness of q-expansions and coefficient interpolation to construct
finite bilinear expressions agreeing with modular ratios when the imaginary parts have
sufficiently large product and j-values differ.
-/

module
public import P.Consequences.M.ModularRatioDoubleQExpansionAtOneThousand
public import P.Consequences.F.FiniteDimensionalCongruenceInvariantSpanPart2
public import P.Consequences.C.CyclotomicTensorDenominatorClearingPart3
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart3
public import P.Consequences.M.ModularRatioAdjugateSymmetryPart3
public import P.Consequences.M.ModularRatioHolomorphyAndExtensionPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem det_map_SL_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem det_map_SL_mul_eq_of_det (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [Matrix.det_mul, det_map_SL_eq_one, one_mul, hψ]

private theorem map_mul_map_inv_eq_one2 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem det_adjugate_eq_of_det (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [Matrix.det_adjugate, Fintype.card_fin, hψ]
  norm_num

private theorem qExpansion_coeff_eq_zero_of_hasSum_zero {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem qExpansion_coeff_unique3 {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (qExpansion_coeff_eq_zero_of_hasSum_zero hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem q_coeff_mem_span_of_mem_span {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : HasShiftedQExpansion p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine qExpansion_coeff_unique3 hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem has_sum_bilinear_right {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_left {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem mdifferentiable_double_sum {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def natPairEquivFinsupp : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem natPairEquivFinsupp_apply (k l : ℕ) :
    natPairEquivFinsupp (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [natPairEquivFinsupp]

private noncomputable def doubleCoeff (S : ModMatrix p → MvPowerSeries (Fin 2) (cyclotomicIntegers p))
    (ψ : ModMatrix p) (k l : ℕ) : cyclotomicIntegers p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem IsAdmissibleData.modularRatio_double_qExpansion (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hp : 1000 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) :
    ∃ (basicSection : ModMatrix p → ℕ → ℍ → ℂ) (S : ModMatrix p → MvPowerSeries (Fin 2) (cyclotomicIntegers p))
      (K r : ℕ) (e : Fin r ≃ {ψ : ModMatrix p // ψ.det = t} × Fin (K + 1)) (n : ℕ)
      (m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p) (R : ModMatrix p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : ModMatrix p, ψ.det = t → HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) (S ψ) ∧
        (∀ k, HasShiftedQExpansion p A (basicSection ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            cyclotomicIntegers p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, basicSection (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            firstCuspOrder c ψ m₀ N₀ then 0
          else basicSection ψ ((k : ℤ) - (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            firstCuspOrder c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.adjugate)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * basicSection (e i).1.1 (e i).2 τ₁ *
          basicSection (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => basicSection ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => basicSection ψ.adjugate l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
          R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨basicSection, S, hS⟩ := H.modularRatio_hasSum_qExpansion2 hp ht hA
  have hFourierAll : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k,
      HasShiftedQExpansion p A (basicSection ψ k) fun j => (doubleCoeff S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have hGTransform : ∀ ψ : ModMatrix p, ψ.det = t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, HasShiftedQExpansion p A (fun τ => basicSection ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).det = t := det_map_SL_mul_eq_of_det g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [← Matrix.mul_assoc, map_mul_map_inv_eq_one2, Matrix.one_mul] at h
    by_cases hk : (k : ℤ) < firstCuspOrder c ψ m₀ N₀ -
        firstCuspOrder c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => basicSection ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => basicSection ψ k (g • τ)) = basicSection ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (firstCuspOrder c ψ m₀ N₀ -
            firstCuspOrder c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have hGInvariant : ∀ ψ : ModMatrix p, ψ.det = t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, basicSection ψ k (g • τ) = basicSection ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, Matrix.one_mul, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : ModMatrix p // ψ.det = t} × ℕ → ℍ → ℂ := fun x => basicSection x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    finite_dimensional_span_of_cusp_bound (p := p) f A (fun x g => hGTransform x.1.1 x.1.2 g x.2)
      (fun x g hg τ => hGInvariant x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, hSubBase, hSpanEq, hIndepB⟩ := exists_linearIndependent ℂ (Set.range f)
  have hBFinite : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (hSubBase x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype hIndepB
    exact Set.finite_coe_iff.mp hli.finite
  have hBMemRange : ∀ a ∈ B, ∃ x, f x = a := fun a ha => hSubBase ha
  choose idx hidx using hBMemRange
  set K : ℕ := hBFinite.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with hKDef
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (hBFinite.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : ModMatrix p // ψ.det = t} × Fin (K + 1))) ≃
      {ψ : ModMatrix p // ψ.det = t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : ModMatrix p // ψ.det = t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => basicSection (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : ModMatrix p // ψ.det = t} × Fin (K + 1))) → ℕ → cyclotomicIntegers p :=
    fun i j => doubleCoeff S (e i).1.1 (e i).2 j
  have hb : ∀ i, HasShiftedQExpansion p A (b i) fun j => (β i j : ℂ) :=
    fun i => hFourierAll _ (e i).1.2 _
  have hMemSpan : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := hSpanEq ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have hEntryMem : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k, (fun l => (doubleCoeff S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => q_coeff_mem_span_of_mem_span hb (hFourierAll ψ hψ k) (hMemSpan (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k l,
      doubleCoeff S ψ k l = doubleCoeff S ψ.adjugate l k := by
    intro ψ hψ k l
    have hAdjDet : ψ.adjugate.det = t := det_adjugate_eq_of_det hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (cyclotomicIntegers p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.adjugate)
    have hS' : HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ hAdjDet).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.modularRatio_adjugate_swap hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := HasDoubleQExpansion.unique2 (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold doubleCoeff
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : ModMatrix p, ψ.det = t → ∀ l, (fun k => (doubleCoeff S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := hEntryMem ψ.adjugate (det_adjugate_eq_of_det hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := exists_uniform_tensor_denominator β
    (fun x : {ψ : ModMatrix p // ψ.det = t} => doubleCoeff S x.1) (fun x k => hEntryMem x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : ModMatrix p → Fin _ → Fin _ → cyclotomicIntegers p :=
    fun ψ => if h : ψ.det = t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * doubleCoeff S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have hBilinearSum : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (doubleCoeff S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : cyclotomicIntegers p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : ModMatrix p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have hNNeZero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hLeftSum : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = basicSection ψ k τ := by
    intro ψ hψ k τ
    have h1 := (has_sum_bilinear_right hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (doubleCoeff S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [hBilinearSum ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((hFourierAll ψ hψ k).2 τ))
  have hRightSum : ∀ ψ : ModMatrix p, ψ.det = t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = basicSection ψ.adjugate l τ := by
    intro ψ hψ l τ
    have h1 := (has_sum_bilinear_left hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (doubleCoeff S ψ.adjugate l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, hBilinearSum ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((hFourierAll _ (det_adjugate_eq_of_det hψ) l).2 τ))
  have hRelation2 : ∀ ψ : ModMatrix p, ψ.det = t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => basicSection ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_left hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← hLeftSum ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have hRelation : ∀ ψ : ModMatrix p, ψ.det = t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => basicSection ψ.adjugate l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_right hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← hRightSum ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have hEventual : ∀ ψ : ModMatrix p, ψ.det = t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modularJ τ₁ ≠ modularJ τ₂ → R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (natPairEquivFinsupp.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * basicSection ψ k τ₂)) (fun k => by
        have h0 := ((hFourierAll ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, natPairEquivFinsupp_apply, doubleCoeff, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (hRelation2 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have hUnique := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [hUnique]
    ring
  have hMDiff : ∀ ψ : ModMatrix p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (mdifferentiable_double_sum fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (mdifferentiable_double_sum fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨basicSection, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, hRelation2 ψ hψ, hRelation ψ hψ,
    H.eq_modularRatio_of_large_im_product hψ (hMDiff ψ).1 (hMDiff ψ).2 (hEventual ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ hNNeZero _

theorem IsAdmissibleData.modularRatio_eq_bilinear_sum (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → cyclotomicIntegers p) (n : ℕ)
      (m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p) (R : ModMatrix p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, HasShiftedQExpansion p A (b i) fun k => β i k) ∧
      (∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : ModMatrix p, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
        R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨basicSection, S, K, r, e, n, m, R, hn, h⟩ := H.modularRatio_double_qExpansion hF hp ht hA
  refine ⟨r, fun i => basicSection (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end ArithmeticResults
