/- Reading edition
Combines union bounds, integer-lift coordinate formulas, and modulus error estimates to
construct a jointly nondegenerate family at new moduli whose prime-power reductions agree
with the original family outside small measure.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.F.FiniteCouplingAndModulusSwap

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ModulusCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem measure_exists_le_sum3 {κ : Type} [Fintype κ] (A : κ → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem repr_integer_lift_apply4 {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : ResidueVector D n) (j : D) : b.repr (ZeroEstimates.Field.lift2 b x) j = ((x j).val : ℤ) := by
  unfold ZeroEstimates.Field.lift2
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem reduction_apply_eq_int_cast (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [ZeroDensityData2.upper_companion, coordReduce]
  rw [repr_integer_lift_apply4]

private theorem card_mul_pow_sum_div_prod_le_tau_div (E : ZeroDensityData2 L) (hE : E.withinBounds 1) {m r a b : ℕ} (ha : E.AdmissibleModulus m r a) (hb : E.AdmissibleModulus m r b)
    (ha0 : 0 < a) (hNonneg6 : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, hScaleCond⟩, -, -, hTPowLeBeta, hlo, -⟩, -⟩ := E.width_params_exist
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith
  have hTLeBeta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ hOneLeT (by omega)) hTPowLeBeta
  have hBetaTLeLo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have hLoPos : 0 < E.sc.lo := by nlinarith
  have hBetaPos : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := hScaleCond
  have hEnvBound := E.primeBound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold ZeroDensityData2.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have hZLeT : E.Z ≤ E.sc.T := by simpa using hZT
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    unfold ZeroDensityData2.Υ
    push_cast
    exact this
  have hUpsilonPos : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) hLoSqLeUpsilon
  have hq : ∀ c : ℕ, E.AdmissibleModulus m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have hCPosReal : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ hCPosReal (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast hNonneg6
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb hNonneg6]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hBetaTFourthLeLoFourth : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) hBetaTLeLo 4
    have hOneLeTauBeta : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ hBetaPos.le
      rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
    have hSixtyFourLeTCube : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have hSixtyFourTLeTFourth : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right hSixtyFourLeTCube (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have hOneLeBetaCube : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have hTauPos : 0 < E.sc.τ := by
      have := E.sc.tauPos; exact this
    have hTauBetaTFourthLe : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left hBetaTFourthLeLoFourth hTauPos.le
    have hTauBetaTFourthFactor : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have hTFourthLeProduct : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) hOneLeBetaCube
      have hProductLe := mul_le_mul hOneLeTauBeta h5 (by positivity) (by positivity)
      simpa using hProductLe
    linarith [hd, hZLeT, hSixtyFourTLeTFourth]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem exists_modulus_change_coupling : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)), (∀ z, E.AdmissibleModulus m r (q z)) →
      (∀ z, E.AdmissibleModulus m r (q' z)) → E.jointlyNondegenerate X →
      ∃ X' : ∀ z, SampleDomain → ResidueVector E.w.D (q' z), E.jointlyNondegenerate X' ∧
        ∀ z, prob (fun o => E.upper_companion r (X z) o ≠ E.upper_companion r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => ModulusCoupling2.exists_witness2 (q z) (q' z) (E.P ^ r)
  obtain ⟨W, hWNondeg, hWXIndep⟩ := exists_nondegenerate_indep ((z : ι) → ResidueVector E.w.D (q' z)) hX.1
  have hWXNondeg : Uniform2 (pair2 W fun o z => X z o) := nondegenerate_pair_iff.2 ⟨hWNondeg, hX, hWXIndep⟩
  let G : ((z : ι) → ResidueVector E.w.D (q' z)) × ((z : ι) → ResidueVector E.w.D (q z)) ≃
      ((z : ι) → ResidueVector E.w.D (q' z)) × ((z : ι) → ResidueVector E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := Locality.nondegenerate_comp_equiv hWXNondeg G
  let X' : ∀ z, SampleDomain → ResidueVector E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', Locality.nondegenerate_fst_of_pair (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → ResidueVector E.w.D (q' z)) × ((z : ι) → ResidueVector E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := Locality.nondegenerate_comp_equiv hWXNondeg H
  have h2 := ((nondegenerate_family_iff (E := fun z o => H (pair2 W (fun o z => X z o) o) z)).1 h1).1 z
  have hXWCoordNondeg : ∀ j, Uniform2 (fun o => (X z o j, W o z j)) := fun j =>
    ((nondegenerate_family_iff (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.upper_companion r (X z) o ≠ E.upper_companion r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [reduction_apply_eq_int_cast, reduction_apply_eq_int_cast, hc j]
  have hj : ∀ j, prob (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : prob (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        FiniteEntropy.prob (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      Locality.prob_uniform_pred (hXWCoordNondeg j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold FiniteEntropy.prob
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have hModuliProductPos : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right hModuliProductPos]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := card_mul_pow_sum_div_prod_le_tau_div E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc prob (fun o => E.upper_companion r (X z) o ≠ E.upper_companion r (X' z) o)
      ≤ prob (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, prob (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measure_exists_le_sum3 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end ZetaTheory.ZeroDensityData2.ModulusCoupling

end
