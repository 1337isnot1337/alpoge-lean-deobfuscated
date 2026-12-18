/- Reading edition
Proves value-congruence and reduction formulas for assembled and lifted modular coordinate
maps, uniformity of reduced and lifted pairs, a mixed-radix join equivalence, modulus
admissibility from bounds, and inverse-power scale bounds. Warnings:
`nondegenerate_pair_reduce_left2` and `nondegenerate_top_lift` conclude `Uniform2`, not
nondegeneracy, `copySumJoinEquiv` is the join equivalence with no copy or sum, `hDataZ`
binds `3 ≤ Z`, and `E.depth6` is a depth parameter.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.M.MixedRadixLiftApproximationDescent
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ModulusAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem upper_companion_eq (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]

theorem galoisIntegerLift_congr_val (E : ZeroDensityData2 L) {q q' : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (X' : SampleDomain → ResidueVector E.w.D q') (o : SampleDomain)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.galoisIntegerLift 1 X o = E.w.galoisIntegerLift 1 X' o := by
  simp only [Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, h]

theorem reduce_congr_val (E : ZeroDensityData2 L) (r : ℕ) {q q' : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (X' : SampleDomain → ResidueVector E.w.D q')
    (o : SampleDomain) (h : ∀ j, (X o j).val = (X' o j).val) : E.upper_companion r X o = E.upper_companion r X' o := by
  funext j
  rw [upper_companion_eq, upper_companion_eq, h]

theorem nondegenerate_pair_reduce_left2 (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : SampleDomain → ResidueVector E.w.D N) (H : SampleDomain → ResidueVector E.w.D K) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (pair2 (E.upper_companion r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let reduceMap : ResidueVector E.w.D N →+ ResidueVector E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hReduceMapSurjective : Function.Surjective reduceMap := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : ResidueVector E.w.D N × ResidueVector E.w.D K →+ ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D K :=
    reduceMap.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := hReduceMapSurjective y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.upper_companion r Y o j = ZMod.cast (Y o j)
  rw [upper_companion_eq, ZMod.cast_eq_val, Int.cast_natCast]

theorem prime_pow_mul_compl_eq_top (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.complementModulus r = E.top := by
  simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem nondegenerate_top_lift (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : SampleDomain → ResidueVector E.w.D N) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (pair2 Y H)) :
    Uniform2 (E.liftWithHighMod r Y H E.top) := by
  have hp := nondegenerate_pair_reduce_left2 E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.complementModulus r = N' →
      Uniform2 (fun o (j : E.w.D) => ((((E.upper_companion r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh (E.upper_companion r Y) H hp).1
  exact key E.top (prime_pow_mul_compl_eq_top E hr)

theorem reduce_assembled_copy (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : SampleDomain → ResidueVector E.w.D N) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (o : SampleDomain) :
    E.upper_companion r (E.liftWithHighMod r Y H E.top) o = E.upper_companion r Y o := by
  funext j
  have htop := prime_pow_mul_compl_eq_top E hr
  have hlt : (E.upper_companion r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.upper_companion r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.upper_companion r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.complementModulus r := Nat.mul_le_mul_left _ h2
  rw [upper_companion_eq]
  simp only [ZeroDensityData2.liftWithHighMod]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def join2 (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem join_val {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (join2 Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem join_injective {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (join2 Ω M) := by
  intro x y h
  have hWitness := congrArg ZMod.val h
  rw [join_val, join_val] at hWitness
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) hWitness
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have hOmegaPos : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at hWitness
    exact Nat.eq_of_mul_eq_mul_left hOmegaPos (Nat.add_left_cancel hWitness)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def copySumJoinEquiv (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    ResidueVector D Ω × ResidueVector D M ≃ ResidueVector D (Ω * M) :=
  Equiv.ofBijective (fun x j => join2 Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => join_injective (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem reduce_mixed_radix_lift (E : ZeroDensityData2 L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : SampleDomain → ResidueVector E.w.D Ω) (V : SampleDomain → ResidueVector E.w.D M) (o : SampleDomain) :
    E.upper_companion r (MixedRadixDescent.lift X V) o = E.upper_companion r X o := by
  funext j
  have hWitness : (MixedRadixDescent.lift X V o j).val = (X o j).val + Ω * (V o j).val := join_val (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [upper_companion_eq, upper_companion_eq, hWitness, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem isAdmissibleExtension_of_bounds (E : ZeroDensityData2 L) (hE : E.withinBounds 7) {m N : ℕ} (hNPos : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : IsAdmissibleExtension E.w E.sc m N := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  refine ⟨hY, ?_⟩
  have hPowLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.primeBound : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hPowLeZ
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
  have hLogNLeLogTop : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast hNPos) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hundred_le]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hOneLeZ (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hLogNLeLogTop (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hLogZLe) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem err_mul_T_sq_le_inv_Z_pow (E : ZeroDensityData2 L) {j : ℕ} (hj : j + 2 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have he1 : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hTPos : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem three_mul_inv_pow_succ_le {Z : ℝ} (hDataZ : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZPos]; exact hDataZ
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end ZetaTheory.ZeroDensityData2.ModulusAssembly

end
