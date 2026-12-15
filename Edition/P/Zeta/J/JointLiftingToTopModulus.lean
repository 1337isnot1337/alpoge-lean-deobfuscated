/- Reading edition
Proves uniqueness and existence of mixed-radix digit decompositions and lifts a finite
family to the top modulus while preserving joint nondegeneracy with an auxiliary map.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
import P.Zeta.M.ModularVectorCouplingsAndTranslations
import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.TopModulusLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def encodeTopDigits (E : ZeroDensityData2 L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.complementModulus r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem encode_top_digits_val (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.complementModulus r)) :
    (encodeTopDigits E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.complementModulus r = E.top := by
    simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.complementModulus r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold encodeTopDigits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem encode_top_digits_injective (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.complementModulus r)} (he : encodeTopDigits E r a h = encodeTopDigits E r a' h') :
    a = a' ∧ h = h' := by
  have hValEq := congrArg ZMod.val he
  rw [encode_top_digits_val E hr, encode_top_digits_val E hr] at hValEq
  have hPowPos13 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) hValEq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) hValEq
    simp only [Nat.add_mul_div_left _ _ hPowPos13, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem encode_top_digits_surjective (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.complementModulus r), encodeTopDigits E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.complementModulus r = E.top := by
    simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have hPowPos13 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have hValDivPowLt : z.val / E.P ^ r < E.complementModulus r := by
    rw [Nat.div_lt_iff_lt_mul hPowPos13, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.complementModulus r))), ?_⟩
  apply ZMod.val_injective
  rw [encode_top_digits_val E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hValDivPowLt,
    Nat.mod_add_div]

theorem exists_nondegenerate_family_lift (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → SampleDomain → ResidueVector E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ)
    (h : Uniform2 (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ coords3 : ν → SampleDomain → ResidueVector E.w.D E.top, Uniform2 (fun ω => ((fun i => coords3 i ω), V ω)) ∧ ∀ i, E.upper_companion r (coords3 i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set copiesAndV : SampleDomain → (ν → ResidueVector E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with hPApply
  obtain ⟨H, hH, hind⟩ := RealizationSystem.exists_nondegenerate_indep_family (fun _ : Unit => copiesAndV) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.complementModulus r))
  have hIndepH : AuxiliaryTheory.PrimeCoordinates.Indep copiesAndV H := AuxiliaryTheory.PrimeCoordinates.Indep.mono hind (fun ω ω' e => congrFun e ()) (TowerApproximation.factors_through_self H)
  have hU := TowerApproximation.nondegenerate_pair_linear_forms h hH hIndepH
  have hbij : Function.Bijective (fun p : ((ν → ResidueVector E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.complementModulus r)) =>
      (((fun i j => encodeTopDigits E r (p.1.1 i j) (p.2 (i, j))) : ν → ResidueVector E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        encode_top_digits_injective E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (encode_top_digits_surjective E hr (x i j)).choose.1, v⟩,
        fun p => (encode_top_digits_surjective E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (encode_top_digits_surjective E hr (x i j)).choose_spec
  refine ⟨fun i ω j => encodeTopDigits E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact Locality.nondegenerate_comp_equiv hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.upper_companion r (fun ω j => encodeTopDigits E r (Ê i ω j) (H ω (i, j))) ω j =
        (((encodeTopDigits E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]
    rw [key, encode_top_digits_val E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end ZetaTheory.ZeroDensityData2.TopModulusLifting

end
