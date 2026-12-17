/- Reading edition
Establishes base-P digit uniqueness and bijectivity for modular tuples, characterizes
fibers of individual digits, and constructs a flat subcone containing all prefix-digit, V,
and A partition elements. Warning: `degree4` is the digit map at one place, not a degree.
-/

module

public import P.Zeta.T.TruncatedPartitionDecomposition
public import P.Zeta.P.PrefixResidueJointNondegeneracy
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.BaseDigitsFlatCone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates ZeroEstimates.Field

theorem eq_of_base_digits_eq {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine eq_of_base_digits_eq hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem mod_pow_div_pow_mod {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def digitsEquiv (P r : ℕ) (x : ResidueVector D (P ^ r)) : Fin r → ResidueVector D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem bijective_digitsEquiv (P r : ℕ) [NeZero P] : Function.Bijective (digitsEquiv (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine eq_of_base_digits_eq hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [digitsEquiv] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem mod_pow_eq_iff_digits_eq2 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← mod_pow_div_pow_mod (P := P) a hi, ← mod_pow_div_pow_mod (P := P) b hi, h]
  · intro h
    refine eq_of_base_digits_eq hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [mod_pow_div_pow_mod a hi, mod_pow_div_pow_mod b hi]
    exact h i hi

end ZetaTheory.ZeroDensityData2.DescentStepComparison.BaseDigitsFlatCone

namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.BaseDigitsFlatCone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

def degree4 (F : E.DescentStepData) (i : Fin F.S.r) : SampleDomain → ResidueVector E.w.D F.S.P :=
  fun ω => digitsEquiv F.S.P F.S.r (F.X.upper_companion F.S.r ω) i

theorem reduction_eq_iff_congruent (F : E.DescentStepData) (k : ℕ) (ω ω' : SampleDomain) :
    F.X.upper_companion k ω = F.X.upper_companion k ω' ↔ ∀ c, (F.X.baseCoord7 ω c).val % F.S.P ^ k = (F.X.baseCoord7 ω' c).val % F.S.P ^ k := by
  simp only [Local2.ModularCascade.Construction3.upper_companion, Local2.ModularCascade.castMod, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem digit_map_eq_iff (F : E.DescentStepData) (i : Fin F.S.r) (ω ω' : SampleDomain) :
    degree4 F i ω = degree4 F i ω' ↔ ∀ c, (F.X.baseCoord7 ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.baseCoord7 ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [degree4, digitsEquiv, Local2.ModularCascade.Construction3.upper_companion, Local2.ModularCascade.castMod, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', mod_pow_div_pow_mod _ i.isLt, mod_pow_div_pow_mod _ i.isLt]

theorem exists_flatSubcone_digits_V_A (F : E.DescentStepData) :
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ (∀ j < F.S.r, partitionValue E.w.W (F.X.upper_companion (j + 1)) ∈ 𝒦) ∧
      partitionValue E.w.W F.X.V ∈ 𝒦 ∧ partitionValue E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (bijective_digitsEquiv (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1)))))
  have hJointNondeg : Uniform2 (fun ω => ((fun i => degree4 F i ω), F.X.V ω, F.X.A ω)) :=
    Locality.nondegenerate_comp_equiv (Local2.ModularCascade.ControlData.nondegenerate_prefixMod_V_A F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => ResidueVector E.w.D F.S.totalVGram
    | some none => ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1)))
    | some (some _) => ResidueVector E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (ResidueVector E.w.D F.S.totalVGram))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (ResidueVector E.w.D F.S.P))
  let X : ∀ o, SampleDomain → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => degree4 F i
  let e2 : ((Fin F.S.r → ResidueVector E.w.D F.S.P) × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : Uniform2 (fun ω o => X o ω) := by
    have h2 := Locality.nondegenerate_comp_equiv hJointNondeg e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := TruncPartitionDecomp.exists_flatSubcone_of_nondegenerate (E := E) hX
  have hV : partitionValue E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : partitionValue E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, partitionValue E.w.W (degree4 F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : Uniform2 (fun ω a => degree4 F a ω) :=
    ((nondegenerate_pair_iff (E := fun ω a => degree4 F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 hJointNondeg).1
  have key : ∀ j, j ≤ F.S.r → partitionValue E.w.W (F.X.upper_companion j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : partitionValue E.w.W (F.X.upper_companion 0) = partitionValue E.w.W (fun _ : SampleDomain => ()) :=
        partitionElement_eq_of_refines (fun ω ω' _ => (reduction_eq_iff_congruent F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, partitionElement_const]
      exact h.zero
    | succ j ih =>
      intro hj
      have hjLt : j < F.S.r := hj
      let jFin : Fin F.S.r := ⟨j, hjLt⟩
      have hI : AuxiliaryTheory.PrimeCoordinates.Indep (F.X.upper_companion j) (degree4 F jFin) := by
        refine indep_of_complementary_coordinates hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω jFin (lt_irrefl j))
        refine (reduction_eq_iff_congruent F j ω ω').2 fun c => (mod_pow_eq_iff_digits_eq2 hP j _ _).2 fun i hi => ?_
        exact (digit_map_eq_iff F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have hPartEq : partitionValue E.w.W (F.X.upper_companion (j + 1)) = partitionValue E.w.W (pair2 (F.X.upper_companion j) (degree4 F jFin)) := by
        refine partitionElement_eq_of_refines (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have hPairEq : (F.X.upper_companion j ω, degree4 F jFin ω) = (F.X.upper_companion j ω', degree4 F jFin ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hPairEq
          refine (reduction_eq_iff_congruent F (j + 1) ω ω').2 fun c => (mod_pow_eq_iff_digits_eq2 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (mod_pow_eq_iff_digits_eq2 hP j _ _).1 ((reduction_eq_iff_congruent F j ω ω').1 h1 c) i hi
          · exact (digit_map_eq_iff F jFin ω ω').1 h2 c
        · have hm := (reduction_eq_iff_congruent F (j + 1) ω ω').1 hω
          show (F.X.upper_companion j ω, degree4 F jFin ω) = (F.X.upper_companion j ω', degree4 F jFin ω')
          refine Prod.ext ((reduction_eq_iff_congruent F j ω ω').2 fun c => ?_) ((digit_map_eq_iff F jFin ω ω').2 fun c => ?_)
          · exact (mod_pow_eq_iff_digits_eq2 hP j _ _).2 fun i hi => (mod_pow_eq_iff_digits_eq2 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (mod_pow_eq_iff_digits_eq2 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [hPartEq, (partitionElement_pair_of_indep hI).1]
      exact h.box _ (ih (by omega)) _ (hD jFin)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end ZetaTheory.ZeroDensityData2.DescentStepComparison.BaseDigitsFlatCone

end
