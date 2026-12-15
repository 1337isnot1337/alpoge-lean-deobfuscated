/- Reading edition
Establishes mutual independence and nondegeneracy for shifted residues and quotient
digits, bounds modular shift errors, and derives a Gram lower bound for translated
partitions.
-/

module
public import P.AuxiliaryBounds.D.DigitQuotientCoordinate
public import P.AuxiliaryBounds.M.ModularShiftQuotientStability
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality

def ShiftedDigitCodomain {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance instFintypeShiftedDigitCodomain {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (ShiftedDigitCodomain P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def shiftedResiduesAndDigits {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, SampleDomain → ZMod (q α))
    (colors : SampleDomain → Fin n → σ → ZMod P) : ∀ i, SampleDomain → ShiftedDigitCodomain P n v i
  | .inl (k, α) => fun ω => project2 P (lift2 (X α)) ω + colors ω k α
  | .inr α => digitQuotient (Ω α) (v α) (X α)

theorem quotient_digit_nondegenerate {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    Uniform2 (digitQuotient Ω v X) := by
  show Uniform2 ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (isBalanced_div_cast hq)

theorem quotient_digits_nondegenerate {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω) :
    Uniform2 fun ω α => digitQuotient (Ω α) (v α) (X α) ω := by
  show Uniform2 ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (isBalanced_pi_map (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => isBalanced_div_cast (hq α))

theorem shift_reduction_error_le {q P : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {familySeq : SampleDomain → ℤ}
    (hW : ∀ ω, 0 ≤ familySeq ω ∧ familySeq ω < P) :
    prob (fun ω => project2 P (lift2 (shift2 X familySeq)) ω ≠ project2 P (lift2 X) ω + (familySeq ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → project2 P (lift2 (shift2 X familySeq)) ω = project2 P (lift2 X) ω + (familySeq ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have hAddCastValEq : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [project2, lift2, shift2, hw, hAddCastValEq]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc prob (fun ω => project2 P (lift2 (shift2 X familySeq)) ω ≠ project2 P (lift2 X) ω + (familySeq ω : ZMod P))
      ≤ prob (fun ω => q < (X ω).val + P) := FiniteProbability.prob_mono fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), prob (fun ω => X ω = c) := by
        convert prob_pred_eq_sum hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem exists_renaming_shift_fixing_noise {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω) {colors : SampleDomain → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) colors) (k : Fin n) :
    ∃ g : RenamingGroup, (∀ α, rename2 g (X α) = shift2 (X α) fun ω => ((colors ω k α).val : ℤ)) ∧ rename2 g colors = colors := by
  obtain ⟨g, hg1, hg2⟩ := exists_renaming_conditional_perm hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem mutuallyIndep_coordinate_noise_pairs {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, SampleDomain → ZMod (q α)} {colors : SampleDomain → Fin n → σ → ZMod P}
    (h : Uniform2 (pair2 (fun ω α => X α ω) colors)) : mutuallyIndep fun α => pair2 (X α) fun ω k => colors ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : Uniform2 fun ω α => (X α ω, fun k => colors ω k α) := nondegenerate_comp_equiv h e
  exact (nondegenerate_family_iff.mp hu).2

theorem mutuallyIndep_residue_digit_pairs {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω) :
    mutuallyIndep fun α => pair2 (project2 P (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)) := by
  exact mutuallyIndep_comp (nondegenerate_family_iff.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem shifted_digits_indep_nondegenerate {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, SampleDomain → ZMod (q α)}
    {colors : SampleDomain → Fin n → σ → ZMod P} (h : Uniform2 (pair2 (fun ω α => X α ω) colors)) :
    mutuallyIndep (shiftedResiduesAndDigits P n Ω v X colors) ∧ (∀ k α, Uniform2 (shiftedResiduesAndDigits P n Ω v X colors (.inl (k, α)))) ∧
      ∀ α, Uniform2 (shiftedResiduesAndDigits P n Ω v X colors (.inr α)) := by
  have hJointXNondeg : Uniform2 fun ω α => X α ω := nondegenerate_fst_of_pair h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : Uniform2 (pair2 (fun ω α => X α ω) fun ω k α => project2 P (lift2 (X α)) ω + colors ω k α) := nondegenerate_comp_equiv h S
  obtain ⟨-, hU, hPairIndep⟩ := nondegenerate_pair_iff.mp h1
  have hD := quotient_digits_nondegenerate hq hJointXNondeg
  have hFamilyIndep : Indep (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)
      (fun ω k α => project2 P (lift2 (X α)) ω + colors ω k α) :=
    hPairIndep.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [digitQuotient, hα]) (factors_through_self _)
  have h2 := nondegenerate_pair_iff.mpr ⟨hD, hU, hFamilyIndep⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, ShiftedDigitCodomain P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := nondegenerate_comp_equiv h2 R
  have e : (fun ω i => shiftedResiduesAndDigits P n Ω v X colors i ω) = fun ω => R (pair2 (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)
      (fun ω k α => project2 P (lift2 (X α)) ω + colors ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : Uniform2 fun ω i => shiftedResiduesAndDigits P n Ω v X colors i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := nondegenerate_family_iff.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem mutuallyIndep.of_determinedBy {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} {Y : ∀ α, SampleDomain → Δ α}
    (h : mutuallyIndep Z) (hY : ∀ α, determinedBy (Y α) (Z α)) : mutuallyIndep Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_injective_variable_code
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).of_determined (hY α)
  have h1 : mutuallyIndep fun α => rename2 g (Y α) := by
    refine joint_indep_of_disjoint_supports (I := I) (fun α => ?_) hd
    exact dependsOn_of_determined (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have hAllEqLoc : Loc fun ω => ∀ α, Y α ω = c α := (Loc.stack hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, rename2 g (Y α) ω = c α) = rename2 g (fun ω => ∀ α, Y α ω = c α) from rfl,
    prob_rename g hAllEqLoc] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => rename2 g (Y α) ω = c α) = rename2 g (fun ω => Y α ω = c α) from rfl]
  exact prob_rename g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem entropy_le_log_card {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_local_entropy hI]
  exact FiniteEntropy.entropy_le_log_card _

theorem translated_partition_gram_lower {K : Type} [Field K] (W : EquivariantModel K) {P n : ℕ} [NeZero P] {perturbation : SampleDomain → Fin n → ZMod P}
    (hW : Uniform2 perturbation) {E : SampleDomain → ZMod P} (hE : Loc E) (hi : Indep perturbation E) :
    ((n : ℝ) - 2) * Real.log P ≤ pairing2 (partitionValue W perturbation) (partitionValue W fun ω k => E ω + perturbation ω k) := by
  have hLogPNonneg : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have hShiftNondeg : Uniform2 fun ω k => E ω + perturbation ω k := (Indep.shearMatrix hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have hWLoc : Loc perturbation := hW.1
  have hShiftLoc : Loc fun ω k => E ω + perturbation ω k := hShiftNondeg.1
  have hEntropyWEq : H perturbation = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have hEntropyShiftEq : H (fun ω k => E ω + perturbation ω k) = n * Real.log P := by rw [hShiftNondeg.H]; simp [Real.log_pow]
  have hEntropyELeLogP : H E ≤ Real.log P := by simpa [ZMod.card] using entropy_le_log_card hE
  have hHp : H (pair2 perturbation fun ω k => E ω + perturbation ω k) ≤ n * Real.log P + Real.log P := by
    calc H (pair2 perturbation fun ω k => E ω + perturbation ω k) ≤ H (pair2 perturbation E) :=
          entropy_le_of_measurable (hWLoc.pair2 hE) (fun ω ω' hω => by
            simp only [pair2, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H perturbation + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [hEntropyWEq]; linarith
  have hd := dist_partition_element_le (W := W) hWLoc hShiftLoc
  have hPartitionDistBound : dist (partitionValue W perturbation) (partitionValue W fun ω k => E ω + perturbation ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (pair2 perturbation fun ω k => E ω + perturbation ω k) - H (fun ω k => E ω + perturbation ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (pair2 perturbation fun ω k => E ω + perturbation ω k) - H perturbation ≤ Real.log P by linarith)
    linarith
  have hsq : dist (partitionValue W perturbation) (partitionValue W fun ω k => E ω + perturbation ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg hPartitionDistBound 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt hLogPNonneg]; ring
  have hip : pairing2 (partitionValue W perturbation) (partitionValue W fun ω k => E ω + perturbation ω k) = (norm2 (partitionValue W perturbation) ^ 2 +
      norm2 (partitionValue W fun ω k => E ω + perturbation ω k) ^ 2 - dist (partitionValue W perturbation) (partitionValue W fun ω k => E ω + perturbation ω k) ^ 2) / 2 := rfl
  rw [hip, normFromZero_partitionElement_sq hWLoc, normFromZero_partitionElement_sq hShiftLoc, hEntropyWEq, hEntropyShiftEq]
  linarith

end ZeroEstimates
