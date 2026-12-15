/- Reading edition
Proves measure monotonicity, a finite union bound, a modular addition overflow probability
estimate, and coordinate nondegeneracy, then bounds the failure probability of the linear
integer-lift relation between consecutive variables.
-/

module

public import P.Zeta.A.AdjacentStepIndexDecomposition
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem prob_mono17 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

theorem prob_exists_le_sum6 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), prob (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem prob_zmod_add_overflow_le {q : ℕ} [NeZero q] {Y : SampleDomain → ZMod q} (hY : Uniform2 Y) (M : ℕ) :
    prob (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [Locality.prob_uniform_pred hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem nondegenerate_X_coord (F : E.DescentStepData) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    Uniform2 (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.nondegenerate_prefix_suffix k hk'
  have h2 := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair h)
  have h3 := ((nondegenerate_family_iff (E := fun (i : Fin (F.S.r + 1 - k)) (o : SampleDomain) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : Uniform2 (F.X.X k) := h3
  exact ((nondegenerate_family_iff (E := fun (j : E.w.D) (o : SampleDomain) => F.X.X k o j)).1 h5).1 c

theorem foldToWindow (F : E.DescentStepData) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    prob (fun o => E.w.galoisIntegerLift 1 (F.X.X' k) o ≠ E.w.galoisIntegerLift 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.galoisIntegerLift 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with hMDef
  have hsub : ∀ o, E.w.galoisIntegerLift 1 (F.X.X' k) o ≠
      E.w.galoisIntegerLift 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.galoisIntegerLift 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have hCarryEq : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [Local2.ModularCascade.Construction3.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, hCarryEq, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc prob _ ≤ prob (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        prob_mono17 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), prob (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        prob_exists_le_sum6 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => prob_zmod_add_overflow_le (nondegenerate_X_coord F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [hMDef]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.supportedSet := hd.trans E.w.card_index_le_scale
          have hc3 : 1 ≤ E.w.supportedSet ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
