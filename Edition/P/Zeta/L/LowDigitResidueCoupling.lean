/- Reading edition
Constructs balanced residue-rounding maps to couple nondegenerate modular tuples with
low-digit reductions of small disagreement probability and bounds carry errors for integer
lifts and low digits of modular sums.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.M.ModularDigitCarryEstimates
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZetaTheory.ZeroDensityData2.LowDigitCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates ZeroEstimates.Field

theorem measure_exists_mem_le_sum2 {κ : Type} (s : Finset κ) (A : κ → SampleDomain → Prop) :
    prob (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, prob (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (FiniteProbability.prob_eq_zero_of_impossible fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (FiniteProbability.event_measure_le_add_of_imp_or (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def reduceOrFallback (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem sum_residue_indicator_range_mul (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem is_balanced_map_reduce_or_fallback (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    isBalancedMap (fun z : ZMod q × ZMod k => reduceOrFallback k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if reduceOrFallback (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold reduceOrFallback
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← sum_residue_indicator_range_mul m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem isBalanced_pi_map {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, isBalancedMap (f s)) :
    isBalancedMap (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem card_incomplete_block_le (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem is_balanced_map_prod_id {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : isBalancedMap f) :
    isBalancedMap (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem exists_nondegenerate_mod_coupling {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector D (q i))
    (V : SampleDomain → Γ) (hk : ∀ i, k ≤ q i) (hX : Uniform2 (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → SampleDomain → ResidueVector D k, Uniform2 (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, prob (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, hFSpec⟩ := exists_nondegenerate_indep (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : Uniform2 (pair2 (fun o => ((fun i => X i o), V o)) F) := nondegenerate_pair_iff.2 ⟨hX, hF, hFSpec.symm⟩
  let e : ((∀ i, ResidueVector D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := Locality.nondegenerate_comp_equiv hP e
  have h2 := Uniform2.comp h1 (is_balanced_map_prod_id (C := Γ)
    (isBalanced_pi_map (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => reduceOrFallback k (q p.1) z.1 z.2)
      fun (p : ι × D) => is_balanced_map_reduce_or_fallback k (q p.1) (hk p.1)))
  have h3 := Locality.nondegenerate_comp_equiv h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => reduceOrFallback k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => reduceOrFallback k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [reduceOrFallback, hn j (Finset.mem_univ j)])
  refine (FiniteProbability.prob_mono hsub).trans ((measure_exists_mem_le_sum2 _ _).trans ?_)
  have hNondegX : Uniform2 (fun o i => X i o) := Locality.nondegenerate_fst_of_pair (E' := V) hX
  have hj : ∀ j, prob (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, ResidueVector D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => ResidueVector D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : Uniform2 (fun o => X i o j) := Uniform2.comp hNondegX (uniform_fibers_surjective_add_hom g hg)
    rw [Locality.prob_uniform_pred hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold FiniteEntropy.prob
    rw [ZMod.card]
    gcongr
    have := card_incomplete_block_le k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), prob (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ZetaTheory.ZeroDensityData2.LowDigitCoupling

namespace ZetaTheory.ZeroDensityData2.LowDigitCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_apply_eq_int_cast3 (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift, repr_integerLift]

theorem z_le_T_of_withinBounds (E : ZeroDensityData2 L) (hE : E.withinBounds 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.hundred_le) (by norm_num)).trans hE.2.1

theorem thirty_two_dim_le_tau_mul_upsilon (E : ZeroDensityData2 L) (hcR : 2 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hW := E.width_params_exist.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hW.2.2.1
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hBetaTSqLeLo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ hOneLeBetaT hcR).trans hW.2.2.2.1
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ hOneLeBetaT) hBetaTSqLeLo
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hLoLeUpsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ hOneLeLo (by norm_num)).trans hLoSqLeUpsilon
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.primeBound) _
    exact_mod_cast (h1.le.trans h2)
  have hCardDLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hBetaPos : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul hInvBetaLeTau (hBetaTSqLeLo.trans hLoLeUpsilon) (by positivity) E.sc.tauPos.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.hundred_le_T]) (by linarith)
  linarith

theorem card_mul_pow_div_le_tau_div_thirty_two (E : ZeroDensityData2 L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have hOneLeUpsilonCast : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.primeBound
  have hPPowPos : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have hQNonneg2 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos hPPowPos (by positivity)) hq'
  have hTauNonneg : 0 ≤ E.sc.τ := E.sc.tauPos.le
  have hUpsilonLeSq : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ hOneLeUpsilonCast (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd hPPowPos.le
  have a2 := mul_le_mul_of_nonneg_left hq' hTauNonneg
  rw [div_le_iff₀ hQNonneg2]
  nlinarith [mul_nonneg (mul_nonneg hTauNonneg hPPowPos.le) (sub_nonneg.2 hUpsilonLeSq)]

end ZetaTheory.ZeroDensityData2.LowDigitCoupling

namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_family_low_digits_coupling : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (V : SampleDomain → Γ),
      Uniform2 (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → SampleDomain → ResidueVector E.w.D (E.P ^ r), Uniform2 (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, prob (fun o => Ê i o ≠ E.upper_companion r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := LowDigitCoupling.thirty_two_dim_le_tau_mul_upsilon E hE.1 (LowDigitCoupling.z_le_T_of_withinBounds E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, hEhat, hApproxForMost⟩ := LowDigitCoupling.exists_nondegenerate_mod_coupling (E.P ^ r) q Y V hk hU
  refine ⟨Ê, hEhat, fun i => ?_⟩
  have h1 : ∀ o, E.upper_companion r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (LowDigitCoupling.reduction_apply_eq_int_cast3 E r (Y i) o)
  simp only [h1]
  exact (hApproxForMost i).trans (LowDigitCoupling.card_mul_pow_div_le_tau_div_thirty_two E hd (hq i))

theorem exists_low_digits_coupling : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : SampleDomain → ResidueVector E.w.D q') (V : SampleDomain → Γ),
      Uniform2 (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r), Uniform2 (fun o => (Ê o, V o)) ∧
        prob (fun o => Ê o ≠ E.upper_companion r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := exists_family_low_digits_coupling (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : ResidueVector E.w.D q' × Γ ≃ (Unit → ResidueVector E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, hEhat, hApproxForMost⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (Locality.nondegenerate_comp_equiv hU e) (fun _ => hq)
  let e' : (Unit → ResidueVector E.w.D (E.P ^ r)) × Γ ≃ ResidueVector E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), Locality.nondegenerate_comp_equiv hEhat e', hApproxForMost ()⟩

theorem nat_add_lift_and_low_digits_error_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : SampleDomain → ResidueVector E.w.D q) (Y : SampleDomain → ResidueVector E.w.D q₁),
      Uniform2 (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      prob (fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues X Y) o ≠ E.w.galoisIntegerLift 1 X o + E.w.galoisIntegerLift 1 Y o) ≤ E.sc.τ / 32 ∧
        prob (fun o => E.upper_companion r (E.addLiftedResidues X Y) o ≠ E.upper_companion r X o + E.upper_companion r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := LowDigitCoupling.thirty_two_dim_le_tau_mul_upsilon E hE.1 (LowDigitCoupling.z_le_T_of_withinBounds E hE)
  have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair (E := X) (E' := Y) hU
  have hQOneLeQ : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have hNoLargeCoord : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.addLiftedResidues X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [ZeroDensityData2.addLiftedResidues]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : prob (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (LowDigitCoupling.measure_exists_mem_le_sum2 _ _).trans ?_
    have hj : ∀ j, prob (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have hNondegCoord : Uniform2 (fun o => X o j) := by
        have := Uniform2.comp hX (uniform_fibers_surjective_add_hom _ hs)
        convert this using 1
        funext o
        rfl
      have := ZeroEstimates.FrameShift.prob_le_val_le hNondegCoord (q - q₁)
      rwa [Nat.sub_sub_self hQOneLeQ] at this
    have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hQOneMulUpsilonLeQ : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), prob (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ hQNonneg2]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left hQOneMulUpsilonLeQ E.sc.tauPos.le
        nlinarith
  constructor
  · refine (ZeroEstimates.FrameShift.prob_mono10
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, hNoLargeCoord o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (ZeroEstimates.FrameShift.prob_mono10
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, LowDigitCoupling.reduction_apply_eq_int_cast3, hNoLargeCoord o hn j, Nat.cast_add, Int.cast_add]

end ZetaTheory.ZeroDensityData2

end
