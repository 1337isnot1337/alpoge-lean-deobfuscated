/- Reading edition
Builds a Chinese-remainder style bijection on residue pairs and proves independence of its
components for nondegenerate inputs. It also establishes box-sum identities for partition
elements and a pairing monotonicity estimate.
-/

module
public import P.Zeta.L.LiftedResiduePartitionSum
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.V.VanishingWeightGramEstimates
public import P.ZeroEstimates.I.IndependenceTransferUnderDeterminedMaps
public import P.ZeroEstimates.I.IndependentPartitionPairingBounds
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IndependentCoordinates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem primeProduct_factor_coprime {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (primeProductOf Q A α / Q j) = primeProductOf Q A α ∧
      Nat.Coprime (Q j) (primeProductOf Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : primeProductOf Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold primeProductOf
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have hQuotEq : primeProductOf Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [hQuotEq, ← hsplit], ?_⟩
  rw [hQuotEq]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def crtSplit2 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (hPos22 : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ hPos22⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem crtSplit_injective (q n P D Ω : ℕ) [NeZero q] [NeZero n] (hPos22 : 0 < Ω) (hq : Ω ∣ q)
    (hPD : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (crtSplit2 q n P D Ω hPos22 hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [crtSplit2, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [hPD] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have hValEq : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n hValEq)

theorem crtSplit_bijective2 (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (hPos22 : 0 < Ω)
    (hq : Ω ∣ q) (hPD : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (crtSplit2 q n P D Ω hPos22 hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨crtSplit_injective q n P D Ω hPos22 hq hPD hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ hPos22, ← hPD]
  ring

theorem indep_pi_of_mutuallyIndep_pairs {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, SampleDomain → Γ k}
    {R : ∀ k, SampleDomain → Δ k} (hW : mutuallyIndep fun k => pair2 (U k) (R k)) (hU : mutuallyIndep U) (hR : mutuallyIndep R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨loc_family_of_loc hU.1, loc_family_of_loc hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, pair2 (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, pair2, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have hFunExt : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, hFunExt, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hPairEq : (fun ω => pair2 (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [hPairEq]
  exact (h k).2.2 (c k) (z k)

theorem mutually_indep_and_nondegenerate_pairs {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, SampleDomain → ZMod (q k)} {E : ∀ k, SampleDomain → ZMod (n k)}
    {X' : ∀ k, SampleDomain → ZMod (q' k)} (hU : Uniform2 fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    mutuallyIndep (fun k => pair2 (X₁ k) (pair2 (E k) (X' k))) ∧ (∀ k, Uniform2 (pair2 (X₁ k) (pair2 (E k) (X' k)))) ∧
      ∀ k, Uniform2 (pair2 (X₁ k) (E k)) := by
  have h := (nondegenerate_family_iff (E := fun k => pair2 (X₁ k) (pair2 (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := nondegenerate_pair_iff.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := nondegenerate_pair_iff.1 h2
  exact nondegenerate_pair_iff.2 ⟨h1, h4, h3.mono (Locality.factors_through_self _) fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq] at e; exact e.1⟩

theorem indep_crt_components {q n : ℕ} [NeZero q] [NeZero n] {x : SampleDomain → ZMod q} {e : SampleDomain → ZMod n}
    (hxe : Uniform2 (pair2 x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (hPos22 : 0 < Ω) (hq : Ω ∣ q) (hPD : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      determinedBy (pair2 x e) (pair2 (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := crtSplit_bijective2 q n P D Ω hPos22 hq hPD hcop
  have hI := indep_projections_of_equiv hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, crtSplit2, pair2, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, crtSplit2, pair2, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply crtSplit_injective q n P D Ω hPos22 hq hPD hcop
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [crtSplit2, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem finsetBoxSum_filter_eq_ite {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X} (h : FlatSubcone 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    coneSum (Finset.univ.filter p) u = coneSum Finset.univ fun k => if p k then u k else 0 := by
  refine FlatSubcone.cone_sum_eq_of_inner_sum_eq h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [inner_zero_right2]

theorem pairing_add_partitionElement_le {A : ArithmeticModel} (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : Indep Z Z') {x : A.M.F} (hx : Invariant2 Z' x) (hx0 : x.mean2 = 0) {y : A.M.F} (hy : y.mean2 = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 x) + c * pairing2 y (partitionValue A.toEquivariantModel Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2 (x ⊞₂ c • partitionValue A.toEquivariantModel Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [box_zero]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)).IsAdapted2 := (partitionPath_isAdapted hDataZ.1).imp fun _ h => h.scale_transfer_props hc'
    have hF : A.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)) = c • partitionValue A.toEquivariantModel Z :=
      A.toEquivariantModel.scale c _ hc (partitionPath_isAdapted hDataZ.1)
    have hu : Invariant2 Z (A.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ))) := by
      rw [hF]; exact (stabilizer_fixed_closed_subcone Z).1.smul c _ (partitionElement_fixedByStabilizer hDataZ.1)
    have h := pairing_add_gram_le hI ℓ hDataZ hp hu hx hx0 hy
    rwa [hF, inner_smul_right2] at h

theorem finsetBoxSum_smul_partitionElement {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, SampleDomain → Γ k} (hV : mutuallyIndep V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    coneSum Finset.univ (fun k => c • partitionValue W (V k)) = c • partitionValue W (fun ω k => V k ω) := by
  rw [← mix_rows_one_eq_partition_element W hV hL, ZeroEstimates.mixRows, ZeroEstimates.smul_box_sum]
  simp only [Pi.one_apply, one_smul]

theorem parameter_product_bound {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hZLe4 : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have hSCubeLe : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have hTSqGe : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have hTNonneg : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul hTSqGe hSCubeLe (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this hTNonneg
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end ZetaTheory.IndependentCoordinates
